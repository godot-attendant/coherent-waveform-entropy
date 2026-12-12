"""Targeted phase checks for the Fourier supplement.

Check the two zero-frequency identities by exact signed paths at short
lengths. Then compute individual entries of the real transformed symbol
from raw complex sums. Entropies alone cannot detect conjugating the symbol.

Only the integer matrix under test is obtained from intercept.parameters.
The reference calculation uses a separate signed-slope recurrence, a
longer sum, complex exponentials and an explicit four-term basis rotation.
"""
from functools import lru_cache
from itertools import product
from random import Random

import intercept
from flint import acb, arb, ctx


def need(value, message):
    if not value:
        raise ArithmeticError(message)


def cost(x, y, offset=0):
    """Half the integrated squared distance in units of h^3 / 6."""
    p = 2 * offset
    r = 0
    for a, b in zip(x, y, strict=True):
        t = a - b
        r += 3*p*p + 3*p*t + t*t
        p += t
    return r


def words(n):
    return tuple(product((-1, 1), repeat=n))


def count(x):
    return x.count(1)


def reverse(x):
    return tuple(-a for a in reversed(x))


def check_constant_terms():
    checked = 0
    for m, n in [(1, 1), (2, 3), (3, 3), (2, 5)]:
        A, B = words(m), words(n)
        for x, y, u, v in product(A, A, B, B):
            p = count(y) - count(x)
            r = count(v) - count(u)
            # U_m^* G_m U_m contributes frequency p. Z_n must supply -p.
            full = cost(x + u, y + v)
            need(cost(x, y) + cost(u, v, -p) == full, "unrecorded product")
            # U_n^* W U_n contributes frequency r.
            need((p + r == 0) == (count(x + u) == count(y + v)), "record mask")
            if p + r == 0:
                need(cost(x, y) + cost(u, v, r) == full, "recorded product")
            need(cost(u, v, r) == cost(reverse(u), reverse(v)), "reversed Gram")
            checked += 1
    print(f"Exact signed paths: {checked} pairs, both constant terms and reversal.")


def check_rotation(n):
    ctx.prec = 192
    make = intercept.parameters(n)
    seq = words(n)
    D = 1 << n
    half = D // 2
    rng = Random(114982)
    pairs = [(0, 0), (0, 1), (0, half-1), (half-1, 0), (half//2, 0),
             (half-1, half-1), (1, 7), (half-2, 13)]
    while len(pairs) < 80:
        pair = rng.randrange(half), rng.randrange(half)
        if pair not in pairs:
            pairs.append(pair)
    worst = 0.0
    checked = 0
    nonzero_cross = 0
    for j in (0, 1, 29, 112, 223, 224):
        ctx.prec = 192
        calc = make(j)
        ctx.prec = 350
        t = 2 * arb.pi() * j / 448
        h = arb(11) / 20
        scale = 1 << 69
        cutoff = n + 11
        phase = {d: acb(0, d*t).exp() for d in range(-cutoff, cutoff + 1)}
        # The first omitted |d| is n+12. This bounds the two tails of Z/2.
        tail = (-2*h**3*n*12**2).exp() / (D * (1 - (-2*h**3*n).exp()))

        @lru_cache(None)
        def weight(g):
            return (-h**3*g/6).exp() / (2*D)

        @lru_cache(None)
        def z(i, k):
            return sum(phase[d] * weight(cost(seq[i], seq[k], d)) for d in phase)

        I = acb(0, 1)
        for i, k in pairs:
            for b, c in product((0, 1), repeat=2):
                # Rotate all four entries of the complex matrix by U* and U.
                left = [1, 1] if not b else [-I, I]
                right = [1, 1] if not c else [I, -I]
                true = sum(left[u] * right[v] * z((i, D-i-1)[u], (k, D-k-1)[v])
                           for u, v in product((0, 1), repeat=2)) / 2
                need(true.imag.contains(0), "real basis")
                got = int(calc[i+b*half, k+c*half])
                error = abs(true.real * scale - got) + 2 * scale * tail
                need(error < 2, f"signed rounding at {(n, j, i, k, b, c)}")
                worst = max(worst, float(error.upper()))
                checked += 1
                nonzero_cross += b != c and abs(got) > 2
    need(nonzero_cross > 0, "phase-sensitive entries required")
    print(f"n={n}: {checked} sampled signed entries, largest error estimate "
          f"{worst:.6f} grid units. Each checked below two.")


def main():
    ctx.threads = 1
    check_constant_terms()
    for n in (8, 9):
        check_rotation(n)
    print("PASS: these are sample checks of the Fourier implementation.")


if __name__ == "__main__":
    main()
