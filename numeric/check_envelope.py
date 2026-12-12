"""Numerical diagnostic for the Fourier recursion. Independent of the interval code.

This checks phases, normalizations and inequalities at small sizes using
double precision. It is not a certificate, and it does not use trial bases.
"""
from itertools import product
from math import exp, pi, sqrt
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np


def require(test, label):
    if not test:
        raise AssertionError(label)


def discrepancy(x, y):
    return float(np.max(abs(x - y)))


def kernels(a, t):
    """Evaluate the two representations independently."""
    direct = np.zeros((len(t), len(t), 2, 2), dtype=complex)
    wrapped = np.zeros_like(direct)
    x, y = t[:, None], t[None, :]
    for i, j in product(range(2), repeat=2):
        delta = i - j
        for d in range(-28, 29):
            end = d + delta
            weight = exp(-a * (d*d + d*end + end*end)) / 2
            direct[:, :, i, j] += weight * np.exp(1j * (d*x - end*y))
        for ell in range(-14, 15):
            u = x - y - 2*pi*ell
            w = sqrt(pi / (3*a)) * np.exp(-u*u/(12*a))
            phase = np.exp(-1j*delta*(y + u/2))
            wrapped[:, :, i, j] += w * phase * exp(-a*delta*delta/4) / 2
    require(discrepancy(direct, wrapped) < 2e-13, "Gaussian periodization")
    require(discrepancy(np.trace(direct, axis1=2, axis2=3).mean(axis=0), 1)
            < 2e-13, "trace normalization")
    # Conditional on a given phase difference, even and odd windings
    # give orthogonal qubits. Compute their weights in another basis.
    d = np.arange(1,61)
    def wrapped_beta(theta):
        return 1+2*np.tensordot(np.cos(theta[:,:,None]*d),np.exp(-3*a*d*d/4),
                                 axes=(2,0))

    even = wrapped_beta((x-y)/2)/2
    odd = wrapped_beta((x-y)/2-pi)/2
    eta = exp(-a/4)
    eig = np.stack((even,odd),axis=2)*eta + ((even+odd)*(1-eta)/2)[:,:,None]
    require(discrepancy(np.linalg.eigvalsh(direct),np.sort(eig,axis=2))<2e-13,
            "even and odd winding weights")
    return direct


def matrices(n, h, t):
    """Form Z and V directly from integrated signed paths."""
    words = np.array(list(product((-1,1), repeat=n)))
    up = (words.sum(axis=1)+n)//2
    diff = up[None,:] - up[:,None]

    def offset_matrix(d):
        z = 2*d
        energy = 0
        for slopes in words.T:
            k = slopes[:,None] - slopes[None,:]
            energy = energy + 3*z*z + 3*z*k + k*k
            z = z + k
        return np.exp(-h**3*energy/6) / (2**n)

    freq = np.arange(-n-22,n+23)
    coeff = np.array([offset_matrix(d) for d in freq])
    symbol = np.tensordot(np.exp(1j*np.outer(t, freq)), coeff, axes=(1,0))
    gram = offset_matrix(0)
    marked = gram*(diff == 0)
    phase = np.exp(1j*t[:,None,None]*diff)
    rotated = phase*offset_matrix(diff)
    require(discrepancy(symbol.mean(axis=0), gram)<2e-13, "mean Z")
    require(discrepancy(rotated.mean(axis=0), marked)<2e-13, "mean V")
    require(discrepancy((symbol*phase.conj()).mean(axis=0), offset_matrix(diff))<2e-13,
            "mean conjugation")
    return symbol, rotated, gram, marked


def entropy(X):
    spectrum=np.linalg.eigvalsh(X)
    require(np.min(spectrum)>-2e-13,"nonnegative spectrum")
    return -np.sum(spectrum*np.log2(np.maximum(spectrum,1e-300)),axis=-1)


def test(h):
    a = 2*h**3/3
    beta = 3*a/4
    t = np.arange(96)*(2*pi/96)
    def floor(u):
        return sqrt(pi/u)*exp(-pi*pi/(4*u))
    alpha = (1-exp(-a/4))*floor(3*a)+exp(-a/4)*floor(beta)
    bound = np.log2(np.exp(-beta*np.arange(-60,61)**2).sum())
    kernel = kernels(a,t)
    require(np.linalg.eigvalsh(kernel).min()>alpha/2, "positive component")
    worst = 0.
    previous = None
    for n in range(1,6):
        Z, V, G, M = matrices(n,h,t)
        S = entropy(G)
        D = entropy(M) - S
        F = S - entropy(Z).mean()
        require(0 <= D <= F + 2e-12 and F<=bound+2e-12,"endpoint ordering")
        if n==1:
            prefactor=bound-D
        require(F-D<=prefactor*(1-alpha)**(n-1)+2e-12,"global bound")
        if previous is not None:
            z0,v0,d0,f0=previous
            require(d0<=D+2e-12 and F<=alpha*d0+(1-alpha)*f0+2e-12,"contraction")
            for X0,X in ((z0,Z),(v0,V)):
                # Fuse (i,x) and (j,y) after integrating in s.
                conv=np.einsum("tsij,sxy->tixjy",kernel,X0,optimize=True)
                worst=max(worst,discrepancy(conv.reshape(X.shape)/len(t),X))
        previous = Z,V,D,F
    require(worst<2e-13,"paired recursions")
    gap=f"{F-D:.8g}" if F-D > 2e-12 else "unresolved at tolerance 2e-12"
    print(f"h={h:g}, max recursion error {worst:.2g}, final gap {gap}")


if __name__=="__main__":
    for step in (0.55,1.,1.5):
        test(step)
    print("PASS: floating-point cross-check only.")
