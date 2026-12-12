# A finite phase model for the endpoint record

This is a supplementary mathematical argument. The finite-memory contraction uses [Chen, Kato and Brandão, Proposition III.2, (38)–(41), p. 15](https://arxiv.org/pdf/2010.14682v3#page=15). Their definition on pp. 6–7 takes finite-dimensional systems. The following construction represents each required output block *exactly* with finite classical memory, even though the natural phase variable ranges over a circle. The memory dimension can grow with the requested block length.

## Angular identity

Keep the paper's notation $a=2h^3/3$, $\beta=3a/4$, $\kappa=1-\exp(-a/4)$, and $L(t)=\sqrt{\pi/t}\exp(-\pi^2/(4t))$. Set $|t\rangle=(|0\rangle+e^{-it}|1\rangle)/\sqrt 2$ and

$$
R(t)=\frac{\kappa}{2}I+(1-\kappa)|t\rangle\langle t|.
$$

This qubit is the average of $|t+\zeta\rangle\langle t+\zeta|$ with $\zeta$ centered Gaussian of variance $a/2$. Generate the sites in reversed word order. At each site choose a fresh centered Gaussian $\psi$ of variance $2\beta$, emit $R(\theta+\psi)$, and replace $\theta$ by $\theta+2\psi$ modulo $2\pi$.

For two bit strings in this order put $s_j=x_j-y_j$ and $p_j=\sum_{k>j}s_k$. The local phase at site $j$ contributes to the matrix entry through the exponent $-i(2p_j+s_j)\psi_j$ after accounting for the later sites. With $q_j=p_j+s_j$, the multiplier is

$$
 e^{-\beta(2p_j+s_j)^2-a s_j^2/4}
 =e^{-a(p_j^2+p_j q_j+q_j^2)}.
$$

The product carries normalization $2^{-n}$ and phase $e^{-i\theta_0\sum_j s_j}$. Thus a fixed zero initial phase produces $G_n$ in reversed order. A uniform initial phase gives $M_n$. For any initial phase the conditional state is unitarily equivalent to $G_n$.

## Exact finite memory for a fixed horizon

Fix $N\ge1$. Choose integers $M>J\ge2N+1$ and set

$$
  t_j=\pi j/M,\qquad p(j)=\frac{1}{2M}\sum_{k=-J}^J e^{-\beta k^2}e^{ikt_j},
  \qquad 0\le j<2M.
$$

Write $\tau_J=\sum_{|k|>J}e^{-\beta k^2}$. Gaussian periodization gives

$$
 K_t(x)=\sum_{k\in\mathbb Z}e^{-t k^2}e^{ikx}
 =\sqrt{\pi/t}\sum_{\ell\in\mathbb Z}e^{-(x-2\pi\ell)^2/(4t)}
 \ge L(t).
$$

Therefore $2M p(j)\ge L(\beta)-\tau_J>0$ for large $J$. Orthogonality on the $2M$ roots gives $\sum_jp(j)e^{id t_j}=e^{-\beta d^2}$ for $|d|\le J$, including normalization at $d=0$. There is no aliasing because $2J<2M$.

Use $\psi=t_j$ with probability $p(j)$. The angle $\theta$ now takes the $M$ values $2\pi l/M$. All frequencies needed for lengths $n\le N$ obey $|2p_j+s_j|\le 2N-1$, and the initial-phase frequency obeys $|\sum_j s_j|\le N<M$. The matrices for all these lengths are exactly the desired ones, both for a fixed zero initial phase and for the uniform initial phase. If $X$ is a reference storing the initial uniform phase and $Y^n$ is the qubit output, the classical–quantum mutual information consequently satisfies

$$
 I(X:Y^n)=T_n-S_n=D_n .
$$

## Bounds on the joint step

Let the channel measure its incoming memory register in the phase basis and prepare the emitted qubit and updated phase as just described. For each input $\theta$ and outgoing $\theta+2t_j$, with $0\le j<M$, the corresponding joint output block is

$$
 A_j=p(j)R(\theta+t_j)+p(j+M)R(\theta+t_j+\pi).
$$

The two terms have complementary rank-one projectors in their decompositions. Since $R(t)+R(t+\pi)=I$ and $2M p(j)\le\Theta(\beta)$, the upper bound is $A_j\preceq \Theta(\beta)I/(2M)$. Keeping only the even Fourier modes gives
$M[p(j)+p(j+M)]\ge L(4\beta)-\tau_J$. Thus

$$
 A_j\succeq\frac{\lambda-\tau_J}{2M}I,\qquad
 \lambda=\kappa L(3a)+(1-\kappa)L(\beta)\in(0,1).
$$

Each $L(t)<1$ since $K_t$ has mean one and is nonconstant. The channel consequently has a constant-output component of weight $\lambda-\tau_J>0$, with joint output $I/(2M)$. The remaining channel is obtained by subtracting this multiple from each prepared state and normalizing. The input is measured first, so positivity of each residual state suffices for complete positivity.

## Contraction and an alternative tail estimate

Write $C_n$ for the classical memory after emitting $n$ outputs. By the upper bound on each block and comparison to $\sigma=I/(2M)$, every state $\rho_\theta$ of $Y_1 C_1$ conditional on $X=\theta$ satisfies $D(\rho_\theta\Vert\sigma)\le C_h$. Averaging gives $I(X:Y_1 C_1)\le C_h$, since the average divergence is this mutual information plus $D(\overline\rho\Vert \sigma)$. The chain rule gives $I(X:C_1\mid Y_1)\le C_h-D_1$.

Apply [Chen, Kato and Brandão, Proposition III.2, (39)](https://arxiv.org/pdf/2010.14682v3#page=15) with the memory as input and the qubit as the new conditioning register. The proof needs only the fixed-output component. Indeed, for fixed $AB$ the quantity $I(A:D\mid B)=I(A:BD)-I(A:B)$ is convex in the joint state by joint convexity of relative entropy. For $D$ equal to the new qubit and memory together the constant-output contribution is zero. The other component is bounded by the previous conditional mutual information by data processing. The chain rule allows moving the new qubit from $D$ into $B$ without increasing the bound.

For $1\le n\le N$, the future outputs are obtained from $C_n$ by a channel. Therefore

$$
 D_N-D_n=I(X:Y_{n+1}\cdots Y_N\mid Y^n)
 \le I(X:C_n\mid Y^n)
 \le (C_h-D_1)(1-\lambda+\tau_J)^{n-1}.
$$

At fixed $N,n$ the left side is independent of large $J$. Let $J\to\infty$ and then $N\to\infty$ to obtain

$$
 0\le b+c-D_n\le(C_h-D_1)(1-\lambda)^{n-1}.
$$

This alternative derivation uses neither a conjecture about arbitrary quantum channels nor a fixed finite memory dimension as $N$ grows.

## Closest optics and information-theory comparisons

* [Jarzyna, Banaszek and Demkowicz-Dobrzański, Section 3, (14)–(19)](https://arxiv.org/pdf/1307.6871v2#page=7) use a uniform first phase with independent wrapped Gaussian increments directly between optical bins. Here only the hidden boundary phase has independent increments. For the emitted pure-state phases $\phi_j=\theta_{j-1}+\psi_j+\zeta_j$, adjacent unwrapped increments have variance $4a$ and covariance $a$. The circular dependence is visible from $\mathbb E e^{i(\Delta_j+\Delta_{j+1})}=e^{-5a}$ versus the product $e^{-4a}$.
* [Wiseman, p. 1](https://arxiv.org/pdf/2512.01230v3#page=1) treats Rényi-2 entropy flow for a fixed-magnitude laser with phase diffusion. The waveform observable is the von Neumann entropy of the uniformly weighted real ramps.
* [Gier and Crutchfield, Section 3.8, Propositions 11 and 12](https://www.mdpi.com/1099-4300/27/6/599) give the stationary excess-entropy interpretation of $c$ for the auxiliary process once its finiteness is shown. The unrecorded entropy $S_n$ has $S_2>2S_1$, precluding an interpretation as block entropy of a stationary source.
* [Chen, Kato and Brandão, Proposition III.2](https://arxiv.org/pdf/2010.14682v3#page=15) supply the finite-dimensional contraction principle. Their generic statement leaves the sign-waveform identification, finite-horizon realization, dimension-independent bounds, and the two-sided rate and intercept conclusions to be established for the model.
