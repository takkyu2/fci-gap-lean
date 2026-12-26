# Proof Architecture

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This document summarizes the mathematical architecture of the formal proofs in
[`FCI/`](../FCI/), covering both the spinless fermion model at filling
$\nu = 1/3$ (`FCI.Box.*`) and the two-orbital hard-core boson model at filling
$\nu = 1/2$ (`FCI.Bose.*`). Every theorem is proved from first principles over
Mathlib v4.36.0 without band projection, external magnetic fields, or trusted
numerical oracles.

## 1. Two-orbital Bloch frames and unprojected parent Hamiltonians

### Fermions at filling $1/3$

Set $g = 2\pi / \sqrt{3}$, $a = \sqrt{g}$, $q = e^{-\pi / \sqrt{3}}$, and
$p_1 = 1/g = \sqrt{3}/(2\pi)$. On the auxiliary triangular lattice
$Z(n) = a(n_x + \frac{1}{2} n_y) + \mathrm{i} \frac{a\sqrt{3}}{2} n_y$
($n = (n_x, n_y) \in \mathbb{Z}^2$), the squared norm is
$\lvert Z(n) \rvert^2 = g\, m(n)$ with $m(n) = n_x^2 + n_x n_y + n_y^2$.
With parity $\sigma(n) = (-1)^{n_x n_y}$ and phase
$\phi_k(n) = \sigma(n) e^{-\mathrm{i}(n_x k_x + n_y k_y)}$, the two entire
functions

$$
\theta_j(k; w) = \sum_{n \in \mathbb{Z}^2} \phi_k(n)\,
  e^{\overline{Z(n)} w - \lvert Z(n) \rvert^2 / 2}\,
  (w - Z(n))^j, \qquad j \in \lbrace 0, 1 \rbrace,
$$

define the $2 \times 2$ Hermitian matrix $G(k)$ with row $0$ given by
$\theta_j(k; 0)$ and row $1$ given by $\partial_w \theta_j(k; 0)$
([`Challenge.lean#L204`](../Challenge.lean#L204)). Scaling by
$C = \mathrm{diag}(\sqrt{1 - p_1}, \sqrt{p_1})$ gives trace

$$
F(k) = \mathrm{tr}\bigl(C G(k) C\bigr)
  = \sum_{n \in \mathbb{Z}^2} \sigma(n) \bigl(1 - m(n)\bigr) q^{m(n)}
    \cos(n_x k_x + n_y k_y).
$$

* **Analytic frame bounds.** Separating the leading shells ($m(n) \le 4$) from
  an explicit radial majorant for $m(n) \ge 7$ proves absolute summability and
  the uniform bounds $967/1000 < F(k) < 106/100$ for all $k \in \mathbb{R}^2$
  without momentum-grid sampling ([`FCI/Frame.lean#L104`](../FCI/Frame.lean#L104)).
* **Rank-one projector via Jensen's formula.** Under lattice translation
  $w \mapsto w + Z(s)$, both $\theta_0$ and $\theta_1$ acquire the same
  quasi-periodic multiplier. Hence the odd entire function
  $\theta_0(k; w)\theta_1(k; -w) - \theta_1(k; w)\theta_0(k; -w)$ vanishes at
  every half-lattice point $Z(s)/2$ while growing at most like
  $C e^{(21/20)\lvert w \rvert^2}$. An explicit Jensen zero-count bound forces
  it to vanish identically ([`FCI/HalfZero.lean#L84`](../FCI/HalfZero.lean#L84));
  differentiating at $w = 0$ yields $\det G(k) = 0$
  ([`FCI/Rank.lean#L86`](../FCI/Rank.lean#L86)). Thus
  $P(k) = C G(k) C / F(k)$ is a smooth rank-one orthogonal projector
  ([`FCI/Bloch.lean#L138`](../FCI/Bloch.lean#L138),
  [`FCI/Bloch.lean#L155`](../FCI/Bloch.lean#L155)).
* **Unprojected parent lower bound.** With dispersion
  $d(k) = 6 - (\cos k_x + \cos k_y)/2 \in [5, 7]$, the one-body symbol
  $h(k) = d(k)(I - P(k))$ satisfies $h(k) \ge 5(I - P(k))$
  ([`FCI/Bloch.lean#L164`](../FCI/Bloch.lean#L164)). Folding onto the periodic
  $L \times H$ torus at twisted momenta $((2\pi j + t_x)/L, (2\pi l + t_y)/H)$
  yields a lower-band projector $P_t$ of rank $LH$
  ([`FCI/Parent.lean#L102`](../FCI/Parent.lean#L102)) and the operator
  inequality
  $\mathrm{samples}(P_t, \psi) + 5\,\langle \psi, d\Gamma(I - P_t) \psi \rangle \le 7\,\langle \psi, (d\Gamma(h_t) + V_{\mathrm{onsite}}) \psi \rangle$
  for every state $\psi$ in the full Fock space
  ([`FCI/Parent.lean#L129`](../FCI/Parent.lean#L129)), where
  $V_{\mathrm{onsite}} = \sum_x n_{x, 0} n_{x, 1}$ is the single inter-orbital
  repulsion per cell.

### Hard-core bosons at filling $1/2$

For two hard-core orbitals per cell on $L \times H = 2 N$, the auxiliary
positions use the doubled horizontal lattice $Z(2 s_x, s_y)$ with two
sub-sites $Z(0, 0)$ and $Z(1, 0)$ and half-width Gaussian kernels
$\exp(\mathrm{expo}(u, w)/2)$ ([`Challenge.lean#L807`](../Challenge.lean#L807)).
Periodizing these coherent states defines a $2 \times 2$ Hermitian Gram matrix
`gram x y` whose trace `normalizer x y` is proved analytically to satisfy

$$
\frac{919}{1000} < \mathrm{normalizer}(k) < \frac{1161}{1000}
$$

for all $k \in \mathbb{R}^2$
([`FCI/Bose/Normalizer.lean#L46`](../FCI/Bose/Normalizer.lean#L46)). The
same half-lattice Wronskian argument gives $\det \mathrm{gram}(k) = 0$, so
`band x y` is a smooth rank-one orthogonal projector
([`FCI/Bose/Bloch.lean#L34`](../FCI/Bose/Bloch.lean#L34),
[`FCI/Bose/Bloch.lean#L42`](../FCI/Bose/Bloch.lean#L42)). With dispersion
$3 - (\cos k_x + \cos k_y)/2 \in [2, 4]$, the hopping-only Hamiltonian
satisfies $2\,\langle \psi, \mathrm{hop}(I - P^{\mathrm{B}}_t)\psi \rangle \le \langle \psi, \mathrm{hop}(h^{\mathrm{B}}_t)\psi \rangle$
([`FCI/Bose/Parent.lean#L80`](../FCI/Bose/Parent.lean#L80)), and its exact
zero modes at fixed charge $N$ are precisely the lower-band hard-core states
([`FCI/Bose/Parent.lean#L84`](../FCI/Bose/Parent.lean#L84)).

## 2. Exact zero-energy multiplet and fixed-box topology

* **Holomorphic zero-mode characterization and exact degeneracy.** For
  fermions at $L H = 3 N > 36$, vanishing of the bare Hamiltonian is equivalent
  to membership in the lower band together with vanishing of the differentiated
  pair annihilator. A center-of-mass translation and Vandermonde-determinant
  cube construction produces three linearly independent zero modes at every
  twist, while a capacity bound shows the dimension is at most three
  ([`FCI/Triplet.lean#L61`](../FCI/Triplet.lean#L61),
  [`FCI/Triplet.lean#L83`](../FCI/Triplet.lean#L83),
  [`FCI/Triplet.lean#L92`](../FCI/Triplet.lean#L92)). For hard-core bosons at
  $L H = 2 N$ ($N \ge 3$), squaring a quarter-period Vandermonde determinant
  yields the exact twofold ground-state doublet
  ([`FCI/Bose/Doublet.lean#L58`](../FCI/Bose/Doublet.lean#L58),
  [`FCI/Bose/Doublet.lean#L66`](../FCI/Bose/Doublet.lean#L66)).
* **Fixed-box spectrum, Chern number, and DC response.** At fixed volume,
  compactness in twist yields a positive gap $\mu d$ in both full Fock space
  and charge $N$ ([`FCI/Spectrum.lean#L36`](../FCI/Spectrum.lean#L36),
  [`FCI/Spectrum.lean#L56`](../FCI/Spectrum.lean#L56)). Transition functions of
  the physical ground frames compute the many-body Chern number $1$ and exact
  twist averages $1/3$ (fermions) and $1/2$ (bosons)
  ([`FCI/Chern.lean#L28`](../FCI/Chern.lean#L28),
  [`FCI/Bose/Hall.lean#L52`](../FCI/Bose/Hall.lean#L52)). Taking the
  zero-rate limit $\eta \downarrow 0$ of the switched linear response at fixed
  volume recovers the Kubo formula and exact equal-weight twist average
  ([`FCI/DC.lean#L73`](../FCI/DC.lean#L73)).
* **Fourier decay and fixed-box truncation.** Real-analyticity of the Bloch
  symbols gives exponential decay of the real-space hopping matrices
  ([`FCI/Endpoint.lean#L15`](../FCI/Endpoint.lean#L15),
  [`FCI/Bose/Short/Symbol.lean#L57`](../FCI/Bose/Short/Symbol.lean#L57)),
  yielding the fixed-box finite-range gap and split-multiplet DC response
  ([`FCI/FiniteRange.lean#L68`](../FCI/FiniteRange.lean#L68),
  [`FCI/BandDC.lean#L39`](../FCI/BandDC.lean#L39)).

## 3. Exact integer contact certificates

To obtain a volume-independent spectral gap, the continuous differentiated-pair
contact form is controlled by discrete lattice samples plus particle-number
deficit using an exchange identity whose positivity is certified by exact
integer arithmetic verified inside Lean's kernel (`decide +kernel`):

* **Fermions ([`FCI/Cert/`](../FCI/Cert/)).** Eighteen integer rows from
  [`inputs/witness.json`](../inputs/witness.json) satisfy
  $\eta_{\mathrm{num}} / \mathrm{den}^2 < 890020 / 10^6$, contraction weight
  ratio $< 161$, and strictly positive three-body margins
  $\ge 1943696 / 10^{12}$ across all 15 nonzero channels
  $z \in \lbrace 2, 4, 5, \dots, 17 \rbrace$
  ([`FCI/Cert/Three.lean#L11`](../FCI/Cert/Three.lean#L11)–[`L19`](../FCI/Cert/Three.lean#L19)).
  For every four-body relative degree $1 \le d \le 26$, exact integer null-row
  penalties and shifted rational $L D L^\top$ remainders (strictly diagonally
  dominant) prove nonnegativity on the antisymmetric contact image
  ([`FCI/Cert/All.lean#L36`](../FCI/Cert/All.lean#L36),
  [`Solution.lean#L171`](../Solution.lean#L171)). The retained low-degree pair
  weights at ratio $255/256$ are separately verified to exceed $990307 / 10^6$
  for $0 \le d \le 25$
  ([`FCI/Cert/Retained.lean#L87`](../FCI/Cert/Retained.lean#L87)), while
  analytic factorial bounds control the infinite odd-exchange tail and
  periodic images (`FCI/Tail.lean`).
* **Hard-core bosons ([`FCI/Bose/Cert/`](../FCI/Bose/Cert/)).** Twelve integer
  rows from [`inputs/boson_witness.json`](../inputs/boson_witness.json) satisfy
  $\eta_{\mathrm{num}} / \mathrm{den}^2 < 601 / 1000$ and positive three-body
  margins $\ge 2724693 / 10^{12}$ for $z \in \lbrace 0, 2, 3, \dots, 11 \rbrace$
  ([`FCI/Bose/Cert/Three.lean#L36`](../FCI/Bose/Cert/Three.lean#L36)–[`L40`](../FCI/Bose/Cert/Three.lean#L40)).
  The two symmetric collision relations ($2\partial_A - \partial_B = 0$ at a
  triple coincidence and parity vanishing at odd $d$) are verified identically
  on all six pair sums for $0 \le d \le 17$
  ([`FCI/Bose/Cert/Six.lean#L31`](../FCI/Bose/Cert/Six.lean#L31)–[`L32`](../FCI/Bose/Cert/Six.lean#L32)),
  and exact integer Gram remainders certify all 18 degrees (`D0` through `D17`).

## 4. Finite-density sampling comparison and uniform parent gaps

Working on the full unprojected Fock space (including arbitrary charge
superpositions), let $X = (N - \mathcal{N})_+$ denote the particle-number
deficit (`Fock.deficit`). A finite sequence of local detector tests combined
with selective unnormalized pair removal (retaining zero-weight branches so no
conditional probability lower bound in rare regions is ever needed) proves a
volume- and twist-uniform inequality

$$
\mathrm{continuousSample}(t, \psi)
  \le C \bigl(\mathrm{samples}(P_t, \psi) + \mathrm{deficit}(N, \psi)\bigr)
$$

for every lower-band state $\psi$ ([`FCI/Uniform.lean#L27`](../FCI/Uniform.lean#L27)).
Pairing this with the unprojected parent lower bound yields a volume-uniform
spectral gap $\mu d$ and chemical-potential interval $(0, \mu_0]$ for the
untruncated fermion parent ([`FCI/UniformForm.lean#L14`](../FCI/UniformForm.lean#L14),
[`FCI/Uniform.lean#L40`](../FCI/Uniform.lean#L40)) and, using the logarithmic
Fourier tail bound, the logarithmic-range perturbation theorem
([`FCI/Uniform.lean#L63`](../FCI/Uniform.lean#L63)). The parallel bosonic
canonical contact and detector-pouring chain (`FCI/Bose/Canonical/`,
`FCI/Bose/Pour/`) proves the volume-uniform parent gap and exact twist-averaged
response $1/2$ for hard-core bosons
([`FCI/Bose/UniformGap.lean#L19`](../FCI/Bose/UniformGap.lean#L19),
[`FCI/Bose/UniformHall.lean#L20`](../FCI/Bose/UniformHall.lean#L20)).

## 5. Local indistinguishability, cooling, and fixed-range stability

Because the unprojected models have exponentially decaying parent hoppings and
are not locally frustration-free in the lattice orbital basis, closing the
uniform gap at a **fixed** finite hopping range $R \ge R_0$ under extensive
local perturbations requires three dedicated ingredients:

1. **Exponential local indistinguishability of the parent.** Combining magnetic
   translation meshes, CAR algebra spans, and local screening yields
   $\lVert Q O Q - \nu \mathrm{Tr}(Q O) Q \rVert \le 2 e^{-a m} \lVert O \rVert$
   on disks of radius $\rho m$ for the unprojected parent
   ([`FCI/ParentBlind.lean#L20`](../FCI/ParentBlind.lean#L20); bosonic version
   in `FCI/Bose/Spin/Blind.lean`).
2. **Dissipative cooling and hole-rank replacement.** On the physical space,
   explicit local Lindblad jump operators (detection followed by finite local
   removal) relax the auxiliary contact operator exponentially fast at rate
   $1/400$ with volume-uniform charge-cost control
   ([`FCI/Cooling.lean#L46`](../FCI/Cooling.lean#L46)). Localized motion of the
   auxiliary zero space and a large-box local replacement argument bound the
   dense alternative linearly in the hole deficit $N - n$
   ([`FCI/DenseDemand.lean#L19`](../FCI/DenseDemand.lean#L19)). Together,
   cooling and hole counting establish volume-uniform stretched-exponential
   relative form bounds for arbitrary local perturbations in terms of the
   unprojected parent Hamiltonian
   ([`FCI/Relative.lean#L55`](../FCI/Relative.lean#L55); bosonic parallel in
   `FCI/Bose/Relax/`, `FCI/Bose/Arc/`, and `FCI/Bose/Spin/Relative.lean`).
3. **Quasi-adiabatic spectral flow and exponential amplification.** Spending
   part of the local perturbation budget on the tail beyond fixed hopping range
   $R \ge R_0$, spectral flow preserves the uniform gap $\mu d$ along the entire
   interpolation $s \in [0, 1]$ with stretched-exponential multiplet splitting
   ([`FCI/Unprojected.lean#L38`](../FCI/Unprojected.lean#L38),
   [`FCI/FixedHall.lean#L20`](../FCI/FixedHall.lean#L20),
   [`FCI/Bose/Spin/FixedGap.lean#L92`](../FCI/Bose/Spin/FixedGap.lean#L92)).
   Finite-time energy filtering and a local-algebra resolvent boost then
   sharpen both the multiplet splitting and local indistinguishability to full
   exponential precision $e^{-b m}$
   ([`FCI/ExponentialHall.lean#L21`](../FCI/ExponentialHall.lean#L21)).

## 6. Charge threading, pointwise curvature, and finite switching rates

* **Physical charge threading.** For each cell $x$, the diagonal occupation-basis
  unitary `seamUnit x t` assigns the signed winding jump across the torus
  seams. Conjugating local self-adjoint charge-conserving terms $Y_x$ by
  `seamUnit x t` defines `TwistedChange` (fermions) and `ThreadedChange`
  (bosons). At $t = 0$, this recovers the full `LocalChange` /
  `BallPerturbation` ball with the exact same radius and norm bound
  ([`FCI/PointwiseHall.lean#L21`](../FCI/PointwiseHall.lean#L21),
  [`FCI/Bose/Spin/Pointwise.lean#L31`](../FCI/Bose/Spin/Pointwise.lean#L31)).
* **Pointwise Hall response and compressed curvature.** Using local charge
  phases and finite-time quasi-adiabatic generators, the twist variation of the
  compressed curvature operator $B(t)$ is controlled exponentially in $m$.
  Combining this with the exact finite-box twist average $\nu \in \lbrace 1/3, 1/2 \rbrace$
  pins both $\lvert \mathrm{equalHall}(t) - \nu \rvert \le e^{-a m}$ and
  $\lVert B(t) - \nu Q(t) \rVert \le e^{-a m}$ uniformly over all twists
  ([`FCI/PointwiseHall.lean#L32`](../FCI/PointwiseHall.lean#L32),
  [`FCI/Bose/Spin/Pointwise.lean#L42`](../FCI/Bose/Spin/Pointwise.lean#L42)).
* **Finite switching rates and simultaneous limit.** By charge conservation of
  the twist-derivative currents, the time-integrated response operator
  $\Sigma_s$ lifts identically from the canonical $N$-particle sector and its
  normalized trace equals the full spectral sum `rateHall` / `pairRate` at
  every $s > 0$ ([`FCI/ChargeResponse.lean#L20`](../FCI/ChargeResponse.lean#L20),
  [`FCI/Bose/Spin/PairTrace.lean#L110`](../FCI/Bose/Spin/PairTrace.lean#L110)).
  Spatial decay around the intersection of the two current cuts yields a
  volume-uniform constant $C > 0$ such that the equal-weight trace error is at
  most $C s^2$ for all $s > 0$, while the coherent operator error is at most
  $C(s^2 + e^{-a m}/s^2)$ for $0 < s \le 1$
  ([`FCI/SwitchRate.lean#L38`](../FCI/SwitchRate.lean#L38),
  [`FCI/CoherentHall.lean#L23`](../FCI/CoherentHall.lean#L23),
  [`FCI/Bose/Spin/Coherent.lean#L32`](../FCI/Bose/Spin/Coherent.lean#L32)).
  Balancing $s = e^{-a L / 4}$ on unperturbed square tori $L = H = 3(j + 1)$
  and $L = H = 2(j + 1)$ gives the simultaneous thermodynamic-and-adiabatic
  sequences ([`FCI/SquareSamples.lean#L34`](../FCI/SquareSamples.lean#L34),
  [`FCI/Bose/Spin/Square.lean#L23`](../FCI/Bose/Spin/Square.lean#L23)).
