# Uniform Spectral Gaps and Quantized Hall Response in Unprojected Fractional Chern Insulators

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves—without
band projection, at zero net magnetic field, with ordinary commuting lattice
translations, and with a **fixed finite hopping range** independent of system
size—that two explicit two-orbital tight-binding lattice models host stable,
uniformly gapped fractional Chern insulator phases with quantized many-body
Hall response:

1. **Spinless fermions at $\nu = 1/3$ filling ($L H = 3 N$).** Acting on the
   full $2^{2 L H}$-dimensional occupation basis with two orbitals per cell,
   a finite dispersive upper band, fixed finite-range hopping, and a single
   repulsive on-site inter-orbital density interaction $\sum_x n_{x, 0} n_{x, 1}$,
   the model exhibits a volume-uniform spectral gap above a threefold
   ground-state cluster, stability across a volume-independent open ball of
   finite-range charge-conserving perturbations, exponential splitting and
   local indistinguishability, many-body Chern number $1$, exact finite-box
   twist-averaged Hall conductance $1/3$, exponential pointwise curvature
   flatness, and coherent finite-switching-rate operator error
   $C(s^2 + e^{-a m}/s^2)$.
2. **Hard-core bosons at $\nu = 1/2$ filling ($L H = 2 N$).** Acting on the
   full two-orbital hard-core spin space ($n_{x, \alpha} \in \lbrace 0, 1 \rbrace$)
   with a finite dispersive upper band and fixed finite-range hopping **alone**
   (no additional density interaction at zero perturbation), the model exhibits
   the parallel uniform spectral gap above a twofold ground-state doublet,
   local perturbation stability, exponential splitting and local
   indistinguishability, many-body Chern number $1$, exact finite-box
   twist-averaged Hall conductance $1/2$, exponential pointwise curvature
   flatness, and coherent finite-switching-rate operator error
   $C(s^2 + e^{-a m}/s^2)$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Fermion model at filling $1/3$

Set $g = 2\pi / \sqrt{3}$, $z_n = \sqrt{g}(n_x + e^{\mathrm{i}\pi/3} n_y)$ for
$n = (n_x, n_y) \in \mathbb{Z}^2$, $p_1 = 1/g = \sqrt{3}/(2\pi)$, and
$C = \mathrm{diag}(\sqrt{1 - p_1}, \sqrt{p_1})$. For $k = (k_x, k_y) \in \mathbb{R}^2$,
the two columns of the $2 \times 2$ Hermitian matrix $G(k)$ are the values and
holomorphic first derivatives at $w = 0$ of the entire functions

$$
f_j(k; w) = \sum_{n \in \mathbb{Z}^2} (-1)^{n_x n_y}
  e^{-\mathrm{i}(n_x k_x + n_y k_y)}
  e^{\overline{z_n} w - \lvert z_n \rvert^2 / 2} (w - z_n)^j,
\qquad j = 0, 1.
$$

Normalizing by $F(k) = \mathrm{tr}(C G(k) C)$ (which satisfies
$967/1000 < F(k) < 106/100$ uniformly on $\mathbb{R}^2$) produces a rank-one
orthogonal projector $P(k) = C G(k) C / F(k)$ and the two-orbital Bloch
hopping symbol

$$
h(k) = \left(6 - \frac{\cos k_x + \cos k_y}{2}\right)\bigl(I - P(k)\bigr).
$$

The real-space hopping amplitudes $\hat{h}(n)$ are defined by Fourier
integration before choosing any system size, truncated to the taxicab ball
$\lvert n_x \rvert + \lvert n_y \rvert \le R$, and folded onto the periodic
$L \times H$ torus at twisted momenta
$((2\pi j + t_x)/L, (2\pi l + t_y)/H)$ to obtain the finite-range hopping
matrix $h_{R, t}$. On the full two-orbital fermionic Fock space with creation
and annihilation operators obeying the canonical anticommutation relations
(CAR), the physical Hamiltonian at filling $M = L H = 3 N$ is

$$
K(t) = d\Gamma(h_{R, t}) + \sum_{x} n_{x, 0} n_{x, 1} - \mu (\mathcal{N} - N) + W(t).
$$

The upper band remains fully present (with dispersion in $[5, 7]$), and the
chemical-potential term vanishes identically on the canonical $N$-particle
sector.

Write $m = \min(L, H)$. For any chemical potential $0 < \mu \le \mu_0$ and
aspect-ratio bound $\kappa \ge 1$, the flagship fermion theorem
[`FCI.Box.coherent_hall`](Challenge.lean#L732) produces $\rho, b, a > 0$ and a
minimum cutoff $R_0 \in \mathbb{N}$; for every perturbation radius $r \ge 0$ it
produces $\epsilon > 0$; and for every **fixed** finite hopping range
$R \ge R_0$ it produces $C > 0$ and a box threshold $m_0 \in \mathbb{N}$ such
that on every torus with $m \ge m_0$, $\max(L, H) \le \kappa m$, and
$L H = 3 N$, for every physical charge-threaded local perturbation $W(t)$
(`TwistedChange r ε W`) and every real twist $t = (t_x, t_y)$:

**Uniform spectral gap and exponential splitting in both ensembles.**
Counting eigenvalues upwards with multiplicities in both the full Fock space
and the canonical $N$-particle sector,

$$
E_3 - E_1 \le 2 e^{-b m}, \qquad
E_4 - E_3 \ge \mu d - e^{-b m} \ge \frac{127}{128}\,\mu d.
$$

**Smooth occupied projector and local indistinguishability.** The lowest
three-dimensional spectral subspace lies entirely inside charge $N$, with a
smooth $2\pi$-periodic orthogonal projector $Q(t)$ allowing arbitrary
internal level crossings. For every local CAR observable $O$ generated on a
disk $\lVert z_n \rVert \le \rho m$ around any cell $x$,

$$
\left\lVert Q O Q - \frac{1}{3}\,\mathrm{Tr}(Q O)\, Q \right\rVert
  \le e^{-b m} \lVert O \rVert.
$$

**Many-body Chern number and pointwise Hall curvature.** With orientation
$dt_x \wedge dt_y$, the many-body Chern number of $Q$ is $1$. Defining the
compressed curvature operator
$B(t) = (2\pi / \mathrm{i})\, Q(t)[\partial_x Q(t), \partial_y Q(t)] Q(t)$ in
units of $e^2/h$, the equal-weight DC response
$\mathrm{equalHall}(t) = \frac{1}{3}\mathrm{Tr}(B(t))$ has exact finite-box
twist average $1/3$, and uniformly in $t$,

$$
\left\lvert \mathrm{equalHall}(t) - \frac{1}{3} \right\rvert \le e^{-a m},
\qquad
\left\lVert B(t) - \frac{1}{3}\, Q(t) \right\rVert \le e^{-a m}.
$$

**Finite switching rate and coherent response.** For switching rate $s > 0$,
let $J_s(A) = \int_0^\infty e^{-s\tau} e^{-\mathrm{i}\tau K} A e^{\mathrm{i}\tau K}\, d\tau$
with signed current operators $A_x = -\partial_x K$ and $A_y = -\partial_y K$,
and define

$$
\Sigma_s = \frac{2\pi}{\mathrm{i}} \frac{1}{2 s}\,
  Q \bigl([A_x, J_s(A_y)] - [A_y, J_s(A_x)]\bigr) Q.
$$

By [`FCI.Box.charge_response`](Challenge.lean#L715), $\Sigma_s$ lifts exactly
from the canonical $N$-particle sector and its normalized trace equals the
full antisymmetric spectral sum $\mathrm{rateHall}(s)$ (which includes
intratriplet transitions) in both ensembles for every $s > 0$, converging to
$\mathrm{equalHall}(t)$ as $s \downarrow 0$. Uniformly in $L, H, W, t$,

$$
\left\lvert \mathrm{rateHall}(s) - \mathrm{equalHall}(t) \right\rvert
  \le C s^2 \quad (s > 0),
\qquad
\left\lVert \Sigma_s - \frac{1}{3}\, Q(t) \right\rVert
  \le C \left(s^2 + \frac{e^{-a m}}{s^2}\right) \quad (0 < s \le 1).
$$

**Simultaneous thermodynamic and adiabatic sequence.**
[`FCI.Box.square_samples`](Challenge.lean#L760) realizes an explicit sequence
of unperturbed square tori $L = H = 3(j + 1)$, $N = 3(j + 1)^2$ with a single
fixed finite range $R$ and exponentially decreasing switching rate
$s = e^{-a' L}$ satisfying $\lVert \Sigma_s - \frac{1}{3} Q \rVert \le s$ for
all $j \ge j_0$.

By [`FCI.Box.local_threading`](Challenge.lean#L671), `TwistedChange r ε`
includes zero and realizes every allowed zero-twist local perturbation
(`LocalChange r ε`) at $t = 0$ with the same radius $r$ and local cell norm
$\epsilon$. For arbitrary smooth periodic local perturbations obeying the
per-twist norm bound (not necessarily charge-threaded),
[`FCI.Box.exponential_hall`](Challenge.lean#L626) establishes the uniform gap,
exponential splitting, exponential local indistinguishability, Chern number $1$,
and exact finite-box DC twist average $1/3$ along the entire interpolation
$s \in [0, 1]$ from the untruncated parent.

## Hard-core boson model at filling $1/2$

The second model acts on the $2^{2 L H}$-dimensional two-orbital hard-core
boson space with $L H = 2 N$. Each orbital has occupation $0$ or $1$; the
lowering operator $b_j$ removes a particle with coefficient $1$ on an occupied
orbital and vanishes on an empty one, while operators on distinct orbitals
commute. With the $2 \times 2$ Gaussian Gram projector `FCI.Bose.band`
(whose normalizing trace satisfies $919/1000 < \mathrm{normalizer}(k) < 1161/1000$
everywhere on $\mathbb{R}^2$), dispersion $3 - (\cos k_x + \cos k_y)/2 \in [2, 4]$,
and the same taxicab Fourier truncation prior to periodization, the physical
Hamiltonian is

$$
K_{\mathrm{B}}(t) = \sum_{i, j} h^{\mathrm{B}}_{R, t}(i, j)\, b_i^\dagger b_j - \mu (\mathcal{N} - N) + W(t).
$$

At $W = 0$, the per-orbital hard-core constraint and finite-range hopping
suffice with **no additional density-density interaction**.

[`FCI.Bose.Spin.Response.coherent_hall`](Challenge.lean#L947) proves the exact
parallel theorem with its own positive constants and rank-2 doublet
projector $Q(t)$: in both full spin space and charge sector $N$,

$$
E_2 - E_1 \le 2 e^{-b m}, \qquad
E_3 - E_2 \ge \mu d - e^{-b m} \ge \frac{127}{128}\,\mu d,
$$

with exponential local indistinguishability using $1/2$ in place of $1/3$ for
the spin algebra generated on disks of radius $\rho m$, many-body Chern number
$1$, exact finite-box twist average $1/2$, pointwise and compressed-curvature
errors at most $e^{-a m}$, fixed-charge lift and trace equality
([`charge_response`](Challenge.lean#L932)), full zero-twist perturbation ball
recovery ([`local_threading`](Challenge.lean#L925)), switching bounds
$\lvert \mathrm{pairRate}(s) - \mathrm{equalHall}(t) \rvert \le C s^2$ and
$\lVert \Sigma_s - \frac{1}{2} Q(t) \rVert \le C(s^2 + e^{-a m}/s^2)$, and a
simultaneous square-torus sequence $L = H = 2(j + 1)$, $N = 2(j + 1)^2$
([`square_samples`](Challenge.lean#L975)).

## Verified theorems

[comparator.json](comparator.json) specifies 27 comparison targets verified by
Lake Comparator. [Challenge.lean](Challenge.lean) (991 physical lines, 58,477
bytes) imports only 16 pinned `Mathlib` submodules and places a single
intentional `by sorry` placeholder at each of the 27 theorem statements.
[Solution.lean](Solution.lean) and the 1,518 modules under [`FCI/`](FCI/)
prove all 27 targets without importing `Challenge.lean`, contain zero `sorry`
placeholders, and depend exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`FCI.Cert.contact_certificate`](Challenge.lean#L145) | 18-row integer positivity certificate controlling all nonzero three-body channels ($z \in \lbrace 2, 4, \dots, 17 \rbrace$), contraction weight, and four-body antisymmetric contact forms for degrees $1 \le d \le 26$. | [Solution](Solution.lean#L171) |
| [`FCI.Box.finite_spectrum`](Challenge.lean#L275) | Fixed-box twist-uniform fermion parent triplet and gap in both full Fock space and charge $N$ for $L H = 3 N > 36$, under self-adjoint perturbations of small global form norm. | [Spectrum](FCI/Spectrum.lean#L36) |
| [`FCI.Box.exact_spectrum`](Challenge.lean#L284) | Exact zero-energy triplet and positive gap for the unperturbed fermion parent at fixed volume. | [Spectrum](FCI/Spectrum.lean#L56) |
| [`FCI.Box.parent_chern`](Challenge.lean#L363) | Smooth periodic rank-3 ground projector across $\mu \in (0, \mu_0]$ with many-body Chern number $1$ and exact equal-weight twist average $1/3$. | [Chern](FCI/Chern.lean#L28) |
| [`FCI.Box.parent_hall`](Challenge.lean#L370) | Fixed-box zero-switching-rate limit of the switched Hall response to the Kubo formula and exact twist average $1/3$ for the fermion parent. | [DC](FCI/DC.lean#L73) |
| [`FCI.Box.local_tail`](Challenge.lean#L436) | Exponential decay of real-space fermion hopping amplitudes, weighted Fourier tail bound, uniform symbol truncation error, and global operator-norm error bound. | [Endpoint](FCI/Endpoint.lean#L15) |
| [`FCI.Box.finite_range`](Challenge.lean#L447) | Fixed-box spectral gap along the interpolation to finite hopping range $R \ge R_0$ with global-norm charge-conserving perturbations. | [FiniteRange](FCI/FiniteRange.lean#L68) |
| [`FCI.Box.truncated_hall`](Challenge.lean#L458) | Fixed-box finite-range fermion model with on-site repulsion only: split triplet projector, Chern number $1$, zero-rate limit, and exact twist average $1/3$. | [Endpoint](FCI/Endpoint.lean#L33) |
| [`FCI.Box.finite_hall`](Challenge.lean#L468) | Fixed-box finite-range fermion model with smooth periodic global-norm perturbations along the interpolation path. | [BandDC](FCI/BandDC.lean#L39) |
| [`FCI.Box.uniform_sampling`](Challenge.lean#L518) | Volume- and twist-uniform finite-density sampling inequality bounding continuous differentiated pair contact by lattice samples plus particle-number deficit $(N - \mathcal{N})_+$ for all lower-band states. | [Uniform](FCI/Uniform.lean#L27) |
| [`FCI.Box.uniform_parent_hall`](Challenge.lean#L525) | Volume-uniform spectral gap $\mu d$, chemical-potential interval $(0, \mu_0]$, Chern number $1$, and exact twist-averaged DC Hall response $1/3$ for the untruncated fermion parent. | [Uniform](FCI/Uniform.lean#L40) |
| [`FCI.Box.logarithmic_hall`](Challenge.lean#L534) | Volume-uniform gap, Chern number $1$, and exact twist-averaged response with logarithmic hopping range $R \gtrsim \log(L H / \epsilon)$ and global-norm perturbations. | [Uniform](FCI/Uniform.lean#L63) |
| [`FCI.Box.parent_indistinguishable`](Challenge.lean#L549) | Exponential local indistinguishability of the unprojected fermion parent ground triplet for all local CAR observables on disks of radius $\rho \min(L, H)$. | [ParentBlind](FCI/ParentBlind.lean#L20) |
| [`FCI.Box.fixed_gap`](Challenge.lean#L590) | Fixed volume-independent hopping range $R \ge R_0$ and volume-independent local perturbation ball (`LocalChange r ε`): uniform spectral gap and stretched-exponential triplet splitting in both ensembles. | [Unprojected](FCI/Unprojected.lean#L38) |
| [`FCI.Box.fixed_hall`](Challenge.lean#L610) | Fixed hopping range with smooth periodic local perturbations: occupied triplet projector, Chern number $1$, zero-rate limit, and exact finite-box twist average $1/3$. | [FixedHall](FCI/FixedHall.lean#L20) |
| [`FCI.Box.exponential_hall`](Challenge.lean#L626) | Fixed hopping range along the entire interpolation $s \in [0, 1]$ with exponential triplet splitting and exponential local indistinguishability in $\min(L, H)$. | [ExponentialHall](FCI/ExponentialHall.lean#L21) |
| [`FCI.Box.local_threading`](Challenge.lean#L671) | Physical charge threading (`TwistedChange r ε`) contains zero and recovers the entire zero-twist perturbation ball `LocalChange r ε` without loss of radius or strength. | [PointwiseHall](FCI/PointwiseHall.lean#L21) |
| [`FCI.Box.pointwise_hall`](Challenge.lean#L679) | Fixed hopping range with charge-threaded local perturbations: exponential pointwise Hall deviation and compressed-curvature flatness $\lVert B(t) - \frac{1}{3} Q(t) \rVert \le e^{-a m}$ at every twist. | [PointwiseHall](FCI/PointwiseHall.lean#L32) |
| [`FCI.Box.charge_response`](Challenge.lean#L715) | Exact canonical-sector lift of the time-integrated finite-rate operator $\Sigma_s$ and equality of both normalized traces with `rateHall` for every $s > 0$. | [ChargeResponse](FCI/ChargeResponse.lean#L20) |
| [`FCI.Box.coherent_hall`](Challenge.lean#L732) | Flagship fermion theorem: fixed finite range, uniform gap, local stability, exponential splitting and indistinguishability, Chern number $1$, pointwise curvature flatness, uniform $O(s^2)$ equal-weight error, and coherent error $C(s^2 + e^{-a m}/s^2)$. | [CoherentHall](FCI/CoherentHall.lean#L23) |
| [`FCI.Box.square_samples`](Challenge.lean#L760) | Unperturbed square-torus sequence $L = H = 3(j + 1)$ with fixed $R$ and exponentially slow rate $s = e^{-a' L}$ achieving $\lVert \Sigma_s - \frac{1}{3} Q \rVert \le s$. | [SquareSamples](FCI/SquareSamples.lean#L34) |
| [`FCI.Bose.parent_hall`](Challenge.lean#L844) | Fixed-box untruncated two-orbital hard-core boson parent ($L H = 2 N$, $N \ge 3$): exact rank-2 doublet, positive gap, Chern number $1$, zero-rate limit, and exact twist average $1/2$. | [Bose/Hall](FCI/Bose/Hall.lean#L52) |
| [`FCI.Bose.uniform_parent_hall`](Challenge.lean#L852) | Volume-uniform gap, chemical-potential interval, Chern number $1$, and exact twist-averaged DC response $1/2$ for the untruncated hard-core boson parent. | [Bose/UniformHall](FCI/Bose/UniformHall.lean#L20) |
| [`FCI.Bose.Spin.Response.local_threading`](Challenge.lean#L925) | Physical spin charge threading (`ThreadedChange r ε`) contains zero and recovers the entire zero-twist perturbation ball `BallPerturbation r ε` at $t = 0$. | [Bose/Spin/Pointwise](FCI/Bose/Spin/Pointwise.lean#L31) |
| [`FCI.Bose.Spin.Response.charge_response`](Challenge.lean#L932) | Exact canonical-sector lift of $\Sigma_s$ and equality of both normalized traces with `pairRate` for hard-core bosons at every $s > 0$. | [Bose/Spin/PairTrace](FCI/Bose/Spin/PairTrace.lean#L110) |
| [`FCI.Bose.Spin.Response.coherent_hall`](Challenge.lean#L947) | Flagship hard-core boson theorem: fixed finite hopping range, uniform doublet gap, local stability, exponential splitting and indistinguishability, Chern number $1$, pointwise curvature flatness, $O(s^2)$ equal-weight error, and coherent error $C(s^2 + e^{-a m}/s^2)$. | [Bose/Spin/Coherent](FCI/Bose/Spin/Coherent.lean#L32) |
| [`FCI.Bose.Spin.Response.square_samples`](Challenge.lean#L975) | Unperturbed square-torus sequence $L = H = 2(j + 1)$ with fixed $R$ and exponentially slow rate $s = e^{-a' L}$ achieving $\lVert \Sigma_s - \frac{1}{2} Q \rVert \le s$. | [Bose/Spin/Square](FCI/Bose/Spin/Square.lean#L23) |

## How the proof works

Both the fermion $1/3$ and hard-core boson $1/2$ proofs follow a unified seven-stage
architecture, proved completely from first principles in [`FCI/`](FCI/):

1. **Bloch frame and holomorphic zero modes.** Absolute convergence, analytic
   lower bounds on the frame normalizers ($F(k) > 967/1000$ for fermions,
   $\mathrm{normalizer}(k) > 919/1000$ for bosons), and a half-lattice zero
   count via Jensen's formula show that $P(k)$ and `Bose.band` are smooth
   rank-one projectors. Differentiated pair annihilation characterizes zero
   energy on the unprojected Fock space, and a Vandermonde-determinant power
   construction yields the exact threefold (fermion) and twofold (boson)
   ground-state subspaces at every twist.
2. **Exact integer contact positivity certificates.** For fermions, 18 integer
   rows from [`inputs/witness.json`](inputs/witness.json) control all nonzero
   three-body channels ($z \in \lbrace 2, 4, \dots, 17 \rbrace$) and all
   four-body antisymmetric contact forms for degrees $1 \le d \le 26$ via
   kernel-reduced exact integer Gram remainders and null-space penalties. For
   hard-core bosons, 12 integer rows from
   [`inputs/boson_witness.json`](inputs/boson_witness.json) verify the
   symmetric contact forms through degree $17$ modulo the two collision
   constraints on the six pair choices. Separate analytic tail bounds control
   infinite-degree remainders and periodic images.
3. **Finite-density sampling comparison and uniform parent gap.** Combining
   selective unnormalized pair removal with a finite sequence of detector tests
   bounds the continuous contact form by lattice samples plus particle-number
   deficit $(N - \mathcal{N})_+$ uniformly in twist and large volume, without
   requiring conditional-probability lower bounds in rare regions. Together
   with the one-body lower bound on the upper band, this yields the
   volume-uniform parent gaps in both ensembles.
4. **Dissipative cooling, hole counting, and relative form bounds.** Local
   Lindblad cooling jumps (detection followed by finite local removal) relax
   the auxiliary contact operator uniformly in volume, twist, and charge.
   Combined with localized motion of the auxiliary zero space and a
   large-box local replacement argument, this yields a volume-uniform relative
   form bound for local perturbations in terms of the unprojected parent
   Hamiltonian.
5. **Fixed hopping range and exponential precision.** Quasi-adiabatic spectral
   flow closes the uniform gap along the interpolation to fixed finite hopping
   range $R \ge R_0$ and arbitrary local perturbations in a volume-independent
   ball. Finite-time energy filtering and a local-algebra resolvent boost then
   upgrade stretched-exponential splitting and coarse indistinguishability to
   full exponential decay $e^{-b m}$ in the shorter torus side $m = \min(L, H)$.
6. **Many-body Chern number and pointwise curvature flatness.** Physical frame
   transition functions yield Chern number $1$ and exact finite-box twist
   averages $1/3$ and $1/2$. Antisymmetry cancels intracluster transitions in
   the equal-weight trace prior to the zero-rate limit. Seam-threaded local
   charge phases and finite-time quasi-adiabatic generators control the
   oscillation of the compressed curvature operator, pinning both
   $\mathrm{equalHall}(t)$ and $B(t)$ within $e^{-a m}$ of $\nu$ and $\nu Q(t)$.
7. **Finite switching rate and coherent Hall operator.** Spatial decay around
   the intersection of the two current cuts produces a volume-uniform prefactor
   $C$. Taking the equal-weight trace cancels band-diagonal terms to leave
   $C s^2$ for all $s > 0$, while for arbitrary coherent superpositions the
   residual intracluster splitting contributes $C e^{-a m}/s^2$ for $0 < s \le 1$.

See [docs/Proof.md](docs/Proof.md) for a detailed mathematical roadmap with
direct source links for every stage.

## Scope and background

The formal theorems are zero-temperature spectral and linear-response results
on finite periodic tori with uniform thermodynamic constants. In particular:

* **Existential constants:** the parameters $\mu_0, d, \rho, b, a, R_0, \epsilon, C, m_0$
  are proved to exist and be strictly positive, without claiming optimal phase
  boundaries or sharp numerical gap values.
* **Individual split eigenstates:** at finite volume with nonzero ground-state
  splitting, the quantized zero-rate average $1/3$ or $1/2$ holds for the
  equal-weight trace over the occupied multiplet, and the coherent operator
  bound controls states when $s$ decreases slowly compared to the splitting
  $e^{-a m/2}$; no claim is made that a single split eigenline has fractional
  Chern number or zero-rate Hall conductance.
* **Out of scope:** finite temperature, disorder, edge states, open boundaries,
  and infinite-volume GNS states lie outside this formalization.

Background references consulted for physical and mathematical context (none is
assumed as an external dependency):

* **R. B. Laughlin (1983)**, *Anomalous Quantum Hall Effect: An Incompressible
  Quantum Fluid with Fractionally Charged Excitations*, Phys. Rev. Lett. **50**,
  1395–1398 ([DOI](https://doi.org/10.1103/PhysRevLett.50.1395)).
* **F. D. M. Haldane (1983)**, *Fractional Quantization of the Hall Effect: A
  Hierarchy of Incompressible Quantum Fluid States*, Phys. Rev. Lett. **51**,
  605–608 ([DOI](https://doi.org/10.1103/PhysRevLett.51.605)).
* **Q. Niu, D. J. Thouless, and Y.-S. Wu (1985)**, *Quantized Hall conductance
  as a topological invariant*, Phys. Rev. B **31**, 3372–3377
  ([DOI](https://doi.org/10.1103/PhysRevB.31.3372)).
* **F. D. M. Haldane (1988)**, *Model for a Quantum Hall Effect without Landau
  Levels: Condensed-Matter Realization of the 'Parity Anomaly'*, Phys. Rev. Lett.
  **61**, 2015–2018 ([DOI](https://doi.org/10.1103/PhysRevLett.61.2015)).
* **E. Kapit and E. Mueller (2010)**, *Exact Parent Hamiltonian for the Quantum
  Hall States in a Lattice*, Phys. Rev. Lett. **105**, 215303
  ([DOI](https://doi.org/10.1103/PhysRevLett.105.215303)).
* **T. Neupert, L. Santos, C. Chamon, and C. Mudry (2011)**, *Fractional
  Quantum Hall States at Zero Magnetic Field*, Phys. Rev. Lett. **106**, 236804
  ([DOI](https://doi.org/10.1103/PhysRevLett.106.236804)).
* **N. Regnault and B. A. Bernevig (2011)**, *Fractional Chern Insulator*,
  Phys. Rev. X **1**, 021014 ([DOI](https://doi.org/10.1103/PhysRevX.1.021014)).
* **S. Michalakis and J. P. Zwolak (2013)**, *Stability of Frustration-Free
  Hamiltonians*, Commun. Math. Phys. **322**, 277–302
  ([DOI](https://doi.org/10.1007/s00220-013-1762-6)).
* **M. B. Hastings and S. Michalakis (2015)**, *Quantization of Hall
  Conductance for Interacting Electrons on a Torus*, Commun. Math. Phys.
  **334**, 433–471 ([DOI](https://doi.org/10.1007/s00220-014-2167-x)).
* **S. Bachmann, A. Bols, W. De Roeck, and M. Fraas (2018)**, *Quantization of
  Conductance in Gapped Interacting Systems*, Ann. Henri Poincaré **19**,
  695–708 ([DOI](https://doi.org/10.1007/s00023-018-0651-0)).
* **J. Wang, J. Cano, A. J. Millis, Z. Liu, and B. Yang (2021)**, *Exact Landau
  Level Description of Geometry and Interaction in a Flatband*, Phys. Rev. Lett.
  **127**, 246403 ([DOI](https://doi.org/10.1103/PhysRevLett.127.246403)).

## Verification and reproduction

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
on a Linux host with Git, Bash, `elan`, `curl`, `zstd`, `bwrap`, and Python
3.11+. Offline integrity checks require only Python 3.11+:

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/generate.py --check
python3 -B scripts/four.py --check
python3 -B scripts/bose.py --check
```

For full clean verification from an extracted checkout on Linux (with `work`
set to an empty absolute directory outside the repository):

```sh
. "$HOME/.elan/env"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export FCI_POLICY="$work/tables"
export COMPARATOR_BWRAP="$(command -v bwrap)"
bash scripts/policy.sh "$FCI_POLICY"
bash scripts/prepare-checker.sh "$work/release"
export CON_RON_ARCHIVE="$work/release/lean-4.37.0-rc2-linux.tar.zst"
export CON_RON="$work/release/lean-4.37.0-rc2-linux/bin/con-ron"
bash scripts/cache.sh > "$work/cache.log" 2>&1
bash scripts/verify.sh > "$work/verify.log" 2>&1
python3 -B scripts/verso_setup.py "$work/render" "$FCI_POLICY/verso-toolchains.json"
bash scripts/render.sh "$work/render" > "$work/render.log" 2>&1
```

In the recorded clean 27-target Linux run under a 16-vCPU / 32-GiB cgroup v2
scope ([`docs/verification/clean27.log`](docs/verification/clean27.log)), the
full build and interface check completed 9,783 jobs in 3,475.98 s (auditing all
1,519 solution modules, 20,732 logical declarations, 198 named model
declarations, and all 27 target types and axiom closures), followed by
sandboxed Lake Comparator dual-kernel verification in 1,431.91 s (`con-ron
--jobs=2 --verified` accepted 81,686 declarations at +308.63 s; Lean's default
kernel accepted at +1,431.75 s), with peak cgroup memory 14.86 GB (13.84 GiB)
and zero OOM events. Independent bubblewrap-isolated Verso HTML rendering
([`docs/verification/render27.log`](docs/verification/render27.log)) completed
in 208.76 s and verified all 27 qualified theorem anchors. See
[docs/Verification.md](docs/Verification.md) for complete timings, hashes, and
`PalomarSubmission` static-contract validation logs.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and distributed under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex implemented the Lean
specification, proofs, integer certificate generators, verification scripts,
and explanatory documentation. The standalone verification workflow and local
Lake interface diagnostic adapt conventions from the author's companion
Apache-2.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean),
with all physical models, contact certificates, and proofs developed
independently. Python supplies only untrusted integer witnesses; every
inequality is verified inside Lean by kernel reduction. No independent human
peer review or registry acceptance is claimed.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` at revision `e6254aed` (requiring
the repository to be public).
