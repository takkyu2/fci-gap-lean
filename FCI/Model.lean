module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Physical model of the unprojected two-orbital parent

The grouping of these primitive definitions keeps the generated proof
names for numerals and coercions consistent across independent compilations.
Only Mathlib is imported. All spectral properties are proved in later files.
-/

@[expose] public section
noncomputable section
open Finset Real Module
open scoped InnerProductSpace ComplexConjugate

namespace FCI

/-! ## Occupation basis and physical Hamiltonian -/
namespace Fock

abbrev State (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  EuclideanSpace ℂ (Finset ι)
abbrev Op (ι : Type*) [Fintype ι] [DecidableEq ι] := Module.End ℂ (State ι)
abbrev Orb (X : Type*) := X × Fin 2
abbrev Hopping (X : Type*) := Matrix (Orb X) (Orb X) ℂ

variable {ι : Type*} [Fintype ι]
def key (i : ι) := ((Fintype.equivFin ι) i).val
def phase (i : ι) (s : Finset ι) : ℂ := (-1) ^ (s.filter (key · < key i)).card

variable [DecidableEq ι]

def ann (i : ι) : Op ι where
  toFun ψ := WithLp.toLp 2 (fun s => if i ∈ s then 0 else phase i s * ψ (insert i s))
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi, mul_add]
  map_smul' r ψ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi, mul_left_comm]

def create (i : ι) : Op ι where
  toFun ψ := WithLp.toLp 2 (fun s => if i ∈ s then phase i s * ψ (s.erase i) else 0)
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi, mul_add]
  map_smul' r ψ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi, mul_left_comm]

def occ (i : ι) : Op ι := (create i).comp (ann i)
def dΓ (A : Matrix ι ι ℂ) : Op ι :=
  ∑ i, ∑ j, A i j • ((create i).comp (ann j))
def charge (ι : Type*) [Fintype ι] [DecidableEq ι] : Op ι := dΓ 1
def sectorSpace (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :=
  LinearMap.ker (charge ι - (N:ℂ) • LinearMap.id)
def Conserves {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) :=
  ∀ v, charge ι (A v) = A (charge ι v)

variable {X : Type*} [Fintype X] [DecidableEq X]
def repulsion (X : Type*) [Fintype X] [DecidableEq X] : Op (Orb X) :=
  ∑ x, (occ (x,(0:Fin 2))).comp (occ (x,(1:Fin 2)))
def bare (h : Hopping X) : Op (Orb X) := dΓ h + repulsion X
def physical (h : Hopping X) (μ : ℝ) (N₀ : ℕ) : Op (Orb X) :=
  bare h - (μ:ℂ) • (charge (Orb X) - (N₀:ℂ) • LinearMap.id)

end Fock

/-! ## The size-independent two-by-two Bloch symbol -/

def p₁ : ℝ := Real.sqrt 3 / (2 * Real.pi)

namespace Frame
abbrev Site := ℤ × ℤ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
def g := 2*π / √3
def a := √g
def Z (z : Site) : ℂ := ⟨a*((z.1:ℝ)+(z.2:ℝ)/2), a*√3/2*(z.2:ℝ)⟩
def q : ℝ := exp (-(π / √3))
def m (z : Site) := (z.1^2 + z.1*z.2 + z.2^2).toNat
def parity (z : Site) : ℝ := if (z.1*z.2)%2 = 0 then 1 else -1
def coefficient (z : Site) : ℝ := parity z * (1-(m z:ℝ)) * q^(m z)
def term (x y : ℝ) (z : Site) := coefficient z * Real.cos (z.1*x + z.2*y)
def F (x y : ℝ) := ∑' z, term x y z
def phase (x y : ℝ) (z : Site) : ℂ :=
  (parity z:ℂ) * Complex.exp (-(((z.1:ℝ)*x+(z.2:ℝ)*y:ℝ):ℂ) * Complex.I)
def orb (j : Fin 2) (u : ℂ) := if j = 0 then (1:ℂ) else u
def slope (j : Fin 2) : ℂ := if j = 0 then 0 else 1
def expo (u w : ℂ) := conj u * w - ((‖u‖^2:ℝ):ℂ)/2
def wave (x y : ℝ) (z : Site) (w : ℂ) := phase x y z * Complex.exp (expo (Z z) w)
def part (j : Fin 2) (x y : ℝ) (z : Site) (w : ℂ) := wave x y z w * orb j (w - Z z)
def gradient (j : Fin 2) (x y : ℝ) (z : Site) (w : ℂ) :=
  wave x y z w * (conj (Z z) * orb j (w - Z z) + slope j)
def theta (j : Fin 2) (x y : ℝ) (w : ℂ) : ℂ := ∑' z : Site, part j x y z w
def G (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 then theta j x y 0 else ∑' z, gradient j x y z 0
def c (i : Fin 2) : ℝ := if i = 0 then √(1-p₁) else √p₁
def scaled (x y : ℝ) : Two := Matrix.of fun i j => (c i:ℂ) * G x y i j * c j
def P (x y : ℝ) : Two := (F x y:ℂ)⁻¹ • scaled x y
def dispersion (x y : ℝ) := 6 - (cos x + cos y)/2
def h (x y : ℝ) : Two := (dispersion x y:ℂ) • (1-P x y)
end Frame

/-! ## Spectral order, counting multiplicity -/

namespace Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def compress (W : Submodule ℂ E) (A : Module.End ℂ E) : Module.End ℂ W :=
  W.orthogonalProjectionOnto.toLinearMap.comp (A.comp W.subtype)
def form (A : Module.End ℂ E) (v : E) := (⟪v, A v⟫_ℂ).re
def Small (B : Module.End ℂ E) (ε : ℝ) : Prop := ∀ v, |form B v| ≤ ε * ‖v‖^2
/-- The first three levels lie in [-ε,ε] and the fourth is at least
δ above the third. The reversed order counts from the bottom. -/
def Cluster (A : Module.End ℂ E) (ε δ : ℝ) : Prop :=
  ∃ (ha : A.IsSymmetric) (hd : 3 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
    let h₂ := Nat.lt_trans (Nat.lt_succ_self 2) hd
    let h₁ := Nat.lt_trans (Nat.lt_succ_self 1) h₂
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) h₁
    (-ε) ≤ e ⟨0,h₀⟩ ∧ e ⟨0,h₀⟩ ≤ e ⟨1,h₁⟩ ∧
    e ⟨1,h₁⟩ ≤ e ⟨2,h₂⟩ ∧ e ⟨2,h₂⟩ ≤ ε ∧
    δ ≤ e ⟨3,hd⟩ - e ⟨2,h₂⟩
end Level

/-! ## Torus, twists and both charge ensembles -/

namespace Box
open _root_.FCI.Frame Fock Level Matrix
abbrev Cell (L H : ℕ) := Fin L × Fin H
abbrev Twist := ℝ × ℝ
abbrev Space (L H : ℕ) := State (Orb (Cell L H))
abbrev chargeSpace (L H N : ℕ) := sectorSpace (Orb (Cell L H)) N
def cis (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)
def freq {L : ℕ} (θ : ℝ) (k : Fin L) : ℝ := (2*π*k.val + θ)/L
def loc {L H : ℕ} (x : Cell L H) : Site := ((x.1.val:ℤ),(x.2.val:ℤ))
def chi {L H : ℕ} (θ : Twist) (k : Cell L H) (z : Site) :=
  cis (freq θ.1 k.1 * z.1) * cis (freq θ.2 k.2 * z.2)
def scale (L H : ℕ) := (√((L:ℝ)*H))⁻¹
def U (L H : ℕ) (θ : Twist) : Hopping (Cell L H) :=
  Matrix.of fun x k => if x.2 = k.2 then (scale L H:ℂ) * chi θ k.1 (-loc x.1) else 0
def blocks {X : Type*} [DecidableEq X] (A : X → Two) : Hopping X := Matrix.of fun p q =>
  if p.1 = q.1 then A p.1 p.2 q.2 else 0
def fibre {L H : ℕ} (θ : Twist) (A : ℝ → ℝ → Two) (k : Cell L H) :=
  A (freq θ.1 k.1) (freq θ.2 k.2)
def fold (L H : ℕ) (θ : Twist) (A : ℝ → ℝ → Two) : Hopping (Cell L H) :=
  U L H θ * blocks (fibre θ A) * (U L H θ)ᴴ
def hopping (L H : ℕ) (θ : Twist) := fold L H θ h
def parent (L H : ℕ) (θ : Twist) (μ : ℝ) (N₀ : ℕ) := physical (hopping L H θ) μ N₀

end Box
end FCI
end

/-! ## Projectors and Hall observables -/

noncomputable section
open Real Matrix Module MeasureTheory Set
open scoped ContDiff

namespace FCI.Box
open Fock

def turnX (θ : Twist) : Twist := (θ.1 + ((2:ℕ):ℝ)*π, θ.2)
def turnY (θ : Twist) : Twist := (θ.1,θ.2 + ((2:ℕ):ℝ)*π)
abbrev Config (L H : ℕ) := Finset (Orb (Cell L H))
abbrev Family (L H : ℕ) := Twist → Matrix (Config L H) (Config L H) ℂ
variable {L H : ℕ}
def matrixOf (A : Module.End ℂ (Space L H)) : Matrix (Config L H) (Config L H) ℂ :=
  Matrix.toEuclideanLin.symm A

end FCI.Box

namespace FCI.Berry
open Box

variable {U V : Type*}

/-- Entrywise smoothness uses real parameters and complex values. -/
def Smooth (A : Twist → Matrix U V ℂ) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun t => A t i j)

def D (d : Twist) (A : Twist → Matrix U V ℂ) (t : Twist) : Matrix U V ℂ :=
  .of fun i j => fderiv ℝ (fun x => A x i j) t d
def dx : Twist := (1,0)
def dy : Twist := (0,1)
def cell : Set Twist := (Icc 0 (((2:ℕ):ℝ)*π)) ×ˢ (Icc 0 (((2:ℕ):ℝ)*π))

def avg (f : Twist → ℂ) : ℂ := (∫ t in cell, f t) / (((2:ℕ):ℂ)*(π:ℂ))^2

variable [Fintype U]

def curvature (P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  (P t * (D dx P t * D dy P t - D dy P t * D dx P t)).trace
def chern (P : Twist → Matrix U U ℂ) : ℂ :=
  (∫ t in cell, curvature P t) / (((2:ℕ):ℂ) * (π:ℂ) * Complex.I)

def equalHall (P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((3:ℕ):ℂ)*Complex.I)) * curvature P t
def current (H : Twist → Matrix U U ℂ) (d t : Twist) := -D d H t

variable [DecidableEq U]

def reduced (H P : Matrix U U ℂ) := (H+P)⁻¹ - P
def response (H P : Twist → Matrix U U ℂ) (t : Twist) :=
  let R := reduced (H t) (P t)
  current H dx t * R^2 * current H dy t - current H dy t * R^2 * current H dx t

/-- Kubo Hall conductance in units of e²/h. -/
def kubo (H P : Twist → Matrix U U ℂ) (t : Twist) (ρ : Matrix U U ℂ) : ℂ :=
  (((2:ℕ):ℂ)*(π:ℂ)/Complex.I) * (ρ * response H P t).trace

def equalKubo (H P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  kubo H P t ((1/((3:ℕ):ℂ) : ℂ) • P t)

def shift (H : Matrix U U ℂ) (η : ℝ) := H - (Complex.I*(η:ℂ)) • (1 : Matrix U U ℂ)
def switchedPart (H P : Twist → Matrix U U ℂ) (d e t : Twist) (η : ℝ) :=
  P t * current H d t * ((shift (H t) η)⁻¹ * (current H e t * P t))
def change (H P : Twist → Matrix U U ℂ) (t : Twist) (η : ℝ) :=
  P t * D dy (current H dx) t * P t +
    switchedPart H P dx dy t η + switchedPart H P dy dx t (-η)
/-- The switched linear response, in units of e²/h. The variation of the
current is divided by the electric driving coefficient -η. -/
def switchedHall (H P : Twist → Matrix U U ℂ) (t : Twist) (ρ : Matrix U U ℂ) (η : ℝ) : ℂ :=
  ((2:ℕ):ℂ)*(π:ℂ) * (ρ * change H P t η).trace / -(η:ℂ)

end FCI.Berry

namespace FCI.Box
open Fock Level Berry

/-- A periodic orthogonal projector onto the physical zero eigenspace.
The eigenvalue inequalities are on the full Fock space and its charge sector. -/
def GroundTriple {L H : ℕ} (N : ℕ) (K : Twist → Module.End ℂ (Space L H))
    (P : Family L H) (δ : ℝ) : Prop :=
  Smooth P ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, P t *ᵥ ⇑v = ⇑v ↔ K t v = 0) ∧
    (∀ v, K t v = 0 → v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.ker (K t)) = 3 ∧
    Cluster (K t) 0 δ ∧
    Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) 0 δ

end FCI.Box
end

/-! ## Finite-range spectral cluster and finite-rate response -/

noncomputable section
open Module Matrix Real
namespace FCI.Box
open Level Berry Fock

def errorScale (L H R : ℕ) (r C : ℝ) := 4 * (L:ℝ)*H*(exp (-r*R)*C)

variable {L H : ℕ}

abbrev Operators (L H : ℕ) := Twist → Module.End ℂ (Space L H)

/-- A smooth periodic perturbation of small total form norm. -/
def Allowed (B : Operators L H) (ε : ℝ) : Prop :=
  Smooth (fun t => matrixOf (B t)) ∧ ∀ t, B (turnX t) = B t ∧ B (turnY t) = B t ∧
    (B t).IsSymmetric ∧ Conserves (B t) ∧ Small (B t) ε

/-- Every vector in the cluster has charge N, even in the full space. -/
def SplitTriple (N : ℕ) (K : Operators L H) (P : Family L H) (δ : ℝ) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t,
    P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ (v : Space L H) (a : ℝ), K t v = (a:ℂ) • v → v ≠ 0 →
      P t *ᵥ ⇑v = if |a| < δ/2 then ⇑v else 0) ∧
    (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 3 ∧
    Conserves (K t) ∧ Cluster (K t) (δ/8) (3*δ/4) ∧
    Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) (δ/8) (3*δ/4)

end FCI.Box
end

noncomputable section
open Module Matrix Real
namespace FCI.Berry
open Box

variable {U : Type} [Fintype U] [DecidableEq U] {n : ℕ}

def inBasis (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ U)) :
    Matrix U U ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toEuclideanLin.trans (LinearMap.toMatrix b.toBasis b.toBasis)

def occupied (i : Fin n) : ℂ := if i.rev.val < 3 then 1 else 0

def antisym (X Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :=
  X i j * Y j i - Y i j * X j i

/-- Full spectral sum, including transitions within the triplet. -/
def rateSum (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((3:ℕ):ℂ)*Complex.I)) *
    ∑ i, ∑ j, occupied i * antisym X Y i j /
      ((((e j - e i)^2 + η^2 : ℝ)):ℂ)

def rateHall {L H : ℕ} (K : Operators L H) (t : Twist) (ha : (K t).IsSymmetric) (η : ℝ) :=
  let b := ha.eigenvectorBasis rfl
  let A := fun t => matrixOf (K t)
  rateSum (ha.eigenvalues rfl) (inBasis b (current A dx t)) (inBasis b (current A dy t)) η

end FCI.Berry
end

/-! ## Finite-density sampling -/

noncomputable section
open Real Matrix Module Filter Topology MeasureTheory
namespace FCI

def frameFloor : ℝ := 967 / 1000

namespace Frame
def width (L : ℕ) := a*L
def height (H : ℕ) := a*√3/2*H
def tile (L H : ℕ) (z : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc z.re (z.re+width L) ×ˢ Set.Icc z.im (z.im+height H))
end Frame

namespace Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def mode (v : ι → ℂ) : Op ι := ∑ i, v i • ann i
def deficit (N : ℕ) (ψ : State ι) : ℝ :=
  ∑ s : Finset ι, ((N-s.card:ℕ):ℝ) * ‖ψ s‖^2

variable {X : Type*} [Fintype X] [DecidableEq X]
def pairScale := (1-p₁) * p₁ / frameFloor^2
/-- Lattice samples after embedding into the lower band. -/
def sample (P : Hopping X) (ψ : State (Orb X)) (x : X) : ℝ :=
  ‖mode (P (x,1)) (mode (P (x,0)) ψ)‖^2 / pairScale
def samples (P : Hopping X) (ψ : State (Orb X)) : ℝ := ∑ x, sample P ψ x
end Fock

namespace Box
open _root_.FCI.Frame Fock
def lower (L H : ℕ) (θ : Twist) := fold L H θ P

section
variable {L H : ℕ}
def Low (θ : Twist) (ψ : State (Orb (Cell L H))) :=
  ∀ i, mode ((1-lower L H θ) i) ψ = 0
def unscaled (θ : Twist) (s : Site) (p : Orb (Cell L H)) (w : ℂ) :=
  (scale L H:ℂ)^2 * ∑ k : Cell L H,
    chi θ k (-s+loc p.1) * (F (freq θ.1 k.1) (freq θ.2 k.2) : ℂ)⁻¹ *
    (c p.2 : ℂ) * theta p.2 (freq θ.1 k.1) (freq θ.2 k.2) w
def row (θ : Twist) (p : Orb (Cell L H)) (w : ℂ) :=
  (√frameFloor : ℂ) * unscaled θ 0 p w
end

/-- Integrated squared differentiated pair in physical coordinates. -/
def continuousSample {L H : ℕ} (t : Twist) (v : Space L H) :=
  (2/π) * ∫ z in tile L H 0, exp (-2*‖z‖^2) *
    ‖mode (fun i => row t i z) (mode (fun i => deriv (row t i) z) v)‖^2

end Box
end FCI
end

/-! ## A split band at an arbitrary energy -/

noncomputable section
open Module Matrix
namespace FCI.Box
open Level Berry Fock
open Real _root_.FCI.Frame
open scoped Fin.CommRing

/-- One local term per cell, with small norm before summation. The entire
perturbation is self-adjoint and conserves charge. -/
def LocalChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ)
    (W : Module.End ℂ (Space L H)) : Prop :=
  W.IsSymmetric ∧ Conserves W ∧ ∃ Y : Cell L H → (Space L H →L[ℂ] Space L H),
    (∑ x, Y x).toLinearMap = W ∧ ∀ x, ‖Y x‖ ≤ ε ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
          (B = LinearMap.toContinuousLinearMap (ann i) ∨
           B = LinearMap.toContinuousLinearMap (create i))}

/-- The physical projector selects precisely the three lowest eigenvalues
in decreasing Mathlib order, allowing arbitrary internal crossings. -/
def OccupiedTriple {L H : ℕ} (N : ℕ) (K : Operators L H) (P : Family L H) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t,
    P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 3 ∧ Conserves (K t) ∧
    ∃ ha : (K t).IsSymmetric, inBasis (ha.eigenvectorBasis rfl) (P t) = diagonal occupied

open Finset

/-- Signed crossing encoded as actual minus lifted displacement, in periods. -/
def axisJump {n : ℕ} (x y : Fin n) : ℤ :=
  if 2*x.val+n < 2*y.val then 1 else if 2*y.val+n < 2*x.val then -1 else 0

/-- A diagonal unitary on the occupation basis of both orbitals. -/
def seamUnit {L H : ℕ} (x : Cell L H) (t : Twist) : Space L H →L[ℂ] Space L H :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal
    (fun s : Config L H => cis (∑ i ∈ s,
      (t.1 * (axisJump x.1 i.1.1 : ℝ) + t.2 * (axisJump x.2 i.1.2 : ℝ))))))

/-- Finite-range neutral perturbations threaded by the same two twists. -/
def TwistedChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ) (W : Operators L H) : Prop :=
  ∃ Y : Cell L H → (Space L H →L[ℂ] Space L H),
    (∀ x, ‖Y x‖ ≤ ε ∧ star (Y x) = Y x ∧ Conserves (Y x).toLinearMap ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
        (B = LinearMap.toContinuousLinearMap (ann i) ∨
         B = LinearMap.toContinuousLinearMap (create i))}) ∧
    ∀ t, W t = (∑ x, star (seamUnit x t) * Y x * seamUnit x t).toLinearMap

/-- Compressed curvature in Hall units on the physical Fock space. -/
def tripletHall {L H : ℕ} (P : Family L H) (t : Twist) : Space L H →L[ℂ] Space L H :=
  let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
  let X := LinearMap.toContinuousLinearMap (Berry.D dx P t).toEuclideanLin
  let Y := LinearMap.toContinuousLinearMap (Berry.D dy P t).toEuclideanLin
  (2*(π:ℂ)/Complex.I) • (Q*(X*Y-Y*X)*Q)

end FCI.Box
end

/-! ## Hard-core bosons at half filling
Occupation numbers are zero or one. Operators on distinct sites commute.
The gap here is uniform in twist at a fixed volume. -/
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A particle is removed with coefficient one, independent of all other sites. -/
def lower (i : ι) : Op ι where
  toFun ψ := WithLp.toLp 2 (fun s => if i ∈ s then 0 else ψ (insert i s))
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' a ψ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi]
def raise (i : ι) : Op ι where
  toFun ψ := WithLp.toLp 2 (fun s => if i ∈ s then ψ (s.erase i) else 0)
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' a ψ := by
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> simp [hi]
def hop (A : Matrix ι ι ℂ) : Op ι :=
  ∑ i, ∑ j, A i j • ((raise i).comp (lower j))
def spinHamiltonian (A : Matrix ι ι ℂ) (μ : ℝ) (N : ℕ) :=
  hop A - (μ:ℂ) • (charge ι - (N:ℂ) • LinearMap.id)
open _root_.FCI.Frame
/-- In these holomorphic coordinates the physical length is divided by √2.
The Gaussian exponents below contain this factor squared. -/
def wide : Site →+ Site where
  toFun s := (2*s.1,s.2)
  map_zero' := by simp
  map_add' s t := by simp [mul_add]
def point (α : Fin 2) : Site := ((α.val:ℤ),0)
def pos (s : Site) := Z (wide s)
def subsite (α : Fin 2) := Z (point α)
def gaussian (u w : ℂ) := Complex.exp (expo u w / 2)
def blochTerm (x y : ℝ) (i : Site) (w : ℂ) :=
  Frame.phase x y i * gaussian (pos i) w
def atom (β : Fin 2) (x y : ℝ) (i : Site) (w : ℂ) :=
  blochTerm x y i w * gaussian (subsite β) (w-pos i)
def periodize (β : Fin 2) (x y : ℝ) (w : ℂ) := ∑' i : Site, atom β x y i w
open Box Matrix
def weightAt (α : Fin 2) := gaussian (subsite α) 0 / 2
def gram (x y : ℝ) : Two := Matrix.of fun α β =>
  weightAt α * periodize β x y (subsite α)
def normalizer (x y : ℝ) : ℝ := (gram x y).trace.re
def band (x y : ℝ) := (normalizer x y:ℂ)⁻¹ • gram x y
def spread (x y : ℝ) := 3 - (cos x + cos y)/2
def kinetic (x y : ℝ) : Two :=
  (spread x y:ℂ) • (1-band x y)
def kin (L H : ℕ) (θ : Twist) := Box.fold L H θ kinetic
def hard (L H : ℕ) (θ : Twist) (μ : ℝ) (N : ℕ) :=
  spinHamiltonian (kin L H θ) μ N
open Level Berry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def PairCluster (A : Module.End ℂ E) (ε δ : ℝ) : Prop :=
  ∃ (ha : A.IsSymmetric) (hd : 2 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
    let h₁ := Nat.lt_trans (Nat.lt_succ_self 1) hd
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) h₁
    (-ε) ≤ e ⟨0,h₀⟩ ∧ e ⟨0,h₀⟩ ≤ e ⟨1,h₁⟩ ∧
    e ⟨1,h₁⟩ ≤ ε ∧
    δ ≤ e ⟨2,hd⟩ - e ⟨1,h₁⟩
def GroundPair {L H : ℕ} (N : ℕ) (K : Twist → Module.End ℂ (Space L H))
    (P : Family L H) (δ : ℝ) : Prop :=
  Smooth P ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, P t *ᵥ ⇑v = ⇑v ↔ K t v = 0) ∧
    (∀ v, K t v = 0 → v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.ker (K t)) = 2 ∧
    PairCluster (K t) 0 δ ∧
    PairCluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) 0 δ
variable {U : Type*} [Fintype U] [DecidableEq U]
def equalKubo (H P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  kubo H P t ((1/((2:ℕ):ℂ) : ℂ) • P t)
end FCI.Bose

/-! ## Fixed-range hard-core hopping and its response -/
namespace FCI.Cooling
abbrev Obs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
end FCI.Cooling

namespace FCI.Fock
open Cooling
abbrev BOp (ι : Type) [Fintype ι] [DecidableEq ι] := Obs (State ι)
end FCI.Fock

namespace FCI.Box
open Fock
abbrev EndC (L H : ℕ) := Space L H →L[ℂ] Space L H
abbrev boundedOp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) : BOp ι :=
  LinearMap.toContinuousLinearMap A
end FCI.Box

namespace FCI.Bose
open Fock Box Matrix Berry Level _root_.FCI.Frame
open scoped Fin.CommRing
variable {U : Type*} [Fintype U]
def equalHall (P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((2:ℕ):ℂ)*Complex.I)) * curvature P t

namespace Short
variable {n : ℕ}
def filledTwo (i : Fin n) : ℂ := if i.rev.val < 2 then 1 else 0

/-- Full spectral sum, including transitions within the doublet. -/
def pairSum (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((2:ℕ):ℂ)*Complex.I)) *
    ∑ i, ∑ j, filledTwo i * antisym X Y i j /
      ((((e j - e i)^2 + η^2 : ℝ)):ℂ)

def pairRate {L H : ℕ} (K : Operators L H) (t : Twist) (ha : (K t).IsSymmetric) (η : ℝ) :=
  let b := ha.eigenvectorBasis rfl
  let A := fun t => matrixOf (K t)
  pairSum (ha.eigenvalues rfl) (inBasis b (current A dx t)) (inBasis b (current A dy t)) η

def OccupiedPair {L H : ℕ} (N : ℕ) (K : Operators L H) (P : Family L H) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t,
    P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 2 ∧ Conserves (K t) ∧
    ∃ ha : (K t).IsSymmetric, inBasis (ha.eigenvectorBasis rfl) (P t) = Matrix.diagonal filledTwo
end Short

namespace Spin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
/-- Eigenvalues in increasing order with multiplicities. The three
witnessed indices are the first, the second and the third. -/
def FirstThree (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (n : ℕ) (hn : finrank ℂ E = n) (i j k : Fin n),
    i.val = 0 ∧ j.val = 1 ∧ k.val = 2 ∧
    let e := fun p : Fin n => h.eigenvalues hn p.rev
    c-η ≤ e i ∧ e j ≤ c+η ∧ c+Δ ≤ e k ∧ e j - e i ≤ ((2:ℕ):ℝ)*η ∧ Δ-η ≤ e k - e j

variable {L H : ℕ} [NeZero L] [NeZero H]
/-- Only the total perturbation has to be self-adjoint and charge conserving. -/
def BallPerturbation (R ε : ℝ) (W : Op (Orb (Cell L H))) :=
  W.IsSymmetric ∧ Conserves W ∧ ∃ Y : Cell L H → EndC L H,
    (∑ x, Y x).toLinearMap = W ∧ ∀ x, ‖Y x‖ ≤ ε ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ R ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
          (B = boundedOp (Bose.lower i) ∨ B = boundedOp (Bose.raise i))}

namespace Response
def algebraAt (x : Cell L H) (r : ℝ) : Subalgebra ℂ (EndC L H) :=
  Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
    ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
    (B = boundedOp (Bose.lower i) ∨ B = boundedOp (Bose.raise i))}

/-- Physical twists of charge conserving spin terms supported in a ball. -/
def ThreadedChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ) (W : Operators L H) : Prop :=
  ∃ Y : Cell L H → EndC L H,
    (∀ x, ‖Y x‖ ≤ ε ∧ star (Y x) = Y x ∧ Conserves (Y x).toLinearMap ∧ Y x ∈ algebraAt x r) ∧
    ∀ t, W t = (∑ x, star (seamUnit x t) * Y x * seamUnit x t).toLinearMap

/-- Curvature compressed to the two occupied states, in Hall units. -/
def doubletHall {L H : ℕ} (P : Family L H) (t : Twist) : EndC L H :=
  let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
  let X := LinearMap.toContinuousLinearMap (Berry.D dx P t).toEuclideanLin
  let Y := LinearMap.toContinuousLinearMap (Berry.D dy P t).toEuclideanLin
  (2*(π:ℂ)/Complex.I) • (Q*(X*Y-Y*X)*Q)
end Response
end Spin
end FCI.Bose
end
