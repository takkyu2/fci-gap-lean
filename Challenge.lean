module
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Unprojected fermions at one third and hard-core bosons at one half
The final statements choose a chemical potential and a positive gap before
the side lengths, particle number and twists. They cover the unprojected
parent, local CAR tests, a logarithmic hopping cutoff with perturbations
of small total norm and a fixed hopping cutoff with local perturbations.
The latter supports a split Chern triplet and fractional twist average.
With the physical charge twists the pointwise error is exponentially small.
The lower band occurs in the independent sampling estimate.
Separate proofs give the fixed-range doublet and half Hall response for hard-core bosons.
## Finite contact certificate
The integer coefficients encode the three- and four-particle matrices with
all denominators cleared. The common scale of the latter is
`4^26 · 26! · 10^20 · (d!)^2`. This statement alone does not claim a
uniform gap on the torus.
-/
@[expose] public section
namespace FCI.Cert
section Primitive
-- The integer coefficient formulas use Lean's primitive Nat and Int powers.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
local infixr:80 " ^ᵢ " => @HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int Int.instNatPow))
structure Block where
  i : Nat
  entries : List (Nat × Int)
structure Row where
  t : Nat
  ell : Int
  blocks : List Block
def den : Nat := 10 ^ₙ 10
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def binom (n k : Nat) : Nat := if k ≤ n then fact n / (fact k * fact (n-k)) else 0
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => isum n f + f n
def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + total f l
/-- Coefficient of X^p in (X-2)^z (X+1)^(T-z). -/
def I₃ (z T p : Nat) : Int := isum (min p z + 1) fun k =>
    (-2:Int) ^ᵢ (z-k) * binom z k * binom (T-z) (p-k)
/-- Coefficient of X^p in (X-1)^a (X+1)^b. -/
def diff (a b p : Nat) : Int := isum (min p a + 1) fun k =>
    (if (a-k)%2 = 0 then (1:Int) else -1) * binom a k * binom b (p-k)
/-- Balanced base-2^32 coefficient extraction. Agreement with diff on
the finite range is checked separately. -/
def fastDiff (a b p : Nat) : Int :=
  let B : Nat := 2 ^ₙ 32
  let bias := (B ^ₙ 27-1)/(B-1)*(B/2)
  let digits := (B-1) ^ₙ a * (B+1) ^ₙ b + bias
  ((digits / B ^ₙ p % B : Nat) : Int) - (B/2 : Nat)
def K₄ (d T r p j : Nat) : Int := if p+r ≤ T then fastDiff (d-r) (T-d) p * fastDiff r (T-r-p) j else 0
/-- The leading pair carries the discrete derivative, including its sign. -/
def pair (p a : Nat) : Int := (if a = 0 then 0 else (binom p (a-1) : Int)) - binom p a
def legal (rows : List Row) : Bool := rows.length == 18 && rows.all (fun r => r.t ≤ 8 &&
    decide ((r.blocks.map (·.i)).Pairwise (· < ·)) &&
    r.blocks.all (fun b => b.i ≤ 9 && 2 ≤ r.t + b.i &&
      decide ((b.entries.map Prod.fst).Pairwise (· < ·)) &&
      b.entries.all (fun x => x.1 ≤ 8 && x.1 ≤ r.t + b.i && r.t + b.i - x.1 ≤ 9)))
def etaNum (rows : List Row) : Int := total (fun r : Row => r.ell*r.ell) rows
def contractionDen : Nat := den ^ₙ 2 * 2 ^ₙ 8 * fact 8 * fact 9 * fact 9
def contractionNum (rows : List Row) : Int := total (fun r : Row =>
    let len := total (fun b : Block => b.entries.length) r.blocks
    len * total (fun b : Block =>
      total (fun a : Nat × Int =>
        let weight := 2 ^ₙ (8+r.t-a.1) * fact r.t * (fact 8 / fact a.1) *
          (fact 9 / fact (r.t+b.i-a.1)) * (fact 9 / fact b.i)
        a.2 * a.2 * weight) b.entries) r.blocks) rows
def threeDen : Nat := den ^ₙ 2 * 2 ^ₙ 17 * fact 9 * fact 17 * 3 ^ₙ 17
/-- Signed exchange price minus the three-body contribution in (20),
cleared by the positive common denominator threeDen. -/
def margin (rows : List Row) (z : Nat) : Int :=
  let target := (if z%2 = 0 then (3:Int) else -3) * (3*z-1 : Nat) *
    (threeDen / 2 ^ᵢ (z+1))
  target - total (fun r : Row =>
    total (fun b : Block =>
      let T := r.t + b.i
      if z ≤ T then
        let x := total (fun a : Nat × Int => a.2 * I₃ z T a.1) b.entries
        let y := r.ell * fact b.i * I₃ z T r.t
        let scale := 2 ^ₙ (17+r.t-z) * fact r.t * (fact 9 / fact b.i) *
          (fact 17 / (fact z * fact (T-z))) * 3 ^ₙ (17-T)
        x * (x+2*y) * scale
      else 0) r.blocks) rows
abbrev Table := Nat → Nat → Int
def dim (d : Nat) := (d+1) / 2
def vector (d T h t : Nat) (b : Block) : Int :=
  total (fun a : Nat × Int => a.2 * K₄ d T (2*h+1) a.1 (t+b.i-a.1)) b.entries
def scaledTerm (d h g t : Nat) (u v : Block) : Int :=
  let T := t + u.i + v.i
  if d ≤ T then
    let weight := 2 ^ₙ (1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d))
    vector d T h t u * vector d T g t v * weight
  else 0
/-- Filter the label pairs once, independently of the two tested columns. -/
def pairs (w : List Row) (d : Nat) : List (Nat × Block × Block) :=
  w.flatMap fun r => r.blocks.flatMap fun u =>
    r.blocks.filterMap (fun v =>
      if d ≤ r.t+u.i+v.i then some (r.t, u, v) else none)
def scaledC (w : List Row) (d h g : Nat) : Int := total (fun p : Nat × Block × Block =>
    scaledTerm d h g p.1 p.2.1 p.2.2) (pairs w d)
def cDen : Nat := 4 ^ₙ 26 * fact 26 * den ^ₙ 2
def scaledU (d h : Nat) : Nat := 2 ^ₙ (2*h+1) * binom d (2*h+1)
def four (w : List Row) (d : Nat) : Table := fun h g =>
  let a := scaledU d h
  let b := scaledU d g
  let diag : Nat := if h = g then
     (if h = 0 then 198001 else 1) * (cDen / 100000) * fact d * a
    else 0
  scaledC w d h g * a * b + diag
def wedgeTerm (d h a b j : Nat) : Int := pair (a+b-1) a * K₄ d d (2*h+1) (a+b-1) j
/-- Six choices of pair and the Koszul signs of the permutations. -/
def contact (d a b c e h : Nat) : Int := wedgeTerm d h a b c - wedgeTerm d h a c b + wedgeTerm d h a e b +
  wedgeTerm d h b c a - wedgeTerm d h b e a + wedgeTerm d h c e a
end Primitive
noncomputable section
open Finset
def form (n : ℕ) (M : Table) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ j ∈ range n, (M i j : ℝ) * x i * x j
def space (d : Nat) : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ {x | ∃ a b c e : ℕ, a < b ∧ b < c ∧ c < e ∧ a+b+c+e = d+1 ∧
    x = fun i => (contact d a b c e i : ℝ)}
/-- The same eighteen amplitudes pay for all nonzero three-body modes under
the cutoff and every four-body contact sector through degree 26. The form is restricted
to the antisymmetric image, without any full-space positivity assumption. -/
theorem contact_certificate : ∃ w : List Row, legal w = true ∧
      1000000 * etaNum w < (890020 : Int) * (den^2 : Nat) ∧ contractionNum w < (161 : Int) * contractionDen ∧
      (∀ z ∈ ([2,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat),
        10^12 * margin w z ≥ (1943696 : Int) * threeDen) ∧
      (∀ a b p : Nat, a+b ≤ 26 → p ≤ a+b → fastDiff a b p = diff a b p) ∧
      ∀ d : Nat, 1 ≤ d → d ≤ 26 → ∀ x ∈ space d, 0 ≤ form (dim d) (four w d) x := by
  sorry
end
end FCI.Cert
noncomputable section
open Finset Real Module
open scoped InnerProductSpace ComplexConjugate
namespace FCI

/-! ## Occupation basis and physical Hamiltonian -/
namespace Fock
abbrev State (ι : Type*) [Fintype ι] [DecidableEq ι] := EuclideanSpace ℂ (Finset ι)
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
def dΓ (A : Matrix ι ι ℂ) : Op ι := ∑ i, ∑ j, A i j • ((create i).comp (ann j))
def charge (ι : Type*) [Fintype ι] [DecidableEq ι] : Op ι := dΓ 1
def sectorSpace (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :=
  LinearMap.ker (charge ι - (N:ℂ) • LinearMap.id)
def Conserves {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) := ∀ v, charge ι (A v) = A (charge ι v)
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
def phase (x y : ℝ) (z : Site) : ℂ := (parity z:ℂ) * Complex.exp (-(((z.1:ℝ)*x+(z.2:ℝ)*y:ℝ):ℂ) * Complex.I)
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
def Cluster (A : Module.End ℂ E) (ε δ : ℝ) : Prop := ∃ (ha : A.IsSymmetric) (hd : 3 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
    let h₂ := Nat.lt_trans (Nat.lt_succ_self 2) hd
    let h₁ := Nat.lt_trans (Nat.lt_succ_self 1) h₂
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) h₁
    (-ε) ≤ e ⟨0,h₀⟩ ∧ e ⟨0,h₀⟩ ≤ e ⟨1,h₁⟩ ∧ e ⟨1,h₁⟩ ≤ e ⟨2,h₂⟩ ∧ e ⟨2,h₂⟩ ≤ ε ∧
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
def chi {L H : ℕ} (θ : Twist) (k : Cell L H) (z : Site) := cis (freq θ.1 k.1 * z.1) * cis (freq θ.2 k.2 * z.2)
def scale (L H : ℕ) := (√((L:ℝ)*H))⁻¹
def U (L H : ℕ) (θ : Twist) : Hopping (Cell L H) :=
  Matrix.of fun x k => if x.2 = k.2 then (scale L H:ℂ) * chi θ k.1 (-loc x.1) else 0
def blocks {X : Type*} [DecidableEq X] (A : X → Two) : Hopping X := Matrix.of fun p q =>
  if p.1 = q.1 then A p.1 p.2 q.2 else 0
def fibre {L H : ℕ} (θ : Twist) (A : ℝ → ℝ → Two) (k : Cell L H) := A (freq θ.1 k.1) (freq θ.2 k.2)
def fold (L H : ℕ) (θ : Twist) (A : ℝ → ℝ → Two) : Hopping (Cell L H) :=
  U L H θ * blocks (fibre θ A) * (U L H θ)ᴴ
def hopping (L H : ℕ) (θ : Twist) := fold L H θ h
def parent (L H : ℕ) (θ : Twist) (μ : ℝ) (N₀ : ℕ) := physical (hopping L H θ) μ N₀
variable {L H N : ℕ} [NeZero L] [NeZero H]
/-- A twist-uniform triplet and a gap above it at each fixed volume,
with a finite-box bound for self-adjoint perturbations. -/
theorem finite_spectrum (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ (θ : Twist) (B : Module.End ℂ (Space L H)) (ε : ℝ),
      B.IsSymmetric → Small B ε → Cluster (parent L H θ μ N + B) ε (δ-2*ε) ∧
      Cluster (E := ↥(chargeSpace L H N))
        (compress (chargeSpace L H N) (parent L H θ μ N + B)) ε (δ-2*ε) ∧
      (Conserves B → ∀ ψ : chargeSpace L H N, (compress (chargeSpace L H N) (parent L H θ μ N + B) ψ).val =
          (parent L H θ μ N + B) ψ.val) := by
  sorry

theorem exact_spectrum (hm : L*H = 3*N) (hs : 36 < L*H) : ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∀ θ : Twist,
      Cluster (parent L H θ μ N) 0 δ ∧ Cluster (E := ↥(chargeSpace L H N))
        (compress (chargeSpace L H N) (parent L H θ μ N)) 0 δ := by
  sorry
end Box
end FCI
end

/-! ## Physical Chern number and zero-rate current response
Orient the twist square by the x coordinate followed by the y coordinate.
The equal-weight response is averaged over twists after taking the zero-rate
limit at fixed volume. The sign conventions use negative Hamiltonian
derivatives for current and negative twist velocity for the EMF.
-/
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
def Smooth (A : Twist → Matrix U V ℂ) : Prop := ∀ i j, ContDiff ℝ ∞ (fun t => A t i j)
def D (d : Twist) (A : Twist → Matrix U V ℂ) (t : Twist) : Matrix U V ℂ :=
  .of fun i j => fderiv ℝ (fun x => A x i j) t d
def dx : Twist := (1,0)
def dy : Twist := (0,1)
def cell : Set Twist := (Icc 0 (((2:ℕ):ℝ)*π)) ×ˢ (Icc 0 (((2:ℕ):ℝ)*π))
def avg (f : Twist → ℂ) : ℂ := (∫ t in cell, f t) / (((2:ℕ):ℂ)*(π:ℂ))^2
variable [Fintype U]
def curvature (P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  (P t * (D dx P t * D dy P t - D dy P t * D dx P t)).trace
def chern (P : Twist → Matrix U U ℂ) : ℂ := (∫ t in cell, curvature P t) / (((2:ℕ):ℂ) * (π:ℂ) * Complex.I)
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
def equalKubo (H P : Twist → Matrix U U ℂ) (t : Twist) : ℂ := kubo H P t ((1/((3:ℕ):ℂ) : ℂ) • P t)
def shift (H : Matrix U U ℂ) (η : ℝ) := H - (Complex.I*(η:ℂ)) • (1 : Matrix U U ℂ)
def switchedPart (H P : Twist → Matrix U U ℂ) (d e t : Twist) (η : ℝ) :=
  P t * current H d t * ((shift (H t) η)⁻¹ * (current H e t * P t))
def change (H P : Twist → Matrix U U ℂ) (t : Twist) (η : ℝ) := P t * D dy (current H dx) t * P t +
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
  Smooth P ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧ (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, P t *ᵥ ⇑v = ⇑v ↔ K t v = 0) ∧ (∀ v, K t v = 0 → v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.ker (K t)) = 3 ∧ Cluster (K t) 0 δ ∧
    Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) 0 δ
open Filter Topology
section
variable {L H N : ℕ} [NeZero L] [NeZero H]
/-- The same smooth projector works throughout a chemical potential interval.
The Chern integral uses the two physical derivatives in the occupation basis. -/
theorem parent_chern (hm : L*H = 3*N) (hs : 36 < L*H) : ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧
      (∀ μ ∈ Set.Ioc 0 μ₀, GroundTriple N (fun t => parent L H t μ N) P (μ*d)) ∧
      chern P = 1 ∧ avg (equalHall P) = 1/3 := by
  sorry
end
/-- Zero-rate limit and exact twist-averaged equal-weight current response
at finite volume. No pointwise quantization is claimed. -/
theorem parent_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧ chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (parent L H t μ N)
        GroundTriple N (fun t => parent L H t μ N) P (μ*d) ∧ Smooth A ∧ (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧ avg (equalKubo A P) = 1/3 := by
  sorry
end FCI.Box
end

/-! ## Finite-range hopping and a possibly split triplet -/
noncomputable section
open Real Matrix Module Filter Topology
namespace FCI.Harmonic
open Box _root_.FCI.Frame Berry
def radius (z : Site) := z.1.natAbs + z.2.natAbs
def weight (r : ℝ) (z : Site) := exp (r * radius z)
def cost (r : ℝ) (a : Site → ℂ) (z : Site) := weight r z * ‖a z‖
open Finset in
def ball (R : ℕ) : Finset Site := ((Icc (-(R:ℤ)) R) ×ˢ (Icc (-(R:ℤ)) R)).filter (fun z => radius z ≤ R)
def hop (z : Site) : Two := .of fun i j => avg (fun t => cis (z.1*t.1+z.2*t.2) * h t.1 t.2 i j)
def cut (R : ℕ) (x y : ℝ) : Two := .of fun i j => ∑ z ∈ ball R, cis (-(z.1*x+z.2*y)) * hop z i j
def outside (R : ℕ) : Set Site := (↑(ball R) : Set Site)ᶜ
def weightedTail (s : ℝ) (R : ℕ) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑' z : outside R, cost s (fun w => hop w i j) z.val
end FCI.Harmonic
namespace FCI.Box
open Fock Level Berry Harmonic _root_.FCI.Frame
def truncated (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) := physical (fold L H t (cut R)) μ N
def errorScale (L H R : ℕ) (r C : ℝ) := 4 * (L:ℝ)*H*(exp (-r*R)*C)
def cutPath (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) (B : Module.End ℂ (Space L H)) (s : ℝ) :=
  parent L H t μ N + (s:ℂ) • (truncated L H R t μ N - parent L H t μ N + B)
variable {L H : ℕ}
abbrev Operators (L H : ℕ) := Twist → Module.End ℂ (Space L H)
/-- A smooth periodic perturbation of small total form norm. -/
def Allowed (B : Operators L H) (ε : ℝ) : Prop :=
  Smooth (fun t => matrixOf (B t)) ∧ ∀ t, B (turnX t) = B t ∧ B (turnY t) = B t ∧
    (B t).IsSymmetric ∧ Conserves (B t) ∧ Small (B t) ε
/-- Every vector in the cluster has charge N, even in the full space. -/
def SplitTriple (N : ℕ) (K : Operators L H) (P : Family L H) (δ : ℝ) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧ (∀ (v : Space L H) (a : ℝ), K t v = (a:ℂ) • v → v ≠ 0 →
      P t *ᵥ ⇑v = if |a| < δ/2 then ⇑v else 0) ∧
    (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 3 ∧ Conserves (K t) ∧ Cluster (K t) (δ/8) (3*δ/4) ∧
    Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) (δ/8) (3*δ/4)
end FCI.Box
namespace FCI.Berry
open Box
variable {U : Type} [Fintype U] [DecidableEq U] {n : ℕ}
def inBasis (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ U)) :
    Matrix U U ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toEuclideanLin.trans (LinearMap.toMatrix b.toBasis b.toBasis)
def occupied (i : Fin n) : ℂ := if i.rev.val < 3 then 1 else 0
def antisym (X Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) := X i j * Y j i - Y i j * X j i
/-- Full spectral sum, including transitions within the triplet. -/
def rateSum (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((3:ℕ):ℂ)*Complex.I)) * ∑ i, ∑ j, occupied i * antisym X Y i j /
      ((((e j - e i)^2 + η^2 : ℝ)):ℂ)
def rateHall {L H : ℕ} (K : Operators L H) (t : Twist) (ha : (K t).IsSymmetric) (η : ℝ) :=
  let b := ha.eigenvectorBasis rfl
  let A := fun t => matrixOf (K t)
  rateSum (ha.eigenvalues rfl) (inBasis b (current A dx t)) (inBasis b (current A dy t)) η
end FCI.Berry
namespace FCI.Box
open Fock Level Berry Harmonic _root_.FCI.Frame
theorem local_tail : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ i j, Summable (cost r (fun z => hop z i j))) ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      (∀ R x y i j, ‖h x y i j - cut R x y i j‖ ≤ exp (-r*R)*C) ∧
      ∀ (L H : ℕ) [NeZero L] [NeZero H] (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ),
      Small (truncated L H R t μ N - parent L H t μ N) (errorScale L H R r C) := by
  sorry

section
variable {L H N : ℕ} [NeZero L] [NeZero H]
/-- At fixed volume, including nonsmooth choices of the perturbation at each twist. -/
theorem finite_range (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀, ∀ (t : Twist)
      (B : Module.End ℂ (Space L H)), B.IsSymmetric → Conserves B → Small B (δ/16) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := cutPath L H R t μ N B s
        Conserves K ∧ Cluster K (δ/8) (3*δ/4) ∧
        Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) K) (δ/8) (3*δ/4) ∧
        ∀ ψ : chargeSpace L H N, (compress (chargeSpace L H N) K ψ).val = K ψ.val := by
  sorry
end
/-- The finite radius is chosen after the box, before the twist.
There is one onsite repulsion and no perturbation here. -/
theorem truncated_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀,
      let K := fun t => truncated L H R t μ N
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 := by
  sorry

/-- Smooth periodic perturbations in a ball of total form norm. -/
theorem finite_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀, ∀ B : Operators L H,
      Allowed B (δ/16) → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => cutPath L H R t μ N (B t) s
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 := by
  sorry
end FCI.Box
end

/-! ## Uniform estimates and the finite-density sampling inequality -/
noncomputable section
open Real Matrix Module Filter Topology MeasureTheory
namespace FCI
def frameFloor : ℝ := 967 / 1000
namespace Frame
def width (L : ℕ) := a*L
def height (H : ℕ) := a*√3/2*H
def tile (L H : ℕ) (z : ℂ) : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc z.re (z.re+width L) ×ˢ Set.Icc z.im (z.im+height H))
end Frame
namespace Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def mode (v : ι → ℂ) : Op ι := ∑ i, v i • ann i
def deficit (N : ℕ) (ψ : State ι) : ℝ := ∑ s : Finset ι, ((N-s.card:ℕ):ℝ) * ‖ψ s‖^2
variable {X : Type*} [Fintype X] [DecidableEq X]
def pairScale := (1-p₁) * p₁ / frameFloor^2
def sample (P : Hopping X) (ψ : State (Orb X)) (x : X) : ℝ :=
  ‖mode (P (x,1)) (mode (P (x,0)) ψ)‖^2 / pairScale
def samples (P : Hopping X) (ψ : State (Orb X)) : ℝ := ∑ x, sample P ψ x
end Fock
namespace Box
open _root_.FCI.Frame Fock
def lower (L H : ℕ) (θ : Twist) := fold L H θ P
section
variable {L H : ℕ}
def Low (θ : Twist) (ψ : State (Orb (Cell L H))) := ∀ i, mode ((1-lower L H θ) i) ψ = 0
def unscaled (θ : Twist) (s : Site) (p : Orb (Cell L H)) (w : ℂ) := (scale L H:ℂ)^2 * ∑ k : Cell L H,
    chi θ k (-s+loc p.1) * (F (freq θ.1 k.1) (freq θ.2 k.2) : ℂ)⁻¹ *
    (c p.2 : ℂ) * theta p.2 (freq θ.1 k.1) (freq θ.2 k.2) w
def row (θ : Twist) (p : Orb (Cell L H)) (w : ℂ) := (√frameFloor : ℂ) * unscaled θ 0 p w
end
/-- Integrated squared differentiated pair in physical coordinates. -/
def continuousSample {L H : ℕ} (t : Twist) (v : Space L H) := (2/π) * ∫ z in tile L H 0, exp (-2*‖z‖^2) *
    ‖mode (fun i => row t i z) (mode (fun i => deriv (row t i) z) v)‖^2
open Level Berry
/-- Full range of particle numbers in the lower band, including superpositions.
The deficit is an unnormalized expectation of the positive part. -/
theorem uniform_sampling : ∃ C ≥ (1:ℝ), ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N → ∀ t (v : Space L H), Low t v →
        continuousSample t v ≤ C * (samples (lower L H t) v + deficit N v) := by
  sorry

/-- All sufficiently large tori, both ensembles and a common interval of
chemical potentials. The smooth triplet depends on the box only. -/
theorem uniform_parent_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N → ∃ P : Family L H, chern P = 1 ∧ ∀ μ ∈ Set.Ioc 0 μ₀,
        let A := fun t => matrixOf (parent L H t μ N)
        GroundTriple N (fun t => parent L H t μ N) P (μ*d) ∧ Smooth A ∧ (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧ avg (equalKubo A P) = 1/3 := by
  sorry

/-- A common spectral scale with a logarithmic cutoff. The additional
perturbation is bounded in total form norm. The DC limit precedes averaging. -/
theorem logarithmic_hall :
    ∃ μ δ r b : ℝ, 0 < μ ∧ 0 < δ ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N → ∀ ε ∈ Set.Ioc 0 (δ/16), ∀ R : ℕ, b + log ((L:ℝ)*H/ε) ≤ r*R →
      ∀ B : Operators L H, Allowed B ε → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => cutPath L H R t μ N (B t) s
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t, Cluster (K t) (2*ε) (δ-4*ε) ∧ Cluster (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) (2*ε) (δ-4*ε) := by
  sorry

open scoped Fin.CommRing
/-- Local indistinguishability on the original Fock space. The test algebra
is generated by both creation and annihilation operators within a ball of
radius proportional to the shorter side, including all periodic images. -/
theorem parent_indistinguishable (K : ℝ) : ∃ μ₀ > 0, ∃ ρ > 0, ∃ a > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ μ ∈ Set.Ioc 0 μ₀, ∀ t : Twist,
      let V := LinearMap.ker (parent L H t μ N)
      let Q := V.starProjection
      finrank ℂ V = 3 ∧ ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
        O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
          ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
          (B = LinearMap.toContinuousLinearMap (ann i) ∨ B = LinearMap.toContinuousLinearMap (create i))} →
        ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤
          2*exp (-a*(min L H:ℕ))*‖O‖ := by
  sorry
end Box
end FCI
end

/-! ## A fixed hopping range with a local perturbation budget -/
noncomputable section
open Module Real
namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
/-- Eigenvalues in increasing order with multiplicities. The three
witnessed indices are the first, the third and the fourth. -/
def FirstFour (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (n : ℕ) (hn : finrank ℂ E = n) (i j k : Fin n), i.val = 0 ∧ j.val = 2 ∧ k.val = 3 ∧
    let e := fun p : Fin n => h.eigenvalues hn p.rev
    c-η ≤ e i ∧ e j ≤ c+η ∧ c+Δ ≤ e k ∧ e j - e i ≤ ((2:ℕ):ℝ)*η ∧ Δ-η ≤ e k - e j
end FCI.Level
namespace FCI.Box
open _root_.FCI.Frame Fock Level
open scoped Fin.CommRing
/-- One local term per cell, with small norm before summation. The entire
perturbation is self-adjoint and conserves charge. -/
def LocalChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ) (W : Module.End ℂ (Space L H)) : Prop :=
  W.IsSymmetric ∧ Conserves W ∧ ∃ Y : Cell L H → (Space L H →L[ℂ] Space L H),
    (∑ x, Y x).toLinearMap = W ∧ ∀ x, ‖Y x‖ ≤ ε ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧ (B = LinearMap.toContinuousLinearMap (ann i) ∨
           B = LinearMap.toContinuousLinearMap (create i))}
/-- A single cutoff works throughout the tail of the thermodynamic sequence.
Both ensembles have the same gap bound, including after truncation at s = 1. -/
theorem fixed_gap : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*√(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ t : Twist, ∀ R ≥ R₀, ∀ W, LocalChange r ε W →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let A := cutPath L H R t μ N W s
      Conserves A ∧ ∃ c : ℝ, FirstFour A c η (μ*d) ∧
        FirstFour (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) A) c η (μ*d) := by
  sorry

open Matrix Berry Filter Topology
/-- The physical projector selects precisely the three lowest eigenvalues
in decreasing Mathlib order, allowing arbitrary internal crossings. -/
def OccupiedTriple {L H : ℕ} (N : ℕ) (K : Operators L H) (P : Family L H) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧ (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 3 ∧ Conserves (K t) ∧
    ∃ ha : (K t).IsSymmetric, inBasis (ha.eigenvectorBasis rfl) (P t) = diagonal occupied
/-- All twists of a smooth periodic local perturbation. The DC limit
at each twist precedes the exact finite-volume equal-weight average. -/
theorem fixed_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*√(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ R ≥ R₀, ∀ W : Operators L H, Smooth (fun t => matrixOf (W t)) →
      (∀ t, W (turnX t) = W t ∧ W (turnY t) = W t ∧ LocalChange r ε (W t)) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := fun t => cutPath L H R t μ N (W t) s
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t, ∃ c : ℝ,
          FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d) := by
  sorry

/-- A single hopping cutoff suffices. The spectral width and local
distinguishability decay exponentially in the shorter side. -/
theorem exponential_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ R ≥ R₀, ∀ W : Operators L H, Smooth (fun t => matrixOf (W t)) →
      (∀ t, W (turnX t) = W t ∧ W (turnY t) = W t ∧ LocalChange r ε (W t)) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := fun t => cutPath L H R t μ N (W t) s
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          (∃ c : ℝ, FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (ann i) ∨
               B = LinearMap.toContinuousLinearMap (create i))} →
            ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  sorry

open Finset
/-- Signed crossing encoded as actual minus lifted displacement, in periods. -/
def axisJump {n : ℕ} (x y : Fin n) : ℤ :=
  if 2*x.val+n < 2*y.val then 1 else if 2*y.val+n < 2*x.val then -1 else 0
/-- A diagonal unitary on the occupation basis of both orbitals. -/
def seamUnit {L H : ℕ} (x : Cell L H) (t : Twist) : Space L H →L[ℂ] Space L H :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal
    (fun s : Config L H => cis (∑ i ∈ s, (t.1 * (axisJump x.1 i.1.1 : ℝ) + t.2 * (axisJump x.2 i.1.2 : ℝ))))))
/-- Finite-range neutral perturbations threaded by the same two twists. -/
def TwistedChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ) (W : Operators L H) : Prop :=
  ∃ Y : Cell L H → (Space L H →L[ℂ] Space L H),
    (∀ x, ‖Y x‖ ≤ ε ∧ star (Y x) = Y x ∧ Conserves (Y x).toLinearMap ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧ (B = LinearMap.toContinuousLinearMap (ann i) ∨
         B = LinearMap.toContinuousLinearMap (create i))}) ∧
    ∀ t, W t = (∑ x, star (seamUnit x t) * Y x * seamUnit x t).toLinearMap
/-- Compressed curvature in Hall units on the physical Fock space. -/
def tripletHall {L H : ℕ} (P : Family L H) (t : Twist) : Space L H →L[ℂ] Space L H :=
  let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
  let X := LinearMap.toContinuousLinearMap (Berry.D dx P t).toEuclideanLin
  let Y := LinearMap.toContinuousLinearMap (Berry.D dy P t).toEuclideanLin
  (2*(π:ℂ)/Complex.I) • (Q*(X*Y-Y*X)*Q)
/-- The allowed twists are nonempty. At the origin they realize the full
charge-preserving perturbation ball without a loss of radius or strength. -/
theorem local_threading (L H : ℕ) [NeZero L] [NeZero H] (r ε : ℝ) (he : 0 ≤ ε) :
    TwistedChange r ε (fun _ => (0 : Module.End ℂ (Space L H))) ∧
    ∀ V : Module.End ℂ (Space L H), LocalChange r ε V ↔
      ∃ W : Operators L H, TwistedChange r ε W ∧ W 0 = V := by
  sorry

/-- One fixed finite range, all real twists. The triplet average is exact
after integrating in the two twists. The pointwise error is exponential. -/
theorem pointwise_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ a > 0, ∃ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ R ≥ R₀, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*(min L H:ℕ))
    let ζ := exp (-a*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ W : Operators L H, TwistedChange r ε W →
      let K := fun t => truncated L H R t μ N + W t
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          (∃ c : ℝ, FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ‖equalHall P t - 1/3‖ ≤ ζ ∧ ‖tripletHall P t - (1/3:ℂ) • Q‖ ≤ ζ ∧
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (ann i) ∨
               B = LinearMap.toContinuousLinearMap (create i))} →
            ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  sorry
end FCI.Box
namespace FCI.Switch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
/-- Exponential switching from negative time to time zero. -/
def laplace (H A : E →L[ℂ] E) (η : ℝ) : E →L[ℂ] E := ∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) •
    (NormedSpace.exp ((-t) • (Complex.I • H)) * A * star (NormedSpace.exp ((-t) • (Complex.I • H))))
/-- The antisymmetric finite-rate operator, including intratriplet coherence. -/
def response (H A B Q : E →L[ℂ] E) (η : ℝ) : E →L[ℂ] E :=
  let X := laplace H A η
  let Y := laplace H B η
  (((2:ℕ):ℂ)*(Real.pi:ℂ)/Complex.I/(((2:ℕ):ℂ)*(η:ℂ))) • (Q*(A*Y-Y*A-(B*X-X*B))*Q)
end FCI.Switch
namespace FCI.Box
open Berry Level
theorem charge_response {L H N : ℕ} {K : Operators L H} {S : Family L H}
    (hs : OccupiedTriple N K S) (t : Twist) (ha : (K t).IsSymmetric) {η : ℝ} (he : 0 < η) :
    let T := LinearMap.toContinuousLinearMap (K t)
    let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
    let Q := LinearMap.toContinuousLinearMap (S t).toEuclideanLin
    let V := chargeSpace L H N
    let f := fun Y : Space L H →L[ℂ] Space L H => LinearMap.toContinuousLinearMap (compress V Y.toLinearMap)
    let B := Switch.response T (A dx) (A dy) Q η
    let C := Switch.response (E := ↥V) (f T) (f (A dx)) (f (A dy)) (f Q) η
    B = V.subtypeL.comp (C.comp V.orthogonalProjectionOnto) ∧
    rateHall K t ha η = (3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) B.toLinearMap ∧
    rateHall K t ha η = (3:ℂ)⁻¹ * LinearMap.trace ℂ (↥V) C.toLinearMap := by
  sorry

open Real Module Filter Topology Fock _root_.FCI.Frame
open scoped Fin.CommRing
/-- Physical charges, all twists and finite switching rates. -/
theorem coherent_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ a > 0, ∃ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ R ≥ R₀, ∃ C > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*(min L H:ℕ))
    let ζ := exp (-a*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ W : Operators L H, TwistedChange r ε W →
      let K := fun t => truncated L H R t μ N + W t
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          (∃ c : ℝ, FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ‖equalHall P t - 1/3‖ ≤ ζ ∧ ‖tripletHall P t - (1/3:ℂ) • Q‖ ≤ ζ ∧
          let T := LinearMap.toContinuousLinearMap (K t)
          let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
          (∀ h > (0:ℝ), (∀ ha : (K t).IsSymmetric, ‖rateHall K t ha h - equalHall P t‖ ≤ C*h^2) ∧
            (h ≤ 1 → ‖Switch.response T (A dx) (A dy) Q h - (1/3:ℂ) • Q‖ ≤ C*(h^2 + ζ/h^2))) ∧
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (ann i) ∨
               B = LinearMap.toContinuousLinearMap (create i))} →
            ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  sorry

/-- A fixed finite range and a simultaneous size and rate limit. -/
theorem square_samples : ∃ μ Δ a b : ℝ, 0 < μ ∧ 0 < Δ ∧ 0 < a ∧ 0 < b ∧ ∃ R j₀ : ℕ, ∀ j ≥ j₀,
    let L := 3*(j+1)
    let N := 3*(j+1)^2
    let K := fun t => truncated L L R t μ N
    let s := exp (-a*L)
    let e := exp (-b*L)
    e ≤ Δ/128 ∧ ∃ P : Family L L, OccupiedTriple N K P ∧ chern P = 1 ∧ avg (equalHall P) = 1/3 ∧ ∀ t,
        (∃ c : ℝ, FirstFour (K t) c e Δ ∧ FirstFour (E := ↥(chargeSpace L L N))
          (compress (chargeSpace L L N) (K t)) c e Δ) ∧
        let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
        let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
        ‖Switch.response (LinearMap.toContinuousLinearMap (K t)) (A dx) (A dy) Q s - (1/3:ℂ) • Q‖ ≤ s := by
  sorry
end FCI.Box
end

/-! ## Hard-core bosons at half filling
Occupation numbers are zero or one. Operators on distinct sites commute.
The uniform parent result fixes the gap scale before both side lengths and all twists. -/
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
def hop (A : Matrix ι ι ℂ) : Op ι := ∑ i, ∑ j, A i j • ((raise i).comp (lower j))
def spinHamiltonian (A : Matrix ι ι ℂ) (μ : ℝ) (N : ℕ) := hop A - (μ:ℂ) • (charge ι - (N:ℂ) • LinearMap.id)
open _root_.FCI.Frame
def wide : Site →+ Site where
  toFun s := (2*s.1,s.2)
  map_zero' := by simp
  map_add' s t := by simp [mul_add]
def point (α : Fin 2) : Site := ((α.val:ℤ),0)
def pos (s : Site) := Z (wide s)
def subsite (α : Fin 2) := Z (point α)
def gaussian (u w : ℂ) := Complex.exp (expo u w / 2)
def blochTerm (x y : ℝ) (i : Site) (w : ℂ) := Frame.phase x y i * gaussian (pos i) w
def atom (β : Fin 2) (x y : ℝ) (i : Site) (w : ℂ) := blochTerm x y i w * gaussian (subsite β) (w-pos i)
def periodize (β : Fin 2) (x y : ℝ) (w : ℂ) := ∑' i : Site, atom β x y i w
open Box Matrix
def weightAt (α : Fin 2) := gaussian (subsite α) 0 / 2
def gram (x y : ℝ) : Two := Matrix.of fun α β => weightAt α * periodize β x y (subsite α)
def normalizer (x y : ℝ) : ℝ := (gram x y).trace.re
def band (x y : ℝ) := (normalizer x y:ℂ)⁻¹ • gram x y
def spread (x y : ℝ) := 3 - (cos x + cos y)/2
def kinetic (x y : ℝ) : Two := (spread x y:ℂ) • (1-band x y)
def kin (L H : ℕ) (θ : Twist) := Box.fold L H θ kinetic
def hard (L H : ℕ) (θ : Twist) (μ : ℝ) (N : ℕ) := spinHamiltonian (kin L H θ) μ N
open Level Berry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def PairCluster (A : Module.End ℂ E) (ε δ : ℝ) : Prop := ∃ (ha : A.IsSymmetric) (hd : 2 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
    let h₁ := Nat.lt_trans (Nat.lt_succ_self 1) hd
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) h₁
    (-ε) ≤ e ⟨0,h₀⟩ ∧ e ⟨0,h₀⟩ ≤ e ⟨1,h₁⟩ ∧ e ⟨1,h₁⟩ ≤ ε ∧
    δ ≤ e ⟨2,hd⟩ - e ⟨1,h₁⟩
def GroundPair {L H : ℕ} (N : ℕ) (K : Twist → Module.End ℂ (Space L H))
    (P : Family L H) (δ : ℝ) : Prop :=
  Smooth P ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧ (P t)ᴴ = P t ∧ P t * P t = P t ∧
    (∀ v : Space L H, P t *ᵥ ⇑v = ⇑v ↔ K t v = 0) ∧ (∀ v, K t v = 0 → v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.ker (K t)) = 2 ∧ PairCluster (K t) 0 δ ∧
    PairCluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) 0 δ
variable {U : Type*} [Fintype U] [DecidableEq U]
def equalKubo (H P : Twist → Matrix U U ℂ) (t : Twist) : ℂ := kubo H P t ((1/((2:ℕ):ℂ) : ℂ) • P t)
theorem parent_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ (P : Family L H) (μ₀ d : ℝ), 0 < μ₀ ∧ 0 < d ∧ chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (hard L H t μ N)
        GroundPair N (fun t => hard L H t μ N) P (μ*d) ∧ Smooth A ∧ (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧ avg (equalKubo A P) = 1/2 := by
  sorry

theorem uniform_parent_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ N : ℕ, L*H = 2*N → ∃ P : Family L H, chern P = 1 ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, let A := fun t => matrixOf (hard L H t μ N)
        GroundPair N (fun t => hard L H t μ N) P (μ*d) ∧ Smooth A ∧ (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧ avg (equalKubo A P) = 1/2 := by
  sorry
end FCI.Bose

/-! ## Fixed-range hard-core hopping and physical twists at filling 1/2
Only the hopping is Fourier truncated. The on-site Hilbert space of each orbital remains two dimensional. -/
namespace FCI.Cooling
abbrev Obs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
end FCI.Cooling
namespace FCI.Fock
abbrev BOp (ι : Type) [Fintype ι] [DecidableEq ι] := Cooling.Obs (State ι)
end FCI.Fock
namespace FCI.Box
open Fock
abbrev EndC (L H : ℕ) := Space L H →L[ℂ] Space L H
abbrev boundedOp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) : BOp ι := LinearMap.toContinuousLinearMap A
end FCI.Box
namespace FCI.Bose
open Fock Box Matrix Berry Level _root_.FCI.Frame
open scoped Fin.CommRing
variable {U : Type*} [Fintype U]
def equalHall (P : Twist → Matrix U U ℂ) (t : Twist) : ℂ :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((2:ℕ):ℂ)*Complex.I)) * curvature P t
namespace Short
open Harmonic
def edge (z : Site) : Two := .of fun i j => avg (fun t => cis (z.1*t.1+z.2*t.2) * kinetic t.1 t.2 i j)
def symbol (R : ℕ) (x y : ℝ) : Two := .of fun i j => ∑ z ∈ ball R, cis (-(z.1*x+z.2*y)) * edge z i j
def truncated (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) := spinHamiltonian (Box.fold L H t (symbol R)) μ N
variable {n : ℕ}
def filledTwo (i : Fin n) : ℂ := if i.rev.val < 2 then 1 else 0
def pairSum (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :=
  (((2:ℕ):ℂ)*(π:ℂ)/(((2:ℕ):ℂ)*Complex.I)) *
    ∑ i, ∑ j, filledTwo i * antisym X Y i j / (((e j - e i)^2 + η^2 : ℝ):ℂ)
def pairRate {L H : ℕ} (K : Operators L H) (t : Twist) (ha : (K t).IsSymmetric) (η : ℝ) :=
  let b := ha.eigenvectorBasis rfl
  let A := fun t => matrixOf (K t)
  pairSum (ha.eigenvalues rfl) (inBasis b (current A dx t)) (inBasis b (current A dy t)) η
def OccupiedPair {L H : ℕ} (N : ℕ) (K : Operators L H) (P : Family L H) : Prop :=
  Smooth P ∧ Smooth (fun t => matrixOf (K t)) ∧ ∀ t, P (turnX t) = P t ∧ P (turnY t) = P t ∧
    (P t)ᴴ = P t ∧ P t * P t = P t ∧ (∀ v : Space L H, (P t).toEuclideanLin v ∈ chargeSpace L H N) ∧
    finrank ℂ (LinearMap.range (P t).toEuclideanLin) = 2 ∧ Conserves (K t) ∧
    ∃ ha : (K t).IsSymmetric, inBasis (ha.eigenvectorBasis rfl) (P t) = Matrix.diagonal filledTwo
end Short
namespace Spin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def FirstThree (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (n : ℕ) (hn : finrank ℂ E = n) (i j k : Fin n), i.val = 0 ∧ j.val = 1 ∧ k.val = 2 ∧
    let e := fun p : Fin n => h.eigenvalues hn p.rev
    c-η ≤ e i ∧ e j ≤ c+η ∧ c+Δ ≤ e k ∧ e j - e i ≤ ((2:ℕ):ℝ)*η ∧ Δ-η ≤ e k - e j
variable {L H : ℕ} [NeZero L] [NeZero H]
def BallPerturbation (R ε : ℝ) (W : Op (Orb (Cell L H))) :=
  W.IsSymmetric ∧ Conserves W ∧ ∃ Y : Cell L H → EndC L H, (∑ x, Y x).toLinearMap = W ∧ ∀ x, ‖Y x‖ ≤ ε ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ R ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
          (B = boundedOp (Bose.lower i) ∨ B = boundedOp (Bose.raise i))}
namespace Response
def algebraAt (x : Cell L H) (r : ℝ) : Subalgebra ℂ (EndC L H) :=
  Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site), ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
    (B = boundedOp (Bose.lower i) ∨ B = boundedOp (Bose.raise i))}
def ThreadedChange {L H : ℕ} [NeZero L] [NeZero H] (r ε : ℝ) (W : Operators L H) : Prop :=
  ∃ Y : Cell L H → EndC L H,
    (∀ x, ‖Y x‖ ≤ ε ∧ star (Y x) = Y x ∧ Conserves (Y x).toLinearMap ∧ Y x ∈ algebraAt x r) ∧
    ∀ t, W t = (∑ x, star (seamUnit x t) * Y x * seamUnit x t).toLinearMap
def doubletHall {L H : ℕ} (P : Family L H) (t : Twist) : EndC L H :=
  let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
  let X := LinearMap.toContinuousLinearMap (Berry.D dx P t).toEuclideanLin
  let Y := LinearMap.toContinuousLinearMap (Berry.D dy P t).toEuclideanLin
  (2*(π:ℂ)/Complex.I) • (Q*(X*Y-Y*X)*Q)
/-- The local perturbation ball is exactly recovered at twist zero. -/
theorem local_threading (L H : ℕ) [NeZero L] [NeZero H] (r ε : ℝ) (he : 0 ≤ ε) :
    ThreadedChange r ε (fun _ => (0 : Module.End ℂ (Space L H))) ∧
    ∀ V : Module.End ℂ (Space L H), BallPerturbation r ε V ↔
      ∃ W : Operators L H, ThreadedChange r ε W ∧ W 0 = V := by
  sorry

/-- Both charge ensembles give the same integrated response. -/
theorem charge_response {L H N : ℕ} {K : Operators L H} {S : Family L H}
    (hs : Short.OccupiedPair N K S) (t : Twist) (ha : (K t).IsSymmetric) {η : ℝ} (he : 0 < η) :
    let T := LinearMap.toContinuousLinearMap (K t)
    let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
    let Q := LinearMap.toContinuousLinearMap (S t).toEuclideanLin
    let V := chargeSpace L H N
    let f := fun Y : Space L H →L[ℂ] Space L H => LinearMap.toContinuousLinearMap (compress V Y.toLinearMap)
    let B := Switch.response T (A dx) (A dy) Q η
    let C := Switch.response (E := ↥V) (f T) (f (A dx)) (f (A dy)) (f Q) η
    B = V.subtypeL.comp (C.comp V.orthogonalProjectionOnto) ∧
    Short.pairRate K t ha η = (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) B.toLinearMap ∧
    Short.pairRate K t ha η = (2:ℂ)⁻¹ * LinearMap.trace ℂ (↥V) C.toLinearMap := by
  sorry

/-- Fixed finite hopping range, all twists, and the switching error for the doublet. -/
theorem coherent_hall : ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ a > 0, ∃ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ R ≥ R₀, ∃ C > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 2*N →
    let η := exp (-b*(min L H:ℕ))
    let ζ := exp (-a*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ W : Operators L H, ThreadedChange r ε W →
      let K := fun t => Short.truncated L H R t μ N + W t
      ∃ P : Family L H, Short.OccupiedPair N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (Short.pairRate K t ha) (𝓝[>] 0) (𝓝 (Bose.equalHall P t))) ∧
        avg (Bose.equalHall P) = 1/2 ∧ ∀ t,
          (∃ c : ℝ, FirstThree (K t) c η (μ*d) ∧ FirstThree (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ‖Bose.equalHall P t - 1/2‖ ≤ ζ ∧ ‖doubletHall P t - (1/2:ℂ) • Q‖ ≤ ζ ∧
          let T := LinearMap.toContinuousLinearMap (K t)
          let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
          (∀ h > (0:ℝ), (∀ ha : (K t).IsSymmetric, ‖Short.pairRate K t ha h - Bose.equalHall P t‖ ≤ C*h^2) ∧
            (h ≤ 1 → ‖Switch.response T (A dx) (A dy) Q h - (1/2:ℂ) • Q‖ ≤ C*(h^2 + ζ/h^2))) ∧
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (Bose.lower i) ∨
               B = LinearMap.toContinuousLinearMap (Bose.raise i))} →
            ‖Q*O*Q - ((2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  sorry

/-- Square tori with an exponentially decreasing rate. -/
theorem square_samples : ∃ μ Δ a b : ℝ, 0 < μ ∧ 0 < Δ ∧ 0 < a ∧ 0 < b ∧ ∃ R j₀ : ℕ, ∀ j ≥ j₀,
    let L := 2*(j+1)
    let N := 2*(j+1)^2
    let K := fun t => Short.truncated L L R t μ N
    let s := exp (-a*L)
    let e := exp (-b*L)
    e ≤ Δ/128 ∧ ∃ P : Family L L, Short.OccupiedPair N K P ∧ chern P = 1 ∧ avg (Bose.equalHall P) = 1/2 ∧ ∀ t,
        (∃ c : ℝ, FirstThree (K t) c e Δ ∧ FirstThree (E := ↥(chargeSpace L L N))
          (compress (chargeSpace L L N) (K t)) c e Δ) ∧
        let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
        let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
        ‖Switch.response (LinearMap.toContinuousLinearMap (K t)) (A dx) (A dy) Q s - (1/2:ℂ) • Q‖ ≤ s := by
  sorry
end Response
end Spin
end FCI.Bose
end
