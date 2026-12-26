module

public import FCI.Bose.Arc.Ends
public import FCI.Bose.Arc.Twisted

/-!
# Exact splitting at both endpoints, including sites with a zero weight
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {p q : Mask L H} {A : Mono L H} {u : ℂ} {η : Twist}

def pairing (p q : Mask L H) (a : Cell L H) (g : Gauge L H) :
    Branch (Index L H) (SiteId L H) where
  f i := if i.1 then shiftCell a i.2 else i.2
  c i := if i.1 then g i.2 * (q i.2.1:ℂ) else (p i.2.1:ℂ)

def PairWeights (p q : Mask L H) (a : Cell L H) := ∀ x, p (x+a)^2 + q x^2 = 1

variable {a : Cell L H} {g : Gauge L H}

theorem pairing_pure (he : PairWeights p q a) (hg : ∀ i, ‖g i‖ = 1) :
    (pairing p q a g).Pure := by
  apply Matrix.ext
  intro i j
  obtain ⟨k,rfl⟩ := (shiftCell a).surjective i
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.one_apply]
  simp only [conjTranspose_apply,Branch.mat,of_apply,pairing,Bool.false_eq_true,ite_true,
    ite_false,Equiv.apply_eq_iff_eq,apply_ite star,star_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ]
  by_cases hj : shiftCell a k = j
  · simp only [ite_eq_left hj]
    simp only [Complex.star_def,map_mul,Complex.conj_ofReal,shiftCell_at]
    have hg' : conj (g k) * g k = 1 := by rw [Complex.conj_mul',hg]; norm_num
    have he' : (p (k.1+a):ℂ)^2 + (q k.1:ℂ)^2 = 1 := by exact_mod_cast he k.1
    linear_combination (q k.1:ℂ)^2 * hg' + he'
  · simp [hj]

def wrap (t : Twist) (a : Site) (g : Gauge L H) : Gauge L H :=
  fun i => g i * (Motion.scalarPhase L H t a * border t (cellOf L H a) i)

theorem wrap_norm (hg : ∀ i, ‖g i‖ = 1) (t : Twist) (a : Site) (i : Index L H) :
    ‖wrap t a g i‖ = 1 := by
  simp only [wrap,norm_mul,hg,Motion.scalar_norm,border_norm,one_mul]

theorem pairing_mul (p q : Mask L H) (a : Cell L H) (g : Gauge L H) (M : Mono L H)
    (i : SiteId L H) (j : Index L H) :
    ((pairing p q a g).mat * M) i j =
      (pairing p q a g).c i * M ((pairing p q a g).f i) j := by
  simp [Matrix.mul_apply,Branch.mat,ite_mul]

theorem start_layers (t : Twist) (p q : Mask L H) (g : Gauge L H) :
    layers t p q 0 g = (pairing p q 0 g).mat * Bose.plane L H t := by
  apply Matrix.ext
  rintro ⟨_|_,i⟩ j
  · rw [pairing_mul]
    change (cut p * Bose.plane L H t) i j = (p i.1:ℂ) * _
    rw [cut,diagonal_mul]; rfl
  · rw [pairing_mul]
    change (phaseMat g * (cut q * shift L H t 0)) i j =
      g i * q i.1 * Bose.plane L H t (shiftCell 0 i) j
    rw [shift_zero,phaseMat,cut,diagonal_mul,diagonal_mul,shiftCell_at,add_zero,mul_assoc]

theorem end_layers (t : Twist) (p q : Mask L H) (a : Site) (g : Gauge L H) :
    layers t p q (pos a) g =
      (pairing p q (cellOf L H a) (wrap t a g)).mat * Bose.plane L H t := by
  apply Matrix.ext
  rintro ⟨_|_,i⟩ j
  · rw [pairing_mul]
    change (cut p * Bose.plane L H t) i j = (p i.1:ℂ) * _
    rw [cut,diagonal_mul]; rfl
  · rw [pairing_mul]
    change (phaseMat g * (cut q * shift L H t (pos a))) i j =
      wrap t a g i * q i.1 * Bose.plane L H t (shiftCell (cellOf L H a) i) j
    rw [phaseMat,cut,diagonal_mul,diagonal_mul,shift_cell,Pi.smul_apply,smul_eq_mul,wrap]
    ring

theorem start_at (h : Assured t (layers t p q 0 g)) (he : PairWeights p q 0)
    (hg : ∀ i, ‖g i‖ = 1) :
    EndAt t (layers t p q 0 g) (inverse t (layers t p q 0 g)) (pairing p q 0 g) :=
  ⟨h.recover,pairing_pure he hg,start_layers ..⟩

theorem end_at {a : Site} (h : Assured t (layers t p q (pos a) g))
    (he : PairWeights p q (cellOf L H a)) (hg : ∀ i, ‖g i‖ = 1) :
    EndAt t (layers t p q (pos a) g) (inverse t (layers t p q (pos a) g))
      (pairing p q (cellOf L H a) (wrap t a g)) :=
  ⟨h.recover,pairing_pure he (wrap_norm hg t a),end_layers ..⟩

end FCI.Bose.Canonical.Arc
