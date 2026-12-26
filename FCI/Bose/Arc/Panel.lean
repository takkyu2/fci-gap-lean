module

public import FCI.Bose.Canonical.SpinGap

/-!
# A sampled contact family with general weights and a second, auxiliary spin layer
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame

abbrev SiteId (L H : ℕ) := Bool × Fock.Orb (Cell L H)
abbrev Full (L H K : ℕ) := Ket (SiteId L H) K

structure Panel (L H : ℕ) where
  theta : Twist
  base : SiteId L H → ℂ → ℂ
  sheet : ∀ i, Sheet L H theta (base i)
  kernel : ∀ z w, (∑ i, base i z * conj (base i w)) =
    ∑ i : Fock.Orb (Cell L H), Bose.basisRow theta i z * conj (Bose.basisRow theta i w)
  r : SiteId L H → ℝ
  bound : ∀ i, 79/100 ≤ r i ^ 2 ∧ r i ^ 2 ≤ 1
  U : Matrix (SiteId L H) (SiteId L H) ℂ
  orth : ∀ i j, (∑ p, U i p * conj (U j p)) = if i = j then 1 else 0
  test : SiteId L H → ℂ → ℂ
  expansion : ∀ i z, (contactScale:ℂ)*test i z = ∑ k, (r k:ℂ)*base k z * U k i

variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
instance : CoeOut (Panel L H) Twist := ⟨Panel.theta⟩

def assay (t : Panel L H) := t.test

theorem row_decomp (t : Panel L H) (p : SiteId L H) (z : ℂ) :
    (contactScale:ℂ)*assay t p z = ∑ k, (t.r k:ℂ)*t.base k z * t.U k p :=
  t.expansion p z

theorem contact_ne : (contactScale:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by unfold contactScale; positivity)

theorem assay_diff (t : Panel L H) (p : SiteId L H) : Differentiable ℂ (assay t p) := by
  have he : assay t p = fun z => (contactScale:ℂ)⁻¹ * ∑ k, (t.r k:ℂ)*t.base k z * t.U k p := by
    funext z
    rw [← row_decomp,inv_mul_cancel_left₀ contact_ne]
  rw [he]
  exact (Differentiable.fun_sum fun i _ => (((t.sheet i).entire).const_mul _).mul_const _).const_mul _

theorem assay_turn (t : Panel L H) (p : SiteId L H) (s : Site) (z : ℂ) :
    assay t p (z+Z (turn (2*L) H s)) = seam t L H s z * assay t p z := by
  apply mul_left_cancel₀ contact_ne
  rw [row_decomp,mul_left_comm, row_decomp,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := (t.sheet i).rule z s
  rw [offset] at h
  rw [h]
  ring

def basis (L H : ℕ) (θ : Panel L H) (x : ℂ) (p : SiteId L H) :=
  (envelopeAt (small x):ℂ) * θ.base p x

def probe (L H : ℕ) (θ : Panel L H) (x : ℂ) (p : SiteId L H) :=
  (envelopeAt (small x):ℂ) * (contactScale * assay θ p x)

theorem probe_sum (θ : Panel L H) (x : ℂ) (p : SiteId L H) :
    probe L H θ x p = ∑ i, (θ.r i:ℂ) * basis L H θ x i * θ.U i p := by
  rw [probe,row_decomp,mul_sum]
  exact sum_congr rfl fun i _ => by rw [basis]; ring

@[fun_prop] theorem probe_cont (L H : ℕ) (θ : Panel L H) : Continuous (probe L H θ) := by
  apply continuous_pi
  intro p
  exact (Complex.continuous_ofReal.comp (env_cont.comp small_cont)).mul
    (continuous_const.mul (assay_diff θ p).continuous)

@[fun_prop] theorem basis_cont (L H : ℕ) (θ : Panel L H) : Continuous (basis L H θ) :=
  continuous_pi fun p => (Complex.continuous_ofReal.comp (env_cont.comp small_cont)).mul ((θ.sheet p).entire).continuous

theorem ortho_split (θ : Panel L H) (g h : SiteId L H → ℂ) :
    (∑ p, (∑ i, g i * θ.U i p) * conj (∑ j, h j * θ.U j p)) =
      ∑ i, g i * conj (h i) := by
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  trans ∑ j, (g j * conj (h i)) * ∑ p, θ.U j p * conj (θ.U i p)
  · simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  simp only [θ.orth,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem window (L H : ℕ) (θ : Panel L H) :
    Window (basis L H θ) (pristine (probe L H θ)) := by
  refine ⟨basis_cont L H θ,fun i => θ.r i ^ 2,fun i => θ.bound i,?_⟩
  funext p
  simp only [pristine,kernel,probe_sum]
  rw [ortho_split,gram]
  exact sum_congr rfl fun i _ => by rw [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]; ring


end FCI.Bose.Canonical.Arc
