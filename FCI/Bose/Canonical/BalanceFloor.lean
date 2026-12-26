module

public import FCI.Bose.Canonical.Residual

/-!
# Excluding positive contact energy at the bottom of the tilted spectrum
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Screen
variable {hp : Mild p} {D : ℝ} {P : Envelope} {f : Cell L H → ℝ} {c : Cell L H}
variable [NeZero L] [NeZero H]
variable {k : ℕ}

theorem Affordable.upper (ha : Affordable P k s) (h : Least θ mild_one n s a v)
    (hk : n+2 < K) (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1)
    (hu : Sampled L H θ) (hg : RootSamples L H θ P) :
    ‖fullOp θ v‖^2 ≤ 1/50 * contact θ v + twiceHit θ v - 3/4 * near θ v := by
  have hi : IntegrableOn (fun x => ip (removed θ (fullOp θ v) x) (removed θ v x)) (dom L H) :=
    (Complex.continuous_re.comp ((removed_cont θ (fullOp θ v)).inner (𝕜:=ℂ)
      (removed_cont θ v))).continuousOn.integrableOn_compact (compact_dom ..)
  have hj : IntegrableOn (fun x => localContact θ (removed θ v x) x) (dom L H) :=
    (near_joint θ v).integral_prod_left
  have he := integral_mono hi
    ((((mass_int θ v).const_mul (1/50)).add (next_contact_int θ v)).sub (hj.const_mul (3/4)))
    (ha.before h hk hw hu hg)
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_sub (f := fun x => 1/50 * mass θ v x + contact θ (removed θ v x))
    (((mass_int θ v).const_mul _).add (next_contact_int θ v)) (hj.const_mul _),
    integral_add ((mass_int θ v).const_mul _) (next_contact_int θ v),
    integral_const_mul,integral_const_mul] at he
  rw [← ip_self,full_ip,near_local,twiceHit,contact]
  refine (mul_le_mul_of_nonneg_left he weight_pos.le).trans_eq ?_
  unfold mass
  ring

def Reserve (t : Twist) (n K : ℕ) (L H : ℕ) := ∀ v : Full L H K, Below (n+2) v →
  1/25 * contact t v + twiceHit t v - 3/4 * near t v ≤ ‖fullOp t v‖^2

theorem Affordable.zero (ha : Affordable P k s) (h : Least θ mild_one n s a v)
    (hk : n+2 < K) (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1)
    (hu : Sampled L H θ) (hg : RootSamples L H θ P) (hr : Reserve θ n K L H) :
    cost θ v = 0 := by
  have hh := h.vacant hk (ha.small.2.trans (by norm_num))
  rw [cost,countQ_zero.mpr hh,add_zero]
  linarith only [contact_nn θ v,hr v h.below,ha.upper h hk hw hu hg]

end FCI.Bose.Canonical
