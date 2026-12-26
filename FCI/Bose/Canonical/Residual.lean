module

public import FCI.Bose.Canonical.PostMinimum

/-!
# Passing the exact charge through a removal at the unmodified minimum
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

theorem Vacant.number (hv : Vacant θ v) : Canonical.number K (upper L H θ) v = 0 := by
  simp only [Canonical.number,LinearMap.sum_apply,LinearMap.comp_apply,hv _,map_zero,sum_const_zero]

theorem Vacant.remove (hv : Vacant θ v) (x : ℂ) : Vacant θ (removed θ v x) := by
  intro i
  rw [removed,hitAt,mode_pair,hv i,map_zero]

theorem ordinary (t : Twist) (v : Full L H K) :
    gradedOp L H K t mild_one v = fullOp t v := by
  apply ext_inner_left ℂ
  intro w
  rw [graded_inner,full_inner]
  simp

theorem Least.original (h : Least θ mild_one n s a v) (hv : Vacant θ v) :
    fullOp θ v = (a:ℂ) • v + (s:ℂ) • particles (SiteId L H) K v := by
  have he := h.eigen
  rw [tilted,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    ordinary,hv.number,add_zero,sub_eq_iff_eq_add] at he
  exact he

theorem Least.pass (h : Least θ mild_one n s a v) (hv : Vacant θ v)
    (hk : n+2 < K) (x : ℂ) :
    ip (removed θ (fullOp θ v) x) (removed θ v x) =
      (a+2*s) * mass θ v x + s * ip (removed θ v x)
        (particles (SiteId L H) K (removed θ v x)) := by
  rw [h.original hv,removed,hitAt,map_add,map_smul,map_smul,pair_total h.below hk]
  have he (u w z : Full L H K) : ip (u+w) z = ip u z + ip w z := by
    rw [ip,inner_add_left,Complex.add_re,ip,ip]
  rw [he,ip_left,ip_left,he,← Complex.ofReal_ofNat,ip_left,ip_swap (particles _ _ _)]
  simp only [mass,removed,hitAt,ip_self]
  ring

variable [NeZero L] [NeZero H] {k : ℕ}

theorem Affordable.before (ha : Affordable P k s) (h : Least θ mild_one n s a v)
    (hk : n+2 < K) (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1)
    (hu : Sampled L H θ) (hg : RootSamples L H θ P) (x : ℂ) :
    ip (removed θ (fullOp θ v) x) (removed θ v x) ≤
      1/50 * mass θ v x + contact θ (removed θ v x) - 3/4 * localContact θ (removed θ v x) x := by
  have hv := h.vacant hk (ha.small.2.trans (by norm_num))
  have he := ha.after h hk hw hu hg x (w:=removed θ v x) (h.below.hit _)
  rw [balance_one,cost,countQ_zero.mpr (hv.remove x)] at he
  rw [h.pass hv hk,mass]
  linarith only [he,mul_le_mul_of_nonneg_right ha.small.2.le (sq_nonneg ‖removed θ v x‖),sq_nonneg ‖removed θ v x‖]

end FCI.Bose.Canonical
