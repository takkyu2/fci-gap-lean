module

public import FCI.Bose.Canonical.Affordable

/-!
# A uniform variational bound after a local weakening of the interaction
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

theorem Affordable.local (ha : Affordable P k s) (h : Least θ hp n s a v)
    (hk : n+2 < K) (hr : Repeats L H p) (hu : Sampled L H θ) (hg : RootSamples L H θ P)
    (x : ℂ) : localContact θ v x ≤ 1/100 * ‖v‖^2 := by
  obtain ⟨i,z,hz,hd⟩ := locate_peak θ v
  have hl := ha.low h hk hr hu hg i hz hd
  have hw : (∫ u, nearWeight u) = 99/100 * 2 * 8192 := by
    unfold nearWeight
    rw [integral_const_mul,bell_total (by norm_num),weight]
    field_simp
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg
    (near_pos _).le (show 0 ≤ mass θ v _ from sq_nonneg _))
    (near_int.mul_const (‖v‖^2/10000000)) (Eventually.of_forall fun u =>
      mul_le_mul_of_nonneg_left ((hd.bound _).trans hl) (near_pos u).le)).trans ?_
  rw [integral_mul_const,hw]
  linarith only [sq_nonneg ‖v‖]

omit [NeZero L] [NeZero H] in
theorem mild_one : Mild (fun _ => 1) := ⟨continuous_const,fun _ => by norm_num,fun _ => le_rfl⟩

omit [NeZero L] [NeZero H] in
theorem balance_one (t : Twist) (s : ℝ) (v : Full L H K) :
    balance t (fun _ => 1) s v = cost t v - s * ip v (particles (SiteId L H) K v) := by
  simp only [balance,graded,one_mul,mass,cost,contact]

theorem balance_weaken (t : Twist) (s : ℝ) (v : Full L H K) (x : ℂ) :
    balance t (weaken L H x) s v = balance t (fun _ => 1) s v - 3/4 * localContact t v x := by
  have hw : Continuous (windowAt L H x) := continuous_const.mul
    ((wrapped_cont L H (show (0:ℝ) < 1/8192 by norm_num)).comp
      (small_cont.comp (continuous_id.sub continuous_const)))
  have hi : IntegrableOn (fun y => windowAt L H x y * mass t v y) (dom L H) :=
    (hw.mul (mass_cont t v)).continuousOn.integrableOn_compact (compact_dom ..)
  simp only [balance,graded,weaken,sub_mul,one_mul,mul_assoc (3/4:ℝ)]
  rw [integral_sub (mass_int t v) (hi.const_mul (3/4)),integral_const_mul,local_folding]
  ring

theorem Affordable.after (ha : Affordable P k s)
    (h : Least θ mild_one n s a v) (hk : n+2 < K)
    (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1)
    (hu : Sampled L H θ) (hg : RootSamples L H θ P)
    (x : ℂ) (hb : Below (n+2) w) :
    (a-1/100) * ‖w‖^2 ≤ balance θ (fun _ => 1) s w - 3/4 * localContact θ w x := by
  obtain ⟨b,z,hz⟩ := exists_least L H K n θ (mild_weaken hw x) s
  have hl := ha.local hz hk (periodic_weaken L H x) hu hg x
  have he := hz.value
  rw [balance_weaken] at he
  have hh : a-1/100 ≤ b := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz.ne))
    linarith only [hl,he,h.floor _ hz.below,sq_nonneg ‖z‖]
  rw [← balance_weaken]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (hz.floor w hb)

end FCI.Bose.Canonical
