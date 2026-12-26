module

public import FCI.Bose.Relax.Loaded
public import FCI.Bose.Relax.FlowCone

/-!
# Paying the cooling energy only on the test region
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}

variable {S : Finset (SiteId L H)} {v : Chamber L H}

def ceiling := loadCap design.P * (capacity:ℝ)^2 + (gate design.a capacity)^2

theorem ceiling_nn : 0 ≤ ceiling :=
  add_nonneg (mul_nonneg (loadCap_nn _) (sq_nonneg _)) (sq_nonneg _)

omit [NeZero L] [NeZero H] in
theorem gate_ceiling (h : EmptyOff S v) :
    ∑ i, ‖mark capacity i (gate design.a) v‖^2 ≤
      S.card*(gate design.a capacity * ‖v‖)^2 := by
  rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [(h i hi).2,norm_zero]; norm_num),
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (((toObs (mark capacity i (gate design.a))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (gate_norm i) (norm_nonneg _))) _

theorem rate_ceiling (t : Twist) (h : EmptyOff S v) :
    Cooling.val (flow L H t).rate v ≤ ceiling*S.card*‖v‖^2 := by
  let G := design.net L H t
  have hh := (design.fit L H t).light G design.attenuate
  rw [rate_eq,Filt.rate_val,← design.form,Design.core,Cap.gram_diag,Design.jump,Fintype.sum_sum_type]
  refine (add_le_add (h.total (D:=G.all) (T:=loadCap design.P) ?_) (gate_ceiling h)).trans_eq ?_
  · exact hh.full
  unfold ceiling
  ring

end FCI.Bose.Relax
