module

public import FCI.Avoid

/-!
# One-body matrix elements of a local terminal lift
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {E B : BOp ι}
    {i j : ι} {ε : ℝ}

theorem remote_ann (hb : Supported S 0 B) (he : ‖E-B‖ ≤ ε) (hi : i ∉ S)
    (v : State ι) : ‖ann i (E v) - E (ann i v)‖ ≤ 2*ε*‖v‖ := by
  have ha : ann i (B v) = B (ann i v) := by
    simpa only [zpow_zero,one_smul] using! (Body.sign hb hi v).symm
  have hn := (norm_nonneg _).trans he
  have hd (w) : ‖(E-B) w‖ ≤ ε*‖w‖ :=
    ((E-B).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hf : ann i (E v) - E (ann i v) = ann i ((E-B) v) - (E-B) (ann i v) := by
    rw [sub_apply,map_sub,ha,sub_apply]
    abel
  rw [hf]
  exact (norm_sub_le ..).trans ((add_le_add ((ann_contract i _).trans (hd _))
    ((hd _).trans (mul_le_mul_of_nonneg_left (ann_contract _ _) hn))).trans_eq (by ring))

theorem remote_hop (hb : Supported S 0 B) (he : ‖E-B‖ ≤ ε) (hs : star E = E)
    (hi : i ∉ S) (hj : j ∉ S) (u v : State ι) :
    ‖⟪ann i (E u),ann j v⟫_ℂ - ⟪ann i u,ann j (E v)⟫_ℂ‖ ≤ 4*ε*‖u‖*‖v‖ := by
  have hn := (norm_nonneg _).trans he
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪E (ann i u),ann j v⟫_ℂ _).trans ?_
  rw [← inner_sub_left,symmetric_of_star hs,norm_sub_rev ⟪ann i u,E (ann j v)⟫_ℂ,
    ← inner_sub_right]
  have hl := mul_le_mul (remote_ann hb he hi u) (ann_contract j v) (norm_nonneg _) (by positivity)
  have hr := mul_le_mul (ann_contract i u) (remote_ann hb he hj v) (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add ((norm_inner_le_norm ..).trans hl)
    ((norm_inner_le_norm ..).trans hr)).trans_eq (by ring)

end FCI.Fock
