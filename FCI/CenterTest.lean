module

public import FCI.CenterBox

/-!
# The translated observable has exactly the same triplet expectation
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Cooling Fock Screen _root_.FCI.Frame

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {A : EndC L H} {m U a : ℝ} {P : LocalRates}

theorem Test.translate (ht : Test x m A) (hm : L*H = 3*N) (t : Twist) (b : Site) :
    ∃ B : EndC L H, Test (x+cellOf L H (3 • b)) m B ∧
      ∀ v ∈ ground L H t N, deviation (ground L H t N) v A = deviation (ground L H t N) v B := by
  obtain ⟨T,u,hT,z,hz,h⟩ := scalar_shift hm t b
  obtain ⟨B,hB,hn,hs,he⟩ := hT.translate_test (shift_sites _ _ _) ht.localOp ht.norm ht.symm
  have hq (v : Space L H) (hv : v ∈ ground L H t N) : expectation v A = expectation v B := by
    change (⟪v,A v⟫_ℂ).re = (⟪v,B v⟫_ℂ).re
    rw [← hT.inner_eq v (B v),← he,h _ hv,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_mul',hz]
    simp
  have hu : thirdMean (ground L H t N) A = thirdMean (ground L H t N) B := by
    rw [thirdMean,smul_apply,smul_apply,sum_apply,sum_apply]
    exact congrArg (_ • ·) (sum_congr rfl fun _ _ => hq _ (Subtype.property _))
  refine ⟨B,⟨ht.size,hB,hn,hs⟩,fun v hv => ?_⟩
  rw [deviation,sub_apply,sub_apply,smul_apply,smul_apply,hu,hq _ hv]

theorem Interior.everywhere (hi : Interior P U a m) (hm : L*H = 3*N)
    (hl : 30*(P.reach*m) ≤ L) (hh : 30*(P.reach*m) ≤ H)
    (hl' : (L:ℝ) ≤ U*m) (hh' : (H:ℝ) ≤ U*m) (ht : Test x m A)
    {v : Space L H} (hv : v ∈ ground L H t N) :
    |deviation (ground L H t N) v A| ≤ exp (-a*m)*‖v‖^2 := by
  have hz := le_mul_of_one_le_left (zero_le_one.trans ht.size) P.reach_ge
  have hr : 1 ≤ P.reach*m+m+m := by linarith only [ht.size,hz]
  have hu : 10*(P.reach*m+m+m) ≤ 30*(P.reach*m) := by linarith only [hz]
  obtain ⟨b,hb⟩ := center_box hr (hu.trans hl) (hu.trans hh) x
  obtain ⟨B,hB,he⟩ := ht.translate hm t b
  rw [he v hv]
  exact hi L H N hm hl hh hl' hh' t _ B hB hb v hv

end FCI.Box.Mesh
