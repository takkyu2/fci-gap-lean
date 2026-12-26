module

public import FCI.PatchMesh

/-!
# The polynomial losses before choosing the mesh
-/

@[expose] public section
noncomputable section
namespace FCI.Box.Mesh

def displacement (U J : ℝ) := U^2 * (2*U^2)^2 * (boostBound*J*((16*U+3)*2))
def probeCost (U : ℝ) (P : LocalRates) := 1+3*U^2*P.W*P.M^2

variable {L H N k : ℕ} {m U J ε : ℝ}

theorem growth (h : L*H = 3*N)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) :
    (L:ℝ)*H ≤ U^2*m^2 ∧ (N:ℝ) ≤ U^2*m^2 ∧ orbitals L H ≤ 2*U^2*m^2 := by
  have hv : (L:ℝ)*H ≤ U^2*m^2 := by
    rw [← mul_pow,sq]
    exact mul_le_mul hl hh (by positivity) ((Nat.cast_nonneg _).trans hl)
  have hn : (L:ℝ)*H = 3*N := by exact_mod_cast h
  rw [orbitals_eq]
  exact ⟨hv,by linarith only [hn,hv,Nat.cast_nonneg (α := ℝ) N],by linarith only [hv]⟩

theorem step_growth (h : L*H = 3*N) (hm : 1 ≤ m) (hj : 0 ≤ J)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) (hk : 0 < k) :
    stepSize L H N (gridEntry J L H k)*k ≤ displacement U J*m^7 := by
  obtain ⟨_,hn,hd⟩ := growth h hl hh
  have hb := boostBound_nn
  have ho := orbitals_nn L H
  have hs : 8*((L:ℝ)+H)+3 ≤ (16*U+3)*m := by linarith only [hl,hh,hm]
  rw [stepSize,firstCost,gridEntry,mul_assoc,mul_assoc,mul_assoc,mul_assoc _ (2/(k:ℝ)),
    div_mul_cancel₀ _ (by positivity)]
  refine (mul_le_mul hn (mul_le_mul hd (mul_le_mul hd
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ boostBound*J)) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  unfold displacement
  ring

theorem travel_growth (P : LocalRates) (hm : 1 ≤ m) (he : 0 ≤ ε)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) :
    travel P m L H ε ≤ probeCost U P*m^3*ε := by
  have hw := P.weight
  have hv : (L:ℝ)*H ≤ U^2*m^2 := by
    rw [← mul_pow,sq]
    exact mul_le_mul hl hh (by positivity) ((Nat.cast_nonneg _).trans hl)
  apply mul_le_mul_of_nonneg_right _ he
  unfold probeCost
  linarith only [one_le_pow₀ hm (n := 3),mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 3*m*P.W*P.M^2)]

end FCI.Box.Mesh
