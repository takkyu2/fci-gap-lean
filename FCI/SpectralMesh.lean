module

public import FCI.SpectralStart

/-!
# A finite homotopy argument with a mesh allowed to depend on the volume
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


theorem subdivision {C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    {F : ℝ → Operators L H}
    (hi : ∀ s ∈ Set.Icc (0:ℝ) 1, Isolated N η δ (F s))
    (hb : ∀ s t : ℝ, ∀ u, Small (F t u - F s u) (|t-s| * C))
    (h₀ : CarriesFrame N η δ (F 0)) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    CarriesFrame N η δ (F s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(δ/64))
  have hr : 0 < δ/64 := by positivity
  have hn' : 0 < (n:ℝ) := (div_nonneg hc hr.le).trans_lt hn
  have hh : s/n*C ≤ δ/64 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn']
    have h := (div_lt_iff₀ hr).mp hn
    linarith only [h,mul_le_mul_of_nonneg_right hs.2 hc]
  let f := fun j : ℕ => (j:ℝ)*s/n
  have hf (i : ℕ) (hi : i ≤ n) : f i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (by positivity) hs.1) hn'.le,?_⟩
    unfold f
    rw [div_le_iff₀ hn',one_mul]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg i) hs.2).trans (Nat.cast_le.mpr hi)
  have carry (i : ℕ) (h : i ≤ n) : CarriesFrame N η δ (F (f i)) := by
    induction i with
    | zero => simpa [f] using h₀
    | succ i ih =>
      refine (ih (by omega)).step (hi _ (hf _ h)) (fun t => (hb _ _ t).mono ?_)
      rw [show f (i+1) - f i = s/n by simp only [f,Nat.cast_add,Nat.cast_one]; ring,
        abs_of_nonneg (div_nonneg hs.1 hn'.le)]
      exact hh
  simpa only [show f n = s by unfold f; field_simp] using carry n le_rfl

theorem distributed_small [NeZero L] [NeZero H] {r M : ℝ} {hr : 0 < r} (h : PathLocal hr M A) :
    Small A (((Fintype.card (Cell L H)):ℝ)*M) := by
  obtain ⟨Y,hy,he⟩ := h.2
  have hn : ‖boundedOp A‖ ≤ ((Fintype.card (Cell L H)):ℝ)*M := by
    rw [← he]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => (hy i).norm)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul]))
  exact fun v => (Cooling.val_bound (boundedOp A) v).trans
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

end SpectralBand
end FCI.Box
