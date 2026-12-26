module

public import FCI.Earned

/-!
# Crossing from a negative to a strictly positive comparison coefficient

No radius needs to be fixed for all steps. The number of steps is
finite, and independent of both side lengths, twist and charge sector.
-/

@[expose] public section
noncomputable section
namespace FCI.Box.StageBound

variable {A : ℕ} {U : Finset ℂ} {P : Envelope} {b : Scan} {k k₀ r : ℝ}

theorem cross (h : StageBound A U b k₀) (hr : 0 < r)
    (step : ∀ k ≤ (0:ℝ), StageBound A U b k → StageBound A U b (k+r)) :
    ∃ k > 0, StageBound A U b k := by
  by_contra hn
  have claim (n : ℕ) : StageBound A U b (k₀+n*r) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact step _ (le_of_not_gt fun hk => hn ⟨_,hk,ih⟩) ih
  obtain ⟨n,hh⟩ := exists_nat_gt (-k₀/r)
  exact hn ⟨_,by linarith only [(div_lt_iff₀ hr).mp hh],claim n⟩

theorem weaken (h : StageBound A U .three k) : StageBound A U .two k := by
  obtain ⟨C,hc,m₀,hm⟩ := h
  refine ⟨C,hc,m₀,?_⟩
  intro m h' L H N hL hH hw t v
  apply (hm m h' L H N hw t v).trans
  rw [stage_three,stage_two,Pi.add_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sense_nn ..)) hc.le) _

theorem pair (h : StageBound A U .two k₀) (net : Net U) (hp : Calibrated P U) :
    ∃ k > 0, StageBound A U .two k := by
  have hi := P.inc_pos U
  apply h.cross (half_pos hi)
  intro k hk hold
  obtain ⟨C,hc,m₀,hm⟩ := hold.earn net hp hk (half_pos hi)
  refine ⟨C+P.increment U,by positivity,m₀,?_⟩
  intro m h' L H N hL hH hw t v
  have hx := hm m h' L H N hw t v
  rw [stage_two,Pi.add_apply] at hx ⊢
  unfold meter at *
  linarith only [hx,mul_nonneg hi.le (sense_nn .three t v U)]

theorem triple (h : StageBound A U .three k₀) (net : Net U) (hp : Calibrated P U)
    {j : ℝ} (hj : 0 < j) (hpair : StageBound A U .two j) :
    ∃ k > 0, StageBound A U .three k := by
  obtain ⟨C,hc,m₀,hm⟩ := hpair
  let α := P.increment U / C
  have hα : 0 < α := div_pos (P.inc_pos _) hc
  have he : α*C = P.increment U := div_mul_cancel₀ _ hc.ne'
  let η := α*j/2
  have hη : 0 < η := by unfold η; positivity
  apply h.cross (div_pos hη (by positivity : 0 < 1+α))
  intro k hk hold
  obtain ⟨B,hb,m₁,hn⟩ := hold.earn net hp hk hη
  have hi := P.inc_pos U
  refine ⟨(B+P.increment U)/(1+α),by positivity,max m₀ m₁,?_⟩
  intro m h' L H N hL hH hw t v
  have hx := mul_le_mul_of_nonneg_left (hm m (le_of_max_le_left h') L H N hw t v) hα.le
  rw [stage_two,Pi.add_apply,mul_add,← mul_assoc α C,he] at hx
  have hy := hn m (le_of_max_le_right h') L H N hw t v
  rw [stage_three] at hy ⊢
  have hz := mul_nonpos_of_nonpos_of_nonneg hk (mul_nonneg hα.le (meter_nn U t v))
  unfold η at hy ⊢
  field_simp
  linarith only [hx,hy,hz]

/-- A lower charge bound with any finite slope suffices. The conclusion
controls the physical residual without a three-body penalty. -/
theorem positive (h : StageBound A U .three k₀) (net : Net U) :
    ∃ k > 0, StageBound A U .three k := by
  obtain ⟨P,hp⟩ := calibration U
  obtain ⟨j,hj,hpair⟩ := h.weaken.pair net hp
  exact h.triple net hp hj hpair

end FCI.Box.StageBound
