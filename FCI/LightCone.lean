module

public import FCI.LocalMoment

/-!
# Lieb–Robinson bound for a contractive local dynamics

The ambient space can be the algebra of physical observables. The support
condition is tested separately for the actual generator being used.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Screen Cooling

variable {L H : ℕ} [NeZero L] [NeZero H]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {I : Type*} [Fintype I] {K : I → Obs X} {G : Obs X} {S : I → Finset (Cell L H)}
  {c : I → Cell L H} {ρ : I → ℝ} {r D m t : ℝ} {u : Cell L H} {x : X}

def cone (r D m R t : ℝ) :=
  49*m^2*volumeSum (r/2)*exp (2*(D*volumeSum r)*t - r/2*(R-m))

theorem cone_nn (r D m R t : ℝ) : 0 ≤ cone r D m R t :=
  mul_nonneg (mul_nonneg (by positivity) (volumeSum_pos _)) (exp_pos _).le

theorem LocalMoment.cone (h : LocalMoment K S c ρ r D)
    (hd : LocalDynamics G K S) (hm : 1 ≤ m)
    (hl : ∀ i, Disjoint (S i) (inside u m) → K i x = 0)
    (R : ℝ) (ht : 0 ≤ t) :
    ‖evolve G t x - evolve (withinOp K S (inside u R)) t x‖ ≤
      ‖x‖ * Box.cone r D m R t := by
  by_cases hx : x = 0
  · simp [hx]
  have hu : (inside u m).Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,by rw [sep_self]; linarith⟩⟩
  have he := (h.influence hu hx hl).localized hd (inside u R) ht
  refine he.trans ((mul_le_mul_of_nonneg_right
    (siteWeight_tail h.pos (norm_nonneg x) u m R) (exp_pos _).le).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inside_card u hm)
      (norm_nonneg _)) (volumeSum_pos _)) (exp_pos _).le) (exp_pos _).le) ?_
  unfold Box.cone
  rw [sub_eq_add_neg (2*(D*volumeSum r)*t),exp_add,neg_mul]
  exact le_of_eq (by ring)

end FCI.Box
