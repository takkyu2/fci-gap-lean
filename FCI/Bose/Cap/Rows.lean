module

public import FCI.Bose.Cap.Wrapped
public import FCI.Bose.Spin.Bounds

/-!
# One uniform exponential envelope for upper rows and all points of every tile
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {P : Envelope} {i j : SiteId L H} {r R : ℝ} {c : ℕ} [NeZero L] [NeZero H]

theorem upper_row (p : Spin.Bounds) (t : Twist) (i : SiteId L H) :
    Rooted (20*p.r/2) (1+p.D) i.1 (upper L H t i) := by
  intro j
  have h := p.pos
  have hh : ‖(1 : Fock.Hopping (Cell L H)) i j‖ ≤ decay (20*p.r/2) i.1 j.1 := by
    by_cases he : i = j
    · subst j; simp [decay]
    simpa [Matrix.one_apply,he] using (decay_pos (20*p.r/2) i.1 j.1).le
  rw [Canonical.upper,Matrix.sub_apply,plane,fold_entry]
  exact (norm_sub_le ..).trans ((add_le_add hh
    (entry_decay (by positivity : 0 ≤ 20*p.r) (p.budget i.2 j.2) t i.1 j.1)).trans_eq (by ring))

structure Fit (P : Envelope) (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) : Prop where
  one : ∀ i, Rooted (2*P.r) P.C i.1 (upper L H t i)
  two : ∀ i : SiteId L H, ∀ z ∈ Canonical.patch,
    Rooted (2*P.r) P.C i.1 (Canonical.probe L H t (atTile i z))

omit [NeZero L] [NeZero H] in
theorem fit_exists :
    ∃ P : Envelope, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], ∀ t, Fit P L H t := by
  obtain ⟨Q,hQ⟩ := localized
  obtain ⟨p⟩ := Spin.bounds
  have hp := p.pos
  have hq := Q.pos
  let P : Envelope := ⟨min Q.r (5*p.r),max Q.C (1+p.D),by positivity,Q.one.trans (le_max_left ..)⟩
  have h₁ : 2*P.r ≤ 2*Q.r := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  have h₂ : 2*P.r ≤ 20*p.r/2 := by
    have : P.r ≤ 5*p.r := min_le_right ..
    linarith
  refine ⟨P,fun L H _ _ t => ⟨fun i j => ?_,fun i z hz j => ?_⟩⟩
  · exact ((upper_row p t i).mono (le_max_right Q.C _) j).trans
      (mul_le_mul_of_nonneg_left (decay_mono h₂ ..) P.Cpos.le)
  · have he := hQ L H t i 0 (by rw [norm_zero]; exact (Frame.span_pos 1 1).le) z hz
    rw [add_zero] at he
    exact (he.mono (le_max_left Q.C (1+p.D)) j).trans
      (mul_le_mul_of_nonneg_left (decay_mono h₁ ..) P.Cpos.le)

end FCI.Bose.Cap
