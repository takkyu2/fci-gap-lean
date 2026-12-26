module

public import FCI.Encounters
public import FCI.PhysicalKernel

/-!
# The maximal filling, without a spectral assumption

For a nonzero n-particle contact zero mode with n ≥ 2, every family of
additional pinned zeros of multiplicity ≤ 3 uses up flux. In particular
the unprojected parent has no zero modes above a third of the cells.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} [NeZero L] [NeZero H]
  {θ : Twist} {ψ : State (Orb (Cell L H))}
  {α : Type} [Fintype α] {t : α → ℂ} {b : α → ℕ}

theorem last_two (h : ZeroMode θ 2 ψ) (hp : Pinned θ t b ψ)
    (ht : Distinct L H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 3) (hne : ψ ≠ 0) :
    6 + ∑ x, b x ≤ L*H := by
  obtain ⟨w,_,hw⟩ := one_exists h.low h.sector hne dense_univ
  have h' := h.remove w
  obtain ⟨v,hv,hvw⟩ := one_exists h'.low h'.sector hw (away_dense L H t w)
  let a := (w+v)/2
  let z := (v-w)/2
  have hn : opposite θ ψ a 0 0 z ≠ 0 := by
    rw [opposite,show a+z=v by unfold a z; ring,show a-z=w by unfold a z; ring]
    exact hvw
  obtain ⟨s,hs⟩ := some_component hn
  have hz : AtMarks L H (relative L H t a) (opposite θ ψ a 0 0) (observe s)
      (multiplicity b) := by
    intro x j k hk
    exact (congrArg (observe s) (encounters h hp (fun u => (hb u).2) a x j k hk)).trans
      (map_zero _)
  have hb' : ∀ x, 0 < multiplicity b x := by
    rintro ((x|x)|p)
    · exact (hb _).1
    · exact (hb _).1
    · exact Nat.zero_lt_succ _
  have hd := degree_marks (relative_distinct ht (a := a) hv) (by norm_num : (0:ℝ) ≤ 2)
    (opposite_diff θ ψ a 0 0) (c := z) (l := observe s) hs (growth_opposite θ ψ a) hb' hz
  have hn' : ∑ x, multiplicity b x ≤ 2 * (L*H) := by exact_mod_cast hd
  rw [multiplicity_sum] at hn'
  omega

theorem capacity_aux (m : ℕ) (h : ZeroMode θ (m+2) ψ) (hp : Pinned θ t b ψ)
    (ht : Distinct L H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 3) (hne : ψ ≠ 0) :
    3*(m+2) + ∑ x, b x ≤ L*H := by
  induction m generalizing ψ α with
  | zero => exact last_two h hp ht hb hne
  | succ m ih =>
    obtain ⟨z,hz,hn⟩ := one_exists h.low h.sector hne (fresh_dense L H t)
    have hb' (i : Option α) : 0 < extend b 3 i ∧ extend b 3 i ≤ 3 := by
      cases i
      · simp [extend]
      · exact hb _
    have he := ih (h.remove z) (hp.remove h z) (ht.extend hz) hb' hn
    rw [Fintype.sum_option] at he
    simp only [extend] at he
    omega

theorem capacity (h : ZeroMode θ n ψ) (hn : 2 ≤ n) (hp : Pinned θ t b ψ)
    (ht : Distinct L H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 3) (hne : ψ ≠ 0) :
    3*n + ∑ x, b x ≤ L*H := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact capacity_aux _ h hp ht hb hne

theorem max_filling (h : ZeroMode θ n ψ) (hn : 2 ≤ n) (hne : ψ ≠ 0) :
    3*n ≤ L*H := by
  let t : Empty → ℂ := Empty.elim
  let b : Empty → ℕ := Empty.elim
  simpa using capacity h hn (t := t) (b := b) (by intro x; cases x)
    (by intro x; cases x) (by intro x; cases x) hne

/-- Above one-third filling the physical, unprojected hopping plus the one
onsite interaction is strictly positive on every nonzero canonical vector. -/
theorem overfilled {N : ℕ} (hm : L*H = 3*N) (hs : 36 < L*H)
    (hn : N < n) (hψ : Sector n ψ) (hne : ψ ≠ 0) (θ : Twist) :
    0 < energy (bare (hopping L H θ)) ψ := by
  refine lt_of_le_of_ne (bare_nonneg θ ψ) fun he => ?_
  have h0 := (bare_kernel θ ψ).mpr ((energy_zero θ ψ).mp he.symm)
  obtain ⟨hq,hc⟩ := (physical_kernel (by omega) hψ.atLeast θ).mp h0
  have hz : ZeroMode θ n ψ := ⟨hψ,low_iff.mpr hq,contact_zero.mp hc⟩
  have := max_filling hz (by omega) hne
  omega

end FCI.Box
