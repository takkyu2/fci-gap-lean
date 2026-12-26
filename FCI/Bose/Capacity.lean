module

public import FCI.Bose.Encounters

/-!
# Half filling is maximal for the hard-core zero modes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

variable {I : Type} {t : I → ℂ} {b : I → ℕ} {a : ℂ}

variable [NeZero L] [NeZero H] [Fintype I]

theorem last_two (h : Dark θ 2 ψ) (hp : Pin θ t b ψ)
    (ht : Distinct (2*L) H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 2) (hne : ψ ≠ 0) :
    4 + ∑ x, b x ≤ L*H := by
  obtain ⟨w,_,hw⟩ := exists_probe h.low h.sector hne dense_univ
  have h' := h.remove w
  obtain ⟨v,hv,hvw⟩ := exists_probe h'.low h'.sector hw (away_dense (2*L) H t w)
  let a := (w+v)/2
  let z := (v-w)/2
  have hn : atEnds θ ψ a 0 0 z ≠ 0 := by
    rw [atEnds,show a+z=v by unfold a z; ring,show a-z=w by unfold a z; ring]
    exact hvw
  obtain ⟨s,hs⟩ := some_component hn
  have hz : AtMarks (2*L) H (relative (2*L) H t a) (atEnds θ ψ a 0 0) (observe s)
      (hits b) := by
    intro x j k hk
    exact (congrArg (observe s) (encounters h hp (fun u => (hb u).2) a x j k hk)).trans
      (map_zero _)
  have hb' : ∀ x, 0 < hits b x := by
    rintro ((x|x)|p)
    · exact (hb _).1
    · exact (hb _).1
    · exact Nat.zero_lt_succ _
  have hd := degree_marks (relative_distinct ht (a := a) hv) (by norm_num : (0:ℝ) ≤ 1)
    (ends_diff θ ψ a) (c := z) (l := observe s) hs (growth_ends θ ψ a) hb' hz
  have hn' : ∑ x, hits b x ≤ 1 * (2*L*H) := by exact_mod_cast hd
  rw [hits_sum,one_mul,mul_assoc] at hn'
  omega

theorem capacity_aux (m : ℕ) (h : Dark θ (m+2) ψ) (hp : Pin θ t b ψ)
    (ht : Distinct (2*L) H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 2) (hne : ψ ≠ 0) :
    2*(m+2) + ∑ x, b x ≤ L*H := by
  induction m generalizing ψ I with
  | zero => exact last_two h hp ht hb hne
  | succ m ih =>
    obtain ⟨z,hz,hn⟩ := exists_probe h.low h.sector hne (fresh_dense (2*L) H t)
    have hb' (i : Option I) : 0 < extend b 2 i ∧ extend b 2 i ≤ 2 := by
      cases i
      · simp [extend]
      · exact hb _
    have he := ih (h.remove z) (hp.remove h z) (ht.extend hz) hb' hn
    rw [Fintype.sum_option] at he
    simp only [extend] at he
    omega

theorem capacity (h : Dark θ n ψ) (hn : 2 ≤ n) (hp : Pin θ t b ψ)
    (ht : Distinct (2*L) H t) (hb : ∀ x, 0 < b x ∧ b x ≤ 2) (hne : ψ ≠ 0) :
    2*n + ∑ x, b x ≤ L*H := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact capacity_aux _ h hp ht hb hne

theorem max_filling (h : Dark θ n ψ) (hn : 2 ≤ n) (hne : ψ ≠ 0) :
    2*n ≤ L*H := by
  let t : Empty → ℂ := Empty.elim
  let b : Empty → ℕ := Empty.elim
  simpa using capacity h hn (t := t) (b := b) (by intro x; cases x)
    (by intro x; cases x) (by intro x; cases x) hne

theorem overfilled (hm : L*H = 2*N) (hs : 2 ≤ N)
    (hn : N < n) (hψ : Sector n ψ) (hne : ψ ≠ 0) (θ : Twist) :
    0 < energy (hop (kin L H θ)) ψ := by
  by_contra! h
  have hu := upper_cost θ ψ
  have hp : 0 ≤ energy (hop (1-plane L H θ)) ψ := by
    rw [projector_count (plane_proj θ).compl]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := (empty_upper (plane_proj θ)).mp
    (show energy (hop (1-plane L H θ)) ψ = 0 by linarith)
  have hd := (hard_iff hψ (by omega) 0).mp ((kernel_fixed hψ _).mpr hl)
  have := max_filling hd (by omega) hne
  omega

end FCI.Bose
