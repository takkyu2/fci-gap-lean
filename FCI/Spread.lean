module

public import FCI.TwiceOffset

/-!
# Weighted packing at a prescribed root distance
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

theorem Spaced.mono {t : Finset (Cell L H)} (hs : Spaced s R) (ht : t ⊆ s) : Spaced t R :=
  fun x hx y hy hne => hs x (ht hx) y (ht hy) hne

theorem Spaced.extend (hs : Spaced s R) {x : Cell L H} (hx : ∀ y ∈ s, R < rootDist x y) :
    Spaced (insert x s) R := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with ha'|ha' <;> rcases mem_insert.mp hb with hb'|hb'
  · exact (hne (ha'.trans hb'.symm)).elim
  · rw [ha']; exact hx b hb'
  · rw [hb',rootDist_symm]; exact hx a ha'
  · exact hs _ ha' _ hb' hne

theorem packing (s : Finset (Cell L H)) (f : Cell L H → ℝ) (hR : 1 ≤ R) :
    ∃ t ⊆ s, Spaced t R ∧ (∑ x ∈ s, f x) ≤ 49*R^4*∑ x ∈ t, f x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases hp : ∃ x ∈ s, 0 < f x
  · obtain ⟨z,hz,hp⟩ := hp
    obtain ⟨x,hx,hm⟩ := exists_max_image s f ⟨z,hz⟩
    have hfx := hp.trans_le (hm _ hz)
    let u := s.filter fun y => rootDist x y ≤ R
    have hu := filter_subset (fun y => rootDist x y ≤ R) s
    have hxu : x ∈ u := mem_filter.mpr ⟨hx,by simp only [rootDist,sep_self,Real.sqrt_zero]; linarith⟩
    have hs : s \ u ⊂ s := ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hx)).2 hxu⟩
    obtain ⟨t,ht,hsp,he⟩ := ih _ hs
    have hxt : x ∉ t := fun h => (mem_sdiff.mp (ht h)).2 hxu
    have ht' : t ⊆ s := ht.trans sdiff_subset
    refine ⟨insert x t,insert_subset hx ht',hsp.extend fun y hy => ?_,?_⟩
    · by_contra! h
      exact (mem_sdiff.mp (ht hy)).2 (mem_filter.mpr ⟨ht' hy,h⟩)
    have hcard : (u.card:ℝ) ≤ 49*R^4 := by
      have hsub : u ⊆ Screen.inside x (R^2) := by
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← rootDist_sq]
        exact pow_le_pow_left₀ (rootDist_nn ..) (mem_filter.mp hy).2 _
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        ((Screen.inside_card x (one_le_pow₀ hR)).trans_eq (by rw [← pow_mul]))
    have hk : ∑ y ∈ u, f y ≤ 49*R^4*f x := by
      refine (sum_le_sum fun y hy => hm y (hu hy)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hfx.le
    rw [← sum_sdiff hu,sum_insert hxt,mul_add]
    linarith only [he,hk]
  · push Not at hp
    exact ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,
      by simpa using sum_nonpos hp⟩

end FCI.Box
