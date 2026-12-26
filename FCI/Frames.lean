module

public import FCI.CompactForm

/-!
# A common gap for compact parameter sets and a constant nullity

Test with all orthonormal frames of length one greater than the nullity.
No continuous choice of basis of the kernel is needed.
-/

@[expose] public section
noncomputable section
open Finset Module Metric
open scoped InnerProductSpace
namespace FCI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {k : ℕ}

theorem compact_frames (I : Type*) :
    IsCompact {b : I → E | Orthonormal ℂ b} := by
  classical
  have hc : IsCompact {b : I → E | ∀ i, b i ∈ sphere (0:E) 1} :=
    isCompact_pi_infinite (s := fun _ : I => sphere (0:E) 1) fun _ => isCompact_sphere _ _
  refine hc.of_isClosed_subset ?_ ?_
  · simp only [orthonormal_iff_ite, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  · intro b hb i
    rw [mem_sphere,dist_zero_right]
    exact hb.1 i

omit [FiniteDimensional ℂ E] in
theorem attach_unit {W : Submodule ℂ E} {v : E} (hv : v ∈ Wᗮ) (hn : ‖v‖ = 1)
    (b : OrthonormalBasis (Fin k) ℂ W) :
    Orthonormal ℂ (fun i : Option (Fin k) => i.elim v (fun j => (b j).val)) := by
  rw [orthonormal_iff_ite]
  have ho (j) : ⟪(b j).val,v⟫_ℂ = 0 := (W.mem_orthogonal _).mp hv _ (b j).property
  intro i j
  cases i <;> cases j
  · simp [inner_self_eq_norm_sq_to_K,hn]
  · rename_i j
    simp [inner_eq_zero_symm.mpr (ho j)]
  · simp [ho]
  · simp only [Option.elim_some,Option.some.injEq]
    exact (orthonormal_iff_ite.mp b.orthonormal) _ _

variable {T : Type*} [TopologicalSpace T] {K : Set T}
  {q : T → E → ℝ} {W : T → Submodule ℂ E}

theorem frame_gap (hk : IsCompact K) (hc : Continuous (Function.uncurry q))
    (hq : ∀ t, 0 ≤ q t) (hz : ∀ t v, q t v = 0 → v ∈ W t)
    (hr : ∀ t, finrank ℂ (W t) ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ b : Option (Fin k) → E, Orthonormal ℂ b →
      δ ≤ ∑ i, q t (b i) := by
  let S := K ×ˢ {b : Option (Fin k) → E | Orthonormal ℂ b}
  have hs : IsCompact S := hk.prod (compact_frames _)
  let f := fun p : T × (Option (Fin k) → E) => ∑ i, q p.1 (p.2 i)
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hc.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hp (p) (h : p ∈ S) : 0 < f p := by
    apply lt_of_le_of_ne (sum_nonneg fun i _ => hq p.1 (p.2 i))
    intro he
    have hh (i) : p.2 i ∈ W p.1 :=
      hz _ _ ((sum_eq_zero_iff_of_nonneg (fun i _ => hq p.1 (p.2 i))).mp he.symm i (mem_univ _))
    let B := fun i => (⟨p.2 i,hh i⟩ : W p.1)
    have hb : Orthonormal ℂ B := by
      rw [orthonormal_iff_ite]
      intro i j
      exact orthonormal_iff_ite.mp (show Orthonormal ℂ p.2 from h.2) i j
    have hdim := hb.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_option,Fintype.card_fin] at hdim
    exact (Nat.not_succ_le_self k) (hdim.trans (hr _))
  by_cases he : S.Nonempty
  · obtain ⟨p,hp',hm⟩ := hs.exists_isMinOn he hf.continuousOn
    exact ⟨_,hp p hp',fun t ht b hb => hm (show (t,b) ∈ S from ⟨ht,hb⟩)⟩
  · exact ⟨1,one_pos,fun t ht b hb => False.elim (he ⟨(t,b),ht,hb⟩)⟩

theorem common_gap (hk : IsCompact K) (hc : Continuous (Function.uncurry q))
    (hq : ∀ t, 0 ≤ q t) (hz : ∀ t v, q t v = 0 ↔ v ∈ W t)
    (hr : ∀ t, finrank ℂ (W t) = k)
    (hs : ∀ t (a : ℂ) v, q t (a • v) = ‖a‖^2*q t v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ v ∈ (W t)ᗮ, δ * ‖v‖^2 ≤ q t v := by
  obtain ⟨δ,hδ,h⟩ := frame_gap hk hc hq (W := W) (fun t v => (hz t v).mp)
    (fun t => (hr t).le)
  refine ⟨δ,hδ,fun t ht v hv => ?_⟩
  by_cases hv0 : v = 0
  · simpa [hv0] using hq t (0:E)
  let b := (stdOrthonormalBasis ℂ (W t)).reindex (finCongr (hr t))
  let a := (‖v‖:ℂ)⁻¹
  have ha : 0 < ‖a‖^2 := by
    have : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
    positivity
  have hn : ‖a • v‖ = 1 := norm_smul_inv_norm hv0
  have he := h t ht _ (attach_unit ((W t)ᗮ.smul_mem a hv) hn b)
  have hb (j) : q t (b j).val = 0 := (hz t _).mpr (b j).property
  rw [Fintype.sum_option] at he
  simp only [Option.elim_none,Option.elim_some,hb,sum_const_zero,add_zero] at he
  have he' : δ * ‖a • v‖^2 ≤ q t (a • v) := by simpa [hn]
  rw [hs,norm_smul,mul_pow,mul_left_comm] at he'
  exact le_of_mul_le_mul_left he' ha

end FCI
