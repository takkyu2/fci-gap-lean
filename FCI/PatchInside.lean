module

public import FCI.PatchRead

/-!
# Preservation of the local test and its contrast in the two implanted ensembles
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v u : Space L H} {w : Space D D}
    {V W : Submodule ℂ (Space L H)} {x : Cell L H}
    {r l δ z R : ℝ} {X : EndC L H}

theorem inside_sep (h : Mesh.Clear x R) (hL : L ≤ D) (hH : H ≤ D)
    {y : Cell L H} (hy : sep x y ≤ R) :
    sep (embed hL hH x) (embed hL hH y) ≤ sep x y := by
  let a := short (y-x)
  have he := h.loc_add a ((component_bound _).1.trans hy) ((component_bound _).2.trans hy)
  rw [show cellOf L H a = y-x from short_projects _,add_sub_cancel] at he
  exact sep_le (u := a) (eq_sub_iff_add_eq.mpr (by
    rw [embed_add hL hH he,add_comm]))

theorem embedded_test (a : Fibres (orb (embed hL hH))) (h : LocalTest x z X)
    (hx : Mesh.Clear x R) (hz : z^2 ≤ R) :
    LocalTest (embed hL hH x) z (a.includeOp X) := by
  refine ⟨(a.support h.supp).mono ?_,(a.contract X).trans h.norm,
    by rw [← a.include_star,h.symm]⟩
  intro i hi
  obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_map.mp hi
  have hb : sep x y ≤ z^2 := (mem_filter.mp (mem_product.mp hy).1).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (inside_sep hx hL hH (hb.trans hz)).trans hb⟩,mem_univ _⟩

theorem contrast (a : Fibres (orb (embed hL hH))) (h : Detector V W x r l 1 X)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hg : u ∈ V) (hw : ‖w‖ = 1)
    (hit : δ/4 ≤ ‖X v‖^2) (hz : l ≤ z) (he : 3*attenuation r (z-l) ≤ δ/16)
    (hx : Mesh.Clear x R) (hr : z^2 ≤ R) :
    ∃ Y : EndC D D, LocalTest (embed hL hH x) z Y ∧
      δ/4 ≤ averageValue (a.replace v w) Y - averageValue (a.replace u w) Y := by
  obtain ⟨Y,hY,hc⟩ := test_diff h hv hu hg hit hz he
  refine ⟨_,embedded_test a hY hx hr,?_⟩
  rwa [averageValue,averageValue,a.inside_value _ v hw,a.inside_value _ u hw]

end FCI.Box.Patch
