module

public import FCI.Bose.Canonical.Bump
public import FCI.CellIntegral

/-!
# Shifted cell decompositions of the doubled torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}

def indexCell (p : SiteId L H) : Cell (2*L) H :=
  (⟨2*p.1.1.val+p.2.val,by omega⟩,p.1.2)

theorem index_eq (p : SiteId L H) : Z (loc (indexCell p)) = Bose.tile p := by
  rw [Bose.tile,subsite,pos,← Z_add]
  congr 1
  simp [loc,indexCell,point,wide]
  ring

theorem index_bij (L H : ℕ) : Function.Bijective (indexCell (L:=L) (H:=H)) := by
  constructor
  · rintro ⟨⟨a,b⟩,α⟩ ⟨⟨c,d⟩,β⟩ h
    simp only [indexCell,Prod.mk.injEq,Fin.mk.injEq] at h
    change 2*a.val+α.val = 2*c.val+β.val ∧ b=d at h
    have h1 : a = c := Fin.ext (by omega)
    have h2 : α = β := Fin.ext (by omega)
    exact Prod.ext (Prod.ext h1 h.2) h2
  · rintro ⟨a,b⟩
    refine ⟨((⟨a.val/2,by omega⟩,b),⟨a.val%2,by omega⟩),?_⟩
    refine Prod.ext (Fin.ext ?_) rfl
    change 2*(a.val/2)+a.val%2 = a.val
    omega

theorem shift_patch (F : ℂ → ℝ) :
    (∫ z in patch, F z) = ∫ z in Frame.tile 1 1 0, F (z+corner) := by
  rw [← (measurePreserving_add_right volume corner).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding]
  have he : (fun z => z+corner) ⁻¹' patch = Frame.tile 1 1 0 := by
    ext z
    simp only [Set.mem_preimage,patch,mem_tile,Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im,
      zero_add]
    constructor <;> intro h <;> rcases h with ⟨⟨_,_⟩,⟨_,_⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [he]

variable [NeZero L] [NeZero H]

theorem mosaic_shift (F : ℂ → ℝ) (hc : Continuous F)
    (he : ∀ y j, F (y+periods (2*L) H j) = F y) (z : ℂ) :
    (∫ y in dom L H, F y) = ∑ i : SiteId L H, ∫ u in patch, F (Bose.tile i+z+u) := by
  let G := fun y => F (y+(z+corner))
  have hp (y j) : G (y+periods (2*L) H j) = G y := by
    unfold G; rw [add_right_comm,he]
  rw [dom,← tile_shift (2*L) H he (z+corner),cell_integral
    (show Continuous G from hc.comp (continuous_id.add continuous_const)) hp]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective indexCell (index_bij L H)) _ _ fun i => ?_
  rw [shift_patch]
  apply setIntegral_congr_fun (compact_tile ..).measurableSet
  intro u _
  simp only [G,Equiv.ofBijective_apply,index_eq]
  congr 1
  abel

end FCI.Bose.Canonical
