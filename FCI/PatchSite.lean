module

public import FCI.PatchLink

/-!
# No boundary cost for the chemical potential or the on-cell repulsion
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


namespace Change


variable {L H D : ℕ} {f : Cell L H ↪ Cell D D}
    (q : Change (orb f)) (a : Fibres (orb f))

theorem number :
    q.φ (boundedOp (charge (Orb (Cell D D)))) =
      q.φ (a.includeOp (boundedOp (charge (Orb (Cell L H))))) := by
  rw [charge,charge,q.outer Matrix.isHermitian_one,q.inner a]
  simp only [Matrix.one_apply,apply_ite,map_zero,
    sum_ite_eq,mem_univ,ite_true,q.both_in]

def onsite {X : Type} [Fintype X] [DecidableEq X] (x : X) : BOp (Orb X) :=
  link (x,0) (x,0) * link (x,1) (x,1)

theorem onsite_sum (X : Type) [Fintype X] [DecidableEq X] :
    boundedOp (repulsion X) = ∑ x, onsite x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [boundedOp,LinearMap.coe_toContinuousLinearMap',repulsion,LinearMap.sum_apply,
    onsite,link,Motion.bAdj,ann_adj,sum_apply,mul_apply_eq_comp,occ,LinearMap.comp_apply]

theorem onsite_in (x : Cell L H) : a.includeOp (onsite x) = onsite (f x) := by
  rw [onsite,map_mul,link_include,link_include]; rfl

theorem onsite_out (x : Cell D D) (hx : x ∉ univ.map f) : q.φ (onsite x) = 0 := by
  have he (i : Fin 2) : (x,i) ∈ (univ.map (orb f))ᶜ := by
    rw [mem_compl]
    intro h
    obtain ⟨⟨y,j⟩,_,hy⟩ := mem_map.mp h
    exact hx (mem_map.mpr ⟨y,mem_univ _,congrArg Prod.fst hy⟩)
  exact q.away ((link_support (he 0) (he 0)).mul (link_support (he 1) (he 1))) disjoint_compl_left

theorem density :
    q.φ (boundedOp (repulsion (Cell D D))) =
      q.φ (a.includeOp (boundedOp (repulsion (Cell L H)))) := by
  simp only [onsite_sum,map_sum,onsite_in]
  exact sum_embed f (fun x => q.φ (onsite x)) q.onsite_out

theorem expansion (L H : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    boundedOp (parent L H t μ N) =
      boundedOp (dΓ (hopping L H t)) + boundedOp (repulsion (Cell L H)) -
        (μ:ℂ) • (boundedOp (charge (Orb (Cell L H))) - (N:ℂ) • (1 : EndC L H)) := by
  rfl

end Change

end FCI.Box.Patch
