module

public import FCI.Flux

/-!
# A physical rank-three frame and its boundary matrices
-/

@[expose] public section
noncomputable section
open Module Matrix
namespace FCI.Box
open Fock Berry

abbrev Basis₃ (L H N : ℕ) := Basis (Fin 3) ℂ (images L H 0 N)

variable {L H N : ℕ} [NeZero L] [NeZero H]

def basis₃ (hm : L*H = 3*N) : Basis₃ L H N :=
  finBasisOfFinrankEq ℂ _ ((images_finrank L H 0 N).trans (ground_three hm 0))

variable (b : Basis₃ L H N)

def columns (t : Twist) : Matrix (Config L H) (Fin 3) ℂ :=
  .of fun s j => moving L H N t (b j) s

theorem columns_repr (t : Twist) (f : images L H 0 N) :
    (columns b t) *ᵥ b.equivFun f = ⇑(moving L H N t f) := by
  funext s
  have he := congrArg (fun g => observe s (moving L H N t g)) (b.sum_repr f)
  simp only [map_sum,map_smul,observe_at,smul_eq_mul] at he
  simp only [mulVec,dotProduct,columns,of_apply,Basis.equivFun_apply]
  simpa only [mul_comm] using he

theorem columns_frame : Berry.Frame (columns b) := by
  refine ⟨fun s j => smooth_observe (moving_smooth L H N (b j)) s,?_⟩
  intro t u v
  obtain ⟨f,rfl⟩ := b.equivFun.surjective u
  obtain ⟨g,rfl⟩ := b.equivFun.surjective v
  rw [columns_repr,columns_repr]
  intro he
  exact congrArg b.equivFun (moving_injective L H N t (PiLp.ext (congrFun he)))

theorem columns_range (hm : L*H = 3*N) (t : Twist) :
    Set.range (columns b t).mulVec =
    {v | WithLp.toLp 2 v ∈ ground L H t N} := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨f,rfl⟩ := b.equivFun.surjective x
    rw [columns_repr]
    exact moving_ground _ _ _ _ _
  · intro he
    change WithLp.toLp 2 v ∈ ground L H t N at he
    rw [← moving_range hm t] at he
    obtain ⟨f,hf⟩ := he
    exact ⟨b.equivFun f,by rw [columns_repr,hf]⟩

theorem columns_cycle (j : _root_.FCI.Frame.Site) (t : Twist) (s : Config L H) (i : Fin 3) :
    (columns b t * LinearMap.toMatrix b b (cycle L H 0 N j)) s i =
      moving L H N t (cycle L H 0 N j (b i)) s := by
  simp only [Matrix.mul_apply,LinearMap.toMatrix_apply]
  exact congrFun (columns_repr b t (cycle L H 0 N j (b i))) s

theorem proj_periodic (hm : L*H = 3*N) (hs : 36 < L*H) {t u : Twist}
    (hh : SameGrid L H t u) : proj (columns b) t = proj (columns b) u := by
  apply (columns_frame b).same
  rw [columns_range _ hm,columns_range _ hm,ground_eq_of_hopping hm hs hh.hopping_eq]

theorem columns_flux (hm : L*H = 3*N) (hs : 36 < L*H) :
    chern (proj (columns b)) = 1 ∧ avg (equalHall (proj (columns b))) = 1/3 := by
  apply (columns_frame b).flux
  · refine (columns_frame b).edgeX (LinearMap.toMatrix b b (cycle L H 0 N (0,-1))) ?_
      (fun t => proj_periodic b hm hs (gridX L H t))
    intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionX hm hs t (b i))
  · refine (columns_frame b).edgeY (LinearMap.toMatrix b b (cycle L H 0 N (1,0))) ?_
      (fun t => proj_periodic b hm hs (gridY L H t))
    intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionY hm hs t (b i))

end FCI.Box
