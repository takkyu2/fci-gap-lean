module

public import FCI.SeamFlat

/-!
# Charge-neutral disks and the generated local CAR algebra
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


def algebraAt (x : Cell L H) (r : ℝ) : Subalgebra ℂ (EndC L H) :=
  Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
    ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
    (B = boundedOp (ann i) ∨ B = boundedOp (create i))}

theorem algebra_car (h : A ∈ algebraAt x r) : A ∈ carSpace (sites (inside x r)) := by
  refine adjoin_local ?_ h
  rintro B ⟨i,z,hz,hx,hb⟩
  have he : cellOf L H z = i.1-x := by rw [hx,add_sub_cancel_left]; rfl
  have hs : i ∈ sites (inside x r) :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sep_le he).trans hz⟩,mem_univ _⟩
  rcases hb with rfl|rfl
  · exact car_ann hs
  · exact car_create hs

theorem inside_lift {i : Orb (Cell L H)} (hi : i ∈ sites (inside x r)) :
    ∃ z : Site, ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) := by
  refine ⟨short (i.1-x),(mem_filter.mp (mem_product.mp hi).1).2,?_⟩
  change i.1 = x + cellOf L H (short (i.1-x))
  rw [short_projects,add_sub_cancel]

theorem body_mem {q : ℤ} {T : Op (Orb (Cell L H))} (h : Body (sites (inside x r)) q T) :
    boundedOp T ∈ algebraAt x r := by
  induction h with
  | zero => exact (algebraAt x r).zero_mem
  | one => exact (algebraAt x r).one_mem
  | @lower i hi =>
    obtain ⟨u,hu,he⟩ := inside_lift hi
    exact Algebra.subset_adjoin ⟨i,u,hu,he,Or.inl rfl⟩
  | @raise i hi =>
    obtain ⟨u,hu,he⟩ := inside_lift hi
    exact Algebra.subset_adjoin ⟨i,u,hu,he,Or.inr rfl⟩
  | smul c _ ih => exact (algebraAt x r).smul_mem ih c
  | add _ _ ih ik => exact (algebraAt x r).add_mem ih ik
  | comp _ _ ih ik => exact (algebraAt x r).mul_mem ih ik

theorem disk_iff : Disk x r A ↔ Conserves A.toLinearMap ∧ A ∈ algebraAt x r := by
  constructor
  · exact fun h => ⟨Supported.conserves h,body_mem (show Body (sites (inside x r))
      0 A.toLinearMap from h)⟩
  rintro ⟨hc,ha⟩
  obtain ⟨B,hb,he⟩ := neutral_part (algebra_car ha)
  rwa [← recover_neutral hc (hb.mono (subset_univ _)) he]

end Flux
end FCI.Box
