module

public import FCI.MotionContact
public import FCI.MotionStrand

/-!
# A common decomposition for the Hamiltonian and every seam increment
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open MetricPath
open Radius (Series Distributed)

omit [NeZero L] [NeZero H] in
theorem clear_zero (x : Cell L H) : Mesh.Clear x 0 := by
  intro a h k
  have e : a = 0 := by
    apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
      norm_cast at h k <;> omega
  rw [e,add_zero]
  simp [Mesh.Fits,loc]

def cellEnergy (θ : Twist) (x : Cell L H) :=
  Kit.piece θ x + strand (1-lower L H θ) x

theorem total_energy : ∑ x : Cell L H, cellEnergy θ x = iso L H θ := by
  rw [iso,cells]
  simp only [cellEnergy,Kit.piece,sum_add_distrib,strands]
  rfl

namespace Kit
variable (p : Kit) {x : Cell L H} {C m : ℝ} (s : ℝ)

theorem changed_high (h : ∀ i j, Budget p.r C (fun k => P k.1 k.2 i j))
    (hx : Mesh.Clear x m) :
    Series (fast L H p.positive) x (toll L H s p.r m * (strain v p.r * p.rowFee C))
      (strand (1-lower L H (angle L H θ (s*v))) x - strand (1-lower L H θ) x) := by
  rw [strand_sub,show toll L H s p.r m * (strain v p.r * p.rowFee C) =
    p.rowFee (toll L H s p.r m * (strain v p.r * C)) by unfold rowFee; ring]
  refine p.quadratic (mul_nonneg (toll_nn s) (mul_nonneg (strain_nn v p.pos.le)
    (h 0 0).nn)) fun y i j => ?_
  rw [sub_sub_sub_cancel_left,Matrix.sub_apply,norm_sub_rev,Box.lower,Box.lower,fold_entry,fold_entry]
  exact entry_rate θ v s hx p.pos (h i j) y

theorem bulk : ∃ M ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] θ,
    Distributed (fast L H p.positive) M (iso L H θ) := by
  obtain ⟨C,hc,h⟩ := p.valid.projections
  refine ⟨π*p.siteSize + p.rowFee C,add_nonneg (mul_nonneg pi_pos.le p.site_nn)
    (p.fee_nn hc),fun {L H} _ _ θ => ⟨cellEnergy θ,fun x => ?_,total_energy θ⟩⟩
  refine (p.contact_piece θ 0 0 (clear_zero x)).1.plus
    (p.quadratic hc fun y i j => ?_)
  exact ((h θ x i).2 (y,j)).trans (mul_le_mul_of_nonneg_left
    (decay_mono (by linarith [p.pos]) _ _) hc)

theorem boundary : ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist) (s : ℝ)
    {x : Cell L H} {m : ℝ}, Mesh.Clear x m →
    Series (fast L H p.positive) x (toll L H s p.r m * C)
      (cellEnergy (angle L H θ (s*v)) x - cellEnergy θ x) := by
  obtain ⟨C,hc,h⟩ := p.projections
  have ht := strain_nn v p.pos.le
  refine ⟨4*π*strain v p.r*p.siteSize + strain v p.r*p.rowFee C,
    add_nonneg (mul_nonneg (by positivity) p.site_nn) (mul_nonneg ht (p.fee_nn hc)),?_⟩
  intro L H _ _ θ s x m hx
  rw [cellEnergy,cellEnergy,add_sub_add_comm,mul_add]
  exact (p.contact_piece θ v s hx).2.plus (p.changed_high θ v s h hx)

end Kit

end Motion
end FCI.Box
