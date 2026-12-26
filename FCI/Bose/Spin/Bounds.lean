module

public import FCI.Bose.Spin.Offset
public import FCI.Seam

/-!
# A common rate for the spin dispersion and projection at the boundary
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Harmonic Matrix _root_.FCI.Frame

structure Bounds extends Short.Rate where
  D : ℝ
  budget : ∀ i j : Fin 2, Budget (20*r) D (fun t => band t.1 t.2 i j)

theorem bounds : Nonempty Bounds := by
  obtain ⟨r,hr⟩ := some_decay
  have hp (i j : Fin 2) : Local r (fun t => band t.1 t.2 i j) := by
    simp only [band,gram,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    have hg := period_budget hr.cap (le_refl ‖subsite i‖) j
    exact hr.inv.locality.mul hr.pos.le ((Local.const _ _).mul hr.pos.le hg.locality)
  choose M hm using fun i j => (hp i j).budget
  have hn (i j) := (hm i j).nn
  have h := hr.pos
  refine ⟨⟨⟨r/20,by positivity,?_⟩,∑ i, ∑ j, M i j,?_⟩⟩
  · intro i j
    simp only [show 20*(r/20) = r by ring,Short.edge_eq]
    exact (Short.kinetic_local hr i j).canonical
  · intro i j
    change Budget (20*(r/20)) _ _
    rw [show 20*(r/20) = r by ring]
    exact (hm i j).mono ((single_le_sum (fun j _ => hn i j) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, M i j)
        (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ i)))

namespace Bounds
variable (p : Bounds)

theorem nonneg : 0 ≤ p.D := (p.budget 0 0).nn

theorem plane_le (t : Twist) (i j : Orb (Cell L H)) : ‖plane L H t i j‖ ≤ p.D := by
  rw [plane,fold_entry]
  have h := p.pos
  exact (entry_decay (by positivity : 0 ≤ 20*p.r) (p.budget i.2 j.2) t i.1 j.1).trans
    (mul_le_of_le_one_left p.nonneg (decay_le (by positivity) _ _))

theorem diff_le (h : Clear i.1 m) (hm : 0 ≤ m) (t s : Twist) (j : Orb (Cell L H)) :
    ‖plane L H t i j - plane L H s i j‖ ≤ 2*p.D * exp (-p.r*m) := by
  rw [plane,plane,fold_entry,fold_entry]
  have hp := p.pos
  have hn := p.nonneg
  exact (h.entries (by positivity : 0 ≤ 20*p.r) (p.budget i.2 j.2) t s j.1).trans
    ((mul_le_of_le_one_right (by positivity) (decay_le (by positivity) _ _)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)))

theorem kin_le (t : Twist) (i j : Orb (Cell L H)) : ‖kin L H t i j‖ ≤ p.C := by
  have hp := p.pos
  exact (p.entry_bound t i.1 j.1 i.2 j.2).trans
    (mul_le_of_le_one_left p.nn (decay_le (by positivity) _ _))

theorem far (h : m ≤ sep i.1 j.1) (t : Twist) :
    ‖kin L H t i j‖ ≤ p.C * exp (-p.r*m) := by
  rw [mul_comm]
  have hp := p.pos
  refine (p.entry_bound t i.1 j.1 i.2 j.2).trans (mul_le_mul_of_nonneg_right ?_ p.nn)
  exact exp_le_exp.mpr (by nlinarith [sep_nn i.1 j.1])

end Bounds

end FCI.Bose.Spin
