module

public import FCI.CutBudget
public import FCI.Bose.RowBudget
public import FCI.Bose.Bloch

/-!
# Hopping range on the physical hard-core lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short

open Fock Box Harmonic Matrix _root_.FCI.Frame Berry
variable {L H R N : ℕ} {θ : Twist} {r μ ε δ : ℝ}

def edge (z : Site) : Two := .of fun i j =>
  avg (fun t => cis (z.1*t.1+z.2*t.2) * kinetic t.1 t.2 i j)

def symbol (R : ℕ) (x y : ℝ) : Two := .of fun i j =>
  ∑ z ∈ ball R, cis (-(z.1*x+z.2*y)) * edge z i j

def truncated (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :=
  spinHamiltonian (fold L H t (symbol R)) μ N

def path (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ)
    (B : Module.End ℂ (Space L H)) (s : ℝ) :=
  hard L H t μ N + (s:ℂ) • (truncated L H R t μ N - hard L H t μ N + B)

theorem kinetic_local (hr : DecayRate r) (i j : Fin 2) :
    Local r (fun t => kinetic t.1 t.2 i j) := by
  have hd : Local r (fun t => (spread t.1 t.2:ℂ)) := by
    have he (t : Twist) : (spread t.1 t.2:ℂ) = (dispersion t.1 t.2:ℂ) - (3:ℂ) := by
      simp only [spread,dispersion,Complex.ofReal_sub,Complex.ofReal_ofNat]
      ring
    rw [funext he]
    exact (Local.dispersion hr.pos.le).sub (Local.const _ _)
  have hp : Local r (fun t => band t.1 t.2 i j) := by
    simp only [band,gram,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    have hg := period_budget hr.cap (le_refl ‖subsite i‖) j
    exact hr.inv.locality.mul hr.pos.le ((Local.const _ _).mul hr.pos.le hg.locality)
  simp only [kinetic,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  exact hd.mul hr.pos.le ((Local.const _ _).sub hp)

theorem edge_eq (z : Site) (i j : Fin 2) :
    edge z i j = Harmonic.fourier (fun t => kinetic t.1 t.2 i j) z := by
  simp [edge,Harmonic.fourier,char_cis,add_comm]

theorem symbol_entry (R : ℕ) (i j : Fin 2) (t : Twist) :
    symbol R t.1 t.2 i j = ∑ z ∈ ball R, character z t * edge z i j := by
  simp only [symbol,of_apply,char_cis]


theorem series :
    ∃ r : ℝ, 0 < r ∧ ∀ i j,
      Expands r (fun t => kinetic t.1 t.2 i j) (fun z => edge z i j) := by
  obtain ⟨r,hr⟩ := some_decay
  refine ⟨r,hr.pos,fun i j => ?_⟩
  simp only [edge_eq]
  exact (kinetic_local hr i j).canonical

theorem edge_symm (z : Site) : (edge (-z))ᴴ = edge z := by
  ext i j : 1
  rw [conjTranspose_apply,← starRingEnd_apply,edge_eq,edge_eq,Harmonic.fourier,Harmonic.fourier,
    avg,avg,map_div₀,map_pow,map_mul,Complex.conj_ofReal,Complex.conj_natCast,← integral_conj]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he : conj (kinetic t.1 t.2 j i) = kinetic t.1 t.2 i j := congrFun (congrFun (kinetic_self t.1 t.2) i) j
  simp only [map_mul,neg_neg,character_conj,he]

theorem symbol_symm (R : ℕ) (t : Twist) : (symbol R t.1 t.2)ᴴ = symbol R t.1 t.2 := by
  ext i j : 1
  rw [conjTranspose_apply,← starRingEnd_apply,symbol_entry,symbol_entry,map_sum]
  apply sum_equiv (Equiv.neg Site) (fun z => (ball_neg z R).symm)
  intro z _
  have he : conj (edge z j i) = edge (-z) i j := by
    have hh := edge_symm (-z)
    rw [neg_neg] at hh
    exact congrFun (congrFun hh i) j
  rw [map_mul,character_conj,he]
  rfl

theorem symbol_smooth (R : ℕ) : Smooth (fun t => symbol R t.1 t.2) := by
  intro i j
  simp only [symbol_entry]
  exact ContDiff.sum fun z _ => (character_smooth z).mul contDiff_const


end FCI.Bose.Short
