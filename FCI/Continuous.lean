module

public import FCI.Param
public import FCI.Slice

/-!
# Joint continuity in the physical Hilbert space
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {T : Type*} [TopologicalSpace T] {L H : ℕ} {t : T → Twist} {w : T → ℂ}
  {u : T → State (Orb (Cell L H))}

theorem freq_cont {x : T → ℝ} (hx : Continuous x) (i : Fin L) :
    Continuous (fun s => freq (x s) i) := by unfold freq; fun_prop

theorem chi_cont (ht : Continuous t) (k : Cell L H) (z : Site) :
    Continuous (fun s => chi (t s) k z) := by
  unfold chi cis freq
  fun_prop

theorem fold_cont (ht : Continuous t) {A : ℝ → ℝ → Two}
    (ha : ∀ k : Cell L H, ∀ i j, Continuous (fun s => fibre (t s) A k i j))
    (p q : Orb (Cell L H)) : Continuous (fun s => fold L H (t s) A p q) := by
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  simp only [fold_entry]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (chi_cont ht k _).mul (ha k i j))

theorem hopping_cont (ht : Continuous t) (p q : Orb (Cell L H)) :
    Continuous (fun s => hopping L H (t s) p q) :=
  fold_cont ht (A := h) (fun k i j => h_cont (freq_cont ht.fst k.1) (freq_cont ht.snd k.2) i j) p q

theorem lower_cont (ht : Continuous t) (p q : Orb (Cell L H)) :
    Continuous (fun s => lower L H (t s) p q) :=
  fold_cont ht (A := P) (fun k i j => P_cont (freq_cont ht.fst k.1) (freq_cont ht.snd k.2) i j) p q

theorem bare_cont (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun s => energy (bare (hopping L H (t s))) (u s)) := by
  simp only [bare_energy]
  apply Continuous.add _ ((energy_cont _).comp hu)
  unfold energy
  simp only [dΓ_expect]
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (hopping_cont ht i j).mul (((ann i).continuous_of_finiteDimensional.comp hu).inner
    ((ann j).continuous_of_finiteDimensional.comp hu))

theorem penalty_cont (L H N : ℕ) : Continuous (Function.uncurry (penalty L H N)) :=
  (bare_cont continuous_fst continuous_snd).add ((deficit_cont _).comp continuous_snd)

theorem row_cont (ht : Continuous t) (hw : Continuous w) (p : Orb (Cell L H)) :
    Continuous (fun s => row (t s) p (w s)) := by
  unfold row unscaled
  apply Continuous.const_mul
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro k _
  have hx := freq_cont ht.fst k.1
  have hy := freq_cont ht.snd k.2
  exact (((chi_cont ht k _).mul (F_inv_cont hx hy)).mul continuous_const).mul (theta_cont hx hy hw _)

theorem row_derivative (θ : Twist) (p : Orb (Cell L H)) (z : ℂ) :
    deriv (row θ p) z = (√frameFloor : ℂ) * ((scale L H:ℂ)^2 * ∑ k : Cell L H,
      chi θ k (-0+loc p.1) * (F (freq θ.1 k.1) (freq θ.2 k.2) : ℂ)⁻¹ *
      (c p.2 : ℂ) * ∑' r, gradient p.2 (freq θ.1 k.1) (freq θ.2 k.2) r z) := by
  apply HasDerivAt.deriv
  unfold row unscaled
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact (theta_deriv _ _ _ _).const_mul _

theorem row_deriv_cont (ht : Continuous t) (hw : Continuous w) (p : Orb (Cell L H)) :
    Continuous (fun s => deriv (row (t s) p) (w s)) := by
  simp only [row_derivative]
  apply Continuous.const_mul
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro k _
  have hx := freq_cont ht.fst k.1
  have hy := freq_cont ht.snd k.2
  exact (((chi_cont ht k _).mul (F_inv_cont hx hy)).mul continuous_const).mul
    (gradient_cont hx hy hw _)

theorem mode_cont {ι : Type*} [Fintype ι] [DecidableEq ι] {v : T → ι → ℂ}
    {φ : T → State ι} (hv : ∀ i, Continuous (fun s => v s i)) (hφ : Continuous φ) :
    Continuous (fun s => mode (v s) (φ s)) := by
  simp only [mode_apply]
  exact continuous_finsetSum _ fun i _ =>
    (hv i).smul ((ann i).continuous_of_finiteDimensional.comp hφ)

theorem pair_cont (ht : Continuous t) (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun s => Jets.pair (row (t s)) (u s) (w s)) := by
  simp only [Jets.pair,w₂,jets,iteratedDeriv_zero,iteratedDeriv_one]
  exact mode_cont (row_cont ht hw) (mode_cont (row_deriv_cont ht hw) hu)

theorem density_cont (ht : Continuous t) (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun s => density (t s) (u s) (w s)) :=
  ((continuous_const.mul (hw.norm.pow 2)).rexp).mul ((pair_cont ht hu hw).norm.pow 2)

end FCI.Box
