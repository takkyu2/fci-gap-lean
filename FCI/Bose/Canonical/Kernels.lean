module

public import FCI.Bose.Canonical.Window

/-!
# Continuity of the states and kernels entering normal ordering
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open MeasureTheory Hol
variable {S : Set ℂ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {b f : ℂ → ι → ℂ} {v : Ket ι K} {D : ℂ → Ket ι K}

variable {X : Type*} [TopologicalSpace X] {j : X → ι → ℂ} {u : X → Ket ι K}

@[fun_prop] theorem continuous_mode (hj : Continuous j) (hu : Continuous u) :
    Continuous (fun x => mode K (j x) (u x)) := by
  simp only [mode_apply]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hj).smul
    ((down K i).continuous_of_finiteDimensional.comp hu)

@[fun_prop] theorem continuous_pair (hj : Continuous j) (hu : Continuous u) :
    Continuous (fun x => pair K (j x) (u x)) := by
  simp only [pair_apply]
  exact (continuous_const (y := (coeff:ℂ))).smul (continuous_mode hj (continuous_mode hj hu))

@[fun_prop] theorem continuous_rise (hj : Continuous j) (hu : Continuous u) :
    Continuous (fun x => LinearMap.adjoint (mode K (j x)) (u x)) := by
  simp only [adj_apply]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hj).star.smul
    ((up K i).continuous_of_finiteDimensional.comp hu)

@[fun_prop] theorem continuous_make (hj : Continuous j) (hu : Continuous u) :
    Continuous (fun x => LinearMap.adjoint (pair K (j x)) (u x)) := by
  simp only [pair_adj]
  exact (continuous_const (y := (coeff:ℂ))).smul (continuous_rise hj (continuous_rise hj hu))

def product (f : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (p : ℂ × ℂ) :=
  ⟪pair K (f p.2) (D p.1),pair K (f p.1) (D p.2)⟫_ℂ

def exchange (b f : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (p : ℂ × ℂ) :=
  2 * pristine b p * ⟪mode K (f p.2) (D p.1),mode K (f p.1) (D p.2)⟫_ℂ

def overlap (b : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (p : ℂ × ℂ) :=
  pristine b p ^ 2 * ⟪D p.1,D p.2⟫_ℂ

def backward (f : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (x : ℂ) :=
  LinearMap.adjoint (mode K (f x)) (D x)

def energy (S : Set ℂ) (f : ℂ → ι → ℂ) (v : Ket ι K) :=
  mean S fun x => LinearMap.adjoint (pair K (f x)) (pair K (f x) v)

theorem product_cont (hf : Continuous f) (hd : Continuous D) : Continuous (product f D) := by
  unfold product; fun_prop

theorem exchange_cont (hb : Continuous b) (hf : Continuous f) (hd : Continuous D) :
    Continuous (exchange b f D) := by
  have h := pristine_cont hb
  unfold exchange
  fun_prop

theorem overlap_cont (hb : Continuous b) (hd : Continuous D) : Continuous (overlap b D) := by
  have h := pristine_cont hb
  unfold overlap
  fun_prop

theorem back_cont (hf : Continuous f) (hd : Continuous D) : Continuous (backward f D) :=
  continuous_rise hf hd

end FCI.Bose.Canonical
