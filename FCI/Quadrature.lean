module

public import FCI.Enveloped
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-point integrals of normalized contractions
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame

abbrev area (L H : ℕ) := (volume : Measure ℂ).restrict (tile L H 0)
abbrev pairWeight : ℝ := 2/π

def quadrature (L H : ℕ) (f : ℂ × ℂ → ℂ) :=
  (pairWeight:ℂ)^2 * ∫ p, f p ∂(area L H).prod (area L H)

variable {L H : ℕ}

theorem quad_int (L H : ℕ) {f : ℂ × ℂ → ℂ} (hf : Continuous f) :
    Integrable f ((area L H).prod (area L H)) := by
  unfold area
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact ((compact_tile ..).prod (compact_tile ..))

theorem quad_iter (L H : ℕ) {f : ℂ × ℂ → ℂ} (hf : Continuous f) :
    quadrature L H f =
      (pairWeight:ℂ)^2 * ∫ x in tile L H 0, ∫ y in tile L H 0, f (x,y) := by
  rw [quadrature,integral_prod _ (quad_int L H hf)]

theorem quad_sum {ι : Type*} [Fintype ι] (L H : ℕ) {f : ι → ℂ × ℂ → ℂ}
    (hf : ∀ i, Continuous (f i)) :
    ∑ i, quadrature L H (f i) = quadrature L H (fun p => ∑ i, f i p) := by
  simp only [quadrature,← mul_sum,integral_finsetSum _ (f := f)
    (fun i _ => quad_int L H (hf i))]

theorem quad_mul (L H : ℕ) (a : ℂ) (f : ℂ × ℂ → ℂ) :
    a * quadrature L H f = quadrature L H (fun p => a * f p) := by
  rw [quadrature,quadrature,integral_const_mul,mul_left_comm]

def wn (t : Deformation) (i j : Index L H) (x : ℂ) :=
  (envelopeAt x:ℂ)^2 * wr t i j x

theorem wn_cont (t : Deformation) (i j : Index L H) : Continuous (wn t i j) :=
  ((Complex.continuous_ofReal.comp env_cont).pow 2).mul (wr_cont t i j)

theorem wn_eq (t : Deformation) (i j : Index L H) (x : ℂ) :
    wn t i j x = basisJet t x 0 i * basisJet t x 1 j -
      basisJet t x 1 i * basisJet t x 0 j := by
  simp only [wn,wr,basisJet_zero,basisJet_one]
  ring

def atom (t : Deformation) (v w : Space L H) (i j a b : Index L H) (p : ℂ × ℂ) :=
  wn t i j p.1 * conj (wn t a b p.2) * ⟪bn t v p.1,bn t w p.2⟫_ℂ

theorem atom_cont (t : Deformation) (v w : Space L H) (i j a b : Index L H) :
    Continuous (atom t v w i j a b) :=
  (((wn_cont t i j).comp continuous_fst).mul
    (continuous_star.comp ((wn_cont t a b).comp continuous_snd))).mul
      (((bn_cont t v).comp continuous_fst).inner ((bn_cont t w).comp continuous_snd))

theorem atom_eq (t : Deformation) (v w : Space L H) (i j a b : Index L H) :
    ⟪contracted t i j v,contracted t a b w⟫_ℂ =
      quadrature L H (atom t v w i j a b) := by
  rw [quad_iter L H (atom_cont ..),contracted_left,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [contracted_right,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [atom,wn,bn,inner_smul_left,inner_smul_right,map_mul,map_pow,
    Complex.conj_ofReal,intensity_four,pairWeight]
  ring

end FCI.Box
