module

public import FCI.Minimum
public import FCI.RealPairing
public import FCI.PulseMinimum

/-!
# A minimum rule for the exact first variation of a real quadratic form
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Hol
variable {f g : State ι → ℝ} {u v : State ι}

def slope (f : State ι → ℝ) (v u : State ι) := (f (v+u) - f (v-u))/4

def Form (f : State ι → ℝ) := Regular f ∧ ∀ v u,
  HasDerivAt (fun r : ℝ => f (v+r • u)) (2*slope f v u) 0

theorem slope_add (f g : State ι → ℝ) (v u : State ι) :
    slope (f+g) v u = slope f v u + slope g v u := by
  simp only [slope,Pi.add_apply]; ring

theorem slope_sub (f g : State ι → ℝ) (v u : State ι) :
    slope (f-g) v u = slope f v u - slope g v u := by
  simp only [slope,Pi.sub_apply]; ring

theorem slope_smul (a : ℝ) (f : State ι → ℝ) (v u : State ι) :
    slope (a • f) v u = a * slope f v u := by
  simp only [slope,Pi.smul_apply,smul_eq_mul]; ring

theorem Form.add (hf : Form f) (hg : Form g) : Form (f+g) := by
  refine ⟨hf.1.add hg.1,fun v u => ?_⟩
  rw [slope_add,mul_add]
  exact (hf.2 v u).add (hg.2 v u)

theorem Form.sub (hf : Form f) (hg : Form g) : Form (f-g) := by
  refine ⟨hf.1.sub hg.1,fun v u => ?_⟩
  rw [slope_sub,mul_sub]
  exact (hf.2 v u).sub (hg.2 v u)

theorem Form.smul (a : ℝ) (hf : Form f) : Form (a • f) := by
  refine ⟨hf.1.smul a,fun v u => ?_⟩
  rw [slope_smul,mul_left_comm]
  exact (hf.2 v u).const_mul a

theorem Form.sum {I : Type} {w : I → State ι → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Form (w i)) : Form (fun v => ∑ i ∈ s, w i v) := by
  refine ⟨Regular.sum s (fun i hi => (h i hi).1),fun v u => ?_⟩
  have hh := HasDerivAt.fun_sum (u := s) fun i hi => (h i hi).2 v u
  simp only [slope,← sum_sub_distrib,← sum_div,← mul_sum] at hh ⊢
  exact hh

theorem slope_op (A : Op ι) (v u : State ι) :
    slope (fun w => ‖A w‖^2) v u = ip (A v) (A u) := by
  rw [slope,map_add,map_sub,← ip_self,← ip_self]
  simp only [ip,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re]
  have h := ip_swap (A v) (A u)
  unfold ip at h; linarith only [h]

theorem Form.op (A : Op ι) : Form (fun w => ‖A w‖^2) := by
  refine ⟨Regular.op A,fun v u => ?_⟩
  have hd : HasDerivAt (fun r : ℝ => v+r • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v
  have he : HasDerivAt (fun r : ℝ => A (v+r • u)) (A u) 0 :=
    (((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (he.inner ℂ he)
  rw [slope_op,two_mul]
  change HasDerivAt (fun r : ℝ => ip (A (v+r • u)) (A (v+r • u)))
    (ip (A (v+(0:ℝ) • u)) (A u) + ip (A u) (A (v+(0:ℝ) • u))) 0 at hh
  simpa only [ip_self,zero_smul,add_zero,ip_swap (A u)] using hh

theorem Form.norm : Form (fun w : State ι => ‖w‖^2) := Form.op LinearMap.id

theorem Form.at_minimum (hf : Form f) (hv : ‖v‖ = 1) (hm : ∀ w, f v*‖w‖^2 ≤ f w)
    (u : State ι) : slope f v u = f v * ip v u := by
  have hx : Form (f - f v • (fun w => ‖w‖^2)) := hf.sub (Form.norm.smul _)
  have ht : IsLocalMin (fun r : ℝ => f (v+r • u) - f v * ‖v+r • u‖^2) 0 := by
    apply Eventually.of_forall
    intro r
    simpa only [zero_smul,add_zero,hv,one_pow,mul_one,sub_self] using
      sub_nonneg.mpr (hm (v+r • u))
  have he := ht.hasDerivAt_eq_zero (hx.2 v u)
  have hu : slope (fun w => ‖w‖^2) v u = ip v u := slope_op LinearMap.id _ _
  rw [slope_sub,slope_smul,hu] at he
  linarith only [he]

end FCI.Bose.Pour
