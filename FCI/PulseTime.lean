module

public import FCI.Pulse
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Real-time parameter of the dissipative semigroup
-/

@[expose] public section
noncomputable section
open NormedSpace
open scoped InnerProductSpace
namespace FCI.Cooling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem clm_at {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : ℝ → X →L[ℂ] Y} {f' : X →L[ℂ] Y} {t : ℝ}
    (hf : HasDerivAt f f' t) (x : X) : HasDerivAt (fun s => f s x) (f' x) t :=
  (((ContinuousLinearMap.apply ℂ Y x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf)

theorem val_deriv {f : ℝ → Obs E} {f' : Obs E} {t : ℝ}
    (hf : HasDerivAt f f' t) (v : E) :
    HasDerivAt (fun s => val (f s) v) (val f' v) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
    (((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (clm_at hf v))

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def evolve (G : Obs X) (t : ℝ) : Obs X := exp (t • G)

omit [CompleteSpace X] in
theorem evolve_zero (G : Obs X) : evolve G 0 = 1 := by rw [evolve,zero_smul,exp_zero]

theorem evolve_comp (G : Obs X) (t s : ℝ) : evolve G (t+s) = evolve G t * evolve G s := by
  let : NormedAlgebra ℚ (Obs X) := NormedAlgebra.restrictScalars ℚ ℂ (Obs X)
  simp only [evolve,add_smul]
  exact exp_add_of_commute (((Commute.refl G).smul_left _).smul_right _)

theorem evolve_time (G : Obs X) (B : X) (t : ℝ) :
    HasDerivAt (fun s => evolve G s B) (evolve G t (G B)) t :=
  clm_at (hasDerivAt_exp_smul_const G t) B

theorem evolve_time' (G : Obs X) (B : X) (t : ℝ) :
    HasDerivAt (fun s => evolve G s B) (G (evolve G t B)) t :=
  clm_at (hasDerivAt_exp_smul_const' G t) B

end
namespace Pulse
variable [CompleteSpace E] (p : Pulse E)

def run (t : ℝ) : Channel E := evolve p.gen t

theorem initial : p.run 0 = 1 := evolve_zero p.gen

theorem compose (t s : ℝ) : p.run (t+s) = p.run t * p.run s := evolve_comp p.gen t s

theorem time (A : Obs E) (t : ℝ) :
    HasDerivAt (fun s => p.run s A) (p.run t (p.gen A)) t :=
  evolve_time p.gen A t

theorem time' (A : Obs E) (t : ℝ) :
    HasDerivAt (fun s => p.run s A) (p.gen (p.run t A)) t :=
  evolve_time' p.gen A t

theorem time_cont (A : Obs E) : Continuous (fun s => p.run s A) :=
  continuous_iff_continuousAt.mpr fun t => (p.time A t).continuousAt

theorem derivative (A : Obs E) (v : E) (t : ℝ) :
    HasDerivAt (fun s => val (p.run s A) v) (val (p.run t (p.gen A)) v) t :=
  val_deriv (p.time A t) v

theorem derivative' (A : Obs E) (v : E) (t : ℝ) :
    HasDerivAt (fun s => val (p.run s A) v) (val (p.gen (p.run t A)) v) t :=
  val_deriv (p.time' A t) v

theorem fixes {A : Obs E} (hA : p.gen A = 0) (t : ℝ) : p.run t A = A := by
  have hd (s : ℝ) : HasDerivAt (fun x => p.run x A) 0 s := by
    simpa only [hA,map_zero] using p.time A s
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [p.initial,one_apply_eq_self] using he

theorem unital (t : ℝ) : p.run t 1 = 1 := p.fixes p.gen_one t

end Pulse
end FCI.Cooling
