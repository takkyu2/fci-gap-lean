module

public import FCI.Bose.Moments
public import FCI.FrameInverse

/-!
# An absolutely convergent weighted inverse of the two-point symbol
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix
open Box Harmonic
variable {r R : ℝ}

def traceCoeff (i : Site) := coeff 0 0 i + coeff 1 1 i

def errorCoeff (i : Site) := (if i = 0 then 1 else 0) - traceCoeff i

def frameError (t : Twist) := 1 - (normalizer t.1 t.2:ℂ)

theorem trace_series (hr : r ≤ 1/16) :
    Expands r (fun t => (normalizer t.1 t.2:ℂ)) traceCoeff := by
  have h (i : Fin 2) : Expands r (fun t => gram t.1 t.2 i i) (coeff i i) :=
    ⟨coeff_sum hr _ _,coeff_series _ _⟩
  have ht (t : Twist) : (normalizer t.1 t.2:ℂ) =
      gram t.1 t.2 0 0 + gram t.1 t.2 1 1 := by
    rw [← trace_real,Matrix.trace,Fin.sum_univ_two]
    rfl
  simp_rw [ht]
  exact (h 0).add (h 1)

theorem error_series (hr : r ≤ 1/16) : Expands r frameError errorCoeff := by
  have h : Expands r (fun _ => 1) (fun z => if z = 0 then 1 else 0) := by
    constructor
    · have he : cost r (fun z => if z = 0 then 1 else 0) =
          fun z => if z = 0 then weight r 0 else 0 := by
        funext z; by_cases h : z=0 <;> simp [Harmonic.cost,h]
      rw [he]; exact (hasSum_ite_eq _ _).summable
    · intro t
      apply (hasSum_ite_eq (0:Site) (1:ℂ)).congr_fun
      intro i
      by_cases hi : i=0 <;> simp [hi,character_zero]
  unfold frameError errorCoeff
  simpa only [sub_eq_add_neg] using h.add (trace_series hr).neg

theorem error_re (i : Site) : ‖errorCoeff i‖ = -(errorCoeff i).re := by
  by_cases hi : i = 0
  · subst i
    have he : traceCoeff 0 = 1 := by
      change entry 0 0 0 0 (tall 0) + entry 1 1 0 0 (tall 0) = 1
      rw [even_entry]
      norm_num [traceTerm,tall,Frame.phase,parity,m,show (0:Site) = (0,0) by rfl]
    simp [errorCoeff,he]
  rw [errorCoeff,ite_eq_right hi,zero_sub,norm_neg,Complex.neg_re,neg_neg]
  unfold traceCoeff coeff
  by_cases ht : i ∈ Set.range tall
  · obtain ⟨j,rfl⟩ := ht
    rw [even_entry,trace_term_re,traceTerm,norm_mul,phase_norm,one_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    simp
  rw [odd_cancel _ _ _ ht,norm_zero,Complex.zero_re]

theorem error_mass : Harmonic.mass 0 errorCoeff = normalizer 0 0 - 1 := by
  have hh := Complex.reCLM.hasSum ((error_series (show (0:ℝ)≤1/16 by norm_num)).value 0)
  have ht : HasSum (cost 0 errorCoeff) (normalizer 0 0-1) := by
    unfold Harmonic.cost
    simpa [Harmonic.weight,error_re,character,frameError,sub_eq_add_neg,add_comm] using hh.neg
  exact ht.tsum_eq

theorem inverse_normalizer :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/16 ∧ Budget r 2 (fun t => (normalizer t.1 t.2:ℂ)⁻¹) := by
  have hc := mass_cont (by norm_num : (0:ℝ)<1/16) (error_series le_rfl).finite
  have he : Harmonic.mass 0 errorCoeff < 1/2 := by
    rw [error_mass]
    linarith only [(normalization 0 0).2]
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), Harmonic.mass r errorCoeff < 1/2 :=
    (hc.tendsto.eventually_lt_const he).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hb⟩ := (hh.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioc 0 (1/16) from
    Ioc_mem_nhdsGT (by norm_num))).exists
  have hu : Budget r (1/2) frameError := ⟨_,error_series hb.2,hr.le⟩
  refine ⟨r,hb.1,hb.2,?_⟩
  have hi := hu.neumann hb.1.le (by norm_num)
  norm_num [frameError] at hi
  exact hi

end FCI.Bose
