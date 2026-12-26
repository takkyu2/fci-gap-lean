module

public import FCI.Symbol

/-!
# Identifying every real-space hop by Fourier integration
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ComplexConjugate
namespace FCI.Harmonic
open Box _root_.FCI.Frame Berry

def fourier (f : Twist → ℂ) (z : Site) : ℂ :=
  avg (fun t => character (-z) t * f t)

theorem cis_integral (n : ℤ) :
    ∫ x in Icc 0 (2*π), cis (x*n) = if n = 0 then 2*(π:ℂ) else 0 := by
  split
  next hn =>
    subst n
    simp [Real.volume_real_Icc,
      max_eq_left (show 0 ≤ 2*π by positivity),Complex.real_smul]
  next hn =>
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => cis (x*n))
        (cis (x*n) * ((n:ℂ)*Complex.I)) x := by
      simpa only [cis,one_mul,Complex.ofReal_intCast] using
        ((((hasDerivAt_id' x).mul_const (n:ℝ)).ofReal_comp).mul_const Complex.I).cexp
    have hc : Continuous (fun x : ℝ => cis (x*n) * ((n:ℂ)*Complex.I)) := by
      unfold cis
      fun_prop
    apply mul_right_cancel₀ (show (n:ℂ)*Complex.I ≠ 0 by simp [hn])
    rw [← integral_mul_const,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hc.intervalIntegrable _ _),cis_one,zero_mul,cis_zero,sub_self,zero_mul]

theorem character_cis (z : Site) (t : Twist) :
    character z t = cis (t.1*(-z.1)) * cis (t.2*(-z.2)) := by
  rw [character,linear_apply,← cis_add,cis]
  push_cast
  congr 1
  ring

theorem character_conj (z : Site) (t : Twist) : conj (character z t) = character (-z) t := by
  rw [character_cis,character_cis,map_mul,← cis_neg,← cis_neg]
  simp

theorem character_int (z : Site) :
    ∫ t in cell, character z t = if z = 0 then (2*(π:ℂ))^2 else 0 := by
  rw [← side_prod,funext (character_cis z),integral_prod_mul
    (fun x => cis (x*(-z.1))) (fun x => cis (x*(-z.2)))]
  unfold side
  have he (n : ℤ) : ∫ x in Icc 0 (2*π), cis (x*(-n:ℝ)) =
      if n = 0 then 2*(π:ℂ) else 0 := by simpa using cis_integral (-n)
  rw [he,he]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> simp_all [sq]

theorem Expands.fourier_eq {r : ℝ} {f : Twist → ℂ} {a : Site → ℂ}
    (ha : Expands r f a) (w : Site) : fourier f w = a w := by
  let b := fun (z : Site) t => character (-w+z) t * a z
  have hs (t) : HasSum (fun z => b z t) (character (-w) t * f t) := by
    simpa only [b,character_add,mul_assoc] using (ha.value t).mul_left (character (-w) t)
  have hu := hasSum_integral_of_dominated_convergence (μ := volume.restrict cell)
    (F := b) (f := fun t => character (-w) t * f t) (fun z _ => ‖a z‖)
    (fun z => ((character_smooth (-w+z)).continuous.mul continuous_const).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun t => by simp only [b,norm_mul,unit,one_mul,le_refl])
    (Eventually.of_forall fun _ => ha.absolute)
    (continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (Eventually.of_forall hs)
  have he (z : Site) : (∫ t in cell, b z t) =
      if z = w then (2*(π:ℂ))^2 * a w else 0 := by
    rw [show b z = fun t => character (-w+z) t * a z from rfl,
      integral_mul_const,character_int]
    by_cases hz : z = w
    · simp [hz]
    · simp [neg_add_eq_zero,Ne.symm hz,hz]
  rw [funext he] at hu
  have h := hu.unique (hasSum_ite_eq w _)
  rw [fourier,avg,h]
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem Local.canonical {r : ℝ} {f : Twist → ℂ} (h : Local r f) :
    Expands r f (fourier f) := by
  obtain ⟨a,h⟩ := h
  rw [funext h.fourier_eq]
  exact h

end FCI.Harmonic
