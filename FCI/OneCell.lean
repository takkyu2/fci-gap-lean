module

public import FCI.CoherentSeed

/-!
# Matching the periodized coherent kernel to both Bloch orbitals
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Frame

theorem translate_seed (x y : ℝ) (s j : Site) (w z : ℂ) :
    seed x y (s+j) w (z+Z s) = multiplier x y s z * seed x y j w z := by
  have h : wave x y (s+j) (z+Z s) = multiplier x y s z * wave x y j z := by
    simpa [part,orb] using translate_part 0 x y s j z
  rw [seed,h,Z_add,show z+Z s-(Z s+Z j) = z-Z j by ring,seed,mul_assoc]

theorem translate_source (x y : ℝ) (s : Site) (w z : ℂ) :
    source x y w (z+Z s) = multiplier x y s z * source x y w z := by
  rw [source,source,← (Equiv.addLeft s).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun j => translate_seed ..

theorem seed_zero (x y : ℝ) (s : Site) (w : ℂ) :
    seed x y s w 0 = conj (wave x y (-s) w) := by
  rw [seed,wave,wave,Z_neg,map_mul,phase_conj,← Complex.exp_conj,mul_assoc,← Complex.exp_add]
  congr 2
  simp only [expo,map_sub,map_mul,map_div₀,map_neg,Complex.conj_ofReal,map_ofNat,norm_neg,
    starRingEnd_self_apply]
  ring

theorem source_zero (x y : ℝ) (w : ℂ) : source x y w 0 = conj (theta 0 x y w) := by
  rw [source,theta,← tsum_comp_neg (fun j => part 0 x y j w),Complex.conj_tsum]
  apply tsum_congr
  intro s
  simp [part,orb,seed_zero]

theorem source_one (x y : ℝ) (w : ℂ) : deriv (source x y w) 0 = conj (theta 1 x y w) := by
  rw [(source_deriv x y w 0).deriv,theta,← tsum_comp_neg (fun j => part 1 x y j w),
    Complex.conj_tsum]
  apply tsum_congr
  intro s
  simp [part,orb,seed_zero,add_comm]

end FCI.Frame

namespace FCI.Box
open _root_.FCI.Frame Fock

theorem mono_chi (t : Twist) : momentum t (0 : Cell 1 1) = t := by
  ext <;> simp [momentum,freq]

theorem source_section (t : Twist) (w : ℂ) : Section 1 1 t (source t.1 t.2 w) := by
  refine ⟨fun z => (source_deriv ..).differentiableAt, fun z j => ?_⟩
  rw [offset,translate_source,← common_multiplier t (0 : Cell 1 1)]
  simp [freq]

theorem cell_singleton {E : Type} [AddCommMonoid E] (f : Cell 1 1 → E) :
    ∑ x, f x = f 0 := by
  rw [sum_eq_single 0]
  · intro x _ hx
    exact False.elim (hx (Subsingleton.elim _ _))
  · simp

theorem one_cell_row (t : Twist) (i : Fin 2) (z : ℂ) :
    row t ((0 : Cell 1 1),i) z =
      (√frameFloor:ℂ) * ((F t.1 t.2:ℂ)⁻¹ * c i * theta i t.1 t.2 z) := by
  rw [row,unscaled,cell_singleton]
  simp [loc,chi,cis,freq,scale]

theorem one_cell_factor (i : Fin 2) : factor 0 i = (√frameFloor:ℂ) / c i := by
  simp [factor,gauge,parity]

theorem one_cell_value {t : Twist} {f : ℂ → ℂ} (hf : Section 1 1 t f) (z : ℂ) :
    f z = ∑ i : Fin 2, (F t.1 t.2:ℂ)⁻¹ * c i ^ 2 * theta i t.1 t.2 z *
      (if i = 0 then f 0 else deriv f 0) := by
  obtain ⟨v,rfl,hv⟩ := hf.represent
  have hx : loc (0 : Cell 1 1) = 0 := by simp [loc]
  have he (i : Fin 2) : (if i = 0 then scalar t v 0 else deriv (scalar t v) 0) =
      (√frameFloor:ℂ) / c i * v (0,i) := by
    fin_cases i
    · simpa [hv,hx,one_cell_factor] using scalar_at t v 0
    · simpa [hv,hx,one_cell_factor] using scalar_first t v 0
  simp_rw [he]
  conv_lhs => rw [scalar,Fintype.sum_prod_type,cell_singleton]
  refine sum_congr rfl fun i _ => ?_
  rw [one_cell_row]
  have := c_ne i
  field_simp

theorem coherent_identity (t : Twist) (z w : ℂ) :
    source t.1 t.2 w z =
      ∑ i : Fin 2, (F t.1 t.2:ℂ)⁻¹ * c i ^ 2 * theta i t.1 t.2 z *
        conj (theta i t.1 t.2 w) := by
  rw [one_cell_value (source_section t w),source_zero,source_one]
  refine sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp

end FCI.Box
