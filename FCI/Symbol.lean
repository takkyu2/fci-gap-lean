module

public import FCI.FrameInverse

/-!
# Locality of the Bloch projector and dispersive two-orbital hopping
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

variable {r : ℝ}

theorem Local.const (r : ℝ) (a : ℂ) : Local r (fun _ => a) :=
  (Harmonic.const r a).locality

theorem Local.char (r : ℝ) (z : Site) : Local r (character z) := by
  simpa only [mul_one] using (spike r z 1).locality

theorem Local.cos (hr : 0 ≤ r) (z : Site) :
    Local r (fun t => (Real.cos (z.1*t.1+z.2*t.2):ℂ)) := by
  have he (t : Twist) : (Real.cos (z.1*t.1+z.2*t.2):ℂ) =
      (character (-z) t+character z t) * (2:ℂ)⁻¹ := by
    rw [Complex.ofReal_cos,Complex.cos,character,character,linear_apply,linear_apply,
      div_eq_mul_inv]
    simp
    ring_nf
  rw [funext he]
  exact ((Local.char r (-z)).add (Local.char r z)).mul hr (Local.const r _)

theorem Local.dispersion (hr : 0 ≤ r) :
    Local r (fun t => (_root_.FCI.Frame.dispersion t.1 t.2:ℂ)) := by
  have hx : Local r (fun t => (Real.cos t.1:ℂ)) := by simpa using Local.cos hr (1,0)
  have hy : Local r (fun t => (Real.cos t.2:ℂ)) := by simpa using Local.cos hr (0,1)
  simp only [_root_.FCI.Frame.dispersion,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  exact (Local.const r _).sub ((hx.add hy).mul hr (Local.const r _))

theorem symbol_local :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧
      (∀ i j, Local r (fun t => P t.1 t.2 i j)) ∧
      (∀ i j, Local r (fun t => h t.1 t.2 i j)) ∧
      Budget r (99/934) (fun t => 1-(frameFloor:ℂ)*(F t.1 t.2:ℂ)⁻¹) := by
  obtain ⟨r,hr,hu,hi,he⟩ := inverse_budget
  have hg (i j : Fin 2) : Local r (fun t => G t.1 t.2 i j) :=
    ⟨atom i j,atom_sum hu i j,atom_series i j⟩
  have hp (i j : Fin 2) : Local r (fun t => P t.1 t.2 i j) := by
    simp only [P,scaled,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    exact hi.locality.mul hr.le (((Local.const _ _).mul hr.le (hg i j)).mul hr.le (Local.const _ _))
  refine ⟨r,hr,hu,hp,fun i j => ?_,he⟩
  simp only [h,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  exact (Local.dispersion hr.le).mul hr.le ((Local.const _ _).sub (hp i j))

theorem attenuation_window (t : Twist) :
    0 ≤ 1-frameFloor/F t.1 t.2 ∧ 1-frameFloor/F t.1 t.2 ≤ 88/1000 := by
  obtain ⟨hl,hu⟩ := uniform t.1 t.2
  have hf := positive t.1 t.2
  unfold frameFloor
  rw [sub_nonneg,div_le_iff₀ hf,sub_le_comm,le_div_iff₀ hf]
  constructor <;> linarith

end FCI.Harmonic
