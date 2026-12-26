module

public import FCI.Bose.Canonical.Kernels

/-!
# The metric inequality for a continuous family of contact rows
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

def credit (b f : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (p : ℂ × ℂ) :=
  lost b (pristine f) p * ⟪backward f D p.1,backward f D p.2⟫_ℂ

def excess (b f : ℂ → ι → ℂ) (D : ℂ → Ket ι K) (p : ℂ × ℂ) :=
  surplus b (pristine f) p * ⟪D p.1,D p.2⟫_ℂ

theorem credit_cont (hb : Continuous b) (hf : Continuous f) (hd : Continuous D) :
    Continuous (credit b f D) := by
  have := back_cont hf hd
  have h := pristine_cont hf
  have h' := pristine_cont hb
  unfold credit lost
  fun_prop

theorem excess_cont (hb : Continuous b) (hf : Continuous f) (hd : Continuous D) :
    Continuous (excess b f D) := by
  have h := pristine_cont hf
  have h' := pristine_cont hb
  unfold excess surplus
  fun_prop

theorem square_at (b f : ℂ → ι → ℂ) (hd : ∀ x, Below n (D x))
    (hn : n+1 < K) (p : ℂ × ℂ) :
    ⟪LinearMap.adjoint (pair K (f p.1)) (D p.1),LinearMap.adjoint (pair K (f p.2)) (D p.2)⟫_ℂ =
      product f D p + ((58/100:ℝ):ℂ) * overlap b D p + ((79/100:ℝ):ℂ) * exchange b f D p +
        ((2:ℝ):ℂ) * credit b f D p + excess b f D p := by
  rw [pair_inner _ _ _ (hd p.2) hn,credit,backward,backward,
    single_inner _ _ _ ((hd p.2).free (by omega))]
  unfold product overlap exchange excess lost surplus pristine
  push_cast
  ring

theorem square_families (hs : IsCompact S) (h : Window b (pristine f)) (hf : Continuous f)
    (hd : Continuous D) (hD : ∀ x, Below n (D x)) (hn : n+1 < K) :
    bracket S (product f D) + 58/100 * bracket S (overlap b D) +
      79/100 * bracket S (exchange b f D) ≤
    ‖mean S (fun x => LinearMap.adjoint (pair K (f x)) (D x))‖^2 := by
  have hu : Continuous (fun x => LinearMap.adjoint (pair K (f x)) (D x)) :=
    continuous_make hf hd
  rw [← ip_self,← br_mean hs hu hu]
  simp_rw [square_at b f hD hn]
  have h₀ := product_cont hf hd
  have h₁ := (continuous_const (y := ((58/100:ℝ):ℂ))).mul (overlap_cont h.cont hd)
  have h₂ := (continuous_const (y := ((79/100:ℝ):ℂ))).mul (exchange_cont h.cont hf hd)
  have h₃ := (continuous_const (y := ((2:ℝ):ℂ))).mul (credit_cont h.cont hf hd)
  erw [br_add hs (((h₀.add h₁).add h₂).add h₃) (excess_cont h.cont hf hd),
    br_add hs ((h₀.add h₁).add h₂) h₃,br_add hs (h₀.add h₁) h₂,br_add hs h₀ h₁,
    br_scalar,br_scalar,br_scalar]
  have hp := h.good (E := Ket ι K) hs
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (hp.1 _ (back_cont hf hd)))) (hp.2 _ hd)

end FCI.Bose.Canonical
