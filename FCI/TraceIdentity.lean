module

public import FCI.SwitchTrace

/-!
# The equal-weight finite-rate spectral sum includes the internal transitions
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

open Berry Matrix
variable {n : ℕ} (b₀ : OrthonormalBasis (Fin n) ℂ E)

theorem coords_comm (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (A B : Obs E) (i : Fin n) :
    coords b₀ (bracket A (laplace H B η) - bracket B (laplace H A η)) i i =
      2*(η:ℂ)*∑ j, antisym (coords b₀ A) (coords b₀ B) i j /
        (↑((e j-e i)^2+η^2:ℝ):ℂ) := by
  simp only [bracket,map_sub,coords_mul,Matrix.sub_apply,Matrix.mul_apply,
    coords_laplace b₀ h he hb,← sum_sub_distrib,Finset.mul_sum,antisym]
  apply sum_congr rfl
  intro j _
  exact rate_factor he _ _ _ _ _ _

theorem coords_diagonal (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (hq : coords b₀ Q = diagonal occupied)
    (A B : Obs E) (i : Fin n) :
    coords b₀ (response H A B Q η) i i = 2*(π:ℂ)/Complex.I*
      ∑ j, occupied i * antisym (coords b₀ A) (coords b₀ B) i j /
        (↑((e j-e i)^2+η^2:ℝ):ℂ) := by
  change coords b₀ ((2*(π:ℂ)/Complex.I/(2*(η:ℂ))) •
    (Q*(bracket A (laplace H B η)-bracket B (laplace H A η))*Q)) i i = _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,coords_mul,coords_mul,hq,mul_diagonal,
    diagonal_mul,coords_comm b₀ h he hb]
  simp only [mul_div_assoc,← Finset.mul_sum]
  have hu := Complex.ofReal_ne_zero.mpr he.ne'
  unfold occupied
  split
  · field_simp
  simp

theorem trace_identity (h : star H = H) (he : 0 < η) {e : Fin n → ℝ}
    (hb : ∀ i, H (b₀ i) = (e i:ℂ) • b₀ i) (hq : coords b₀ Q = diagonal occupied) (A B : Obs E) :
    (3:ℂ)⁻¹ * LinearMap.trace ℂ E (response H A B Q η).toLinearMap =
      rateSum e (coords b₀ A) (coords b₀ B) η := by
  rw [← coords_trace b₀,Matrix.trace,rateSum]
  simp only [diag_apply,coords_diagonal b₀ h he hb hq,← Finset.mul_sum,Nat.cast_ofNat]
  ring

end FCI.Switch
