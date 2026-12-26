module

public import FCI.Bose.Loss.Perturb

/-!
# Approximation by a constant attenuation at the detector center
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}
variable {x y : ι → ℂ} {M : ℝ}

omit [DecidableEq ι] in
theorem complete (v : Ket ι K) : Limited K v := fun s _ i => Nat.le_of_lt_succ (s i).isLt

theorem detect_bound (hK : 1 ≤ K) (hM : 1 ≤ M) (hx : ∑ i, ‖x i‖ ≤ M)
    (double : Bool) (v : Ket ι K) :
    ‖detect K (expand double x) v‖ ≤ M^2*K*‖v‖ := by
  rw [mul_assoc]
  exact (detect_norm hK (complete v) _).trans
    (mul_le_mul_of_nonneg_right (expand_size hM hx _) (by positivity))

theorem detect_diff (hK : 1 ≤ K) (hM : 1 ≤ M) (hx : ∑ i, ‖x i‖ ≤ M)
    (hy : ∑ i, ‖y i‖ ≤ M) (double : Bool) (v : Ket ι K) :
    ‖detect K (expand double x) v - detect K (expand double y) v‖ ≤
      2*M*K * (∑ i, ‖x i-y i‖) * ‖v‖ := by
  have he : detect K (expand double x - expand double y) v =
      detect K (expand double x) v - detect K (expand double y) v := by
    simp only [detect_apply,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [←he]
  exact (detect_norm hK (complete v) _).trans
    ((mul_le_mul_of_nonneg_right (expand_diff hM hx hy double) (by positivity)).trans_eq (by ring))

theorem detect_const (ha : a ∈ Set.Icc (0:ℝ) 1) (x : ι → ℂ) (double : Bool)
    (v : Ket ι K) :
    ‖detect K (expand double (damp (fun _ => a) x)) v‖ ≤ a*‖detect K (expand double x) v‖ := by
  have he : damp (fun _ => a) x = (a:ℂ) • x := rfl
  rw [he]
  cases double
  · simp only [expand,Bool.false_eq_true,ite_false,detect_one,mode_scale,LinearMap.smul_apply,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1,le_refl]
  have hh : pair K ((a:ℂ) • x) v = ((a:ℂ)^2) • pair K x v := by
    simp only [pair_apply,mode_scale,LinearMap.smul_apply,map_smul,smul_smul]
    congr 1
    ring
  simp only [expand,ite_true,detect_two,hh,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [ha.1,ha.2]) (norm_nonneg _)

theorem Bank.hits (p : Bank K S f) (hf : Covers S f) (x : ι → ℂ) (double : Bool)
    (v : Ket ι K) :
    (∑ u, ‖detect K (expand double x) (p.op u v)‖^2) =
      ‖detect K (expand double (damp f x)) v‖^2 := by
  cases double <;> simp only [expand,Bool.false_eq_true,ite_false,ite_true,detect_one,detect_two,
    p.mode_total hf,p.pair_total hf]

end FCI.Bose.Loss
