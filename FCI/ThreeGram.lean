module

public import FCI.TriRay
public import FCI.RealPairing

/-!
# The mixed Gram entries of the pair and spectator

The normalization is 2^(-p) for the pair Taylor coefficient and no extra
factor for the spectator Taylor coefficient. The Gram entry depends on all
winding sectors only through the nonnegative relative masses.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol

def triScale (T z : ℕ) : ℝ :=
  1 / (2^z * 3^T * (z.factorial:ℝ) * (T-z).factorial)

theorem triScale_eq {T z : ℕ} (hz : z ≤ T) (a b C : ℝ) :
    ((a+1)*(b+1)/3)^(T-z) / (T-z).factorial *
      (((a-2)/2)^z * (((b-2)/2)^z*C)) =
    ((a-2)^z*(a+1)^(T-z)) * ((b-2)^z*(b+1)^(T-z)) *
      triScale T z * ((z.factorial:ℝ)/(2/3)^z*C) := by
  have e : (3:ℝ)^T = 3^z * 3^(T-z) := by rw [← pow_add,Nat.add_sub_of_le hz]
  simp only [triScale,div_pow,mul_pow,e]
  have fac : (z.factorial:ℝ) ≠ 0 := by positivity
  field_simp

variable {L H : ℕ} (t : Deformation) (v : Space L H) [NeZero L] [NeZero H]

theorem threeGram_direction (T : ℕ) (a b : ℝ) :
    pairWeight * ip
        (∑ p ∈ range (T+1), ((a^p:ℝ):ℂ) • threeColumn t v T p)
        (∑ p ∈ range (T+1), ((b^p:ℝ):ℂ) • threeColumn t v T p) =
      ∑ z ∈ range (T+1), ((a-2)^z*(a+1)^(T-z)) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z := by
  let P (x : ℝ) := fun z : ℂ => triVec t v (x/2*z) (1*z)
  have hd (x : ℝ) : Differentiable ℂ (P x) :=
    pack_diff L H (triRay_cont t v x 1) (triRay_diff t v x 1)
  have he (x : ℝ) : tay (P x) T = ∑ p ∈ range (T+1),
      ((x^p:ℝ):ℂ) • threeColumn t v T p := by
    simpa only [P,one_pow,mul_one,Complex.ofReal_pow] using triRay_column t v x 1 T
  have hh (x y : ℂ) : ⟪P a x,P b y⟫_ℂ =
      Complex.exp ((((a+1)*(b+1)/3:ℝ):ℂ)*conj x*y) *
      ⟪fThree t v (((a-2)/2:ℝ)*x),fThree t v (((b-2)/2:ℝ)*y)⟫_ℂ := by
    unfold P
    rw [triVec_inner]
    simp only [map_mul,map_div₀,map_ofNat,map_one,Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [← he,← he,ip_factor (hd a) (hd b) (fThree_diff t v) _ _ _ hh,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [triScale_eq (Nat.le_of_lt_succ (mem_range.mp hz)),threeMass,mass]
  ring

theorem threeGram (T : ℕ) {p q : ℕ} (hp : p ≤ T) (hq : q ≤ T) :
    pairWeight * ip (threeColumn t v T p) (threeColumn t v T q) =
      ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * Cert.I₃ z T q *
        triScale T z * threeMass t v z := by
  have h (a b : ℝ) := threeGram_direction t v T a b
  have ha (b : ℝ) :
      pairWeight * ip (threeColumn t v T p)
        (∑ q ∈ range (T+1), ((b^q:ℝ):ℂ) • threeColumn t v T q) =
      ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z := by
    apply Cert.unique (f := fun i => pairWeight * ip (threeColumn t v T i)
      (∑ q ∈ range (T+1), ((b^q:ℝ):ℂ) • threeColumn t v T q))
      (g := fun i => ∑ z ∈ range (T+1), (Cert.I₃ z T i:ℝ) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z) _ hp
    intro a
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    have hh := h a b
    simp only [ip_sum,ip_left,mul_sum] at hh
    refine Eq.trans (sum_congr rfl (fun i _ => mul_left_comm _ _ _)) (hh.trans ?_)
    refine sum_congr rfl fun i hi => ?_
    have e := Cert.I₃_form (Nat.le_of_lt_succ (mem_range.mp hi)) a 1
    simp only [one_pow,mul_one] at e
    rw [e]
    simp only [sum_mul,mul_assoc]
  apply Cert.unique (f := fun j => pairWeight * ip (threeColumn t v T p) (threeColumn t v T j))
    (g := fun j => ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * Cert.I₃ z T j *
      triScale T z * threeMass t v z) _ hq
  intro b
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  have hh := ha b
  simp only [ip_sum',ip_right,mul_sum] at hh
  refine Eq.trans (sum_congr rfl (fun i _ => mul_left_comm _ _ _)) (hh.trans ?_)
  refine sum_congr rfl fun i hi => ?_
  have e := Cert.I₃_form (Nat.le_of_lt_succ (mem_range.mp hi)) b 1
  simp only [one_pow,mul_one] at e
  rw [e]
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end FCI.Box
