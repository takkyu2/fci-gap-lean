module

public import FCI.RelativeColumns

/-!
# Bilinear form of the mixed fourth-order jets
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

abbrev Triple := Σ _ : ℕ, ℕ × ℕ

def triples (T : ℕ) : Finset Triple :=
  (range (T+1)).sigma fun d => range (dim d) ×ˢ range (dim d)

theorem triples_mem {T : ℕ} {l : Triple} :
    l ∈ triples T ↔ l.1 ≤ T ∧ 2*l.2.1+1 ≤ l.1 ∧ 2*l.2.2+1 ≤ l.1 := by
  simp only [triples,mem_sigma,mem_product,mem_range,dim]
  omega

theorem triples_sum {E : Type*} [AddCommMonoid E] (T : ℕ) (f : Triple → E) :
    ∑ l ∈ triples T, f l =
      ∑ d ∈ range (T+1), ∑ h ∈ range (dim d), ∑ g ∈ range (dim d), f ⟨d,h,g⟩ := by
  simp only [triples,sum_sigma,sum_product]

def rotation (T d h : ℕ) (i : Index₂) := rot T d (2*h+1) i.1 i.2

def form4 (T d h : ℕ) (x y : ℝ) :=
  (y-1)^(2*h+1)*(x-(y+1))^(d-(2*h+1))*(x+(y+1))^(T-d)

def centerMass (T d : ℕ) : ℝ := 1/(4^(T-d)*((T-d).factorial:ℝ))

theorem form4_eq {T d h : ℕ} (hd : d ≤ T) (hh : 2*h+1 ≤ d) (x y : ℝ) :
    form4 T d h x y = ∑ i ∈ orders T, x^i.1*y^i.2*rotation T d h i := by
  simpa only [form4,rotation,one_pow,mul_one] using rot_split hh hd x y 1

theorem form4_product (T d h g : ℕ) (x y a b r : ℝ) :
    ((x+(y+1))*(a+(b+1))/4)^(T-d) / (T-d).factorial *
      ((y-1)^(2*h+1)*(x-(y+1))^(d-(2*h+1)) *
        ((b-1)^(2*g+1)*(a-(b+1))^(d-(2*g+1))*r)) =
      form4 T d h x y * form4 T d g a b * (centerMass T d * r) := by
  simp only [form4,centerMass,div_pow,mul_pow]
  ring

theorem mixed_unique {T : ℕ} {l : Index₂ → Index₂ → ℝ} {f : Triple → ℝ}
    (h : ∀ x y a b : ℝ,
      ∑ i ∈ orders T, x^i.1*y^i.2 * (∑ j ∈ orders T, a^j.1*b^j.2*l i j) =
      ∑ u ∈ triples T, form4 T u.1 u.2.1 x y * form4 T u.1 u.2.2 a b * f u)
    {i j : Index₂} (hi : i ∈ orders T) (hj : j ∈ orders T) :
    l i j = ∑ u ∈ triples T, rotation T u.1 u.2.1 i * rotation T u.1 u.2.2 j * f u := by
  have hi' (a b : ℝ) :
      ∑ j ∈ orders T, a^j.1*b^j.2*l i j =
      ∑ u ∈ triples T, rotation T u.1 u.2.1 i * form4 T u.1 u.2.2 a b * f u := by
    apply orders_unique (f := fun i => ∑ j ∈ orders T, a^j.1*b^j.2*l i j)
      (g := fun i => ∑ u ∈ triples T, rotation T u.1 u.2.1 i * form4 T u.1 u.2.2 a b * f u) _ hi
    intro x y
    rw [h]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hd,hh,_⟩ := triples_mem.mp hu
    rw [form4_eq hd hh]
    simp only [sum_mul,mul_assoc]
  apply orders_unique (f := l i) (g := fun j => ∑ u ∈ triples T,
    rotation T u.1 u.2.1 i * rotation T u.1 u.2.2 j * f u) _ hj
  intro a b
  rw [hi']
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hd,_,hg⟩ := triples_mem.mp hu
  rw [form4_eq hd hg,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end FCI.Cert
