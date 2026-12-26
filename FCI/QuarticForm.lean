module

public import FCI.BinomialDual

/-!
# Two successive relative-coordinate transforms

The sum indices are p,j. The other spectator has degree T-p-j.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cert

abbrev Index₂ := Σ _ : ℕ, ℕ

def orders (n : ℕ) : Finset Index₂ := (range (n+1)).sigma (fun p => range (n-p+1))

def oddModes (n : ℕ) : Finset Index₂ := (range (n+1)).sigma (fun d => range (dim d))

theorem orders_mem {n : ℕ} {i : Index₂} : i ∈ orders n ↔ i.1+i.2 ≤ n := by
  simp only [orders,mem_sigma,mem_range]
  omega

theorem oddModes_mem {n : ℕ} {i : Index₂} :
    i ∈ oddModes n ↔ i.1 ≤ n ∧ 2*i.2+1 ≤ i.1 := by
  simp only [oddModes,mem_sigma,mem_range,dim]
  omega

theorem orders_sum {E : Type*} [AddCommMonoid E] (n : ℕ) (f : Index₂ → E) :
    ∑ i ∈ orders n, f i = ∑ p ∈ range (n+1), ∑ j ∈ range (n-p+1), f ⟨p,j⟩ := by
  rw [orders,Finset.sum_sigma]

theorem oddModes_sum {E : Type*} [AddCommMonoid E] (n : ℕ) (f : Index₂ → E) :
    ∑ i ∈ oddModes n, f i = ∑ d ∈ range (n+1), ∑ h ∈ range (dim d), f ⟨d,h⟩ := by
  rw [oddModes,Finset.sum_sigma]

theorem orders_unique {n : ℕ} {f g : Index₂ → ℝ}
    (h : ∀ x y : ℝ, ∑ i ∈ orders n, x^i.1*y^i.2*f i = ∑ i ∈ orders n, x^i.1*y^i.2*g i)
    {k : Index₂} (hk : k ∈ orders n) : f k = g k := by
  have he := orders_mem.mp hk
  have ha (y : ℝ) : ∑ j ∈ range (n-k.1+1), y^j*f ⟨k.1,j⟩ =
      ∑ j ∈ range (n-k.1+1), y^j*g ⟨k.1,j⟩ := by
    apply unique (n := n) (f := fun i => ∑ j ∈ range (n-i+1), y^j*f ⟨i,j⟩)
      (g := fun i => ∑ j ∈ range (n-i+1), y^j*g ⟨i,j⟩) _ (by omega)
    intro x
    simpa only [orders_sum,mul_sum,mul_assoc] using h x y
  exact unique (f := fun j => f ⟨k.1,j⟩) (g := fun j => g ⟨k.1,j⟩) ha (show k.2 ≤ n-k.1 by omega)

def rot (T d r p j : ℕ) : ℝ :=
  if p+r ≤ T then delta (T-r) (d-r) p * delta (T-p) r j else 0

theorem rot_eq {T d r p j : ℕ} (hr : r ≤ d) (hd : d ≤ T) (ht : T ≤ 26) (hp : p+j ≤ T) :
    rot T d r p j = (K₄ d T r p j:ℝ) := by
  rw [K₄_eq hr hd ht hp,rot]
  split
  · rw [Int.cast_mul,delta,delta,show T-r-(d-r) = T-d by omega,
      show T-p-r = T-r-p by omega]
  · simp

theorem rot_split {T d r : ℕ} (hr : r ≤ d) (hd : d ≤ T) (x y z : ℝ) :
    (y-z)^r * (x-(y+z))^(d-r) * (x+(y+z))^(T-d) =
      ∑ i ∈ orders T, x^i.1*y^i.2*z^(T-i.1-i.2)*rot T d r i.1 i.2 := by
  have h := delta_form (n := T-r) (show d-r ≤ T-r by omega) x (y+z)
  rw [show T-r-(d-r) = T-d by omega] at h
  rw [mul_assoc, h, mul_sum,orders_sum]
  rw [← sum_subset (range_mono (show T-r+1 ≤ T+1 by omega)) (by
    intro p _ hn
    have hp : ¬p+r ≤ T := by simp only [mem_range] at hn; omega
    simp only [rot,ite_eq_right hp,mul_zero,sum_const_zero])]
  refine sum_congr rfl fun p hp => ?_
  have ha := mem_range.mp hp
  rw [show T-r-p = T-p-r by omega,
    show (y-z)^r*(x^p*(y+z)^(T-p-r)*delta (T-r) (d-r) p) =
      (x^p*delta (T-r) (d-r) p)*((y-z)^r*(y+z)^(T-p-r)) by ring,
    delta_form (n := T-p) (show r ≤ T-p by omega),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [rot,ite_eq_left (show p+r ≤ T by omega)]
  ring

end FCI.Cert
