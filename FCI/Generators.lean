module

public import FCI.Weyl

/-!
# From the two periods to all windings
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

theorem compose_exponent (u v z : ℂ) :
    (((conj u*v).im:ℂ)*Complex.I) + (conj (u+v)*z + ((‖u+v‖^2:ℝ):ℂ)/2) =
      (conj u*(z+v) + ((‖u‖^2:ℝ):ℂ)/2) + (conj v*z + ((‖v‖^2:ℝ):ℂ)/2) := by
  have he : (u*conj v).re = (conj u*v).re := by simp [Complex.mul_re]
  rw [Complex.sq_norm (u+v),Complex.normSq_add,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,he,map_add]
  push_cast
  linear_combination Complex.re_add_im (conj u*v)

theorem compose_multiplier (x y : ℝ) (s t : Site) (z : ℂ) :
    multiplier x y (s+t) z = multiplier x y s (z+Z t) * multiplier x y t z := by
  unfold multiplier
  rw [phase_add,Z_add,mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add,compose_exponent,Complex.exp_add]
  ring

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem compose_twist (θ : Twist) (i j : Site) (z : ℂ) :
    twistFactor θ L H (i+j) z =
    twistFactor θ L H i (z+offset L H j) * twistFactor θ L H j z := by
  let k : Cell L H := (0,0)
  rw [← common_multiplier θ k, ← common_multiplier θ k, ← common_multiplier θ k,
    show turn L H (i+j) = turn L H i + turn L H j by simp [turn,mul_add],
    compose_multiplier,offset]

theorem generated {P : Site → Prop} (hz : P 0)
    (ha : ∀ i j, P i → P j → P (i+j)) (hn : ∀ i, P i → P (-i))
    (hx : P (1,0)) (hy : P (0,1)) : ∀ i, P i := by
  have h (s : Site) (hs : P s) (m : ℤ) : P (m • s) := by
    induction m using Int.induction_on with
    | zero => simpa using hz
    | succ n ih => rw [add_smul,one_smul];exact ha _ _ ih hs
    | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg];exact ha _ _ ih (hn _ hs)
  rintro ⟨x,y⟩
  simpa [Prod.smul_mk,Prod.mk_add_mk] using ha _ _ (h _ hx x) (h _ hy y)

def Rule (L H : ℕ) (θ : Twist) (f : ℂ → ℂ) (j : Site) :=
  ∀ z, f (z+offset L H j) = twistFactor θ L H j z * f z

theorem generated_rule {θ : Twist} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hx : Rule L H θ f (1,0)) (hy : Rule L H θ f (0,1)) : Section L H θ f := by
  have hz : Rule L H θ f 0 := by
    intro z
    simp [twistFactor,show turn L H 0 = 0 by ext <;> simp [turn],parity]
  have ha (i j) (hi : Rule L H θ f i) (hj : Rule L H θ f j) : Rule L H θ f (i+j) := by
    intro z
    rw [offset_add, add_comm (offset L H i),← add_assoc,hi,hj,compose_twist,mul_assoc]
  have hn (i) (hi : Rule L H θ f i) : Rule L H θ f (-i) := by
    intro z
    have he := hi (z+offset L H (-i))
    rw [add_assoc,← offset_add, neg_add_cancel,offset_zero,add_zero] at he
    have he' := compose_twist (L := L) (H := H) θ i (-i) z
    rw [add_neg_cancel] at he'
    apply mul_left_cancel₀ (twist_ne θ L H i (z+offset L H (-i)))
    rw [← he,← mul_assoc,← he',← hz,offset_zero,add_zero]
  exact ⟨hf,fun z i => generated hz ha hn hx hy i z⟩

def exponent (d z : ℂ) := conj d*z + ((‖d‖^2:ℝ):ℂ)/2

omit [NeZero L] [NeZero H] in
theorem primitive_factor (L H : ℕ) (j : Site) (hj : j.1*j.2 = 0) (z : ℂ) :
    twistFactor 0 L H j z = Complex.exp (exponent (offset L H j) z) := by
  rw [twistFactor,parity_pow,show (turn L H j).1*(turn L H j).2=0 by
    simp [turn];rcases mul_eq_zero.mp hj with h|h <;> simp [h]]
  simp [exponent,offset]

end FCI.Box
