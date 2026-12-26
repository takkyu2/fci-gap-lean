module

public import FCI.Bose.Weyl
public import FCI.Generators

/-!
# Two generators for the half-weight multiplier
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

theorem compose_multiplier (x y : ℝ) (s t : Site) (z : ℂ) :
    multiplier x y (s+t) z = multiplier x y s (z+pos t) * multiplier x y t z := by
  have h := compose_exponent (pos s) (pos t) z
  rw [wide_area] at h
  push_cast at h
  have he : ((conj (Z s)*Z t).im:ℂ)*Complex.I + exponent (pos s+pos t) z / 2 =
      exponent (pos s) (z+pos t) / 2 + exponent (pos t) z / 2 := by
    unfold exponent
    push_cast
    linear_combination h/2
  unfold multiplier
  unfold exponent at he
  rw [phase_add,pos_add,mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add,he,Complex.exp_add]
  ring

theorem seam_ne (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) : seam θ L H j w ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [seam_norm]; exact (Real.exp_pos _).ne')

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem compose_seam (θ : Twist) (i j : Site) (z : ℂ) :
    seam θ L H (i+j) z =
    seam θ L H i (z+offset (2*L) H j) * seam θ L H j z := by
  let k : Cell L H := (0,0)
  rw [← seam_common θ k, ← seam_common θ k, ← seam_common θ k,
    show turn L H (i+j) = turn L H i + turn L H j by simp [turn,mul_add],
    compose_multiplier,offset,← pos_turn]

def Rule (L H : ℕ) (θ : Twist) (f : ℂ → ℂ) (j : Site) :=
  ∀ z, f (z+offset (2*L) H j) = seam θ L H j z * f z

theorem generated_rule {θ : Twist} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hx : Rule L H θ f (1,0)) (hy : Rule L H θ f (0,1)) : Sheet L H θ f := by
  have hz : Rule L H θ f 0 := by
    intro z
    simp [seam,show turn L H 0 = 0 by ext <;> simp [turn],parity,pos]
  have ha (i j) (hi : Rule L H θ f i) (hj : Rule L H θ f j) : Rule L H θ f (i+j) := by
    intro z
    rw [offset_add, add_comm (offset (2*L) H i),← add_assoc,hi,hj,compose_seam,mul_assoc]
  have hn (i) (hi : Rule L H θ f i) : Rule L H θ f (-i) := by
    intro z
    have he := hi (z+offset (2*L) H (-i))
    rw [add_assoc,← offset_add, neg_add_cancel,offset_zero,add_zero] at he
    have he' := compose_seam (L := L) (H := H) θ i (-i) z
    rw [add_neg_cancel] at he'
    apply mul_left_cancel₀ (seam_ne θ L H i (z+offset (2*L) H (-i)))
    rw [← he,← mul_assoc,← he',← hz,offset_zero,add_zero]
  exact ⟨hf,fun z i => generated hz ha hn hx hy i z⟩

omit [NeZero L] [NeZero H] in
theorem primitive_factor (L H : ℕ) (j : Site) (hj : j.1*j.2 = 0) (z : ℂ) :
    seam 0 L H j z = Complex.exp (exponent (offset (2*L) H j) z / 2) := by
  rw [seam,parity_pow,show (turn L H j).1*(turn L H j).2=0 by
    simp [turn];rcases mul_eq_zero.mp hj with h|h <;> simp [h]]
  simp [exponent,offset,pos_turn]


end FCI.Bose
