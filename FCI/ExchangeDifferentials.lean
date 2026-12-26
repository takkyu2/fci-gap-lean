module

public import FCI.Polarized

/-!
# Two derivatives of the polarized overlap

The first variable is conjugated in the scalar kernel. The term 1/3 is
the mixed derivative of the center factor.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {P Q F : ℂ → E} {p q : E} {u : ℂ}

theorem ket {g : ℂ → E} {w : E} {x : ℂ} (v : E) (h : HasDerivAt g w x) :
    HasDerivAt (fun z => ⟪v,g z⟫_ℂ) ⟪v,w⟫_ℂ x :=
  (innerSL ℂ v).hasFDerivAt.comp_hasDerivAt x h

theorem bra {g : ℂ → E} {w : E} {x : ℂ} (v : E) (h : HasDerivAt g w x) :
    HasDerivAt (fun z => ⟪g (conj z),v⟫_ℂ) ⟪w,v⟫_ℂ (conj x) := by
  simpa only [Function.comp_def,inner_conj_symm] using! (ket v h).conj_conj

def covDeriv (F : ℂ → E) (u : ℂ) := deriv F u + (2/3*conj u) • F u

def center (u a b : ℂ) := Complex.exp (a * (2*u+b)/3)

def Splits (u : ℂ) (P Q F : ℂ → E) :=
  ∀ a b, ⟪P a,Q b⟫_ℂ = center u (conj a) b * ⟪F (-a),F (u-b)⟫_ℂ

theorem Splits.right (h : Splits u P Q F) (hf : Differentiable ℂ F)
    (hq : HasDerivAt Q q 0) (a : ℂ) :
    ⟪P a,q-conj u • Q 0⟫_ℂ = center u (conj a) 0 *
      ((conj a/3-conj u)*⟪F (-a),F u⟫_ℂ - ⟪F (-a),deriv F u⟫_ℂ) := by
  have hc : HasDerivAt (center u (conj a)) (center u (conj a) 0 * (conj a / 3)) 0 := by
    simpa only [mul_one] using! ((((hasDerivAt_id' (0:ℂ)).const_add (2*u)).const_mul
      (conj a)).div_const 3).cexp
  have hd : HasDerivAt (fun b => F (u-b)) (-deriv F u) 0 := by
    simpa only [sub_zero,neg_smul,one_smul] using!
      ((hf (u-0)).hasDerivAt.scomp (0:ℂ) ((hasDerivAt_id' 0).const_sub u))
  have hk := ket (P a) hq
  simp_rw [h a] at hk
  have he := hk.unique (hc.mul (ket (F (-a)) hd))
  rw [inner_sub_right,inner_smul_right,h,sub_zero,he,sub_zero,inner_neg_right]
  ring

theorem Splits.both (h : Splits u P Q F) (hf : Differentiable ℂ F)
    (hp : HasDerivAt P p u) (hq : HasDerivAt Q q 0) :
    ⟪p,q-conj u • Q 0⟫_ℂ + ⟪P u,Q 0⟫_ℂ = center u (conj u) 0 *
      ((4/3:ℂ)*⟪F (-u),F u⟫_ℂ + ⟪covDeriv F (-u),covDeriv F u⟫_ℂ) := by
  have hd : HasDerivAt (fun a => F (-a)) (-deriv F (-u)) u := by
    simpa only [neg_smul,one_smul] using! ((hf (-u)).hasDerivAt.scomp u (hasDerivAt_id' u).neg)
  have hc : HasDerivAt (fun a => center u a 0) (center u (conj u) 0 * (2*u/3)) (conj u) := by
    simpa only [center,one_mul,add_zero] using!
      (((hasDerivAt_id' (conj u)).mul_const (2*u+0)).div_const 3).cexp
  have hh := bra (q-conj u • Q 0) hp
  simp_rw [h.right hf hq,starRingEnd_self_apply] at hh
  have he := hh.unique (hc.mul (((((hasDerivAt_id' (conj u)).div_const 3).sub_const
    (conj u)).mul (bra (F u) hd)).sub (bra (deriv F u) hd)))
  rw [he,h]
  simp only [covDeriv,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    map_neg,map_mul,map_div₀,map_ofNat,starRingEnd_self_apply,inner_neg_left,sub_zero]
  ring

end FCI.Hol
