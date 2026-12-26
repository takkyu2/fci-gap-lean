module

public import FCI.LiftCAR

/-!
# The upper-band charge and the integrated pair operator
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

variable {L H : ℕ}

def high (L H : ℕ) (t : Twist) := dΓ (1-lower L H t)
def pairOp (L H : ℕ) (t : Twist) := ∑ x : Cell L H, piece t x none

theorem hit_single (t : Twist) (x : Cell L H) (i : Fin 2) (z : ℂ) (v : Space L H) :
    hit t x (some i) z v = mode ((1-lower L H t) (x,i)) v := rfl

theorem hit_pair (t : Twist) (x : Cell L H) (z : ℂ) (v : Space L H) :
    hit t x none z v = probe .two t v x z := rfl

theorem pair_mode (t : Twist) (x : Cell L H) (z : ℂ) (f : Orb (Cell L H) → ℂ)
    (v : Space L H) : hit t x none z (mode f v) = mode f (hit t x none z v) := by
  let A := mode (jetRow t x z 0)
  let B := mode (jetRow t x z 1)
  change A (B (mode f v)) = mode f (A (B v))
  unfold A B
  rw [mode_mode _ f,map_neg,mode_mode (jetRow t x z 0) f,neg_neg]

theorem piece_single (t : Twist) (x : Cell L H) (i : Fin 2) (v w : Space L H) :
    ⟪v,piece t x (some i) w⟫_ℂ =
      ⟪mode ((1-lower L H t) (x,i)) v,mode ((1-lower L H t) (x,i)) w⟫_ℂ := by
  simp only [piece_inner,hit_single,intensity,setIntegral_const,area,Nat.cast_one,
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

theorem high_symm [NeZero L] [NeZero H] (t : Twist) : (high L H t).IsSymmetric :=
  Level.symm (by rw [high,dΓ_adj,(lower_proj t).compl.symm])

theorem pair_symm (t : Twist) : (pairOp L H t).IsSymmetric := by
  intro v w
  simp only [pairOp,LinearMap.sum_apply,inner_sum,sum_inner,piece_symm t _ _ v w]

variable [NeZero L] [NeZero H]

theorem aux_decompose (t : Twist) : auxOp L H t = pairOp L H t + high L H t := by
  apply LinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  simp only [auxOp,localOp,pairOp,LinearMap.sum_apply,LinearMap.add_apply,inner_sum,
    Fintype.sum_option,inner_add_right,sum_add_distrib,piece_single,high,(lower_proj t).compl.inner]
  exact congrArg (_ + ·) (Fintype.sum_prod_type (fun i =>
    ⟪mode ((1-lower L H t) i) v,mode ((1-lower L H t) i) w⟫_ℂ)).symm

theorem pair_energy (t : Twist) (v : Space L H) : energy (pairOp L H t) v = contact t v := by
  have h := aux_energy t v
  rw [aux_decompose,energy,LinearMap.add_apply,inner_add_right,Complex.add_re,aux,add_comm] at h
  exact add_left_cancel h

theorem global_high (t : Twist) (v : Space L H) (z : ℂ) :
    Jets.pair (row t) (high L H t v) z = high L H t (Jets.pair (row t) v z) := by
  have h₀ : (fun p : Orb (Cell L H) => row t p z) ᵥ* (1-lower L H t) = 0 :=
    funext fun p => congrFun (upper_scalar t p) z
  have h₁ : (fun p : Orb (Cell L H) => deriv (row t p) z) ᵥ* (1-lower L H t) = 0 := by
    funext p
    have he := scalar_deriv t (fun i => (1-lower L H t) i p) z
    rw [upper_scalar,deriv_zero] at he
    exact he.symm
  have hz : mode (0 : Orb (Cell L H) → ℂ) = 0 := by simp [mode]
  simp only [Jets.pair,w₂,jets,iteratedDeriv_zero,iteratedDeriv_one,high,mode_lift,
    h₀,h₁,hz,LinearMap.zero_apply,add_zero]

theorem hit_global (t : Twist) (x : Cell L H) (z : ℂ) (v : Space L H) :
    Jets.pair (row t) v (z+Z (loc x)) =
      bridge t (0 : Cell L H) (loc x) z ^ 2 • hit t x none z v := by
  have h := probe_shift t (0 : Cell L H) (loc x) z .two v
  rw [land,cellOf_loc,zero_add] at h
  rw [← show localRow t (0 : Cell L H) = row t from funext (local_origin t)]
  exact h

theorem hit_high (t : Twist) (x : Cell L H) (z : ℂ) (v : Space L H) :
    hit t x none z (high L H t v) = high L H t (hit t x none z v) := by
  have hb : bridge t (0 : Cell L H) (loc x) z ≠ 0 :=
    norm_pos_iff.mp (by rw [bridge_norm]; positivity)
  have he := global_high t v (z+Z (loc x))
  rw [hit_global,hit_global,map_smul] at he
  exact smul_right_injective _ (pow_ne_zero 2 hb) he

end FCI.Box
