module

public import FCI.SiteBudget

/-!
# One density repulsion and the full Fock chemical potential
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

theorem series_site (hr : 0 < r) (ha : Supported (sites ({x} : Finset (Cell L H))) 0 A)
    (he : ‖A‖ ≤ M) : Series (fast L H hr) x M A := by
  have hl : ({x} : Finset (Cell L H)) ⊆ (fast L H hr).region x 0 :=
    singleton_subset_iff.mpr (inside_center le_rfl x)
  refine (Series.atom (d := fast L H hr) (x := x) le_rfl (ha.mono (sites_mono hl))).mono ?_
  rwa [mul_zero,exp_zero,mul_one]

theorem series_occ (hr : 0 < r) (x : Cell L H) (i : Fin 2) :
    Series (fast L H hr) x 1 (boundedOp (occ (x,i))) :=
  series_site hr (bilinear_support (mem_singleton_self _) (mem_singleton_self _) i i)
    (bilinear_bound ..)

theorem distribute_repulsion (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) :
    Distributed (fast L H hr) 1 (boundedOp (repulsion (Cell L H))) := by
  let Y (x : Cell L H) (i : Fin 2) := bilinear (x,i) (x,i)
  refine ⟨fun x => Y x 0 * Y x 1,fun x => ?_,?_⟩
  · have hs (i) : Supported (sites ({x} : Finset (Cell L H))) 0 (Y x i) :=
      bilinear_support (mem_singleton_self _) (mem_singleton_self _) i i
    refine series_site hr ((hs 0).mul (hs 1)) ((norm_mul_le ..).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (bilinear_bound ..)).trans (bilinear_bound ..)
  · apply ContinuousLinearMap.ext
    intro v
    change _ = repulsion (Cell L H) v
    rw [sum_apply,repulsion,LinearMap.sum_apply]
    rfl

theorem distribute_charge (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) :
    Distributed (fast L H hr) 2 (boundedOp (charge (Orb (Cell L H)))) := by
  refine ⟨fun x => ∑ i, boundedOp (occ (x,i)),fun x => ?_,?_⟩
  · have he := Radius.Series.sum (s := univ) (fun i _ => series_occ hr x i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using he
  · apply ContinuousLinearMap.ext
    intro v
    have hh : charge (Orb (Cell L H)) v = ∑ i, occ i v := by
      simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
    change _ = charge (Orb (Cell L H)) v
    rw [hh]
    simp only [sum_apply,Fintype.sum_prod_type]
    rfl

theorem distribute_offset (hr : 0 < r) (hm : L*H = 3*N) :
    Distributed (fast L H hr) 1 ((N:ℂ) • (1 : EndC L H)) := by
  have he : ‖(1 : EndC L H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
  refine ⟨fun _ => ((3:ℂ)⁻¹) • (1 : EndC L H),fun x => series_site hr
    ((Supported.one _).smul _) ?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_ofNat]
    exact (mul_le_of_le_one_right (by norm_num) he).trans (by norm_num)
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hm,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul,Nat.cast_ofNat,
      mul_right_comm, mul_inv_cancel₀ (by norm_num : (3:ℂ) ≠ 0),one_mul]

theorem distribute_debt (hr : 0 < r) (hm : L*H = 3*N) :
    Distributed (fast L H hr) 3
      (boundedOp (charge (Orb (Cell L H)) - (N:ℂ) • LinearMap.id)) := by
  have he := (distribute_charge L H hr).add (distribute_offset hr hm).neg
  rw [← sub_eq_add_neg,show (2:ℝ)+1 = 3 by norm_num] at he
  exact he

end FCI.Box
