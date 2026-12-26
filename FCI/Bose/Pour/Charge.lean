module

public import FCI.Bose.Pour.Minimum
public import FCI.Bose.Pour.Earning

/-!
# The exact two-particle cost of a fired detector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Hol
variable {f g : State ι → ℝ} {u v : State ι}

theorem Form.count (B : Finset ι) : Form (countIn B) :=
  Form.sum (w := fun i v => ‖ann i v‖^2) B fun _ _ => Form.op _

theorem charge_slope (v u : State ι) :
    slope (countIn univ) v u = ip (charge ι v) u := by
  have h : ip v (charge ι u) = ip (charge ι v) u := by
    have hc : LinearMap.adjoint (charge ι) = charge ι := by
      rw [charge,dΓ_adj,Matrix.conjTranspose_one]
    rw [ip,← LinearMap.adjoint_inner_left,hc,ip]
  rw [slope,count_energy,count_energy]
  change (ip (v+u) (charge ι (v+u)) - ip (v-u) (charge ι (v-u)))/4 = _
  simp only [ip,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,Complex.add_re,Complex.sub_re]
  have hh := ip_swap u (charge ι v)
  unfold ip at h hh
  linarith only [h,hh]

theorem row_charge (a : ι → ℂ) (v : State ι) :
    Bose.row a (charge ι v) = charge ι (Bose.row a v) + Bose.row a v := by
  simp only [Bose.row_apply,map_sum,map_smul,lower_charge,smul_add,sum_add_distrib]

open Box
variable {L H N : ℕ}

theorem clicked (t : Twist) (x : Cell L H) (c : ℂ) (v : Space L H) :
    click t x c (charge _ v) = charge _ (field t v x c) + field t v x c + field t v x c := by
  simp only [field,click,wave,LinearMap.comp_apply,row_charge,map_add]

theorem Form.signed (N : ℕ) : Form (Box.signed (L := L) (H := H) N) := by
  have he : Box.signed (L := L) (H := H) N =
      (N:ℝ) • (fun v => ‖v‖^2) - countIn univ := funext (signed_eq N)
  rw [he]
  exact (Form.norm.smul _).sub (Form.count _)

theorem shot_charge (t : Twist) (x : Cell L H) (c : ℂ) (S : Finset (Cell L H))
    {a : Space L H} (ha : ‖a‖ = 1) (hc : (S.card:ℝ)/2 ≤ countIn (sites S) a)
    (v : Space L H) : shot (click t x c) (sites S) a (signed N) v ≤
      -gain S (field t v x c) := by
  have he : signed (L := L) (H := H) N =
      (N:ℝ) • (fun v => ‖v‖^2) - countIn univ := funext (signed_eq N)
  let W := click t x c
  have hn : slope (fun w => ‖w‖^2) v (LinearMap.adjoint W (W v)) = ‖W v‖^2 := by
    rw [show slope (fun w => ‖w‖^2) v (LinearMap.adjoint W (W v)) =
      ip v (LinearMap.adjoint W (W v)) from slope_op LinearMap.id _ _,
      ip,LinearMap.adjoint_inner_right,← ip_self]
    rfl
  have hu : slope (countIn univ) v (LinearMap.adjoint W (W v)) =
      countIn univ (W v) + 2*‖W v‖^2 := by
    rw [charge_slope,ip,LinearMap.adjoint_inner_right,show W (charge _ v) =
        charge _ (W v) + W v + W v from clicked t x c v,
      inner_add_left,inner_add_left,Complex.add_re,Complex.add_re,count_energy]
    change ip (charge _ (W v)) (W v) + ip (W v) (W v) + ip (W v) (W v) =
      ip (W v) (charge _ (W v)) + _
    rw [ip_self,ip_swap (charge _ _),two_mul,add_assoc]
  rw [he,shot_apply,slope_sub,slope_smul,hn,hu]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,crossPatch_norm,
    crossPatch_count,ha,one_pow,mul_one]
  unfold gain field W
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg ‖click t x c v‖),
    partition_count (sites S) (click t x c v)]

end FCI.Bose.Pour
