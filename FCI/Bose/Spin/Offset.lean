module

public import FCI.Bose.Spin.Hops

/-!
# Chemical offset at half filling and locality of the spin Hamiltonian
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {A : EndC L H} {r C μ M : ℝ}

theorem series_site (hr : 0 < r) (ha : Supported (sites ({x} : Finset (Cell L H))) 0 A)
    (he : ‖A‖ ≤ M) : Series (fast L H hr) x M A := by
  have hl : ({x} : Finset (Cell L H)) ⊆ (fast L H hr).region x 0 :=
    singleton_subset_iff.mpr (inside_center le_rfl x)
  refine (Series.atom (d := fast L H hr) (x := x) le_rfl (ha.mono (sites_mono hl))).mono ?_
  rwa [mul_zero,exp_zero,mul_one]

theorem series_occ (hr : 0 < r) (x : Cell L H) (i : Fin 2) :
    Series (fast L H hr) x 1 (boundedOp (occ (x,i))) := by
  rw [show boundedOp (occ (x,i)) = bilinear (x,i) (x,i) by
    apply ContinuousLinearMap.ext
    intro v
    exact (raise_lower (x,i) v).symm]
  exact series_site hr (bilinear_support (mem_singleton_self _) (mem_singleton_self _) i i)
    (bilinear_bound ..)

theorem distribute_charge (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) :
    Distributed (fast L H hr) 2 (boundedOp (charge (Orb (Cell L H)))) := by
  refine ⟨fun x => ∑ i, boundedOp (occ (x,i)),fun x => ?_,?_⟩
  · have he := Series.sum (s := univ) (fun i _ => series_occ hr x i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using he
  · apply ContinuousLinearMap.ext
    intro v
    have hh : charge (Orb (Cell L H)) v = ∑ i, occ i v := by
      simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
    change _ = charge (Orb (Cell L H)) v
    rw [hh]
    simp only [sum_apply,Fintype.sum_prod_type]
    rfl

theorem distribute_offset (hr : 0 < r) (hm : L*H = 2*N) :
    Distributed (fast L H hr) 1 ((N:ℂ) • (1 : EndC L H)) := by
  have he : ‖(1 : EndC L H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
  refine ⟨fun _ => ((2:ℂ)⁻¹) • (1 : EndC L H),fun x => series_site hr
    ((Supported.one _).smul _) ?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_ofNat]
    exact (mul_le_of_le_one_right (by norm_num) he).trans (by norm_num)
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hm,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul,Nat.cast_ofNat,
      mul_right_comm, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul]

theorem distribute_debt (hr : 0 < r) (hm : L*H = 2*N) :
    Distributed (fast L H hr) 3
      (boundedOp (charge (Orb (Cell L H)) - (N:ℂ) • LinearMap.id)) := by
  have he := (distribute_charge L H hr).add (distribute_offset hr hm).neg
  rw [← sub_eq_add_neg,show (2:ℝ)+1 = 3 by norm_num] at he
  exact he

def base (p : Short.Rate) (μ : ℝ) := 4*volumeSum p.r*p.C+|μ| * 3

theorem base_nn (p : Short.Rate) (μ : ℝ) : 0 ≤ base p μ := by
  have := volumeSum_pos p.r
  have := p.nn
  unfold base
  positivity

theorem local_parent (p : Short.Rate) (hm : L*H = 2*N) (t : Twist) (μ : ℝ) :
    Distributed (fast L H p.pos) (base p μ) (boundedOp (hard L H t μ N)) := by
  have hh := distribute_hop p.pos p.nn (p.entry_bound (L := L) (H := H) t)
  have hd := ((distribute_debt p.pos hm).mul (μ:ℂ)).neg
  rw [Complex.norm_real,Real.norm_eq_abs] at hd
  exact hh.add hd

end FCI.Bose.Spin
