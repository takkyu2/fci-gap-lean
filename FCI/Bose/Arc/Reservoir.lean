module

public import FCI.Bose.Arc.Alternative
public import FCI.Bose.Arc.Exterior
public import FCI.DenseGeometry
public import FCI.Bose.Spin.Blind

/-!
# Choosing a half-filled square and its cooled state
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc.Dense
open Box Cooling Fock Screen Routing
open Box.Patch (embed orb guardLoss range_choice Stretches stretch)
open Box.Motion (place natural project_point grid_apart spacing spacing_sq guard_size ratePrice price_ge)
open Box.Dense (Host sizes dimensions embedding retain)
set_option exponentiation.threshold 12000

section
variable {B W D j : ℕ} {τ : ℝ}
theorem host (hb : 32768 ≤ B) (hj : B = 2^j) (ht : 36/τ^2 ≤ (B:ℝ)) (hp : 0 < τ) :
    ∃ W D J : ℕ, 0 < D ∧ D*D = 2*J ∧ Host B W D j τ := by
  let W := B^2
  let D := 384*(W^2)^1024
  have h : 0 < B := by omega
  have hW : 0 < W := by unfold W; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨W,D,192*(W^2)^1024*D,hD,?_,rfl,hb,?_,?_,?_,?_⟩
  · unfold D; ring
  · exact ⟨by positivity,by unfold D; omega,by unfold D; omega⟩
  · by_contra! hz
    obtain rfl : j = 0 := by omega
    norm_num at hj
    omega
  · have hs : D ≤ B^4097 := by
      unfold D W
      rw [← pow_mul,← pow_mul,pow_succ' B 4096]
      exact Nat.mul_le_mul_right _ (by omega)
    have hx : (D:ℝ)*D ≤ ((2:ℝ)^j)^8194 := by
      exact_mod_cast (Nat.mul_le_mul hs hs).trans_eq (show B^4097*B^4097 = ((2:ℕ)^j)^8194 by
        rw [← pow_add,hj])
    have hh := log_le_log (by positivity : 0 < (D:ℝ)*D) hx
    rw [log_pow,log_pow] at hh
    norm_num at hh
    have hi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) j),
      Nat.cast_nonneg (α := ℝ) j]
  · have hj' : (2:ℝ)^j = B := by exact_mod_cast hj.symm
    rw [Signal.fee,Fintype.card_fin,hj',show W = B^2 from rfl,Nat.cast_pow]
    rw [div_le_iff₀ (by positivity)] at ht
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg B)]
end

section
variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}

structure Bath (R : Spin.Patch.Resources) (W J : ℕ) (τ : ℝ) (p : Spin.Station D D) [NeZero D] : Prop where
  cooled : Spin.Cooled p 0 J R.μ R.c R.C
  data : Spin.SignalData R.P p 0 J R.P.ν W
  small : attenuation R.P.ν (√(2*(D+(D:ℝ))))*12 ≤ 48*τ

theorem uniform_bath (R : Spin.Patch.Resources) (ht : 0 < τ) :
    ∃ m : ℕ, ∀ {W D J : ℕ} [NeZero D], m ≤ W → W^2 ≤ D → D*D = 2*J →
    ∃ p : Spin.Station D D, Bath R W J τ p := by
  obtain ⟨ρ,hr,e,he,m₁,h₁⟩ := Spin.uniform_blind 1
  obtain ⟨m₂,h₂⟩ := exists_nat_ge (max (1/ρ) (max (4/e^2) (τ⁻¹/R.P.ν)))
  refine ⟨1+R.m₀+m₁+m₂,?_⟩
  intro W D J _ hw hd hm
  have hl : W ≤ D := le_trans (le_self_pow₀ (by omega : 1 ≤ W) (by decide : (2:ℕ) ≠ 0)) hd
  have h₃ := h₂.trans (Nat.cast_le.mpr (show m₂ ≤ W by omega))
  obtain ⟨hf,hg,hk⟩ := show 1/ρ ≤ W ∧ 4/e^2 ≤ W ∧ τ⁻¹/R.P.ν ≤ W by
    simpa only [max_le_iff] using h₃
  obtain ⟨p,hp,hc⟩ := R.cool D D J (by omega) (by omega) hm 0
  have hv : (W:ℝ)^2 ≤ D := by exact_mod_cast hd
  have hy : (W:ℝ) ≤ ρ*D := by
    have hu := (div_le_iff₀ hr).mp hf
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg W),
      mul_le_mul_of_nonneg_left hv hr.le]
  have hz : √(2*(D+(D:ℝ))) ≤ e*D := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hu := (div_le_iff₀ (by positivity : 0 < e^2)).mp (hg.trans (Nat.cast_le.mpr hl))
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg D)]
  have hu : exp (-e*D) ≤ attenuation R.P.ν (√(2*(D+(D:ℝ)))) := by
    have hv := R.P.time
    rw [attenuation,exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg ((mul_le_of_le_one_left (sqrt_nonneg _) (by linarith)).trans hz)
  refine ⟨p,hc,⟨hm,hp,hc.twist,?_,R.P.decay,R.P.time⟩,?_⟩
  · have hi := h₁ D D J (by omega) (by simp) hm 0
    rw [min_self] at hi
    intro x X hX hs v hv
    exact (hi x X (hX.mono (sites_mono (inside_mono hy x))) hs v hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (sq_nonneg _))
  · have hd' : (W:ℝ) ≤ √(2*(D+(D:ℝ))) := le_sqrt_of_sq_le (by linarith)
    have hx := (div_le_iff₀ R.P.decay).mp hk
    have hi := mul_le_mul_of_nonneg_left hd' R.P.decay.le
    have hn : τ⁻¹ ≤ exp (R.P.ν*√(2*(D+(D:ℝ)))) := by
      linarith only [hx,hi,add_one_le_exp (R.P.ν*√(2*(D+(D:ℝ))))]
    rw [attenuation,neg_mul,exp_neg]
    have hh := one_div_le_one_div_of_le (inv_pos.mpr ht) hn
    rw [one_div,one_div,inv_inv] at hh
    linarith
end
theorem ground_unit {L H N : ℕ} [NeZero L] [NeZero H] (hm : L*H = 2*N) (t : Twist) :
    ∃ v ∈ Bose.ground L H t N, ‖v‖ = 1 := by
  have : Nontrivial (Bose.ground L H t N) :=
    Module.finrank_pos_iff.mp (by rw [Bose.ground_two hm]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : Bose.ground L H t N)
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  refine ⟨(‖x.val‖⁻¹:ℂ) • x.val,(Bose.ground L H t N).smul_mem _ x.property,?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (norm_pos_iff.mpr hn),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]


end FCI.Bose.Canonical.Arc.Dense
