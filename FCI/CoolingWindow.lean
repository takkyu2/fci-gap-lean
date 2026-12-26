module

public import FCI.LocalTest

/-!
# Choice of the testing radius and decay exponents
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Screen Fock Cooling

def speed (r D : ℝ) := 2*(2*(D*volumeSum r)+1)/r
def window (r D m t : ℝ) := m + speed r D*(t+1)
def areaFactor (r D : ℝ) := 98 * (1+3200*speed r D)^2
def edgeFactor (r : ℝ) := 49*volumeSum (r/2)
def timeFactor (t : ℝ) := exp (-(t/1600))

variable {r D t m s : ℝ}

theorem speed_nn (hr : 0 < r) (hd : 0 ≤ D) : 0 ≤ speed r D := by
  have := volumeSum_pos r
  unfold speed
  positivity

theorem timeFactor_pos (t : ℝ) : 0 < timeFactor t := exp_pos _
theorem areaFactor_nn (r D : ℝ) : 0 ≤ areaFactor r D := by unfold areaFactor; positivity
theorem edgeFactor_nn (r : ℝ) : 0 ≤ edgeFactor r :=
  mul_nonneg (by norm_num) (volumeSum_pos _)

theorem window_ge (hr : 0 < r) (hd : 0 ≤ D) (ht : 0 ≤ t) (m : ℝ) :
    m ≤ window r D m t :=
  le_add_of_nonneg_right (mul_nonneg (speed_nn hr hd) (by positivity))

theorem window_cone (hr : 0 < r) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hs : s ≤ t+1) (m : ℝ) :
    cone r D m (window r D m t) s ≤ edgeFactor r * m^2 * timeFactor t := by
  rw [cone,edgeFactor,timeFactor,mul_right_comm 49]
  have hi := volumeSum_pos (r/2)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [window,add_sub_cancel_left,speed]
  have he := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*(D*volumeSum r) from mul_nonneg (by norm_num) (mul_nonneg hd (volumeSum_pos r)))
  have eq : r/2*(2*(2*(D*volumeSum r)+1)/r*(t+1)) = (2*(D*volumeSum r)+1)*(t+1) := by
    field_simp
  rw [eq]
  linarith

theorem window_le (hr : 0 < r) (hd : 0 ≤ D) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    window r D m t ≤ m * (1+3200*speed r D) * exp (t/3200) := by
  have h := speed_nn hr hd
  have he := Real.add_one_le_exp (t/3200)
  have hn := le_trans zero_le_one hm
  have hx : t+1 ≤ 3200 * exp (t/3200) := by linarith only [he]
  have hz := mul_le_mul_of_nonneg_left hx h
  have ha := mul_le_mul_of_nonneg_right hm (mul_nonneg h (by positivity : 0 ≤ 3200*exp (t/3200)))
  unfold window
  linarith only [hz,ha,le_mul_of_one_le_right hn (one_le_exp_iff.mpr
    (by positivity : 0 ≤ t/3200))]

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem window_cost (hr : 0 < r) (hd : 0 ≤ D) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (u : Cell L H) :
    exp (-((1/400)/2*t)) * (sites (inside u (window r D m t))).card ≤
      areaFactor r D * m^2 * timeFactor t := by
  have hw := hm.trans (window_ge hr hd ht m)
  have he : ((sites (inside u (window r D m t))).card:ℝ) ≤
      98*(m * (1+3200*speed r D) * exp (t/3200))^2 := by
    simp only [sites,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [inside_card u hw,pow_le_pow_left₀ (zero_le_one.trans hw)
      (window_le hr hd hm ht) 2]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_
  have hh : exp (-((1/400)/2*t)) * exp (t/3200)^2 = timeFactor t := by
    rw [sq,← exp_add,← exp_add,timeFactor]
    ring_nf
  rw [areaFactor,← hh]
  ring

end FCI.Box
