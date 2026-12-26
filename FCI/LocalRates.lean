module

public import FCI.MomentTime
public import FCI.CommutatorForm

/-!
# One set of volume-independent constants for the relative estimates
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock Cooling

structure LocalRates where
  r : ℝ
  M : ℝ
  W : ℝ
  C : ℝ
  ν : ℝ
  pos : 0 < r
  size : 0 ≤ M
  weight : 0 ≤ W
  ceiling : 0 ≤ C
  decay : 0 < ν
  space : ν ≤ r
  time : ν ≤ 1/3200

namespace LocalRates

variable (P : LocalRates)

def r₀ := P.r/4
def D := 2*P.M^2*P.W
def shift := shiftRadius P.r₀ P.D
def cost (q : ℕ) :=
  6*transientCost P.r₀ P.D P.C * P.M * √P.W * commTotal P.ν q *
    momentTime P.ν P.shift (q+4)

theorem r₀_pos : 0 < P.r₀ := div_pos P.pos (by norm_num)
theorem D_nn : 0 ≤ P.D := mul_nonneg (by positivity) P.weight
theorem shift_pos : 0 < P.shift := zero_lt_one.trans_le (shiftRadius_ge P.r₀_pos P.D_nn)
theorem cost_nn (q : ℕ) : 0 ≤ P.cost q := by
  have ht := transientCost_pos (r := P.r₀) (D := P.D) P.ceiling
  have hm := P.size
  have hh := commTotal_nn P.ν q
  have hk := momentTime_nn P.decay P.shift_pos.le (q+4)
  unfold cost
  positivity

end LocalRates

variable {L H : ℕ} [NeZero L] [NeZero H]

structure LocalCooling (P : LocalRates) (p : Pulse (Space L H)) : Prop where
  mix : MixingData p P.r₀ P.D P.C
  jumps : Nonempty (JumpTerms p P.r P.M P.W)

def Tests (V : Submodule ℂ (Space L H)) (ν l N : ℝ) (Y : Cell L H → EndC L H) :=
  ∀ x, SqrtTail x 0 ν l N (Y x) ∧ Kills V (Y x) ∧ star (Y x) = Y x

theorem uniform_local_cooling :
    ∃ P : LocalRates, ∃ μ₀ > 0, ∃ c ≥ (1:ℝ), ∃ D > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
    ∀ t : Twist, ∃ p : Pulse (Space L H), LocalCooling P p ∧
      ∀ μ ∈ Set.Ioc 0 μ₀, Cooled p t N μ c (D/μ) := by
  obtain ⟨r,hr,M,hM,W,hW,C,hC,_,_,μ₀,hμ,c,hc,D,hD,m₀,h⟩ := uniform_mixing
  let P : LocalRates := ⟨r,M,W,C,min r (1/3200),hr,hM.le,hW,hC,
    lt_min hr (by norm_num),min_le_left ..,min_le_right ..⟩
  refine ⟨P,μ₀,hμ,c,hc,D,hD,m₀,?_⟩
  intro L H N hL hH hl hh he t
  obtain ⟨p,hj,hm,_,hp⟩ := h L H N hl hh he t
  exact ⟨p,⟨hm,hj⟩,hp⟩

end FCI.Box
