module

public import FCI.FluxBulk

/-!
# Choosing a common time window for the small and large disks
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

def propagation (r M δ R : ℝ) (n : ℕ) :=
  exp (4*r*(R/16))*volumeSum (r/2)*
    exp ((Radius.speed (volumeSum (r/2)) M+1)*(n*duration δ)-(r/2)*R)

theorem propagation_eq (r M δ R : ℝ) (n : ℕ) :
    propagation r M δ R n = volumeSum (r/2) *
      exp ((Radius.speed (volumeSum (r/2)) M+1)*(n*duration δ)-(r/4)*R) := by
  rw [propagation,mul_comm (exp _),mul_assoc,← exp_add]
  congr 2
  ring

theorem propagation_anti (hr' : 0 < r) (h : R ≤ ℓ) :
    propagation r M δ ℓ n ≤ propagation r M δ R n := by
  rw [propagation_eq,propagation_eq]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))) (volumeSum_pos _)

theorem propagation_time (hr' : 0 < r) (hm : 0 ≤ M) (hd : 0 < δ)
    (h : propagation r M δ R n ≤ 1) : n*duration δ ≤ (r/4)*R := by
  have hv : 1 ≤ volumeSum (r/2) := by
    have he := (volumeSum_finite (half_pos hr')).le_tsum (0 : _root_.FCI.Frame.Site) (fun _ _ => (exp_pos _).le)
    simpa [volumeSum] using! he
  rw [propagation_eq] at h
  have hi := sub_nonpos.mp (exp_le_one_iff.mp
    ((le_mul_of_one_le_left (exp_pos _).le hv).trans h))
  have ht := duration_pos hd
  exact (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (by unfold Radius.speed; positivity))).trans hi

theorem window (hr' : 0 < r) (hm : 0 ≤ M) (hd : 0 < δ) (hρ : 0 < ρ) (hb : 0 < b) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop, ∃ n : ℕ,
      (1:ℝ)/4^n ≤ exp (-a*m) ∧ exp (-a*m) ≤ 1 ∧ exp (-b*m) ≤ exp (-a*m) ∧
      n*duration δ ≤ (r/4)*(ρ*m) ∧ propagation r M δ (ρ*m) n ≤ exp (-a*m) := by
  obtain ⟨u,hu,hw⟩ := mean_scale hr' hd hm hρ (volumeSum (r/2))
  refine ⟨min u b,lt_min hu hb,?_⟩
  filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with m h hs
  obtain ⟨n,hn,he⟩ := h
  have ht : propagation r M δ (ρ*m) n ≤ 1/4^n := by
    rw [propagation,show ρ*m/16 = ρ/16*m by ring]
    exact hn
  have h₁ : (1:ℝ)/4^n ≤ exp (-(min u b)*m) := by
    refine le_trans ?_ (he.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hs)))
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have h₂ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (lt_min hu hb).le) hs)
  exact ⟨n,h₁,h₂,exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (min_le_right ..)) hs),propagation_time hr' hm hd (ht.trans (h₁.trans h₂)),ht.trans h₁⟩

end Flux
end FCI.Box
