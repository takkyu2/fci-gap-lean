module

public import FCI.Bose.Pour.Score

/-!
# Improving the energy comparison by an increment independent of the previous constant
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}
open Canonical (spinHigh spinCost)
variable {k C ε : ℝ}

theorem RefillData.trial [NeZero L] [NeZero H] (a : RefillData P U t N L H)
    (hn : Enough U n) (hf : Fits n L H) :
    Trial (a.drive n) (signed N) (test U t) (spinHigh t) (sense U t) (score U n t)
      share (scoreLimit P U) (budget P U * (n:ℝ)⁻¹) := by
  refine ⟨a.minimum n,fun v => ?_,fun v => (a.energy_le hn v).1,
    fun v => (a.energy_le hn v).2,fun v => (abs_le.mp (a.score_change hn hf v)).1⟩
  unfold score
  linarith only [a.charge hn.base.pos v]

def slopeSize (P : Envelope) (U : Finset ℂ) := share/(1+scoreLimit P U)
def step (P : Envelope) (U : Finset ℂ) := slopeSize P U * share/2

theorem size_pos (P : Envelope) (U : Finset ℂ) : 0 < slopeSize P U :=
  div_pos share_pos (add_pos_of_pos_of_nonneg zero_lt_one (scoreLimit_nn ..))

theorem step_pos (P : Envelope) (U : Finset ℂ) : 0 < step P U :=
  half_pos (mul_pos (size_pos ..) share_pos)

theorem price_le (P : Envelope) (U : Finset ℂ) :
    slopeSize P U * scoreLimit P U ≤ share := by
  have h := scoreLimit_nn P U
  rw [slopeSize,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [share_pos]

theorem choose_scale (P : Envelope) (U : Finset ℂ) (C k : ℝ) :
    ∃ n, Enough U n ∧
      slopeSize P U * ((C+(step P U-k))*(budget P U * (n:ℝ)⁻¹)) ≤ step P U := by
  obtain ⟨m,hm⟩ := enough U
  have hp := step_pos P U
  obtain ⟨n,hn⟩ := exists_nat_gt (slopeSize P U * (C+(step P U-k)) * budget P U/step P U)
  have hh := hm (m+n) (by omega)
  refine ⟨m+n,hh,?_⟩
  have hl := hh.base.pos
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (step P U)]
  exact ((div_lt_iff₀ hp).mp hn).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le)

def Stage (U : Finset ℂ) (k : ℝ) :=
  ∃ C > (0:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
    m ≤ L → m ≤ H → ∀ (N : ℕ), L*H = 2*N → 3 ≤ N →
      ∀ (t : Twist) (v : Space L H), k * test U t v ≤ signed N v + C * spinHigh t v

theorem Cover.initial (h : Cover U) : ∃ k, Stage U k := by
  obtain ⟨s,hs,m,hm⟩ := Canonical.spin_charge
  refine ⟨-(8*ratio+1)/s,1,zero_lt_one,m,fun L H _ _ hL hH N he hn t v => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hs.1]
  linarith only [hm L H hL hH N he (by omega) t v,h.test_bound t v,
    mul_nonneg hs.1.le (high_nn t v)]

theorem Stage.advance (hs : Stage U k) (h : Cover U) (hp : Controls P U) (hk : k ≤ 0) :
    Stage U (k+step P U) := by
  obtain ⟨C,hC,m,hm⟩ := hs
  obtain ⟨n,hn,hε⟩ := choose_scale P U C k
  obtain ⟨d,hd⟩ := exists_nat_gt (2*Grid.radius n)
  obtain ⟨K,hK,hg⟩ := h.earned hn
  have ha := size_pos P U
  have ht := step_pos P U
  refine ⟨C+slopeSize P U*K+2*step P U,by positivity,m+d+3,
    fun L H _ _ hL hH N he hN t v => ?_⟩
  have hf : Fits n L H := ⟨by omega,by omega,hd.trans_le (Nat.cast_le.mpr (by omega)),
    hd.trans_le (Nat.cast_le.mpr (by omega))⟩
  have a : RefillData P U t N L H := ⟨hp,he,hN⟩
  have hi := (a.trial hn hf).improve (Form.signed N) (test_form U t) (high_form t)
    (score_reg hf U t) (fun _ => sense_nn ..) (fun _ => test_nn ..) hC.le hk ha ht
    (price_le P U) hε (hm L H (by omega) (by omega) N he hN t) (hg hf t) v
  unfold test step at hi ⊢
  linarith only [hi]

theorem Cover.positive (h : Cover U) : ∃ k > (0:ℝ), Stage U k := by
  obtain ⟨k,hk⟩ := h.initial
  obtain ⟨P,hp⟩ := controls U
  by_contra! hh
  have ht (n : ℕ) : Stage U (k+n*step P U) := by
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have hn : k+n*step P U ≤ 0 := le_of_not_gt fun he => hh _ he ih
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.advance h hp hn
  obtain ⟨n,hn⟩ := exists_nat_gt (-k/step P U)
  exact hh _ (by linarith [(div_lt_iff₀ (step_pos P U)).mp hn]) (ht n)

end FCI.Bose.Pour
