module

public import FCI.Score

/-!
# Choosing the physical tests before the volume

The large error constant in the charge estimate is selected only after
the error tolerance, with the tilt and increment independent of both.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Grid Refill

variable {P : Envelope} {U : Finset ℂ} {t : Twist} {b : Scan}
    {A m L H N n : ℕ} {ε k η C : ℝ}

def Envelope.tilt (P : Envelope) (U : Finset ℂ) := reserve / (1+P.scoreCost U)
def Envelope.increment (P : Envelope) (U : Finset ℂ) := P.tilt U * reserve

theorem Envelope.tilt_pos (P : Envelope) (U : Finset ℂ) : 0 < P.tilt U :=
  div_pos reserve_pos (add_pos_of_pos_of_nonneg zero_lt_one (P.score_nn _))

theorem Envelope.inc_pos (P : Envelope) (U : Finset ℂ) : 0 < P.increment U :=
  mul_pos (P.tilt_pos _) reserve_pos

theorem Envelope.tilt_le (P : Envelope) (U : Finset ℂ) :
    P.tilt U * P.scoreCost U ≤ reserve := by
  have hp := P.score_nn U
  rw [tilt,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [reserve_pos]

theorem Envelope.tolerate (P : Envelope) (U : Finset ℂ) (he : 0 < ε) :
    ∃ n, Large U n ∧ P.energyCost U * (n:ℝ)⁻¹ ≤ ε := by
  obtain ⟨m,hm⟩ := large_radii U
  obtain ⟨u,hu⟩ := exists_nat_gt (P.energyCost U / ε)
  have hn := hm (m+u) (by omega)
  have hp := hn.pos
  refine ⟨m+u,hn,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact ((div_lt_iff₀ he).mp hu).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he.le)

theorem Region.eventual_fits (n : ℕ) : ∃ m₀, ∀ {A m L H N}, m₀ ≤ m → Region A m L H N →
    Fits n L H := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*radius n)
  refine ⟨d+3,fun {_ _ _ _ _} hm hw => ?_⟩
  have hs := hw.size
  exact ⟨by omega,by omega,hd.trans_le (Nat.cast_le.mpr (by omega)),
    hd.trans_le (Nat.cast_le.mpr (by omega))⟩

theorem Firing.test [NeZero L] [NeZero H] (a : Firing P U b t N L H)
    (hn : Large U n) (hf : Fits n L H) (he : P.energyCost U * (n:ℝ)⁻¹ ≤ ε) :
    Test (a.drive n) (signed N) (meter U t) (stageCost U b t) (sense U b t) (score U b n t)
      reserve (P.scoreCost U) ε := by
  refine ⟨a.minimum n,fun v => ?_,fun v => ?_,fun v => ?_,
    fun v => (abs_le.mp (a.score_change hn hf v)).1⟩
  · unfold score
    linarith only [a.charge hn.pos v]
  · exact (a.meter_le hn v).trans (mul_le_mul_of_nonneg_right he (meter_nn ..))
  · exact (a.stage_le hn v).trans (mul_le_mul_of_nonneg_right he (meter_nn ..))

theorem Net.earned (h : Net U) (b : Scan) (hn : Large U n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H), reserve * sense U b t v ≤
        score U b n t v + K * stageCost U b t v := by
  obtain ⟨C,hC,hc⟩ := h.net_gain b hn
  have hr := radius_pos hn.pos
  refine ⟨((radius n)^2)⁻¹ * C,by positivity,fun {L H} _ _ hf t v => ?_⟩
  have ht := hc hf t v
  rw [score,reserve]
  field_simp
  linarith only [ht]

def StageBound (A : ℕ) (U : Finset ℂ) (b : Scan) (k : ℝ) :=
  ∃ C > (0:ℝ), ∃ m₀, ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
    Region A m L H N → ∀ t (v : Space L H), k * meter U t v ≤ signed N v + C * stageCost U b t v

theorem StageBound.earn (hold : StageBound A U b k) (h : Net U) (hp : Calibrated P U)
    (hk : k ≤ 0) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∃ m₀, ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      Region A m L H N → ∀ t (v : Space L H),
        k * meter U t v + P.increment U * sense U b t v ≤
          signed N v + C * stageCost U b t v + η * meter U t v := by
  obtain ⟨C,hc,m₀,hm⟩ := hold
  have ha := P.tilt_pos U
  have hd : 0 < C+(η-k) := by linarith
  let ε := η / (P.tilt U * (C+(η-k)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : P.tilt U * ((C+(η-k))*ε) ≤ η := by
    unfold ε
    exact le_of_eq (by field_simp)
  obtain ⟨n,hn,hε⟩ := P.tolerate U he
  obtain ⟨m₁,hf⟩ := Region.eventual_fits n
  obtain ⟨K,hK,hk'⟩ := h.earned b hn
  refine ⟨C+P.tilt U*K,by positivity,max m₀ m₁,?_⟩
  intro m hm' L H N hL hH hw t v
  have fit := hf (le_of_max_le_right hm') hw
  have a : Firing P U b t N L H := ⟨hp,hw.filling,hw.large⟩
  exact (a.test hn fit hε).improve (signed_reg N) (meter_reg U t) (stage_reg U b t)
    (score_reg fit U b t) (fun v => sense_nn ..) (fun v => meter_nn ..) hc.le hk ha hη
    (P.tilt_le U) he' (hm m (le_of_max_le_left hm') L H N hw t) (hk' fit t) v

end FCI.Box
