module

public import FCI.SeamHit

/-!
# One family of cooling maps for cross-twist probes, independent of the test
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box.Mesh
open Cooling Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist} {P : LocalRates} {r C c : ℝ}

structure Shield (P : LocalRates) (r C c : ℝ) (L H : ℕ) [NeZero L] [NeZero H]
    (t : Twist) where
  p : Pulse (Space L H)
  mix : MixingData p P.r₀ P.D P.C
  relax : Relaxation p t (1/400) c
  j : JumpTerms p P.r P.M P.W
  probe : ∀ {x : Cell L H} {m ε : ℝ}, 1 ≤ m → Clear x (P.reach*m+m+m) →
    C*exp (-r*m) ≤ ε → ∀ (s : Twist) (n : ℕ), NearDark j x m ε (ground L H s n)

theorem shields :
    ∃ T : LocalRates, ∃ r > 0, ∃ C ≥ (0:ℝ), ∃ c : ℝ, ∃ m₀ : ℕ,
    ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
    ∀ t : Twist, Nonempty (Shield T r C c L H t) := by
  obtain ⟨R,hR,B,hB,K,_,m₀,h⟩ := cooling
  obtain ⟨P,hP⟩ := instrument
  obtain ⟨D,hD,hd⟩ := aux_upper
  obtain ⟨r,hr,C,hC,hc⟩ := seam_hit
  have hm := P.Mpos
  let T : LocalRates := ⟨P.r,1*exp (P.r*B)*P.M^4,6*2^⌈K⌉₊*volumeSum (P.r/4),
    D,min P.r (1/3200),P.pos,by positivity,mul_nonneg (by positivity) (volumeSum_pos _),
    hD,lt_min P.pos (by norm_num),min_le_left ..,min_le_right ..⟩
  have hb := zero_le_one.trans (hR.trans hB)
  have hM : 1 ≤ T.M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le le_rfl (one_le_exp_iff.mpr (mul_nonneg P.pos.le hb)))
    (one_le_pow₀ P.Mge)
  refine ⟨T,r,hr,C,hC,400*(K+2),m₀,?_⟩
  intro L H hL hH hl hh t
  obtain ⟨b,hf,ha⟩ := h L H hl hh t
  let j := b.terms hb hP
  refine ⟨⟨b.channel,⟨T.r₀_pos,T.D_nn,ha.gapped hf (by norm_num) (by norm_num),
    ⟨hD,fun v => by rw [b.rate_val]; exact hd t v⟩,j.light⟩,ha,j,?_⟩⟩
  intro x m ε hm' hx he s n v hv i hi
  change b.Idx at i
  have hy : Clear i.1 m := hx.near (zero_le_one.trans hm') hi
  have he' := hc hy t s i.2.1 ((b.atoms i.1 i.2.1).inside i.2.2.1) v.val v.property hv
  exact ((b.wash i.1).contract i.2.2.2 _).trans (he'.trans
    (he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans (he'.trans he)) hM)))

end FCI.Box.Mesh
