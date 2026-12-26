module

public import FCI.Bose.Spin.HoleTest

/-!
# Physical ground states and tests on the capped space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Bridge
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}
open Canonical (spinCost spinCost_zero)
variable {ψ : Space L H}
open Cap (design)
open Relax (flow Filt Chamber rates)
variable {Y : Cell L H → EndC L H} {F : Cell L H → Relax.Action L H}

def liftSpace (V : Submodule ℂ (Space L H)) : Submodule ℂ (Chamber L H) := V.map (Bridge.put _)

theorem quiet (t : Twist) (N : ℕ) :
    Relax.Quiet (flow L H t) (liftSpace (Bose.ground L H t N)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := (Submodule.mem_map.mp hw)
  have hd : Bose.Dark t N v := hv
  rw [Relax.rate_eq,Filt.stationary_iff]
  exact ⟨v,rfl,spinCost_zero.mpr ⟨hd.low,hd.pair⟩⟩

omit [NeZero L] [NeZero H] in
theorem val_read (X : Relax.Action L H) (ψ : Space L H) :
    Cooling.val (Bridge.read X) ψ = Cooling.val X (Bridge.put _ ψ) :=
  congrArg Complex.re (read_inner X ψ ψ)

omit [NeZero L] [NeZero H] in
theorem val_encode (A : EndC L H) (ψ : Space L H) :
    Cooling.val (encode A) (Bridge.put _ ψ) = Cooling.val A ψ := by
  rw [← val_read,read_encode]

theorem rate_spin (t : Twist) (ψ : Space L H) :
    Cooling.val (flow L H t).rate (Bridge.put _ ψ) = spinCost t ψ := by
  rw [Relax.rate_eq,Filt.rate_val]
  exact Cap.fee_spin ..

theorem read_tests (h : Relax.Tests (liftSpace V) ν l M F) :
    Tests V ν l M (fun x => Bridge.read (F x)) := by
  intro x
  refine ⟨read_tail (h x).1,?_,by rw [← read_star,(h x).2.2]⟩
  intro v hv
  have hm : Bridge.put _ v ∈ liftSpace V := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  rw [read_apply,(h x).2.1 _ hm,map_zero]

theorem encode_tests (h : Tests V ν l M Y) :
    Relax.Tests (liftSpace V) ν l M (fun x => encode (Y x)) := by
  intro x
  refine ⟨(h x).1.encode,?_,by rw [← encode_star,(h x).2.2]⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
  rw [encode_put,(h x).2.1 _ hv,map_zero]

theorem read_form (h : Relax.FormBound (liftSpace V) ν q (Bridge.put _ ψ) b) :
    FormBound V ν q ψ b := by
  intro l M Y hy
  simpa only [val_encode] using h _ _ _ (encode_tests hy)

theorem defect_limit (hl : design.minimum ≤ L) (hh : design.minimum ≤ H)
    (hm : L*H = 2*N) (hs : 2 ≤ N)
    (ha : Conserves (Bridge.read X).toLinearMap) (hd : DefectBound t N (Bridge.read X) b)
    (hb : 0 ≤ b) (ψ : Space L H) :
    |(flow L H t).limit X (Bridge.put _ ψ)| ≤ b*(Box.signed N ψ+Filt.costBound*spinCost t ψ) := by
  have hg := Relax.gapped hl hh t
  have hu : (flow L H t).limit (Loss.deficits _ _ N) (Bridge.put _ ψ) ≤
      Box.signed N ψ+Filt.costBound*spinCost t ψ := by
    rw [Relax.limit_eq]
    exact sub_le_iff_le_add'.mp (Loss.charge_limit (p:=design) hl hh t N ψ).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hb)
  rw [← hg.scale]
  apply hg.abs_compare
  intro v hv
  rw [Relax.rate_eq,Filt.stationary_iff] at hv
  obtain ⟨w,rfl,hw⟩ := hv
  rw [val_smul,Loss.spin_deficits]
  exact (congrArg abs (val_read X w).symm).le.trans (hd.kernel hm hs ha hw)

end FCI.Bose.Spin
