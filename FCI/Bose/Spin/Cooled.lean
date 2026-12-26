module

public import FCI.Bose.Spin.Sample
public import FCI.Bose.UniformGap
public import FCI.BathCost

/-!
# Initial cooling rate and terminal charge controlled by one hard-core energy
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

variable {p : Station L H} {c C μ : ℝ}

theorem debt_test (t : Twist) (L H N : ℕ) :
    DefectBound t N (costOp L H N) 1 := by
  intro n hn v hv
  rw [costOp_val,signed_sector N (show Bose.Dark t n v from hv).sector,one_mul]
  exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn)) (sq_nonneg _)) |>.le

structure Cooled (p : Station L H) (t : Twist) (N : ℕ) (μ c C : ℝ) : Prop where
  twist : p.t = t
  ready : Ready L H N t c
  nn : ∀ v, 0 ≤ energy (hard L H t μ N) v
  joint : ∀ v, Cooling.val p.rate v + p.limit (costOp L H N) v ≤ C * energy (hard L H t μ N) v

theorem Cooled.filling (h : Cooled p t N μ c C) : L*H = 2*N := h.ready.filling

theorem Cooled.dark (h : Cooled p t N μ c C) (v : Space L H) (hv : v ∈ Bose.ground L H t n) :
    spinCost p.t v = 0 := by rw [h.twist]; exact cost_dark hv

theorem Cooled.loss (h : Cooled p t N μ c C) (v : Space L H) : 0 ≤ p.limit (costOp L H N) v := by
  refine (abs_nonneg _).trans (p.abs_compare (A := costOp L H N) ?_ v)
  intro w hw
  rw [h.twist] at hw
  have hd := (debt_test t L H N).kernel h.filling (by have := h.ready.size; omega)
    (debt_conserves L H N) hw
  rwa [one_mul,← costOp_val] at hd

theorem Ready.joint (h : Ready L H N p.t c)
    (hμ : 0 < μ) (he : ∀ v, μ*Bose.penalty L H N p.t v ≤ energy (hard L H p.t μ N) v)
    (v : Space L H) :
    Cooling.val p.rate v + p.limit (costOp L H N) v ≤
      ((c+lossCost c)/μ)*energy (hard L H p.t μ N) v := by
  have hd := debt_test p.t L H N
  have hb := defect_limit (X := encode (costOp L H N)) h.hl h.hh h.filling
    (by have := h.size; omega)
    (by rw [read_encode]; exact debt_conserves L H N)
    (by rw [read_encode]; exact hd) zero_le_one v
  rw [one_mul] at hb
  have hn : 0 ≤ (c+lossCost c)/μ := div_nonneg (add_nonneg (zero_le_one.trans h.pos)
    (lossCost_pos h.pos).le) hμ.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he v) hn)
  rw [← mul_assoc,div_mul_cancel₀ _ hμ.ne',add_mul,p.rate_val]
  exact add_le_add (h.spin _) ((le_abs_self _).trans (hb.trans (h.loss v)))

theorem uniform_cooling :
    ∃ μ > 0, ∃ c ≥ (1:ℝ), ∃ C > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 2*N →
      ∀ s : Twist, ∃ p : Station L H, LocalCooling rates p ∧ Cooled p s N μ c C := by
  obtain ⟨μ,_,hp,_,m,hm⟩ := Bose.uniform_gap
  obtain ⟨c,hc,k,hk⟩ := uniform_ready
  have := lossCost_pos hc
  refine ⟨μ,hp,c,hc,(c+lossCost c)/μ,by positivity,m+k+3,?_⟩
  intro L H N _ _ hl hh he s
  have hn : 3 ≤ N := by
    have := Nat.mul_le_mul (show 3 ≤ L by omega) (show 3 ≤ H by omega)
    omega
  have h := hk L H (by omega) (by omega) N he hn s
  have hg := hm L H (by omega) (by omega) N he hn μ ⟨hp,le_rfl⟩ s
  let p : Station L H := ⟨s,h.hl,h.hh⟩
  exact ⟨p,Relax.cooling h.hl h.hh s,rfl,h,hg.1,Ready.joint (p:=p) h hp hg.2.2.2.2⟩

end FCI.Bose.Spin
