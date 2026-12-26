module

public import FCI.ProbeCut

/-!
# A common locality window for a physical test and its terminal lift
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Screen Fock Cooling

def LocalRates.reach (P : LocalRates) := 1+2*speed P.r₀ P.D
def LocalRates.leak (P : LocalRates) := edgeFactor P.r₀ + mixCost P.r₀ P.D P.C

theorem LocalRates.reach_ge (P : LocalRates) : 1 ≤ P.reach :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (speed_nn P.r₀_pos P.D_nn))

theorem LocalRates.leak_nn (P : LocalRates) : 0 ≤ P.leak :=
  add_nonneg (edgeFactor_nn _) (mixCost_nn _ _ P.ceiling)

namespace Mesh
variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {P : LocalRates}
  {m ε : ℝ} {p : Pulse (Space L H)} {A : EndC L H}

structure Test (x : Cell L H) (m : ℝ) (A : EndC L H) : Prop where
  size : 1 ≤ m
  localOp : Supported (sites (inside x m)) 0 A
  norm : ‖A‖ ≤ 1
  symm : star A = A

theorem Test.localize (h : Test x m A) (b : MixingData p P.r₀ P.D P.C)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) m) :
    ∃ B : EndC L H, Supported (sites (inside x (P.reach*m))) 0 B ∧ ‖B‖ ≤ 1 ∧
      ‖p.run s A-B‖ ≤ edgeFactor P.r₀ * m^2 * timeFactor m := by
  have hm := zero_le_one.trans h.size
  obtain ⟨B,hb,hb',he⟩ := b.light x m h.size _ h.localOp _
    (window_ge b.pos b.nn hm m) s hs.1
  have hw : window P.r₀ P.D m m ≤ P.reach*m := by
    rw [window,LocalRates.reach]
    linarith only [mul_le_mul_of_nonneg_left h.size (speed_nn b.pos b.nn)]
  refine ⟨B,hb.mono (sites_mono (inside_mono hw x)),hb'.trans h.norm,he.trans ?_⟩
  have hn := edgeFactor_nn P.r₀
  have ht := timeFactor_pos m
  exact (mul_le_mul_of_nonneg_left (window_cone b.pos b.nn hm (hs.2.trans
    (le_add_of_nonneg_right zero_le_one)) m) (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) h.norm)

theorem Test.mix (h : Test x m A) (b : MixingData p P.r₀ P.D P.C) :
    ‖p.run m A - p.terminal A‖ ≤ mixCost P.r₀ P.D P.C * m^2 * timeFactor m := by
  refine (b.mix x m h.size _ h.localOp m (zero_le_one.trans h.size)).trans
    (mul_le_mul_of_nonneg_right ?_ (timeFactor_pos _).le)
  exact mul_le_of_le_one_right (mul_nonneg (mixCost_nn _ _ b.rate.nn) (sq_nonneg _)) h.norm

theorem Test.lift (h : Test x m A) (b : MixingData p P.r₀ P.D P.C)
    (he : P.leak*m^2*timeFactor m ≤ ε) :
    ∃ B : EndC L H, Supported (sites (inside x (P.reach*m))) 0 B ∧ ‖B‖ ≤ 1 ∧
      ‖p.terminal A-B‖ ≤ ε := by
  obtain ⟨B,hb,hb',hd⟩ := h.localize b (Set.right_mem_Icc.mpr (zero_le_one.trans h.size))
  refine ⟨B,hb,hb',(norm_sub_le_norm_sub_add_norm_sub _ (p.run m A) _).trans ?_⟩
  rw [norm_sub_rev]
  exact (add_le_add (h.mix b) hd).trans ((by unfold LocalRates.leak; ring : _ = P.leak*m^2*timeFactor m).le.trans he)

end Mesh
end FCI.Box
