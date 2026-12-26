module

public import FCI.Bose.Arc.Lanes
public import FCI.Bose.Spin.PatchCount
public import FCI.Bose.Spin.Labels

/-!
# Selected and unselected spin signals
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}
open Lanes
open Box.Motion (lane_bounds remote_gate fee_scale combined_cost price_ge ratePrice recorded_rate)
variable {r l : ℝ} {m W n N : ℕ} {w : Space L H}
   {A U V : EndC L H} {p : List ℕ}
variable {X : ι → EndC L H} {f : ι → Fin W} {ε δ τ : ℝ}

section
def atGate (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j a : Fin W) := station θ c (x i) (gate (y i) j a) (X i)

def checkedGate (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j a : Fin W) :=
  star (atGate θ c x y X i j a)*atGate θ c x y X i j a

def watch (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point) (W : ℕ)
    (X : ι → EndC L H) := ∑ i ∈ s, ∑ j : Fin W, ∑ a : Fin W, checkedGate θ c x y X i j a

def chosen (θ : Twist) (c : Cell L H) (x y : ι → Point) (X : ι → EndC L H)
    (i : ι) (j : Fin W) := station θ c (x i) (Lanes.target (y i) j) (X i)

theorem watch_value (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (X : ι → EndC L H) (w : Space L H) :
    Cooling.val (watch θ c s x y W X) w =
      ∑ i ∈ s, ∑ j : Fin W, ∑ a : Fin W, ‖atGate θ c x y X i j a w‖^2 := by
  change expectation w (watch θ c s x y W X) = _
  have hs (A : EndC L H) : expectation w (star A*A) = ‖A w‖^2 := square_val A w
  simp only [watch,checkedGate,map_sum,hs]

theorem watch_nn (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (X : ι → EndC L H) (w : Space L H) :
    0 ≤ Cooling.val (watch θ c s x y W X) w := by
  rw [watch_value]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem watch_conserves (θ : Twist) (y : ι → Point) (W : ℕ)
    (hx : ∀ i ∈ s, Spin.SqrtTail (place c (x i)) 0 r l 1 (X i)) :
    Conserves (watch θ c s x y W X).toLinearMap := by
  have he : Spin.Supported univ 0 (watch θ c s x y W X) := by
    refine .sum fun i hi => .sum fun j _ => .sum fun a _ => ?_
    exact (station_tail (u := gate (y i) j a) (hx i hi) θ).square.global
  exact he.conserves

theorem gate_kills (hk : Spin.Kills (Bose.ground L H θ N) A) (c : Cell L H) (p q : Point) :
    Spin.Kills (Bose.ground L H θ N) (station θ c p q A) := by
  let a := place c q-place c p
  intro w hw
  change translate θ a A w = 0
  have he := shift_ground (represents θ a) hw
  unfold translate
  rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,hk (shiftOp θ a w) he,map_zero]
end

section
theorem Letters.selected (h : Letters θ c s x y f r l ε δ V)
    (hx : ∀ i ∈ s, Spin.SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hw : w ∈ Bose.ground L H θ n) (hn : ‖w‖ = 1)
    (he : ε ≤ τ^2/2) (ht : τ^2*s.card ≤ ∑ i ∈ s, ‖X i w‖^2) :
    τ^2/2*s.card ≤ ∑ i ∈ s, ‖chosen θ c x y X i (f i) (V w)‖^2 := by
  have hi (i) (hi : i ∈ s) : ‖X i w‖^2 - ‖chosen θ c x y X i (f i) (V w)‖^2 ≤ ε :=
    (abs_le.mp (h.onLetter i hi hw hn _ (hx i hi))).2
  have hh := sum_le_sum hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  linarith only [hh,ht,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s.card)]

theorem Letters.row (h : Letters θ c s x y f r l ε δ V)
    {i : ι} (hi : i ∈ s) (hx : Spin.SqrtTail (place c (x i)) 0 r l 1 A)
    (hw : w ∈ Bose.ground L H θ n) (hn : ‖w‖ = 1) (hδ : 0 ≤ δ)
    (hW : W*δ ≤ 1) :
    (∑ j : Fin W, ‖station θ c (x i) (Lanes.target (y i) j) A (V w)‖^2) ≤
      (∑ j : Fin W, ∑ a : Fin W, ‖station θ c (x i) (gate (y i) j a) A w‖^2) + 2 := by
  let u (j a : Fin W) := ‖station θ c (x i) (gate (y i) j a) A w‖^2
  have he (j : Fin W) : ‖station θ c (x i) (Lanes.target (y i) j) A (V w)‖^2 ≤
      (∑ a, u j a)+δ+(if f i = j then 1 else 0) := by
    have hu : ∀ a ∈ (univ : Finset (Fin W)), 0 ≤ u j a := fun _ _ => sq_nonneg _
    by_cases hj : j = f i
    · rw [hj,ite_eq_left rfl]
      refine le_add_of_nonneg_of_le (add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hδ) ?_
      exact pow_le_one₀ (norm_nonneg _) ((Signal.norm_succ (station_tail hx θ).norm _).trans
        ((unit_vec h.unit _).trans hn).le)
    · rw [ite_eq_right (Ne.symm hj),add_zero]
      refine le_trans ?_ (add_le_add_left (single_le_sum hu (mem_univ (f i))) δ)
      have hh := (abs_le.mp (h.offLetter i hi hw hn _ hx j hj)).1
      unfold u
      linarith only [hh]
  have ht := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_ite_eq,ite_eq_left (mem_univ _)] at ht
  exact ht.trans ((add_le_add_left (add_le_add_right hW _) _).trans_eq
    (by rw [add_assoc,one_add_one_eq_two]))

theorem Letters.total (h : Letters θ c s x y f r l ε (17/(W:ℝ)^4) V)
    (hx : ∀ i ∈ s, Spin.SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hw : w ∈ Bose.ground L H θ n) (hn : ‖w‖ = 1) (hb : 32768 ≤ W)
    (hz : Cooling.val (watch θ c s x y W X) w ≤ s.card) :
    (∑ i ∈ s, ∑ j : Fin W, ‖chosen θ c x y X i j (V w)‖^2) ≤ 3*s.card := by
  have hh : (32768:ℝ) ≤ W := by exact_mod_cast hb
  have he : (W:ℝ)*(17/(W:ℝ)^4) ≤ 1 := by
    have hw' : 0 < (W:ℝ) := by linarith
    field_simp
    exact (show 17 ≤ (W:ℝ) by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have ht := sum_le_sum fun i hi => h.row hi (hx i hi) hw hn (by positivity) he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  rw [watch_value] at hz
  unfold atGate at hz
  exact ht.trans (by linarith only [hz])
end

section
theorem Routes.dimension [NeZero W] (h : Routes θ c s x y W r l ε)
    (hx : ∀ i ∈ s, Spin.SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hW : 32768 ≤ W) (hm : L*H = 2*N) (h₀ : n < N)
    (hw : w ∈ Bose.ground L H θ n) (hn : ‖w‖ = 1)
    (he : ε ≤ τ^2/2) (ht : τ^2*s.card ≤ ∑ i ∈ s, ‖X i w‖^2)
    (hz : Cooling.val (watch θ c s x y W X) w ≤ s.card) (j : ℕ) :
    (j:ℝ)/3*(τ^2/2*s.card) - Signal.fee j (Fin W)*(3*s.card) ≤
      3*((N-n:ℕ):ℝ)*log ((L:ℝ)*H) := by
  have hr (f : ι → Fin W) : ∃ v ∈ Bose.ground L H θ n, ‖v‖ = 1 ∧
      τ^2/2*s.card ≤ ∑ i ∈ s, ‖chosen θ c x y X i (f i) v‖^2 ∧
      (∑ i ∈ s, ∑ a : Fin W, ‖chosen θ c x y X i a v‖^2) ≤ 3*s.card := by
    obtain ⟨U,hu⟩ := h.2 f
    exact ⟨_,hu.ground_mem hw,(unit_vec hu.unit _).trans hn,
      hu.selected hx hw hn he ht,hu.total hx hw hn hW hz⟩
  have hd := Signal.dimension_sq (X := fun i a => chosen θ c x y X i a) j
    (fun i hi a => (station_tail (u := Lanes.target (y i) a) (hx i hi) θ).norm) hr
  have hf := hd.trans (Nat.cast_le.mpr (Spin.ground_holes θ hm h₀) :
    (Module.finrank ℂ (Bose.ground L H θ n) : ℝ) ≤ (((L*H)^(3*(N-n)):ℕ):ℝ))
  have hg := log_le_log (exp_pos _) hf
  rw [log_exp,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at hg
  exact hg
end

end FCI.Bose.Canonical.Arc
