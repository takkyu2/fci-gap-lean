module

public import FCI.Bose.Arc.Record
public import FCI.GuardValue

/-!
# Controlling terminal spin signals outside the inserted rectangle
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing Box.Patch
open _root_.FCI.Frame
open Bridge (read_encode)
open Spin (Station read_tail)
set_option exponentiation.threshold 4096
open scoped Fin.CommRing

section
variable {L H D J : ℕ} [NeZero D] {g : Cell L H ↪ Cell D D}
    {t : Twist} {v : Space L H} {w : Space D D} {b : Spin.Station D D}
    {P : LocalRates} {l R μ c C : ℝ} {A : EndC D D} {x : Cell D D}

theorem terminal_square (h : Spin.LocalCooling P b) (ha : Spin.SqrtTail x 0 P.ν l 1 A) :
    Spin.SqrtTail x 0 P.ν (l+P.shift) (3*P.sensorCost*l^4) (b.terminal (star A*A)) := by
  have ht := h.mix.transient_tail P.time ha.square.encode (le_refl 0)
  rw [add_zero,attenuation,mul_zero,exp_zero,mul_one] at ht
  have ht' := read_tail ht
  rw [Pulse.transient,Pulse.initial,one_apply_eq_self,map_sub,read_encode] at ht'
  change Spin.SqrtTail x 0 P.ν (l+P.shift) _ (star A*A - b.terminal (star A*A)) at ht'
  have hh := (ha.square.mono (le_add_of_nonneg_right P.shift_pos.le) le_rfl).sub ht'
  rw [sub_sub_cancel] at hh
  refine hh.mono le_rfl ?_
  unfold LocalRates.sensorCost
  linarith only [one_le_pow₀ ha.one (n := 4)]
end

section
variable {L H D J : ℕ} [NeZero D] {g : Cell L H ↪ Cell D D}
    {t : Twist} {v : Space L H} {w : Space D D} {b : Spin.Station D D}
    {P : LocalRates} {l R μ c C : ℝ} {A : EndC D D} {x : Cell D D}

theorem exterior (a : Spin.Fibres (orb g)) (h : Spin.LocalCooling P b) (hb : Spin.Cooled b t J μ c C)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hg : w ∈ Bose.ground D D t J)
    (ha : Spin.SqrtTail x 0 P.ν l 1 A) (hk : Spin.Kills (Bose.ground D D t J) A)
    (hr : l+P.shift ≤ R/2)
    (hd : ∀ i, R^2 < sep x (g i)) :
    Spin.finalValue (a.replace v w) b (star A*A) ≤ guardLoss P R := by
  have hh : 1 ≤ l := ha.one
  have hl : 0 ≤ l := zero_le_one.trans hh
  have hr' : l+P.shift ≤ R := by linarith [P.shift_pos]
  obtain ⟨Y,hy,he⟩ := (terminal_square h ha).approx R hr'
  have hs : Disjoint (sites (inside x (R^2))) (univ.map (orb g)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_map.mp hj
    exact (hd u).not_ge (mem_filter.mp (mem_product.mp hi).1).2
  let q := Spin.Patch.changeOf a hv hw
  have hf := (le_abs_self _).trans (q.bound (b.terminal (star A*A) - Y))
  rw [map_sub,q.away hy hs,sub_zero] at hf
  have ho : b.terminal (star A*A) w = 0 := b.terminal_kill (hb.dark w hg)
    (by rw [mul_apply_eq_comp,hk w hg,map_zero])
  have hi : q.φ (b.terminal (star A*A)) = Spin.finalValue (a.replace v w) b (star A*A) := by
    rw [Spin.Patch.change_value,show Cooling.val (b.terminal (star A*A)) w = 0 by
      rw [Cooling.val,ho,inner_zero_right,Complex.zero_re],sub_zero]
    exact sum_congr rfl fun _ _ => b.terminal_val _ _
  rw [hi] at hf
  have hu := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  refine hf.trans (hu.trans ?_)
  rw [guardLoss,← mul_assoc,← mul_assoc,show 2*(3*P.sensorCost) = 6*P.sensorCost by ring]
  have hs' := P.sensorCost_pos
  exact mul_le_mul (by gcongr; linarith [P.shift_pos])
    (attenuation_mono P.decay.le (by linarith)) (attenuation_pos ..).le (by positivity)
end

section
variable {D : ℕ}


open Matrix
variable [NeZero D] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell D D}

variable {r l : ℝ} {m W n N : ℕ} {w : Space D D}
   {A U V : EndC D D} {p : List ℕ}

open Lanes

variable {X : ι → EndC D D} {f : ι → Fin W} {ε δ τ : ℝ}

open Box.Patch
open Box.Motion (place remote_support)
variable {L H : ℕ} {g : Cell L H ↪ Cell D D} {v : Space L H} {p : Spin.Station D D}
  {P : LocalRates} {μ k C M : ℝ}

theorem watch_final (a : Spin.Fibres (orb g)) (h : Spin.LocalCooling P p)
    (hb : Spin.Cooled p θ N μ k C) (hf : Motion.Fits D D (W^2)) (hW : 32768 ≤ W)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hg : w ∈ Bose.ground D D θ N)
    (hs : ∀ u, ∃ d, InBox (Routing.span W) d ∧ g u = place c d)
    (hy : ∀ i ∈ s, InBox (Routing.span W) (y i))
    (hx : ∀ i ∈ s, Spin.SqrtTail (place c (x i)) 0 P.ν l 1 (X i))
    (hk : ∀ i ∈ s, Spin.Kills (Bose.ground D D θ N) (X i))
    (hr : l+P.shift ≤ W/2)
    (hm : 0 ≤ M) (ht : M*(W:ℝ)^2*guardLoss P W ≤ τ) :
    M*Spin.finalValue (a.replace v w) p (watch θ c s x y W X) ≤ τ*s.card := by
  have h₁ (i : ι) (hi : i ∈ s) (j d : Fin W) :
      Spin.finalValue (a.replace v w) p (checkedGate θ c x y X i j d) ≤ guardLoss P W := by
    refine exterior a h hb hv hw hg (station_tail (u := gate (y i) j d) (hx i hi) θ)
      (gate_kills (hk i hi) _ _ _) hr ?_
    intro u
    obtain ⟨e,he,hu⟩ := hs u
    rw [hu]
    have hw' : (W:ℝ) ≤ (↑(W^2:ℕ):ℝ) :=
      Nat.cast_le.mpr (le_self_pow₀ (by omega) (by decide))
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hw' 2)
      (remote_support hf hW (hy i hi) he j d c)
  have hh := sum_le_sum (fun i hi => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun d _ => h₁ i hi j d)))
  simp only [watch,fun u Y => Spin.Patch.final_total u Y p (a.replace v w)]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact (mul_le_mul_of_nonneg_left hh hm).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
end

end FCI.Bose.Canonical.Arc
