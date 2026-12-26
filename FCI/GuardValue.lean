module

public import FCI.LaneRecord
public import FCI.GuardFinal

/-!
# A uniform upper bound for the entire exterior observable on a cooled patch
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {D : ℕ}

namespace Motion

open Matrix
variable [NeZero D] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell D D}

variable {θ} {r l : ℝ} {m W n N : ℕ} {w : Space D D}
   {A U V : EndC D D} {p : List ℕ}

open Lanes

variable {X : ι → EndC D D} {f : ι → Fin W} {ε δ τ : ℝ}

open Patch
variable {L H : ℕ} {g : Cell L H ↪ Cell D D} {v : Space L H} {p : Pulse (Space D D)}
  {P : LocalRates} {μ k C M : ℝ}

theorem watch_final (a : Fibres (orb g)) (h : LocalCooling P p)
    (hb : Cooled p θ N μ k C) (hf : Fits D D (W^2)) (hW : 32768 ≤ W)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hg : w ∈ ground D D θ N)
    (hs : ∀ u, ∃ d, InBox (Routing.span W) d ∧ g u = place c d)
    (hy : ∀ i ∈ s, InBox (Routing.span W) (y i))
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 P.ν l 1 (X i))
    (hk : ∀ i ∈ s, Kills (ground D D θ N) (X i))
    (hr : l+P.shift ≤ W/2)
    (hm : 0 ≤ M) (ht : M*(W:ℝ)^2*guardLoss P W ≤ τ) :
    M*finalValue (a.replace v w) p (watch θ c s x y W X) ≤ τ*s.card := by
  have h₁ (i : ι) (hi : i ∈ s) (j d : Fin W) :
      finalValue (a.replace v w) p (checkedGate θ c x y X i j d) ≤ guardLoss P W := by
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
  simp only [watch,fun u Y => final_total u Y hb.gap (a.replace v w)]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact (mul_le_mul_of_nonneg_left hh hm).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))

theorem guard_size (P : LocalRates) (M : ℝ) (ht : 0 < τ) :
    ∃ W₀ : ℕ, ∀ W ≥ W₀, M*(W:ℝ)^2*guardLoss P W ≤ τ := by
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp (Mesh.poly_exp (M*6*P.sensorCost/τ) 6
    (half_pos P.decay))
  obtain ⟨W₀,hW⟩ := exists_nat_ge a
  refine ⟨W₀,fun W hw => ?_⟩
  have hh := ha W (hW.trans (Nat.cast_le.mpr hw))
  rw [guardLoss,attenuation,neg_mul,exp_neg,show P.ν*(W/2) = (P.ν/2)*W by ring]
  field_simp at hh ⊢
  linarith only [hh]

end Motion
end FCI.Box
