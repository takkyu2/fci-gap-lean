module

public import FCI.GuidedGap
public import FCI.FixedPath
public import FCI.ChargedBlind

/-!
# Exponential indistinguishability for a fixed-cutoff path of physical Hamiltonians
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

structure LocalBand (N : ℕ) (hr : 0 < r) (M δ η m ε : ℝ)
    (A : EndC L H) (T : Submodule ℂ (Space L H)) : Prop where
  sector : T ≤ chargeSpace L H N
  rank : finrank ℂ T = 3
  gap : ∃ c : ℝ, Gap T A c η δ
  localSum : Radius.Distributed (Radius.Scale.linear L H hr) M A
  test : Blind T m ε

namespace FixedData
variable (P : FixedData K μ δ)

def uniform (ρ a : ℝ) (m₀ : ℕ) : Prop :=
  ∀ {r ε : ℝ}, P.Tolerance r ε →
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ t : Twist, ∀ R ≥ P.data.R₀, ∀ W, BallPerturbation r ε W → ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ T : Submodule ℂ (Space L H), LocalBand N P.data.p.pos (P.data.p.base μ+1) δ
      (width P.data.b L H) (ρ*(min L H:ℕ)) (2*exp (-a*(min L H:ℕ)))
      (boundedOp (cutPath L H R t μ N W s)) T

theorem local_band : ∃ ρ > 0, ∃ a > 0, ∃ m₀ ≥ P.m₀, P.uniform ρ a m₀ := by
  let p := P.data.p
  obtain ⟨ρ,hρ,b,hb,m₁,h₁⟩ := uniform_indistinguishable K
  have hp := Radius.coarse_path P.data.f p.pos (p.base_nn μ) hρ
  obtain ⟨a,ha,he⟩ := Radius.amplify_disk p.pos P.data.gap
    (add_nonneg (p.base_nn μ) zero_le_one) (show 0 < ρ/256 by positivity)
  have he' : ∀ᶠ m : ℝ in atTop, exp (-b*m) ≤ 1/64 :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hb))).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨m₂,h₂⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (hp.and (he.and he')))
  refine ⟨ρ/256/16,by positivity,a,ha,max P.m₀ (max m₁ m₂),le_max_left ..,?_⟩
  intro r ε ht L H N _ _ hm hk hn t R hR W hW s hs
  obtain ⟨hm₀,hm₁,hm₂⟩ := (max_le_iff.mp hm).imp_right max_le_iff.mp
  obtain ⟨h₃,h₄,h₅⟩ := h₂ _ hm₂
  obtain ⟨a',ε',hg⟩ := P.data.guide (P.size.trans hm₀) hk hn (P.holes L H N hm₀ hk hn t)
    hR (ht L H W hW)
  have hu := track_unit P.data.f hg.path.hk hg.path.hw s
  have hrk := (carried_rank hu _).trans hg.readable.rank
  obtain ⟨c,hg'⟩ := hg.resolved (P.initial hm₀ hk hn).1 hs
  have hco := Radius.Coarse.transport (R := ρ*(min L H:ℕ)) (T := ground L H t N) hu
    (fun x B hB => (h₁ L H N hm₁ hk hn t x B hB).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₅]) (norm_nonneg B)))
    (h₃ hg.path hs)
  have hd := hg.path.ramp_budget hs
  have heq : boundedOp (cutPath L H R t μ N W s) = Flow.ramp (boundedOp (parent L H t μ N))
      (boundedOp (truncated L H R t μ N - parent L H t μ N + W)) s := by
    rw [Flow.ramp,← Complex.coe_smul]
    rfl
  rw [heq]
  exact ⟨_,hg.charged s,hrk,⟨c,hg'⟩,hd,h₄ hd hg' hrk hco⟩

end FixedData

end FCI.Box
