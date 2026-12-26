module

public import FCI.PulseDecay
public import FCI.BathCost

/-!
# Dissipative cooling on the actual physical space

Dissipation and loss inequalities (C2), uniform in time, volume, twist,
initial charge and aspect ratio. The Lindblad jumps include a local
removal after the detection. No limit is taken before these estimates.
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Cooling Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist} {R K B ε γ : ℝ}

def Relaxation (p : Pulse (Space L H)) (t : Twist) (a c : ℝ) :=
  (∀ v, p.rate v = auxOp L H t v) ∧
  ∀ s ≥ (0:ℝ), ∀ v (N : ℕ),
    0 ≤ val (p.run s p.rate) v ∧
    val (p.run s p.rate) v ≤ exp (-a*s)*aux t v ∧
    val (p.run s (costOp L H N)) v - signed N v ∈ Set.Icc 0 (c * aux t v)

theorem Bath.relaxes (b : Bath L H t R K B ε) (h : FarSquare L H t R γ)
    (hK : 0 ≤ K) (he : ε < γ) :
    Relaxation b.channel t (γ-ε) ((K+2)/(γ-ε)) := by
  refine ⟨b.rate_apply,fun s hs v N => ⟨b.channel.positive hs b.channel.rate_nn v,?_,?_⟩⟩
  · have hd (u) : val (b.channel.gen b.channel.rate) u ≤ -(γ-ε)*val b.channel.rate u := by
      rw [b.rate_val]
      exact b.dissipation h u
    rw [← b.rate_val]
    exact b.channel.decay hs hd v
  · have hu := b.channel.increases hs (fun w => (b.loss N w).1) v
    have hv := b.channel.cost hs (sub_pos.mpr he) (show 0 ≤ K+2 by positivity)
      b.channel.rate_nn (fun w => by rw [b.rate_val]; exact b.dissipation h w)
      (B := costOp L H N) (fun w => by rw [b.rate_val]; exact (b.loss N w).2) v
    rw [costOp_val] at hu
    rw [b.rate_val,costOp_val] at hv
    exact ⟨sub_nonneg.mpr hu,sub_le_iff_le_add'.mpr hv⟩

theorem cooling :
    ∃ R ≥ (1:ℝ), ∃ B ≥ R, ∃ K ≥ (0:ℝ), ∃ m₀ : ℕ,
      ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Twist, ∃ b : Bath L H t R K B (1/400),
        FarSquare L H t R (1/200) ∧ Relaxation b.channel t (1/400) (400*(K+2)) := by
  obtain ⟨R,hR,m₀,h⟩ := pair_square
  obtain ⟨B,hB,K,hK,hq⟩ := local_removal hR (show (0:ℝ) < 1/400 by norm_num)
  refine ⟨R,hR,B,hB,K,hK,m₀,fun L H _ _ hl hh t => ?_⟩
  have hf : FarSquare L H t R (1/200) := fun w => by
    rw [aux_decompose,LinearMap.add_apply,norm_add_sq (𝕜 := ℂ),aux]
    change _ ≤ _ + 2 * (inner ℂ (pairOp L H t w) (high L H t w)).re + _
    linarith only [retained_bound t R w,h L H hl hh t w,upper_nn t w]
  let b : Bath L H t R K B (1/400) :=
    ⟨fun x i => (atomic_exists t x i).some,fun x => (hq x).some⟩
  have hb := b.relaxes hf hK (by norm_num)
  rw [show (1:ℝ)/200 - 1/400 = 1/400 by norm_num,
    show (K+2)/(1/400) = 400*(K+2) by ring] at hb
  exact ⟨b,hf,hb⟩

end FCI.Box
