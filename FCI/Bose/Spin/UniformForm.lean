module

public import FCI.Bose.Spin.UniformHoles
public import FCI.Relative
public import FCI.FlowFloor

/-!
# A spin form bound at any prescribed positive tail exponent
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Bridge
variable {L H : ℕ} [NeZero L] [NeZero H]

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist}
    {ν a l M μ b : ℝ} {p : Pulse (Space L H)} {P : LocalRates} {q : ℕ}
    {V : Submodule ℂ (Space L H)} {v : Space L H}

theorem SqrtTail.slower {x : Cell L H} {d : ℤ} {A : EndC L H}
    (h : SqrtTail x d ν l M A) (ha : 0 < a) (he : a ≤ ν) : SqrtTail x d a l M A := by
  refine ⟨ha,h.one,h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,hi⟩ := h.approx z hz
  exact ⟨Y,hy,hi.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg he) (sub_nonneg.mpr hz))) h.nn)⟩

theorem FormBound.faster (h : FormBound V a q v b) (ha : 0 < a) (he : a ≤ ν) :
    FormBound V ν q v b :=
  fun _ _ _ hy => h _ _ _ fun x => ⟨(hy x).1.slower ha he,(hy x).2⟩
end

section
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}
open Canonical (spinCost spinCost_zero)
variable {ψ : Space L H}
open Cap (design)
open Relax (flow Filt Chamber rates)
variable {Y : Cell L H → EndC L H} {F : Cell L H → Relax.Action L H}

variable {C Z μ : ℝ}

def boundAt (P : LocalRates) (q : ℕ) (Z C : ℝ) :=
  2 * (holeFactor P.ν (q+8)*Z*lossCost C) + P.overhead q * C

theorem boundAt_nn (P : LocalRates) (q : ℕ) (hz : 0 ≤ Z) (hc : 1 ≤ C) : 0 ≤ boundAt P q Z C := by
  have := P.overhead_nn q
  have := holeFactor_nn P.decay (q+8)
  have := lossCost_pos hc
  have := zero_le_one.trans hc
  unfold boundAt
  positivity

theorem Ready.bound_at {P : LocalRates} (hp : Relax.LocalCooling P (flow L H t)) (h : Ready L H N t C) (hq : 10 ≤ q)
    (hz : 0 ≤ Z) (ht : HoleTest L H N t (q+8) Z) (ψ : Space L H) :
    FormBound (Bose.ground L H t N) P.ν q ψ
      (boundAt P q Z C * Bose.penalty L H N t ψ) := by
  have hf := holeFactor_nn P.decay (q+8)
  have hc := lossCost_pos h.pos
  have he := Bose.penalty_nonneg N t ψ
  have hb := h.terminal hz ht P.decay ψ
  apply read_form
  refine (hp.absorb (quiet t N) hq (by positivity) hb).mono ?_
  rw [rate_spin,boundAt,add_mul,mul_assoc 2,mul_assoc (P.overhead q),mul_assoc _ (lossCost C)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.spin ψ) (P.overhead_nn q))

theorem Ready.hard_at {P : LocalRates} (hp : Relax.LocalCooling P (flow L H t)) (h : Ready L H N t C) (hq : 10 ≤ q)
    (hz : 0 ≤ Z) (ht : HoleTest L H N t (q+8) Z)
    (hμ : 0 < μ) (hc : ∀ v, μ*Bose.penalty L H N t v ≤ energy (hard L H t μ N) v)
    (ψ : Space L H) : FormBound (Bose.ground L H t N) P.ν q ψ
      (boundAt P q Z C / μ * energy (hard L H t μ N) ψ) := by
  apply (h.bound_at hp hq hz ht ψ).mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc ψ) (div_nonneg (boundAt_nn P q hz h.pos) hμ.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hμ.ne']
end

def Relative (V : Submodule ℂ (Space L H)) (t : Twist) (N : ℕ)
    (μ ν : ℝ) (q : ℕ) (C : ℝ) :=
  ∀ v, FormBound V ν q v (C * energy (hard L H t μ N) v)

theorem uniform_form {q : ℕ} (hq : 2048*2051 ≤ q) :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ K ≥ (1:ℝ), ∃ m : ℕ, ∀ ν > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
      L*H = 2*N → ∀ μ ∈ Set.Ioc 0 μ₀, ∀ t : Twist,
      Flow.Floor (Bose.ground L H t N) (μ*d) (boundedOp (hard L H t μ N)) ∧
      Relative (Bose.ground L H t N) t N μ ν q (C/μ) := by
  obtain ⟨μ₀,d,hμ,hd,i,hi⟩ := Bose.uniform_gap
  obtain ⟨B,hB,j,hj⟩ := uniform_ready
  refine ⟨μ₀,d/2,hμ,half_pos hd,fun K hk => ?_⟩
  obtain ⟨Z,hZ,k,hk'⟩ := uniform_holes hk hq
  refine ⟨i+j+k+3,fun ν hν => ?_⟩
  let P := Relax.rates.reduce ν hν
  refine ⟨boundAt P q Z B,boundAt_nn P _ hZ hB,?_⟩
  intro L H N _ _ hm hK hN μ hu t
  obtain ⟨hl,hh⟩ := le_min_iff.mp hm
  have hn : 3 ≤ N := by
    have := Nat.mul_le_mul (show 3 ≤ L by omega) (show 3 ≤ H by omega)
    omega
  have h := hj L H (by omega) (by omega) N hN hn t
  obtain ⟨he,hg,_,hf,hc⟩ := hi L H (by omega) (by omega) N hN hn μ hu t
  have hc' := Relax.cooling h.hl h.hh t
  have hp : Relax.LocalCooling P (Relax.flow L H t) := ⟨hc'.mix,hc'.jumps⟩
  have hz := hk' L H N (by omega) hK hN t
  refine ⟨⟨mul_pos hu.1 (half_pos hd),by rw [Motion.bAdj,hard_hermitian],he,?_,?_⟩,
    fun v => (h.hard_at hp (by omega) hZ hz hu.1 hc v).faster P.decay (min_le_right ..)⟩
  · intro v hv
    rw [← hg] at hv
    exact hv
  · intro v hv
    rw [show 2*(μ*(d/2)) = μ*d by ring]
    exact hf v hv

end FCI.Bose.Spin
