module

public import FCI.Cutoff

/-!
# A finite-box spectral interval for truncation plus perturbations

The required radius is chosen after the box and its lower gap.
This estimate alone does not give a radius common to all large boxes.
-/

@[expose] public section
noncomputable section
open Real Module Filter Topology
namespace FCI.Box
open _root_.FCI.Frame Fock Level Harmonic

variable {L H N : ℕ}

def cutPath (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ)
    (B : Module.End ℂ (Space L H)) (s : ℝ) :=
  parent L H t μ N + (s:ℂ) • (truncated L H R t μ N - parent L H t μ N + B)

theorem cutPath_zero (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) (B : Module.End ℂ (Space L H)) :
    cutPath L H R t μ N B 0 = parent L H t μ N := by simp [cutPath]

theorem cutPath_one (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) (B : Module.End ℂ (Space L H)) :
    cutPath L H R t μ N B 1 = truncated L H R t μ N + B := by
  simp only [cutPath,Complex.ofReal_one,one_smul]
  abel

theorem cutPath_charge (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ)
    {B : Module.End ℂ (Space L H)} (hb : Conserves B) (s : ℝ) :
    Conserves (cutPath L H R t μ N B s) :=
  (physical_conserves _ _ _).add ((((physical_conserves _ _ _).sub
    (physical_conserves _ _ _)).add hb).smul _)

theorem cutoff_limit (L H : ℕ) {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Tendsto (fun R : ℕ => errorScale L H R r C) atTop (𝓝 0) := by
  have hh := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  simpa [errorScale,Function.comp_def] using
    ((hh.mul_const C).const_mul (4*(L:ℝ)*H))

variable [NeZero L] [NeZero H]

theorem radius_for (L H : ℕ) [NeZero L] [NeZero H] {ε : ℝ} (he : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (t : Twist) (μ : ℝ) (N : ℕ),
      Small (truncated L H R t μ N - parent L H t μ N) ε := by
  obtain ⟨r,C,hr,_,_,hu⟩ := cutoff_all
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 ((cutoff_limit L H hr C).eventually_lt_const he)
  exact ⟨R₀,fun R h t μ N => (hu L H R t μ N).mono (hR R h).le⟩

theorem path_small {R : ℕ} {t : Twist} {μ δ : ℝ} (hd : 0 < δ)
    {B : Module.End ℂ (Space L H)} (hb : B.IsSymmetric) (he : Small B (δ/16))
    (hc : Small (truncated L H R t μ N - parent L H t μ N) (δ/16))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let W := (s:ℂ) • (truncated L H R t μ N - parent L H t μ N + B)
    W.IsSymmetric ∧ Small W (δ/8) := by
  have hp := Level.symm (parent_hermitian (L := L) (H := H) t μ N)
  refine ⟨(((truncated_symm R t μ N).sub hp).add hb).smul (Complex.conj_ofReal s),
    ((hc.add he).smul s).mono ?_⟩
  rw [abs_of_nonneg hs.1]
  nlinarith [hs.2]

/-- At fixed volume only. The endpoint has strictly finite hopping range
and the original single onsite repulsion. The perturbation bound is global. -/
theorem finite_range (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀, ∀ (t : Twist)
      (B : Module.End ℂ (Space L H)), B.IsSymmetric → Conserves B → Small B (δ/16) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := cutPath L H R t μ N B s
        Conserves K ∧ Cluster K (δ/8) (3*δ/4) ∧
        Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) K) (δ/8) (3*δ/4) ∧
        ∀ ψ : chargeSpace L H N, (compress (chargeSpace L H N) K ψ).val = K ψ.val := by
  obtain ⟨μ,δ,hμ,hd,h⟩ := finite_spectrum hm hs
  obtain ⟨R₀,hR⟩ := radius_for L H (show 0 < δ/16 by positivity)
  refine ⟨μ,δ,R₀,hμ,hd,fun R h' t B hb hn he s hu => ?_⟩
  obtain ⟨ha,hb'⟩ := path_small hd hb he (hR R h' t μ N) hu
  obtain ⟨h₁,h₂,_⟩ := h t _ _ ha hb'
  rw [show δ-2*(δ/8) = 3*δ/4 by ring] at h₁ h₂
  have h₃ := cutPath_charge R t μ N hn s
  exact ⟨h₃,h₁,h₂,canonical_action h₃⟩

end FCI.Box
