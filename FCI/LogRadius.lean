module

public import FCI.IntervalHall

/-!
# Quantitative cutoffs from the common lower bound

A logarithmic radius suffices at any fixed total accuracy. The same
bounds allow exponentially small accuracy with a radius proportional
to the short side plus a logarithmic volume correction.
-/

@[expose] public section
noncomputable section
open Real Module Filter Topology
namespace FCI.Box
open Level Fock Berry

variable {L H N R : ℕ} {μ δ ε r C : ℝ}

theorem log_radius (hl : 0 < L) (hh : 0 < H) (hc : 0 < C) (he : 0 < ε)
    (hr : log (4*C) + log ((L:ℝ)*H/ε) ≤ r*R) : errorScale L H R r C ≤ ε := by
  have h := exp_le_exp.mpr hr
  rw [exp_add,exp_log (by positivity),exp_log (by positivity)] at h
  rw [errorScale,neg_mul,exp_neg]
  field_simp at h ⊢
  linarith

theorem Allowed.mono {B : Operators L H} (h : Allowed B ε) (he : ε ≤ δ) :
    Allowed B δ := by
  refine ⟨h.1,fun t => ?_⟩
  obtain ⟨hx,hy,hu,hc,hs⟩ := h.2 t
  exact ⟨hx,hy,hu,hc,hs.mono he⟩

variable [NeZero L] [NeZero H]

theorem ParentLower.sharp (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (he : 0 < ε)
    (hr : ∀ t, Small (truncated L H R t μ N - parent L H t μ N) ε)
    {B : Operators L H} (hb : Allowed B ε) {s : ℝ} (hu : s ∈ Set.Icc (0:ℝ) 1) (t : Twist) :
    let K := cutPath L H R t μ N (B t) s
    Cluster K (2*ε) (δ-4*ε) ∧ Cluster (E := ↥(chargeSpace L H N))
      (compress (chargeSpace L H N) K) (2*ε) (δ-4*ε) := by
  let W := (s:ℂ) • (truncated L H R t μ N - parent L H t μ N + B t)
  have hs' : W.IsSymmetric := (((truncated_symm R t μ N).sub
    (Level.symm (parent_hermitian t μ N))).add (hb.2 t).2.2.1).smul (Complex.conj_ofReal _)
  have he' : Small W (2*ε) := by
    apply (((hr t).add (hb.2 t).2.2.2.2).smul s).mono
    rw [abs_of_nonneg hu.1]
    nlinarith [hu.2]
  simpa only [cutPath,W,show δ-2*(2*ε) = δ-4*ε by ring] using h.perturb hd hm hs t hs' he'

theorem ParentLower.log_hall (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (he : ε ∈ Set.Ioc 0 (δ/16))
    (hr : ∀ t, Small (truncated L H R t μ N - parent L H t μ N) ε)
    {B : Operators L H} (hb : Allowed B ε) {s : ℝ} (hu : s ∈ Set.Icc (0:ℝ) 1) :
    let K := fun t => cutPath L H R t μ N (B t) s
    ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
      avg (equalHall P) = 1/3 ∧ ∀ t,
        Cluster (K t) (2*ε) (δ-4*ε) ∧ Cluster (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (K t)) (2*ε) (δ-4*ε) := by
  obtain ⟨P,hp,hc,ht,ha⟩ := h.cut_hall hd hm hs (fun t => (hr t).mono he.2) (hb.mono he.2) hu
  exact ⟨P,hp,hc,ht,ha,h.sharp hd hm hs he.1 hr hb hu⟩

end FCI.Box
