module

public import FCI.ParentLower
public import FCI.DC
public import FCI.BandDC

/-!
# Physical projector and response throughout the common bulk gap
-/

@[expose] public section
noncomputable section
open Module Matrix Filter Topology
namespace FCI.Box
open Fock Level Berry

variable {L H N : ℕ} [NeZero L] [NeZero H] {μ δ : ℝ}

theorem ParentLower.triple (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (b : Basis₃ L H N) :
    GroundTriple N (fun t => parent L H t μ N) (proj (columns b)) δ := by
  have hf := columns_frame b
  refine ⟨hf.smooth_proj,fun t => ?_⟩
  have hk := h.kernel hd hm hs t
  have hv (v : Space L H) : v ∈ ground L H t N ↔ parent L H t μ N v = 0 := by
    rw [← hk,LinearMap.mem_ker]
  refine ⟨proj_periodic b hm hs (gridX L H t),proj_periodic b hm hs (gridY L H t),
    Berry.Frame.adj _ _,hf.idem t,fun v => (columns_fixed hm b t v).trans (hv v),
    fun v he => ground_sector L H N t ((hv v).mpr he),
    by rw [hk,ground_three hm],?_⟩
  have hzero : (0 : Module.End ℂ (Space L H)).IsSymmetric := by intro x y; simp
  simpa only [add_zero,mul_zero,sub_zero] using h.perturb hd hm hs t hzero small_zero

theorem ParentLower.cut_hall (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) {R : ℕ}
    (hr : ∀ t, Small (truncated L H R t μ N - parent L H t μ N) (δ/16))
    {B : Operators L H} (hb : Allowed B (δ/16)) {s : ℝ} (hu : s ∈ Set.Icc (0:ℝ) 1) :
    let K := fun t => cutPath L H R t μ N (B t) s
    ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
      avg (equalHall P) = 1/3 := by
  let K := fun t => cutPath L H R t μ N (B t) s
  have hw (t) := path_small hd (hb.2 t).2.2.1 (hb.2 t).2.2.2.2 (hr t) hu
  have hc (t) : Conserves (K t) ∧ Cluster (K t) (δ/8) (3*δ/4) ∧
      Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) (δ/8) (3*δ/4) := by
    obtain ⟨h₁,h₂⟩ := h.perturb hd hm hs t (hw t).1 (hw t).2
    rw [show δ-2*(δ/8) = 3*δ/4 by ring] at h₁ h₂
    exact ⟨cutPath_charge R t μ N (hb.2 t).2.2.2.1 s,h₁,h₂⟩
  have ht : Transportable N K (δ/2) := by
    apply of_small_shift (μ := μ) hm hs hd (path_smooth _ _ _ _ hb.1)
      (fun t => (gridX L H t).path_eq (hb.2 t).1 s)
      (fun t => (gridY L H t).path_eq (hb.2 t).2.1 s) (fun t => (hc t).2.1)
    intro t
    unfold cutPath
    rw [add_sub_cancel_left]
    exact (hw t).2
  have hz := ht.triple hm hc
  exact ⟨circleBand K (δ/2),hz,(ht.flux hm hs).1,rate_limit hz hd,(ht.flux hm hs).2⟩

end FCI.Box
