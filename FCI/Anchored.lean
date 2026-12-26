module

public import FCI.LocalPerturbation

/-!
# Gap and ground projector for the anchored family

Small further perturbations in total form norm are admitted in the
spectral estimate. They need not vanish on any subspace.
-/

@[expose] public section
noncomputable section
open Module Matrix Filter Topology
namespace FCI.Box
open Fock Cooling Level Berry

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist}
    {δ ε : ℝ} {K B : Module.End ℂ (Space L H)}

namespace Anchored

omit [NeZero L] [NeZero H] in
theorem kernel (h : Anchored t N δ K) (hd : 0 < δ) :
    LinearMap.ker K = ground L H t N := by
  ext v
  rw [LinearMap.mem_ker]
  refine ⟨fun he => ?_,h.ground_zero v⟩
  let V := ground L H t N
  have hi := h.lower _ (V.sub_starProjection_mem_orthogonal v)
  rw [form,map_sub,he,h.ground_zero _ (V.starProjection_apply_mem v),sub_zero,
    inner_zero_right,Complex.zero_re] at hi
  by_contra hn
  have hz : v-V.starProjection v ≠ 0 :=
    sub_ne_zero.mpr (fun hh => hn (Submodule.starProjection_eq_self_iff.mp hh.symm))
  exact (not_lt.mpr hi) (by positivity)

theorem perturb (h : Anchored t N δ K) (hm : L*H = 3*N) (hs : 36 < L*H)
    (hb : B.IsSymmetric) (he : Small B ε) :
    Cluster (K+B) ε (δ-2*ε) ∧ Cluster (E := ↥(chargeSpace L H N))
      (compress (chargeSpace L H N) (K+B)) ε (δ-2*ε) := by
  have hr := ground_three hm t
  have ht := charge_dimension hm hs
  exact ⟨perturbed h.symmetric (ht.trans_le (chargeSpace L H N).finrank_le) hr h.positive
      h.ground_zero h.lower hb he,
    subspace_cluster h.symmetric (ground_sector _ _ _ _) ht hr (fun v _ => h.positive v)
      h.ground_zero (fun v hv _ => h.lower v hv) hb he⟩

variable {A : Operators L H}

theorem triple (h : ∀ t, Anchored t N δ (A t)) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (b : Basis₃ L H N) :
    GroundTriple N A (proj (columns b)) δ := by
  have hf := columns_frame b
  refine ⟨hf.smooth_proj,fun t => ?_⟩
  have hk := (h t).kernel hd
  have hv (v : Space L H) : v ∈ ground L H t N ↔ A t v = 0 := by
    rw [← hk,LinearMap.mem_ker]
  refine ⟨proj_periodic b hm hs (gridX L H t),proj_periodic b hm hs (gridY L H t),
    Berry.Frame.adj _ _,hf.idem t,fun v => (columns_fixed hm b t v).trans (hv v),
    fun v he => ground_sector L H N t ((hv v).mpr he),
    by rw [hk,ground_three hm],?_⟩
  have hzero : (0 : Module.End ℂ (Space L H)).IsSymmetric := by intro x y; simp
  simpa only [add_zero,mul_zero,sub_zero] using (h t).perturb hm hs hzero small_zero

theorem hall (h : ∀ t, Anchored t N δ (A t)) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H)
    (ha : Smooth (fun t => matrixOf (A t))) :
    let K := fun t => matrixOf (A t)
    ∃ P : Family L H, GroundTriple N A P δ ∧ chern P = 1 ∧
      (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
        Tendsto (switchedHall K P t ρ) (𝓝[>] 0) (𝓝 (kubo K P t ρ))) ∧
      avg (equalKubo K P) = 1/3 := by
  let b := basis₃ hm
  obtain ⟨hc,he⟩ := columns_flux b hm hs
  have ht := triple h hd hm hs b
  have hf := ht.bundle ha
  exact ⟨_,ht,hc,fun t _ => hf.dc t,by rw [hf.equal_current,he]⟩

end Anchored
end FCI.Box
