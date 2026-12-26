module

public import FCI.Spectrum

/-!
# A whole interval of physical chemical potentials

The inequality is on the unprojected Fock space with no restriction on
the number of particles. The ground space stays fixed throughout.
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box
open Fock Level

def ParentLower (L H N : ℕ) (μ δ : ℝ) :=
  ∀ t, ∀ v ∈ (ground L H t N)ᗮ, δ * ‖v‖^2 ≤ energy (parent L H t μ N) v

variable {L H N : ℕ} [NeZero L] [NeZero H] {μ μ₀ δ : ℝ}

theorem ParentLower.interval (h : ParentLower L H N μ₀ δ) (hu : μ ∈ Set.Ioc 0 μ₀) :
    ParentLower L H N μ (μ*(δ/μ₀)) := by
  intro t v hv
  have hp := hu.1.trans_le hu.2
  have he := mul_le_mul_of_nonneg_left (h t v hv) hu.1.le
  have hb := mul_nonneg (sub_nonneg.mpr hu.2) (bare_nonneg t v)
  rw [parent,physical_energy] at he ⊢
  field_simp
  linarith only [he,hb]

theorem ParentLower.all (h : ParentLower L H N μ δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (t : Twist) (v : Space L H) :
    δ * ‖v-(ground L H t N).starProjection v‖^2 ≤ energy (parent L H t μ N) v := by
  have hp := Level.symm (parent_hermitian (L := L) (H := H) t μ N)
  have hz := parent_kills hm hs (Submodule.starProjection_apply_mem (ground L H t N) v) μ
  refine (h t _ ((ground L H t N).sub_starProjection_mem_orthogonal v)).trans_eq ?_
  rw [energy,map_sub,hz,sub_zero,inner_sub_left,← hp ((ground L H t N).starProjection v) v,hz,inner_zero_left,sub_zero,energy]

theorem ParentLower.kernel (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (t : Twist) :
    LinearMap.ker (parent L H t μ N) = ground L H t N := by
  ext v
  rw [LinearMap.mem_ker]
  refine ⟨fun hv => ?_,fun hg => parent_kills hm hs hg μ⟩
  have he := h.all hm hs t v
  rw [energy,hv,inner_zero_right,Complex.zero_re] at he
  by_contra hn
  have hz : v-(ground L H t N).starProjection v ≠ 0 :=
    sub_ne_zero.mpr (fun hh => hn (Submodule.starProjection_eq_self_iff.mp hh.symm))
  exact (not_lt.mpr he) (by positivity)

theorem ParentLower.perturb (h : ParentLower L H N μ δ) (hd : 0 < δ)
    (hm : L*H = 3*N) (hs : 36 < L*H) (t : Twist)
    {B : Module.End ℂ (Space L H)} {ε : ℝ} (hb : B.IsSymmetric) (he : Small B ε) :
    Cluster (parent L H t μ N + B) ε (δ-2*ε) ∧
      Cluster (E := ↥(chargeSpace L H N))
        (compress (chargeSpace L H N) (parent L H t μ N + B)) ε (δ-2*ε) := by
  have hp (v : Space L H) : 0 ≤ energy (parent L H t μ N) v :=
    (mul_nonneg hd.le (sq_nonneg _)).trans (h.all hm hs t v)
  have ha := Level.symm (parent_hermitian (L := L) (H := H) t μ N)
  have hr := ground_three hm t
  have ht := charge_dimension hm hs
  have hg (v) (hv : v ∈ ground L H t N) := parent_kills hm hs hv μ
  exact ⟨perturbed ha (ht.trans_le (chargeSpace L H N).finrank_le) hr hp hg (h t) hb he,
    subspace_cluster ha (ground_sector _ _ _ _) ht hr (fun v _ => hp v) hg
      (fun v hv _ => h t v hv) hb he⟩

end FCI.Box
