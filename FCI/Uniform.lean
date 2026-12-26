module

public import FCI.UniformForm
public import FCI.LogRadius
public import FCI.SamplingTest

/-!
# Uniform estimates for unprojected two-orbital fermions

All side thresholds, gaps and chemical potentials are chosen before
the box. The last theorem keeps track of the remaining dependence of
the hopping range on the volume.
-/

@[expose] public section
noncomputable section
open Module Matrix Real Filter Topology
namespace FCI.Box
open Fock Level Berry

theorem unrestricted {L H N : ℕ} (hl : 7 ≤ L) (hh : 7 ≤ H) (hm : L*H = 3*N) :
    Region 0 (min L H) L H N :=
  ⟨rfl,Or.inl rfl,hm,lt_of_lt_of_le (by decide : 36 < 7*7) (Nat.mul_le_mul hl hh)⟩

/-- Full range of particle numbers in the lower band, including superpositions.
The deficit is an unnormalized expectation of the positive part. -/
theorem uniform_sampling :
    ∃ C ≥ (1:ℝ), ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N → ∀ t (v : Space L H), Low t v →
        continuousSample t v ≤ C * (samples (lower L H t) v + deficit N v) := by
  obtain ⟨C,hC,m₀,h⟩ := uniform_O5 0
  refine ⟨C,hC,max 7 m₀,?_⟩
  intro L H N hL hH hl hh hm t v hv
  rw [continuousSample_eq]
  exact h (min L H) (le_min (le_of_max_le_right hl) (le_of_max_le_right hh)) L H N
    (unrestricted (le_of_max_le_left hl) (le_of_max_le_left hh) hm) t v hv

/-- All sufficiently large tori, both ensembles and a common interval of
chemical potentials. The smooth triplet depends on the box only. -/
theorem uniform_parent_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
      ∃ P : Family L H, chern P = 1 ∧ ∀ μ ∈ Set.Ioc 0 μ₀,
        let A := fun t => matrixOf (parent L H t μ N)
        GroundTriple N (fun t => parent L H t μ N) P (μ*d) ∧ Smooth A ∧
        (∀ t ρ, P t * ρ = ρ → ρ * P t = ρ →
          Tendsto (switchedHall A P t ρ) (𝓝[>] 0) (𝓝 (kubo A P t ρ))) ∧
        avg (equalKubo A P) = 1/3 := by
  obtain ⟨μ₀,d,hμ₀,hd,m₀,h⟩ := uniform_lower 0
  refine ⟨μ₀,d,hμ₀,hd,max 7 m₀,?_⟩
  intro L H N hL hH hl hh hm
  have hw := unrestricted (le_of_max_le_left hl) (le_of_max_le_left hh) hm
  have he := h (min L H) (le_min (le_of_max_le_right hl) (le_of_max_le_right hh)) L H N hw
  let b := basis₃ hm
  obtain ⟨hc,ha⟩ := columns_flux b hm hw.large
  refine ⟨proj (columns b),hc,fun μ hμ => ?_⟩
  have ht := (he μ hμ).triple (mul_pos hμ.1 hd) hm hw.large b
  have hf := ht.bundle (parent_smooth L H μ N)
  exact ⟨ht,hf.hamiltonian,fun t _ => hf.dc t,by rw [hf.equal_current,ha]⟩

/-- A common spectral scale with a logarithmic cutoff. The additional
perturbation is bounded in total form norm. The DC limit precedes averaging. -/
theorem logarithmic_hall :
    ∃ μ δ r b : ℝ, 0 < μ ∧ 0 < δ ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
      ∀ ε ∈ Set.Ioc 0 (δ/16), ∀ R : ℕ, b + log ((L:ℝ)*H/ε) ≤ r*R →
      ∀ B : Operators L H, Allowed B ε → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => cutPath L H R t μ N (B t) s
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          Cluster (K t) (2*ε) (δ-4*ε) ∧ Cluster (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) (2*ε) (δ-4*ε) := by
  obtain ⟨μ,d,hμ,hd,m₀,h⟩ := uniform_lower 0
  obtain ⟨r,C,hr,hc,_,hcut⟩ := cutoff_all
  refine ⟨μ,μ*d,r,log (4*C),hμ,mul_pos hμ hd,hr,max 7 m₀,?_⟩
  intro L H N hL hH hl hh hm ε he R hR B hb s hu
  have hw := unrestricted (le_of_max_le_left hl) (le_of_max_le_left hh) hm
  have ht := h (min L H) (le_min (le_of_max_le_right hl) (le_of_max_le_right hh))
    L H N hw μ ⟨hμ,le_rfl⟩
  have hz := log_radius (NeZero.pos L) (NeZero.pos H) hc he.1 hR
  exact ht.log_hall (mul_pos hμ hd) hm hw.large he
    (fun t => (hcut L H R t μ N).mono hz) hb hu

end FCI.Box
