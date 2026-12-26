module

public import FCI.Bose.Short.Spectral
public import FCI.Bose.Short.Path
public import FCI.Bose.UniformHall

/-!
# All-twist Hall response for hard-core hopping at logarithmic range
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short

open Fock Box Level Berry

/-- Both ensembles and all chemical potentials in a common interval.
The extra perturbation is bounded in total form norm. -/
theorem logarithmic_hall :
    ∃ μ₀ d r b : ℝ, 0 < μ₀ ∧ 0 < d ∧ 0 < r ∧ ∃ m₀ : ℕ,
      ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 2*N →
      ∀ μ ∈ Set.Ioc 0 μ₀, ∀ ε ∈ Set.Ioc 0 (μ*d/16),
      ∀ R : ℕ, b + log ((L:ℝ)*H/ε) ≤ r*R →
      ∀ B : Operators L H, Allowed B ε → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => path L H R t μ N (B t) s
      ∃ P : Family L H, OccupiedPair N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (pairRate K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/2 ∧ ∀ t,
          PairCluster (K t) (2*ε) (μ*d-4*ε) ∧ PairCluster (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) (2*ε) (μ*d-4*ε) := by
  obtain ⟨μ₀,d,hμ₀,hd,m,h⟩ := uniform_gap
  obtain ⟨r,C,hr,hc,_,hcut⟩ := cutoff_all
  refine ⟨μ₀,d,r,log (4*C),hμ₀,hd,hr,m+3,?_⟩
  intro L H N _ _ hL hH hm μ hμ ε he R hR B hb s hu
  have hn : 3 ≤ N := by nlinarith
  have hh := h L H (by omega) (by omega) N hm hn μ hμ
  have hz := log_radius (NeZero.pos L) (NeZero.pos H) hc he.1 hR
  have hi := charge_dimension hm hn
  have hv := mul_pos hμ.1 hd
  let K := fun t => path L H R t μ N (B t) s
  let W := fun t => (s:ℂ) • (truncated L H R t μ N - hard L H t μ N + B t)
  have hx (t) := (hcut L H R t μ N).mono hz
  have hw (t) : (W t).IsSymmetric ∧ Small (W t) (μ*d/8) :=
    path_small hv (hb.2 t).2.2.1 ((hb.2 t).2.2.2.2.mono he.2) ((hx t).mono he.2) hu
  have hc (t) (p : ℝ) (hp : Small (W t) p) :
      PairCluster (K t) p (μ*d-2*p) ∧ PairCluster (E := ↥(chargeSpace L H N))
        (compress (chargeSpace L H N) (K t)) p (μ*d-2*p) := by
    obtain ⟨h₁,_,_,h₂,_⟩ := hh t
    have ha := Level.symm (hard_hermitian (L := L) (H := H) t μ N)
    exact ⟨perturbed ha (hi.trans_le (chargeSpace L H N).finrank_le)
      (ground_two hm t) h₁ (fun _ hg => Bose.parent_kills hg μ) h₂ (hw t).1 hp,
      subspace_cluster ha (ground_sector L H N t) hi (ground_two hm t)
        (fun v _ => h₁ v) (fun _ hg => Bose.parent_kills hg μ)
        (fun v h' _ => h₂ v h') (hw t).1 hp⟩
  have ht : PairTransport N K (μ*d/2) := by
    apply of_small_shift (μ := μ) hv (path_smooth _ _ _ _ hb.1)
      (fun t => path_eq (gridX L H t) (hb.2 t).1 s)
      (fun t => path_eq (gridY L H t) (hb.2 t).2.1 s)
    · intro t
      rw [show 3*(μ*d)/4 = μ*d-2*(μ*d/8) by ring]
      exact (hc t _ (hw t).2).1
    intro t
    unfold path
    rw [add_sub_cancel_left]
    exact (hw t).2
  have hg (t) : Conserves (K t) := path_charge R t μ N (hb.2 t).2.2.2.1 s
  refine ⟨circleBand K (μ*d/2),ht.occupied hm hg,(ht.flux hm).1,ht.doublet.rate_limit,
    (ht.flux hm).2,fun t => ?_⟩
  rw [show μ*d-4*ε = μ*d-2*(2*ε) by ring]
  apply hc
  apply (((hx t).add (hb.2 t).2.2.2.2).smul s).mono
  rw [abs_of_nonneg hu.1]
  nlinarith [hu.2,he.1]


end FCI.Bose.Short
