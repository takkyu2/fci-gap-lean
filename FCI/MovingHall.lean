module

public import FCI.SpectralPath
public import FCI.FermiProjector

/-!
# Physical charge, Chern number and equal-weight DC response for moving clusters
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


theorem BandFamily.triple (h : BandFamily N η δ K T) : OccupiedTriple N K T := by
  refine ⟨h.smooth,h.path.smooth,fun t => ?_⟩
  have p := h.physical t
  exact ⟨h.first t,h.second t,p.adj,p.idem,p.sector,p.rank,(h.path.island t).charge,
    p.symm,p.toLowest.diagonal _⟩

theorem BandFamily.fermi (h : BandFamily N η δ K T) : FermiProjector K T := by
  refine ⟨h.smooth,h.path.smooth,fun t => (h.physical t).symm,
    fun t => (h.physical t).idem,fun t => (h.physical t).toLowest.diagonal,?_⟩
  intro t ha i j hi hj
  obtain ⟨c,hc⟩ := (h.physical t).data
  exact (((hc.levels.edges ha i).1 hi).2.trans_lt
    (by linarith [h.path.thin,h.path.gap] : c+η < c+δ)).trans_le ((hc.levels.edges ha j).2 hj)

theorem CarriesFrame.hall (h : CarriesFrame N η δ K) (hn : L*H = 3*N) (hs : 36 < L*H) :
    ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
      avg (equalHall P) = 1/3 ∧ ∀ t, ∃ c : ℝ,
        FirstFour (K t) c η δ ∧ FirstFour (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (K t)) c η δ := by
  obtain ⟨T,Y,hf⟩ := h
  refine ⟨T,hf.triple,hf.flux.1,hf.fermi.rate_limit,hf.flux.2,fun t => ?_⟩
  obtain ⟨c,h₁,h₂⟩ := (hf.path.island t).levels hn hs
  exact ⟨c,h₁.firstFour,h₂.firstFour⟩

end SpectralBand
end FCI.Box
