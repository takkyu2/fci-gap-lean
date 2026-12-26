module

public import FCI.Bose.Spin.Coherent
public import FCI.SquareSamples

/-!
# Nonempty square sequence at half filling and joint size-rate limit
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Level Berry
namespace Response

section
set_option maxHeartbeats 550000 in
/-- No perturbation. The same finite hopping range and an explicit
exponentially decreasing rate work along every sufficiently large square
in an infinite sequence at exactly half filling. -/
theorem square_samples :
    ∃ μ Δ a b : ℝ, 0 < μ ∧ 0 < Δ ∧ 0 < a ∧ 0 < b ∧ ∃ R j₀ : ℕ, ∀ j ≥ j₀,
    let L := 2*(j+1)
    let N := 2*(j+1)^2
    let K := fun t => Short.truncated L L R t μ N
    let s := exp (-a*L)
    let e := exp (-b*L)
    e ≤ Δ/128 ∧ ∃ P : Family L L, Short.OccupiedPair N K P ∧ chern P = 1 ∧
      avg (Bose.equalHall P) = 1/2 ∧ ∀ t,
        (∃ c : ℝ, FirstThree (K t) c e Δ ∧ FirstThree (E := ↥(chargeSpace L L N))
          (compress (chargeSpace L L N) (K t)) c e Δ) ∧
        let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
        let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
        ‖Switch.response (LinearMap.toContinuousLinearMap (K t)) (A dx) (A dy) Q s - (1/2:ℂ) • Q‖ ≤ s := by
  obtain ⟨μ,d,hμ,hd,h⟩ := coherent_hall
  obtain ⟨_,_,b,hb,a,ha,R,hR⟩ := h μ ⟨hμ,le_rfl⟩ 1 le_rfl
  obtain ⟨ε,he,hε⟩ := hR 0 le_rfl
  obtain ⟨C,_,m,hm⟩ := hε R le_rfl
  obtain ⟨n,hn⟩ := eventually_atTop.mp (Box.balanced_rate ha C)
  refine ⟨μ,μ*d,a/4,b,hμ,mul_pos hμ hd,by positivity,hb,R,max m n,?_⟩
  intro j hj
  let L := 2*(j+1)
  let N := 2*(j+1)^2
  have : NeZero L := ⟨by unfold L; omega⟩
  have ht : L*L = 2*N := by unfold L N; ring
  have hh := hm L L N (by rw [min_self]; unfold L; omega) (by rw [max_self,min_self,one_mul]) ht
  rw [min_self] at hh
  have hx := hn L (by unfold L; omega)
  have hz := hh.2 _ (local_threading L L 0 ε he.le).1
  simp only [add_zero] at hz
  obtain ⟨P,hP,hc,_,hv,hp⟩ := hz
  refine ⟨hh.1,P,hP,hc,hv,fun t => ⟨(hp t).1,?_⟩⟩
  exact (((hp t).2.2.2.1 _ hx.1.1).2 hx.1.2).trans hx.2
end

end Response

end FCI.Bose.Spin
