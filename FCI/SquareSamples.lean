module

public import FCI.CoherentHall

/-!
# Nonempty sequence of square tori with exponentially slow switching
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


open Level Berry

theorem balanced_rate {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, let s := exp (-(a/4)*L)
      s ∈ Set.Ioc (0:ℝ) 1 ∧ C*(s^2 + exp (-a*L)/s^2) ≤ s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Mesh.poly_drop (2*C) 0 (show a/4 < a/2 by linarith))] with L h
  dsimp only
  refine ⟨⟨exp_pos _,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))⟩,?_⟩
  rw [sq,← exp_add,← exp_sub,show -(a/4)*L + -(a/4)*L = -(a/2)*L by ring,
    show -a*L - -(a/2)*L = -(a/2)*L by ring]
  exact le_trans (le_of_eq (by ring)) h

set_option maxHeartbeats 550000 in
/-- No perturbation. The same finite hopping range and an explicit
exponentially decreasing rate work along every sufficiently large square
in an infinite sequence at exactly one third filling. -/
theorem square_samples :
    ∃ μ Δ a b : ℝ, 0 < μ ∧ 0 < Δ ∧ 0 < a ∧ 0 < b ∧ ∃ R j₀ : ℕ, ∀ j ≥ j₀,
    let L := 3*(j+1)
    let N := 3*(j+1)^2
    let K := fun t => truncated L L R t μ N
    let s := exp (-a*L)
    let e := exp (-b*L)
    e ≤ Δ/128 ∧ ∃ P : Family L L, OccupiedTriple N K P ∧ chern P = 1 ∧
      avg (equalHall P) = 1/3 ∧ ∀ t,
        (∃ c : ℝ, FirstFour (K t) c e Δ ∧ FirstFour (E := ↥(chargeSpace L L N))
          (compress (chargeSpace L L N) (K t)) c e Δ) ∧
        let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
        let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
        ‖Switch.response (LinearMap.toContinuousLinearMap (K t)) (A dx) (A dy) Q s - (1/3:ℂ) • Q‖ ≤ s := by
  obtain ⟨μ,d,hμ,hd,h⟩ := coherent_hall
  obtain ⟨_,_,b,hb,a,ha,R,hR⟩ := h μ ⟨hμ,le_rfl⟩ 1 le_rfl
  obtain ⟨ε,he,hε⟩ := hR 0 le_rfl
  obtain ⟨C,_,m,hm⟩ := hε R le_rfl
  obtain ⟨n,hn⟩ := eventually_atTop.mp (balanced_rate ha C)
  refine ⟨μ,μ*d,a/4,b,hμ,mul_pos hμ hd,by positivity,hb,R,max m n,?_⟩
  intro j hj
  let L := 3*(j+1)
  let N := 3*(j+1)^2
  have : NeZero L := ⟨by unfold L; omega⟩
  have ht : L*L = 3*N := by unfold L N; ring
  have hh := hm L L N (by rw [min_self]; unfold L; omega) (by rw [max_self,min_self,one_mul]) ht
  rw [min_self] at hh
  have hx := hn L (by unfold L; omega)
  have hz := hh.2 _ (local_threading L L 0 ε he.le).1
  simp only [add_zero] at hz
  obtain ⟨P,hP,hc,_,hv,hp⟩ := hz
  refine ⟨hh.1,P,hP,hc,hv,fun t => ⟨(hp t).1,?_⟩⟩
  exact (((hp t).2.2.2.1 _ hx.1.1).2 hx.1.2).trans hx.2

end FCI.Box
