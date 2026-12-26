module

public import FCI.Bose.Spin.Slope

/-!
# Exponential curvature controls at the endpoint of the spin path
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

def hamiltonian (Z : Operators L H) : Field L H := fun t => boundedOp (Z t)

structure Bulk (N : ℕ) (Z : Operators L H) (S : Family L H) (hr : 0 < r)
    (M δ η ℓ : ℝ) : Prop where
  smooth : Smooth S
  energy : Smooth (fun t => matrixOf (Z t))
  mean : avg (Bose.equalHall S) = 1/2
  budget : ∀ t, Distributed (Scale.linear L H hr) M (hamiltonian Z t)
  band : ∀ t, ∃ V, field S t = Submodule.starProjection V ∧
    Narrow N δ η ℓ (hamiltonian Z t) V

namespace Bulk
variable (p : Bulk N Z S hr M δ η ℓ)
include p

theorem self (t : Twist) : star (hamiltonian Z t) = hamiltonian Z t := by
  obtain ⟨_,_,h⟩ := p.band t
  exact h.gap.self

theorem variation (d t : Twist) :
    Variation (hamiltonian Z t) (field S t)
      (act (Berry.D d (fun t => matrixOf (Z t)) t)) (act (Berry.D d S t)) := by
  apply along_variation (op_along p.energy d t) (field_along p.smooth d t) p.self
  · intro s
    obtain ⟨V,hv,_⟩ := p.band s
    rw [hv,proj_star]
  · intro s
    obtain ⟨V,hv,_⟩ := p.band s
    rw [hv,projection_sq]
  · intro s
    obtain ⟨V,hv,ht⟩ := p.band s
    rw [hv]
    exact ht.gap.comm

theorem phase (he : (1:ℝ)/4^n ≤ ε) (he' : ε ≤ 1) (hη : η ≤ ε) (hℓ : 3*R ≤ ℓ)
    (ha : ∀ t, Reach (hamiltonian Z t) δ R ε n)
    (hb : ∀ t, Reach (hamiltonian Z t) δ (64*R) ε n) :
    Phase (hamiltonian Z) (field S) δ R ε n := by
  refine ⟨he,he',ha,hb,?_,fun t d _ => ⟨_,_,op_along p.energy d t,field_along p.smooth d t,
    p.variation d t⟩,?_⟩
  · intro t
    obtain ⟨V,hv,ht⟩ := p.band t
    exact ⟨V,_,_,hv,ht.rank,ht.gap⟩
  intro t x A hA
  obtain ⟨V,hv,ht⟩ := p.band t
  rw [hv]
  exact (ht.local_bound x A (Submodule.subset_span ⟨0,hA.enlarge hℓ⟩)).trans
    (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

end Bulk
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

variable {κ μ : ℝ} {R₀ : ℕ} {P₀ : FixedData κ μ δ} (p : P₀.Accuracy)

def physical (L H N R : ℕ) (μ : ℝ) (Z : Operators L H) : Operators L H :=
  fun t => Short.truncated L H R t μ N + Z t

theorem physical_bulk (ht : P₀.Tolerance r ε) (hm : p.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ)) (hn : L*H = 2*N) (hR : P₀.R₀ ≤ R₀)
    (hw : Smooth (fun t => matrixOf (Z t)))
    (hp : ∀ t, Z (turnX t) = Z t ∧ Z (turnY t) = Z t ∧ BallPerturbation r ε (Z t)) :
    let K := physical L H N R₀ μ Z
    ∃ S : Family L H, Short.OccupiedPair N K S ∧ chern S = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (Short.pairRate K t ha) (𝓝[>] 0) (𝓝 (Bose.equalHall S t))) ∧
      Bulk N K S P₀.p.pos (base P₀.p μ+1) (δ/2)
        (exp (-p.b*(min L H:ℕ))) (p.ρ*(min L H:ℕ)) := by
  have hl := p.size.trans hm
  have hs := P₀.large hl hn
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hf := frame_path ht hl hk hn hR hw hp h₁
  have he : (fun t => Short.path L H R₀ t μ N (Z t) 1) = physical L H N R₀ μ Z :=
    funext fun _ => Short.path_one ..
  rw [he] at hf
  obtain ⟨S,Y,hf⟩ := hf
  refine ⟨S,hf.occupied,hf.flux.1,hf.doublet.rate_limit,hf.smooth,hf.path.smooth,hf.flux.2,?_,?_⟩
  · intro t
    obtain ⟨_,_,hg⟩ := P₀.guide hl hk hn t hR (ht L H _ (hp t).2.2)
    have hi := hg.path.ramp_budget h₁
    rw [Flow.ramp,← Complex.coe_smul] at hi
    change Distributed _ _ (boundedOp (Short.path L H R₀ t μ N (Z t) 1)) at hi
    rw [Short.path_one] at hi
    exact hi
  · intro t
    obtain ⟨V,hV⟩ := p.all ht L H N hm hk hn t R₀ hR _ (hp t).2.2 1 h₁
    rw [Short.path_one] at hV
    exact ⟨V,hV.projector ((Bose.charge_dimension hn hs).trans_le (chargeSpace L H N).finrank_le)
      (hf.physical t).toLowest,hV⟩
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

variable {a : ℝ}

theorem control_phase (h : Control δ r M ρ b a m n)
    (p : Bulk N Z S hr M δ (exp (-b*m)) ℓ) (hℓ : 3*(ρ*m) ≤ ℓ)
    (hm : 0 ≤ M) (hd : 0 < δ) :
    Phase (hamiltonian Z) (field S) δ (ρ*m) (exp (-a*m)) n := by
  have hR := mul_nonneg h.pos.le h.nn
  refine p.phase h.precision h.upper h.width hℓ ?_ ?_
  · exact fun t => reach_of_budget (p.budget t) hm (p.self t) hd hR (exp_pos _).le h.cost
  exact fun t => reach_of_budget (p.budget t) hm (p.self t) hd (by positivity) (exp_pos _).le
    ((propagation_anti hr (by linarith : ρ*m ≤ 64*(ρ*m))).trans h.cost)
end

end Response

end FCI.Bose.Spin
