module

public import FCI.Bose.Spin.StableData
public import FCI.Bose.Spectrum

/-!
# Fixed finite hopping range and a uniform gap in both ensembles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
open Level

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def PairLevels (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (hd : 2 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => h.eigenvalues rfl i.rev
    let h₁ := Nat.lt_trans (Nat.lt_succ_self 1) hd
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) h₁
    c-η ≤ e ⟨0,h₀⟩ ∧ e ⟨1,h₁⟩ ≤ c+η ∧ c+Δ ≤ e ⟨2,hd⟩ ∧
    e ⟨1,h₁⟩ - e ⟨0,h₀⟩ ≤ 2*η ∧ Δ-η ≤ e ⟨2,hd⟩ - e ⟨1,h₁⟩

theorem pair_levels {A : Module.End ℂ E} {c η Δ : ℝ} (h : A.IsSymmetric)
    (hd : 2 < finrank ℂ E) {V : Submodule ℂ E} (hr : finrank ℂ V = 2)
    (hl : ∀ v, (c-η)*‖v‖^2 ≤ form A v)
    (hu : ∀ v ∈ V, form A v ≤ (c+η)*‖v‖^2)
    (ho : ∀ v ∈ Vᗮ, (c+Δ)*‖v‖^2 ≤ form A v) : PairLevels A c η Δ := by
  have he := Level.lower h rfl (⟨0,by omega⟩ : Fin (finrank ℂ E)) (W := ⊥)
    (a := c-η) (by simp) (fun v _ => hl v)
  have hi := Level.upper h rfl (⟨1,by omega⟩ : Fin (finrank ℂ E)) (W := V) (by simp [hr]) hu
  have hj := Level.lower h rfl (⟨2,hd⟩ : Fin (finrank ℂ E)) (W := V) (by simp [hr]) ho
  exact ⟨h,hd,he,hi,hj,by linarith only [hi,he],by linarith only [hi,hj]⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem PairLevels.firstThree {A : Module.End ℂ E} {c η Δ : ℝ} (h : PairLevels A c η Δ) :
    FirstThree A c η Δ := by
  obtain ⟨ha,hd,hh⟩ := h
  exact ⟨ha,_,rfl,⟨0,by omega⟩,⟨1,by omega⟩,⟨2,hd⟩,rfl,rfl,rfl,hh⟩
end

section
variable {L H N : ℕ} {A : Op (Orb (Cell L H))} {η Δ : ℝ}

theorem Island.levels (h : Island N η Δ A) (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ c : ℝ, PairLevels A c η Δ ∧ PairLevels (E := ↥(chargeSpace L H N))
      (compress (chargeSpace L H N) A) c η Δ := by
  obtain ⟨c,V,hv,hr,hk⟩ := h.bounds
  have hl (v) : (c-η)*‖v‖^2 ≤ form A v := by
    have he := hk.lower v
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]
  have hu (v) (hi : v ∈ V) : form A v ≤ (c+η)*‖v‖^2 := by
    have he := hk.upper v hi
    rw [centered_val] at he
    change Cooling.val (boundedOp A) v ≤ _
    linarith only [he]
  have ho (v) (hi : v ∈ Vᗮ) : (c+Δ)*‖v‖^2 ≤ form A v := by
    have he := hk.outside v hi
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]
  let T := chargeSpace L H N
  let U := LinearMap.range (Submodule.inclusion hv)
  have hd := Bose.charge_dimension hm hs
  have hh : finrank ℂ U = 2 :=
    (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hv)).trans hr
  refine ⟨c,pair_levels h.self (hd.trans_le T.finrank_le) hr hl hu ho,
    pair_levels (compress_symm _ h.self) hd hh ?_ ?_ ?_⟩
  · intro v
    rw [form_compress]
    exact hl v.val
  · rintro _ ⟨v,rfl⟩
    rw [form_compress]
    exact hu v.val v.property
  · intro v hi
    have he : v.val ∈ Vᗮ := lifted_orthogonal hv (v := v) hi
    rw [form_compress]
    exact ho v.val he
end

section
theorem fixed_interval :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
    width b L H ≤ μ*d/128 ∧
    ∀ t : Twist, ∀ R ≥ R₀, ∀ W, BallPerturbation r ε W → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let A := Short.path L H R t μ N W s
      Island N (width b L H) (μ*d) A ∧
      ∃ c : ℝ, PairLevels A c (width b L H) (μ*d) ∧
        PairLevels (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) A) c (width b L H) (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk => ?_⟩
  obtain ⟨P⟩ := h μ hu K hk
  refine ⟨P.b,P.exponent,P.m₀,P.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := P.tolerance hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN
  refine ⟨(P.initial hm hK hN).1,fun t R hR W hw s hs => ?_⟩
  have hi := P.island ht hm hK hN t hR hw hs
  exact ⟨hi,hi.levels hN (P.large hm hN)⟩
end

end FCI.Bose.Spin
