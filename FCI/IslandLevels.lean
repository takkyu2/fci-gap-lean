module

public import FCI.PhysicalIsland

/-!
# Bounds on actual eigenvalues, in the full and fixed-number spaces
-/

@[expose] public section
noncomputable section
open Module
open scoped InnerProductSpace
namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def Levels (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (hd : 3 < finrank ℂ E),
    let e := fun i : Fin (finrank ℂ E) => h.eigenvalues rfl i.rev
    let h₂ := Nat.lt_trans (Nat.lt_succ_self 2) hd
    let h₀ := Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_trans (Nat.lt_succ_self 1) h₂)
    c-η ≤ e ⟨0,h₀⟩ ∧ e ⟨2,h₂⟩ ≤ c+η ∧ c+Δ ≤ e ⟨3,hd⟩ ∧
    e ⟨2,h₂⟩ - e ⟨0,h₀⟩ ≤ 2*η ∧ Δ-η ≤ e ⟨3,hd⟩ - e ⟨2,h₂⟩

theorem levels {A : Module.End ℂ E} {c η Δ : ℝ} (h : A.IsSymmetric)
    (hd : 3 < finrank ℂ E) {V : Submodule ℂ E} (hr : finrank ℂ V = 3)
    (hl : ∀ v, (c-η)*‖v‖^2 ≤ form A v)
    (hu : ∀ v ∈ V, form A v ≤ (c+η)*‖v‖^2)
    (ho : ∀ v ∈ Vᗮ, (c+Δ)*‖v‖^2 ≤ form A v) : Levels A c η Δ := by
  have he := lower h rfl (⟨0,by omega⟩ : Fin (finrank ℂ E)) (W := ⊥)
    (a := c-η) (by simp) (fun v _ => hl v)
  have hi := upper h rfl (⟨2,by omega⟩ : Fin (finrank ℂ E)) (W := V) (by simp [hr]) hu
  have hj := lower h rfl (⟨3,hd⟩ : Fin (finrank ℂ E)) (W := V) (by simp [hr]) ho
  exact ⟨h,hd,he,hi,hj,by linarith only [hi,he],by linarith only [hi,hj]⟩

omit [FiniteDimensional ℂ E] in
theorem lifted_orthogonal {V T : Submodule ℂ E} (hv : V ≤ T) {v : T}
    (hi : v ∈ (LinearMap.range (Submodule.inclusion hv))ᗮ) : v.val ∈ Vᗮ := by
  let U := LinearMap.range (Submodule.inclusion hv)
  rw [Submodule.mem_orthogonal]
  intro x hx
  let y : V := ⟨x,hx⟩
  exact (U.mem_orthogonal v).mp hi _ ⟨y,rfl⟩

end FCI.Level

namespace FCI.Box
open Fock Level Flow
variable {L H N : ℕ} {A : Op (Orb (Cell L H))} {η Δ : ℝ}

theorem Island.levels (h : Island N η Δ A) (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ c : ℝ, Levels A c η Δ ∧ Levels (E := ↥(chargeSpace L H N))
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
  have hd := charge_dimension hm hs
  have hh : finrank ℂ U = 3 :=
    (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hv)).trans hr
  refine ⟨c,Level.levels h.self (hd.trans_le T.finrank_le) hr hl hu ho,
    Level.levels (compress_symm _ h.self) hd hh ?_ ?_ ?_⟩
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

end FCI.Box
