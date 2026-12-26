module

public import FCI.Interpolation

/-!
# Dual creation operators for the interpolation points
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {ψ : State ι}

def vacuum (ι : Type*) [Fintype ι] [DecidableEq ι] : State ι :=
  WithLp.toLp 2 (fun s => if s = ∅ then 1 else 0)

theorem vacuum_sector (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Sector 0 (vacuum ι) := by
  intro s hs
  simpa [vacuum] using hs

theorem Sector.empty (h : Sector 0 ψ) (v : ι → ℂ) : Fock.mode v ψ = 0 := by
  have hh (i : ι) : ann i ψ = 0 := by
    apply PiLp.ext
    intro s
    have he : ψ (insert i s) = 0 := by
      by_contra hn
      simpa using h (insert i s) hn
    simp [ann_at,he]
  simp [mode_apply,hh]

theorem Sector.sum {κ : Type*} [Fintype κ] {φ : κ → State ι} (h : ∀ i, Sector n (φ i)) :
    Sector n (∑ i, φ i) := by
  intro s hs
  by_contra hn
  have he (i) : observe s (φ i) = 0 := by
    by_contra hne
    exact hn (h i s hne)
  apply hs
  change observe s (∑ i, φ i) = 0
  rw [map_sum]
  exact sum_eq_zero fun i _ => he i

theorem Sector.smul (h : Sector n ψ) (a : ℂ) : Sector n (a • ψ) :=
  fun s hs => h s fun he => hs (by simp [he])

theorem Sector.raise (h : Sector n ψ) (i : ι) : Sector (n+1) (create i ψ) := by
  intro s hs
  rw [create_at] at hs
  split at hs
  next hi =>
    have hn := h (s.erase i) (right_ne_zero_of_mul hs)
    have hh := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi] at hn
    omega
  · exact (hs rfl).elim

def put (v : ι → ℂ) : Op ι := ∑ i, v i • create i

theorem put_apply (v : ι → ℂ) (ψ : State ι) : put v ψ = ∑ i, v i • create i ψ := by
  simp [put,LinearMap.sum_apply]

theorem Sector.put (h : Sector n ψ) (v : ι → ℂ) : Sector (n+1) (put v ψ) := by
  rw [put_apply]
  exact Sector.sum fun i => (h.raise i).smul _

theorem contract_put (w v : ι → ℂ) (ψ : State ι) :
    mode w (put v ψ) + put v (mode w ψ) = (∑ i, w i * v i) • ψ := by
  have he : put v = LinearMap.adjoint (mode fun i => conj (v i)) := by
    simp [put,mode,map_sum,map_smulₛₗ]
  rw [he,car]
  simp

end FCI.Fock

namespace FCI.Box
open Fock Jets

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem Low.sum {κ : Type*} [Fintype κ] {φ : κ → State (Orb (Cell L H))}
    (h : ∀ i, Low θ (φ i)) : Low θ (∑ i, φ i) := by
  intro j
  rw [map_sum]
  exact sum_eq_zero fun i _ => h i j

theorem Low.smul (h : Low θ ψ) (a : ℂ) : Low θ (a • ψ) := by
  intro j
  rw [map_smul,h j,smul_zero]

namespace Chart

variable (U : Chart L H θ)

def take (x : Cell L H) := modes L H θ (U.sites x) 0

def add (x : Cell L H) := put (U.columns x)

theorem car (i j : Cell L H) (ψ : State (Orb (Cell L H))) :
    U.take i (U.add j ψ) + U.add j (U.take i ψ) = if i = j then ψ else 0 := by
  have h := contract_put (fun p => row θ p (U.sites i)) (U.columns j) ψ
  change _ = scalar θ (U.columns j) (U.sites i) • ψ at h
  rw [U.dual] at h
  simp only [ite_smul,one_smul,zero_smul] at h
  simpa only [take,add,modes,jets,iteratedDeriv_zero] using h

theorem add_low (h : Low θ ψ) (x : Cell L H) : Low θ (U.add x ψ) := by
  intro i
  have hh := contract_put ((1-lower L H θ) i) (U.columns x) ψ
  have he : (∑ p, (1-lower L H θ) i p * U.columns x p) = 0 := congrFun (U.low x) i
  rw [he,zero_smul,h i,map_zero,add_zero] at hh
  exact hh

theorem separate (hl : Low θ ψ) (hn : Sector (n+1) ψ)
    (ht : ∀ x, U.take x ψ = 0) : ψ = 0 := by
  apply one_separates hl hn
  intro z
  apply PiLp.ext
  intro s
  let f := fun w => observe s (oneRow θ ψ w)
  have hf : Section L H θ f := by
    refine ⟨(observe s).differentiable.comp (one_diff θ ψ),fun w j => ?_⟩
    simp only [f,oneRow,offset,shift_zero,LinearMap.smul_apply,map_smul,smul_eq_mul]
  have he (x) : f (U.sites x) = 0 := by
    change observe s (U.take x ψ) = 0
    rw [ht,map_zero]
  exact congrFun (U.unique.values hf he) z

end Chart
end FCI.Box
