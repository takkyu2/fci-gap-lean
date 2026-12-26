module

public import FCI.Triplet
public import FCI.Boxwise

/-!
# Resolving the zero sector of a positive form on full Fock space

The deficit vanishes on all particle numbers above N. We isolate
components by their charge before using the no-overfilling theorem.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def slice (n : ℕ) (ψ : State ι) : State ι :=
  WithLp.toLp 2 fun s => if s.card = n then ψ s else 0

theorem slice_at (n : ℕ) (ψ : State ι) (s : Finset ι) :
    slice n ψ s = if s.card = n then ψ s else 0 := rfl

theorem slice_sector (n : ℕ) (ψ : State ι) : Sector n (slice n ψ) := by
  intro s hs
  by_contra he
  exact hs (by simp [slice_at,he])

theorem ann_slice (n : ℕ) (ψ : State ι) (i : ι) :
    ann i (slice (n+1) ψ) = slice n (ann i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s
  · simp [ann_at,slice_at,hi]
  simp [ann_at,slice_at,hi,card_insert_of_notMem hi,mul_ite]

theorem mode_slice (n : ℕ) (ψ : State ι) (v : ι → ℂ) :
    mode v (slice (n+1) ψ) = slice n (mode v ψ) := by
  rw [mode_apply,mode_apply]
  simp_rw [ann_slice]
  apply PiLp.ext
  intro s
  rw [slice_at,← observe_at,← observe_at (s := s) (ψ := ∑ i, v i • ann i ψ)]
  by_cases hs : s.card = n <;> simp [map_sum, slice_at, hs]

theorem slice_zero (n : ℕ) : slice n (0 : State ι) = 0 := by
  apply PiLp.ext
  intro s
  simp [slice_at]

theorem NoDouble.slice {X : Type*} [Fintype X] [DecidableEq X]
    {ψ : State (Orb X)} (hd : NoDouble ψ) (n : ℕ) : NoDouble (slice (n+2) ψ) := by
  intro x
  rw [ann_slice,ann_slice,hd x,slice_zero]

end FCI.Fock

namespace FCI.Box
open Fock
variable {L H N : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem Low.slice (hl : Low θ ψ) (n : ℕ) : Low θ (Fock.slice (n+1) ψ) := by
  intro i
  rw [mode_slice,hl i,slice_zero]

def penalty (L H N : ℕ) (θ : Twist) (ψ : State (Orb (Cell L H))) :=
  energy (bare (hopping L H θ)) ψ + deficit N ψ

variable [NeZero L] [NeZero H]

theorem penalty_nonneg (N : ℕ) (θ : Twist) (ψ : State (Orb (Cell L H))) :
    0 ≤ penalty L H N θ ψ := add_nonneg (bare_nonneg θ ψ) (deficit_nonneg N ψ)

theorem sector_of_dense (hm : L*H = 3*N) (hs : 36 < L*H)
    (hd : AtLeast N ψ) (hb : bare (hopping L H θ) ψ = 0) : Sector N ψ := by
  intro s h
  have hn := hd s h
  by_contra he
  have h1 : N < s.card := by omega
  have h2 : 2 ≤ s.card := by omega
  obtain ⟨m,hsm⟩ := Nat.exists_eq_add_of_le' h2
  have hne : Fock.slice (m+2) ψ ≠ 0 := by
    intro he
    apply h
    have ha := congrArg (observe s) he
    simpa [slice_at,hsm] using ha
  obtain ⟨hl,ho⟩ := (bare_kernel θ ψ).mp hb
  have hp := overfilled hm hs (show N < m+2 by omega) (slice_sector _ _) hne θ
  exact hp.ne' ((energy_zero θ _).mpr ⟨hl.slice (m+1), ho.slice m⟩)

theorem penalty_zero (hm : L*H = 3*N) (hs : 36 < L*H) :
    penalty L H N θ ψ = 0 ↔ ψ ∈ ground L H θ N := by
  rw [← canonical_eq hm hs θ 0,canonicalKernel,Submodule.mem_inf,
    LinearMap.mem_ker,LinearMap.mem_ker,charge_iff]
  simp only [parent,physical,Complex.ofReal_zero,zero_smul,sub_zero]
  rw [penalty,add_eq_zero_iff_of_nonneg (bare_nonneg θ _) (deficit_nonneg _ _),deficit_zero,
    energy_zero,← bare_kernel]
  exact ⟨fun h => ⟨sector_of_dense hm hs h.2 h.1,h.1⟩,fun h => ⟨h.2,h.1.atLeast⟩⟩

theorem ground_bare (hm : L*H = 3*N) (hs : 36 < L*H) (hg : ψ ∈ ground L H θ N) :
    bare (hopping L H θ) ψ = 0 := by
  rw [← canonical_eq hm hs θ 0] at hg
  have he : parent L H θ 0 N ψ = 0 := hg.2
  simpa [parent,physical] using he

end FCI.Box
