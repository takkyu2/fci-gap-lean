module

public import FCI.Bose.Last
public import FCI.Upper

/-!
# Two independent scalar tests suffice on every half-filled torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]

theorem double_sensors (hm : L*H = 2*N) (θ : Twist) :
    ∃ t : Fin N → ℂ, Distinct (2*L) H t ∧ Resolves L H θ t (fun _ => 2) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card (Cell (2*L) H) by simp [Cell,mul_assoc]; omega)
  have he : Distinct (2*L) H (fun i => Z (loc (e i))) := by
    intro x y j k h
    exact e.injective (point_unique h)
  exact resolves θ he (b := fun _ => 2) (fun _ => by decide) (by simp; omega)

theorem two_tests (hm : L*H = 2*N) (θ : Twist) :
    ∃ J : State (Orb (Cell L H)) →ₗ[ℂ] (Fin 2 → ℂ),
      ∀ ψ, Dark θ N ψ → J ψ = 0 → ψ = 0 := by
  classical
  have hp : 0 < N := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (Nat.pos_of_ne_zero (NeZero.ne H))
    omega
  obtain ⟨t,ht,hd⟩ := double_sensors hm θ
  let x : Fin N := ⟨0,hp⟩
  let s := univ.erase x
  have hs : s.card = N-1 := by simp [s]
  obtain ⟨A,hA⟩ := detectors hm ht θ s (by omega)
  let J : State (Orb (Cell L H)) →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi fun k => (observe ∅).toLinearMap.comp ((jet L H θ (t x) k.val).comp A)
  refine ⟨J,fun ψ hψ hJ => ?_⟩
  obtain ⟨hn,hy,he⟩ := hA ψ hψ
  rw [show N-s.card = 1 by omega] at hn
  have h0 : Pin θ t (fun _ => 2) (A ψ) := by
    intro i k hk
    by_cases hi : i = x
    · subst i
      have hu : Sector 0 (jet L H θ (t x) k (A ψ)) := by
        unfold jet
        split <;> exact take_sector hn.sector _
      exact hu.vacuum (congrFun hJ (⟨k,hk⟩ : Fin 2))
    · exact hy i (mem_erase.mpr ⟨hi,mem_univ _⟩) k hk
  have hv := hd _ (read_sheet θ (A ψ)) (read_vanishes h0 (fun _ => le_rfl))
  by_contra hne
  exact he hne (read_injective hn.low hn.sector hv)

theorem upper_two (hm : L*H = 2*N) (θ : Twist) :
    finrank ℂ (ground L H θ N) ≤ 2 := by
  obtain ⟨J,hJ⟩ := two_tests hm θ
  have hi : Function.Injective (J.domRestrict (ground L H θ N)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ψ hψ
    exact Subtype.ext (hJ ψ ψ.property hψ)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- The physical fixed-charge subspace intersected with the *operator*
kernel of the unprojected parent. -/
def canonicalKernel (L H : ℕ) (θ : Twist) (μ : ℝ) (N : ℕ) :=
  LinearMap.ker (charge (Orb (Cell L H)) - (N:ℂ) • LinearMap.id) ⊓
  LinearMap.ker (hard L H θ μ N)

theorem canonical_eq (hn : 3 ≤ N) (θ : Twist) (μ : ℝ) :
    canonicalKernel L H θ μ N = ground L H θ N := by
  ext ψ
  rw [canonicalKernel,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,charge_iff]
  change _ ↔ Dark θ N ψ
  exact ⟨fun h => (hard_iff h.1 hn μ).mp h.2,
    fun h => ⟨h.sector,(hard_iff h.sector hn μ).mpr h⟩⟩

theorem physical_upper (hm : L*H = 2*N) (hn : 3 ≤ N) (θ : Twist) (μ : ℝ) :
    finrank ℂ (canonicalKernel L H θ μ N) ≤ 2 := by
  rw [canonical_eq hn]
  exact upper_two hm θ

end FCI.Bose
