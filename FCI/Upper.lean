module

public import FCI.Last

/-!
# At most three zero modes at one third, for all twists

The full map consists of N−1 point evaluations followed by the first
three jets at the last point. This gives exactly three scalar tests.
-/

@[expose] public section
noncomputable section
open Finset Module
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem triple_sensors (hm : L*H = 3*N) (θ : Twist) :
    ∃ t : Fin N → ℂ, Distinct L H t ∧ Determines L H θ t (fun _ => 3) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card (Cell L H) by simp [Cell]; omega)
  have he : Distinct L H (fun i => Z (loc (e i))) := by
    intro x y j k h
    exact e.injective (point_unique h)
  exact determines θ he (b := fun _ => 3) (fun _ => by decide) (by simp; omega)

theorem three_tests (hm : L*H = 3*N) (θ : Twist) :
    ∃ J : State (Orb (Cell L H)) →ₗ[ℂ] (Fin 3 → ℂ),
      ∀ ψ, ZeroMode θ N ψ → J ψ = 0 → ψ = 0 := by
  classical
  have hp : 0 < N := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (Nat.pos_of_ne_zero (NeZero.ne H))
    omega
  obtain ⟨t,ht,hd⟩ := triple_sensors hm θ
  let x : Fin N := ⟨0,hp⟩
  let s := univ.erase x
  have hs : s.card = N-1 := by simp [s]
  obtain ⟨A,hA⟩ := detectors hm ht θ s (by omega)
  let J : State (Orb (Cell L H)) →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi fun k => (observe ∅).toLinearMap.comp ((modes L H θ (t x) k.val).comp A)
  refine ⟨J,fun ψ hψ hJ => ?_⟩
  obtain ⟨hn,hy,he⟩ := hA ψ hψ
  rw [show N-s.card = 1 by omega] at hn
  have h0 : Pinned θ t (fun _ => 3) (A ψ) := by
    intro i k hk
    by_cases hi : i = x
    · subst i
      have hu : Sector 0 (modes L H θ (t x) k (A ψ)) := hn.sector.mode _
      exact hu.vacuum (congrFun hJ (⟨k,hk⟩ : Fin 3))
    · exact hy i (mem_erase.mpr ⟨hi,mem_univ _⟩) k hk
  have hv := hd _ (read_section θ (A ψ)) (read_vanishes h0 (fun _ => le_rfl))
  by_contra hne
  exact he hne (read_injective hn.low hn.sector hv)

theorem upper_three (hm : L*H = 3*N) (θ : Twist) :
    finrank ℂ (ground L H θ N) ≤ 3 := by
  obtain ⟨J,hJ⟩ := three_tests hm θ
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
  LinearMap.ker (parent L H θ μ N)

theorem charge_iff {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {ψ : State ι} :
    (charge ι - (n:ℂ) • LinearMap.id : Op ι) ψ = 0 ↔ Sector n ψ := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨?_,fun h => h.charge_eq⟩
  intro h s hs
  have hh := congrArg (fun v : State ι => v s) h
  dsimp only at hh
  rw [charge_at,PiLp.smul_apply,smul_eq_mul] at hh
  exact_mod_cast mul_right_cancel₀ hs hh

theorem canonical_eq (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) (μ : ℝ) :
    canonicalKernel L H θ μ N = ground L H θ N := by
  ext ψ
  rw [canonicalKernel,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,charge_iff]
  change _ ↔ ZeroMode θ N ψ
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨hq,hc⟩ := (parent_kernel hm hs hn θ μ).mp h
    exact ⟨hn,low_iff.mpr hq,contact_zero.mp hc⟩
  · intro h
    exact ⟨h.sector,(parent_kernel hm hs h.sector θ μ).mpr
      ⟨low_iff.mp h.low,contact_zero.mpr h.pair⟩⟩

theorem physical_upper (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) (μ : ℝ) :
    finrank ℂ (canonicalKernel L H θ μ N) ≤ 3 := by
  rw [canonical_eq hm hs]
  exact upper_three hm θ

end FCI.Box
