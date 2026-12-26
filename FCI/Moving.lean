module

public import FCI.Recover

/-!
# A smooth frame on the twist plane in the physical Fock space

The frame has a nontrivial boundary transition. No orthonormality of
the map from analytic sections to the physical space is assumed.
-/

@[expose] public section
noncomputable section
open Module
open scoped ContDiff
namespace FCI.Box
open Fock

variable {L H N : ℕ} {θ : Twist}

theorem ground_injective (L H N : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    Function.Injective ((wave L H θ N).domRestrict (ground L H θ N)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ψ he
  have hv : ZeroMode θ N ψ.val := ψ.property
  exact Subtype.ext (wave_injective hv.low hv.sector he)

variable (L H N) [NeZero L] [NeZero H]

def waveEquiv (θ : Twist) : (ground L H θ N) ≃ₗ[ℂ] (images L H θ N) := by
  let f := (wave L H θ N).domRestrict (ground L H θ N)
  exact LinearEquiv.ofBijective (f.codRestrict (images L H θ N)
    (fun ψ => ⟨ψ.val,ψ.property,rfl⟩))
    ⟨fun _ _ he => ground_injective L H N θ (congrArg Subtype.val he),
      by rintro ⟨g,ψ,hψ,rfl⟩; exact ⟨⟨ψ,hψ⟩,rfl⟩⟩

def transport (θ : Twist) : images L H 0 N →ₗ[ℂ] images L H θ N :=
  (move N (twistShift L H θ)).restrict fun _ hg => (sends_shift L H θ).images hg

def moving (θ : Twist) : images L H 0 N →ₗ[ℂ] Space L H :=
  (ground L H θ N).subtype.comp
    ((waveEquiv L H N θ).symm.toLinearMap.comp (transport L H N θ))

theorem moving_ground (θ : Twist) (f : images L H 0 N) :
    moving L H N θ f ∈ ground L H θ N :=
  ((waveEquiv L H N θ).symm (transport L H N θ f)).property

theorem moving_wave (θ : Twist) (f : images L H 0 N) :
    wave L H θ N (moving L H N θ f) = move N (twistShift L H θ) f.val := by
  exact congrArg Subtype.val ((waveEquiv L H N θ).apply_symm_apply (transport L H N θ f))

theorem moving_injective (θ : Twist) : Function.Injective (moving L H N θ) := by
  intro f g he
  have hu := congrArg (wave L H θ N) he
  rw [moving_wave,moving_wave] at hu
  exact Subtype.ext (move_injective _ _ hu)

theorem moving_smooth (f : images L H 0 N) :
    ContDiff ℝ ∞ (fun θ => moving L H N θ f) := by
  have hv (θ) : ZeroMode θ N (moving L H N θ f) := moving_ground L H N θ f
  apply recover_smooth (n := N) _ (fun t => (hv t).low) (fun t => (hv t).sector)
  obtain ⟨f,ψ,hψ,rfl⟩ := f
  unfold WaveSmooth
  simp only [moving_wave]
  exact smooth_move ψ N

variable {L H N}

theorem moving_range (hm : L*H = 3*N) (θ : Twist) :
    LinearMap.range (moving L H N θ) = ground L H θ N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨f,rfl⟩
    exact moving_ground _ _ _ _ _
  · rw [LinearMap.finrank_range_of_inj (moving_injective _ _ _ _),
      images_finrank,ground_three hm,ground_three hm]

end FCI.Box
