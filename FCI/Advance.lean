module

public import FCI.FlatMesh

/-!
# Analytic magnetic transport on the physical subspaces

This map is a lift of the shift of each coordinate of the wave function.
It is used at every particle number, without changing the physical metric.
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box

variable {L H : ℕ} [NeZero L] [NeZero H] {t s r : Twist} {u a : ℂ}

def advance (h : Sends L H t s u) (n : ℕ) :
    ground L H t n →ₗ[ℂ] ground L H s n :=
  (waveEquiv L H n s).symm.toLinearMap.comp
    (((move n u).restrict fun _ hf => h.images hf).comp (waveEquiv L H n t).toLinearMap)

theorem advance_wave (h : Sends L H t s u) (n : ℕ) (v : ground L H t n) :
    wave L H s n (advance h n v).val = move n u (wave L H t n v.val) :=
  congrArg Subtype.val ((waveEquiv L H n s).apply_symm_apply
    ⟨_,h.images (waveEquiv L H n t v).property⟩)

theorem advance_injective (h : Sends L H t s u) (n : ℕ) :
    Function.Injective (advance h n) := by
  intro v w he
  have hh := congrArg (fun v : ground L H s n => wave L H s n v.val) he
  rw [advance_wave,advance_wave] at hh
  exact ground_injective L H n t (move_injective _ _ hh)

theorem advance_weyl {s' : Twist} (n : ℕ)
    (hx : Sends L H t s u) (hy : Sends L H t s' a)
    (hx' : Sends L H s' r u) (hy' : Sends L H s r a) :
    (advance hx' n).comp (advance hy n) =
    Complex.exp ((n:ℂ)*skew u a) • (advance hy' n).comp (advance hx n) := by
  apply LinearMap.ext
  intro v
  apply ground_injective L H n r
  simp only [LinearMap.domRestrict_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    map_smul,advance_wave]
  exact congrArg (fun T : Module.End ℂ (Points n → ℂ) => T (wave L H t n v.val)) (move_weyl n u a)

end FCI.Box
