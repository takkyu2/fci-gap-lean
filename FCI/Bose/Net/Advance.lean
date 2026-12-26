module

public import FCI.Bose.Moving
public import FCI.MeshTwist

/-!
# Physical displacements and the wrapping edges of the mesh
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box
open Box.Mesh (right up angle wrap)

variable {L H : ℕ} [NeZero L] [NeZero H] {t s r : Twist} {u a : ℂ}

def advance (h : Sends L H t s u) (n : ℕ) :
    ground L H t n →ₗ[ℂ] ground L H s n :=
  (waveEquiv L H n s).symm.toLinearMap.comp
    (((transport n u).restrict fun _ hf => h.images hf).comp (waveEquiv L H n t).toLinearMap)

theorem advance_wave (h : Sends L H t s u) (n : ℕ) (v : ground L H t n) :
    wave L H s n (advance h n v).val = transport n u (wave L H t n v.val) :=
  congrArg Subtype.val ((waveEquiv L H n s).apply_symm_apply
    ⟨_,h.images (waveEquiv L H n t v).property⟩)

theorem advance_injective (h : Sends L H t s u) (n : ℕ) :
    Function.Injective (advance h n) := by
  intro v w he
  have hh := congrArg (fun v : ground L H s n => wave L H s n v.val) he
  rw [advance_wave,advance_wave] at hh
  exact ground_injective L H n t (transport_injective _ _ hh)

theorem advance_weyl {s' : Twist} (n : ℕ)
    (hx : Sends L H t s u) (hy : Sends L H t s' a)
    (hx' : Sends L H s' r u) (hy' : Sends L H s r a) :
    (advance hx' n).comp (advance hy n) =
    Complex.exp ((n:ℂ)*(skew u a/2)) • (advance hy' n).comp (advance hx n) := by
  apply LinearMap.ext
  intro v
  apply ground_injective L H n r
  simp only [LinearMap.domRestrict_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    map_smul,advance_wave]
  exact congrArg (fun T : Module.End ℂ (Points n → ℂ) => T (wave L H t n v.val)) (transport_weyl n u a)


variable {k : ℕ} [NeZero k]

def dx (L H k : ℕ) := pushTwist L H (angle k,0)
def dy (L H k : ℕ) := pushTwist L H (0,angle k)

theorem increment (t s : Twist) :
    Sends L H t (t+s) (pushTwist L H s) := by
  intro z j
  rw [pushTwist,skew_double,skew_shift,seam,seam]
  have he : conj (cis (s.1*j.1)*cis (s.2*j.2)) =
      Complex.exp (-(((s.1*j.1+s.2*j.2:ℝ):ℂ)*Complex.I)) := by
    rw [← cis_add,← cis_neg,cis,Complex.ofReal_neg,neg_mul]
  rw [← he]
  simp only [Prod.fst_add,Prod.snd_add,add_mul,cis_add,map_mul]
  ring

theorem east (t : Twist) (p : Cell k k) :
    Sends L H (Mesh.point t p) (Mesh.point t (right p)) (dx L H k) := by
  intro z j
  rw [dx,(increment (Mesh.point t p) (angle k,0) z j)]
  simp only [seam,Mesh.point,right,Prod.fst_add,Prod.snd_add,add_zero,Mesh.wrap]

theorem north (t : Twist) (p : Cell k k) :
    Sends L H (Mesh.point t p) (Mesh.point t (up p)) (dy L H k) := by
  intro z j
  rw [dy,(increment (Mesh.point t p) (0,angle k) z j)]
  simp only [seam,Mesh.point,Mesh.up,Prod.fst_add,Prod.snd_add,add_zero,Mesh.wrap]


end FCI.Bose.Net
