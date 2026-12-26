module

public import FCI.Bose.Bridge.Network

/-!
# A unital isometric local extension of the spin operators
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

variable {Z : BOp ι}

def extend : BOp ι →ₗ[ℂ] Bounded ι where
  toFun Z := toObs ((put ι).comp (Z.toLinearMap.comp (get ι)))
  map_add' Z W := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (put ι) (Z (get ι v)) (W (get ι v))
  map_smul' c Z := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (put ι) c (Z (get ι v))

theorem extend_apply (Z : BOp ι) (v : Room ι) : extend Z v = put ι (Z (get ι v)) := rfl

theorem read_extend (Z : BOp ι) : read (extend Z) = Z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [read_apply,extend_apply,get_put,get_put]

theorem extend_le (Z : BOp ι) : ‖extend Z‖ ≤ ‖Z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [extend_apply,put_norm]
  exact (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (get_le v) (norm_nonneg _))

def encode : BOp ι →ₗ[ℂ] Bounded ι := (network ι).op.toLinearMap.comp extend

theorem encode_put (Z : BOp ι) (ψ : State ι) : encode Z (put ι ψ) = put ι (Z ψ) :=
  (network ι).act (X:=extend Z) (Z:=Z) (fun φ => by rw [extend_apply,get_put]) ψ

theorem read_encode (Z : BOp ι) : read (encode Z) = Z := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [read_apply,encode_put,get_put]

theorem encode_norm (Z : BOp ι) : ‖encode Z‖ = ‖Z‖ :=
  le_antisymm (((network ι).contract _).trans (extend_le Z))
    ((congrArg Norm.norm (read_encode Z).symm).le.trans (read_le _))

theorem encode_one : encode (1 : BOp ι) = 1 :=
  (read_ext (show read (extend (1:BOp ι)) = read 1 by rw [read_extend,read_one])).trans
    (network ι).unital

theorem encode_star (Z : BOp ι) : encode (star Z) = star (encode Z) := by
  change (network ι).op (extend (star Z)) = star ((network ι).op (extend Z))
  rw [← (network ι).star_eq]
  apply read_ext
  rw [read_extend,read_star,read_extend]

theorem encode_supported (h : Spin.Supported S d Z) :
    Relax.Supported S d (encode Z) := by
  obtain ⟨W,hw,he⟩ := lift_spin design.buffer h
  have hr : read (extend Z) = read (toObs W) := by
    rw [read_extend]
    apply ContinuousLinearMap.ext
    intro ψ
    change Z.toLinearMap ψ = get ι (W (put ι ψ))
    rw [put,he]
    exact (get_put _).symm
  change Relax.Supported S d ((network ι).op (extend Z))
  rw [read_ext hr]
  exact (network ι).support hw

end FCI.Bose.Bridge
