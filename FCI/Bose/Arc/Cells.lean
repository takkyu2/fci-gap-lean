module

public import FCI.Bose.Arc.Embed
public import FCI.Bose.Spin.Indicators
public import FCI.SignalShift

/-!
# Translation preserves the spin hole sectors and all detector bounds
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Fock Cooling Box Flow Screen _root_.FCI.Frame
variable {L H n N : ℕ} [NeZero L] [NeZero H] {θ : Twist} {u x : Cell L H}
  {T : Op (Index L H)} {l ν M : ℝ} {A : EndC L H}
variable (ht : Net.Implements T (shiftCell u) (border θ u))
include ht
theorem shift_unit : boundedOp T ∈ _root_.unitary (EndC L H) := by
  let U := boundedOp T
  have hu : Function.Surjective U :=
    LinearMap.injective_iff_surjective.mp (⟨T,ht.norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective
  have hh (v) : star U (U v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact Spin.inner_eq ht ..
  refine ⟨ContinuousLinearMap.ext hh,ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨v,rfl⟩ := hu v
  change U (star U (U v)) = U v
  rw [hh]

theorem pull_intertwine {X Y : EndC L H} (he : ∀ w, X (T w) = T (Y w)) :
    Flow.pull (boundedOp T) X = Y := by
  rw [Flow.pull_apply,mul_assoc,
    show X * boundedOp T = boundedOp T * Y from ContinuousLinearMap.ext he,
    ← mul_assoc,show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_mul]


theorem lower_transform {v : Space L H} (hv : Low (Bose.plane L H θ) v) (a : Site)
    (ha : cellOf L H a = u) (z : ℂ) :
    Motion.scalarPhase L H θ a • Bose.probe L H θ z (T v) =
      displacer (pos a) z • T (Bose.probe L H θ (z+pos a) v) := by
  have hr (f : Index L H → ℂ) :
      Bose.row f (T v) = ∑ i, f i • (border θ u i • T (Bose.lower (shiftCell u i) v)) := by
    simp only [row_apply,ht.step]
  have hx (i : Index L H) :
      Bose.row (shift L H θ (pos a) i) v =
        (Motion.scalarPhase L H θ a * border θ u i) • Bose.lower (shiftCell u i) v := by
    rw [shift_cell,ha,← hv.project (shiftCell u i)]
    simp only [row_apply,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul]
  have he := read_shift (Net.cell_sends L H θ a) z
  have he' := congrArg (fun f => T (Bose.row f v)) he
  rw [show Bose.row (Matrix.vecMul (read L H θ z) (shift L H θ (pos a))) v =
      ∑ i, read L H θ z i • Bose.row (shift L H θ (pos a) i) v by
        simp only [row_apply,Matrix.vecMul,dotProduct,sum_smul,smul_sum,mul_smul]
        rw [sum_comm],map_sum] at he'
  have hz : Bose.row (displacer (pos a) z • read L H θ (z+pos a)) v =
      displacer (pos a) z • Bose.probe L H θ (z+pos a) v := by
    simp only [Bose.probe,read,row_apply,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul]
  rw [hz,map_smul] at he'
  rw [← he',Bose.probe,hr,smul_sum]
  exact sum_congr rfl fun i _ => by rw [hx,map_smul,map_smul,mul_smul,smul_comm]; rfl

theorem shift_ground {v : Space L H} (hv : v ∈ Bose.ground L H θ n) :
    T v ∈ Bose.ground L H θ n := by
  have h : Dark θ n v := hv
  have hr (i j : Index L H) :
      (1-Bose.plane L H θ : Mono L H) i j * border θ u j =
        border θ u i * (1-Bose.plane L H θ : Mono L H) (shiftCell u i) (shiftCell u j) := by
    rw [Matrix.sub_apply,Matrix.sub_apply,sub_mul,mul_sub,Bose.plane,twisted_row]
    simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
    by_cases e : i = j <;> simp [e]
  refine show Dark θ n (T v) from ⟨?_,mem_sector.mp (ht.conserves.sector n v
    (mem_sector.mpr h.sector)),?_⟩
  · intro i
    rw [ht.rows (hr i),h.low,map_zero,smul_zero]
  intro z
  have ha := cellOf_loc u
  let a := loc u
  have he : Motion.scalarPhase L H θ a ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Motion.scalar_norm]; exact one_ne_zero)
  have hb : Low (Bose.plane L H θ) (Bose.probe L H θ (z+pos a) v) := h.low.row _
  have hp : Bose.probe L H θ (z+pos a) (Bose.probe L H θ (z+pos a) v) = 0 := h.pair _
  refine (smul_eq_zero.mp ?_).resolve_left he
  refine (smul_eq_zero.mp ?_).resolve_left he
  rw [diagonalPair,← map_smul,lower_transform ht h.low a ha,map_smul,smul_comm,
    lower_transform ht hb a ha,hp,map_zero,smul_zero,smul_zero]
theorem shift_back {v : Space L H} (hv : v ∈ Bose.ground L H θ n) :
    star (boundedOp T) v ∈ Bose.ground L H θ n := by
  let V := Bose.ground L H θ n
  let F : V →ₗ[ℂ] V := T.restrict (fun _ h => shift_ground ht h)
  have hi : Function.Injective F := fun _ _ e =>
    Subtype.ext ((⟨T,ht.norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi ⟨v,hv⟩
  have he : boundedOp T w.val = v := congrArg Subtype.val hw
  rw [← he,← mul_apply_eq_comp,
    show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_apply_eq_self]
  exact w.property

theorem shift_local {R : ℝ} (ha : Spin.Supported (sites (inside x R)) 0 A) :
    Spin.Supported (sites (inside (x+u) R)) 0 (Flow.pull (boundedOp T) A) := by
  obtain ⟨B,hB,he⟩ := Spin.translate ht (Mesh.shift_sites x u R) ha
  have hb : Flow.pull (boundedOp T) A = boundedOp B := by
    rw [Flow.pull_apply,mul_assoc,
      show A * boundedOp T = boundedOp T * boundedOp B from ContinuousLinearMap.ext he,
      ← mul_assoc,show star (boundedOp T) * boundedOp T = 1 from (shift_unit ht).1,one_mul]
  rw [hb]
  exact hB

theorem shift_tail (ha : Spin.SqrtTail x 0 ν l M A) :
    Spin.SqrtTail (x+u) 0 ν l M (Flow.pull (boundedOp T) A) := by
  have h := shift_unit ht
  refine ⟨ha.pos,ha.one,(pull_norm h _).trans ha.norm,fun z hz => ?_⟩
  obtain ⟨B,hB,he⟩ := ha.approx z hz
  refine ⟨_,shift_local ht hB,?_⟩
  rw [← map_sub]
  exact (pull_norm h _).trans he

theorem shift_signal (ha : Spin.Detector (Bose.ground L H θ N) (Bose.ground L H θ n) x ν l M A) :
    Spin.Detector (Bose.ground L H θ N) (Bose.ground L H θ n) (x+u) ν l M (Flow.pull (boundedOp T) A) := by
  refine ⟨⟨fun v hv => ?_,fun v hv => ?_⟩,by rw [pull_star,ha.symm],shift_tail ht ha.tail⟩
  · rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      show A (boundedOp T v) = 0 from ha.kills _ (shift_ground ht hv),map_zero]
  · rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact shift_back ht (ha.acts _ (shift_ground ht hv))


end FCI.Bose.Canonical.Arc
