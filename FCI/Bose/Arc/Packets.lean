module

public import FCI.Bose.Arc.LightOrbit

/-!
# Products of charged local terms and exact integration in operator space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}
open _root_.FCI.Frame
variable {q e : ℤ} {a : Site}

inductive Packet (d : Scale L H r V) (x : Cell L H) (q : ℤ) : ℝ → EndD L H → Prop
  | atom {R : ℝ} {A : EndD L H} (hr : 0 ≤ R)
      (ha : Spin.Supported (towers (d.region x R)) q A) :
      Packet d x q (‖A‖ * exp (4*r*R)) A
  | plus {M N : ℝ} {A B : EndD L H} (ha : Packet d x q M A) (hb : Packet d x q N B) :
      Packet d x q (M+N) (A+B)
  | mono {M N : ℝ} {A : EndD L H} (ha : Packet d x q M A) (he : M ≤ N) : Packet d x q N A

namespace Packet

theorem zero (d : Scale L H r V) (x : Cell L H) (q : ℤ) : Packet d x q 0 0 := by
  simpa only [norm_zero,zero_mul] using
    atom (d:=d) (x:=x) (R:=0) le_rfl (Spin.Supported.zero _ q)

theorem sum {I : Type*} {s : Finset I} {F : I → EndD L H} {m : I → ℝ}
    (h : ∀ i ∈ s, Packet d x q (m i) (F i)) : Packet d x q (∑ i ∈ s, m i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero ..
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem nn (h : Packet d x q M A) : 0 ≤ M := by
  induction h with
  | atom => positivity
  | plus _ _ hi hj => exact add_nonneg hi hj
  | mono _ he hi => exact hi.trans he

theorem smul (h : Packet d x q M A) (z : ℂ) : Packet d x q (‖z‖*M) (z • A) := by
  induction h with
  | atom hr ha =>
    have he := atom (d:=d) (x:=x) hr (ha.smul z)
    rwa [norm_smul,mul_assoc] at he
  | plus _ _ hi hj => rw [mul_add,smul_add]; exact hi.plus hj
  | mono _ he hi => exact hi.mono (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem adj (h : Packet d x q M A) : Packet d x (-q) M (star A) := by
  induction h with
  | atom hr ha => simpa only [norm_adj] using atom (d:=d) (x:=x) hr ha.adj
  | plus _ _ hi hj => rw [star_add]; exact hi.plus hj
  | mono _ he hi => exact hi.mono he

theorem sub (h : Packet d x q M A) (g : Packet d x q N B) : Packet d x q (M+N) (A-B) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,sub_eq_add_neg] using h.plus (g.smul (-1))

theorem mul (h : Packet d x q M A) (g : Packet d x e N B) :
    Packet d x (q+e) (M*N) (A*B) := by
  induction h with
  | @atom R A hr ha =>
    induction g with
    | @atom D B hd hb =>
      have he (u : ℝ) (hu : u ≤ R+D) : d.region x u ⊆ d.region x (R+D) :=
        fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans hu⟩
      have h₁ := ha.mono (towers_mono (he R (le_add_of_nonneg_right hd)))
      have h₂ := hb.mono (towers_mono (he D (le_add_of_nonneg_left hr)))
      refine (atom (d:=d) (x:=x) (add_nonneg hr hd) (h₁.mul h₂)).mono ?_
      rw [mul_add,exp_add]
      exact (mul_le_mul_of_nonneg_right (norm_mul_le A B) (by positivity :
        0 ≤ exp (4*r*R)*exp (4*r*D))).trans_eq (by ring)
    | plus _ _ hi hj => rw [mul_add,mul_add]; exact hi.plus hj
    | mono _ he hi => exact hi.mono (mul_le_mul_of_nonneg_left he (by positivity))
  | plus _ _ hi hj => rw [add_mul,add_mul]; exact hi.plus hj
  | mono _ he hi => exact hi.mono (mul_le_mul_of_nonneg_right he g.nn)

theorem series (h : Packet d x 0 M A) : Series d x M A := by
  induction h with
  | atom hr ha => exact .atom hr ha
  | plus _ _ hi hj => exact hi.plus hj
  | mono _ he hi => exact hi.mono he

end Packet

theorem Series.integrate {F : ℂ → EndD L H} (hf : Continuous F)
    (h : ∀ z ∈ disk a, Series d x M (F z)) :
    Series d x (volume.real (disk a) * M) (∫ z in disk a, F z) := by
  have hn : volume (disk a) ≠ 0 :=
    (Metric.measure_closedBall_pos volume _ (extent_pos a)).ne'
  obtain ⟨I,hI,z,w,hz,hw,hs,he⟩ := positive_rule (disk_compact a) hn hf
  rw [← he,← hs,sum_mul]
  refine Series.sum fun i _ => ?_
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),Complex.coe_smul] using
    (h _ (hz i)).smul (w i)

end FCI.Bose.Canonical.Arc
