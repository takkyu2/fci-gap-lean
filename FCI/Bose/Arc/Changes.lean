module

public import FCI.Bose.Arc.Packets

/-!
# Carrying one speed factor through the quartic interaction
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
variable {A' B' : EndD L H} {u w C P : ℝ}

structure Changes (d : Scale L H r V) (x : Cell L H) (q : ℤ)
    (M u : ℝ) (A B : EndD L H) : Prop where
  left : Packet d x q M A
  right : Packet d x q M B
  diff : Packet d x q (u*M) (B-A)

namespace Changes

theorem mul (h : Changes d x q M u A A') (k : Changes d x e N w B B') :
    Changes d x (q+e) (M*N) (u+w) (A*B) (A'*B') := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,?_⟩
  have hh := (h.diff.mul k.right).plus (h.left.mul k.diff)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at hh
  exact hh.mono (le_of_eq (by ring))

theorem adj (h : Changes d x q M u A A') : Changes d x (-q) M u (star A) (star A') :=
  ⟨h.left.adj,h.right.adj,by rw [← star_sub]; exact h.diff.adj⟩

theorem smul (h : Changes d x q M u A A') (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Changes d x q M u (z • A) (z • A') := by
  refine ⟨(h.left.smul z).mono (mul_le_of_le_one_left h.left.nn hz),
    (h.right.smul z).mono (mul_le_of_le_one_left h.right.nn hz),?_⟩
  rw [← smul_sub]
  exact (h.diff.smul z).mono (mul_le_of_le_one_left h.diff.nn hz)

theorem of_fixed (h : Packet d x q M A) : Changes d x q M 0 A A :=
  ⟨h,h,by rw [sub_self,zero_mul]; exact .zero ..⟩

theorem mono (h : Changes d x q M u A A') (hu : 0 ≤ u) (hm : M ≤ N) :
    Changes d x q N u A A' :=
  ⟨h.left.mono hm,h.right.mono hm,h.diff.mono (mul_le_mul_of_nonneg_left hm hu)⟩

theorem sum {I : Type*} {s : Finset I} {F G : I → EndD L H} {m : I → ℝ}
    (h : ∀ i ∈ s, Changes d x q (m i) u (F i) (G i)) :
    Changes d x q (∑ i ∈ s, m i) u (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  refine ⟨Packet.sum fun i hi => (h i hi).left,Packet.sum fun i hi => (h i hi).right,?_⟩
  rw [mul_sum,← sum_sub_distrib]
  exact Packet.sum fun i hi => (h i hi).diff

theorem atom (hr : 0 ≤ R) (hs : Spin.Supported (towers (d.region x R)) q A)
    (hn : ‖A‖ ≤ 1) {z w : ℂ} (hf : Price u M z w) :
    Changes d x q (M*exp (4*r*R)) u (z • A) (w • A) := by
  have hx (z : ℂ) (D : ℝ) (hh : ‖z‖ ≤ D) :
      Packet d x q (D*exp (4*r*R)) (z • A) := by
    refine (Packet.atom hr (hs.smul z)).mono ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
      (norm_nonneg _) hn).trans hh) (exp_pos _).le
  exact ⟨hx _ _ hf.left,hx _ _ hf.right,by rw [← sub_smul,← mul_assoc]; exact hx _ _ hf.diff⟩

end Changes

structure Chargeless (d : Scale L H r V) (x : Cell L H) (M N : ℝ) (A B : EndD L H) :
    Prop where
  left : Series d x M A
  right : Series d x M B
  diff : Series d x N (B-A)

theorem Changes.integrate {F G : ℂ → EndD L H}
    (hf : Continuous F) (hg : Continuous G)
    (h : ∀ z ∈ disk a, Changes d x 0 M u (F z) (G z)) :
    Chargeless d x (volume.real (disk a) * M) (volume.real (disk a) * (u*M))
      (∫ z in disk a, F z) (∫ z in disk a, G z) := by
  refine ⟨Series.integrate hf (fun z hz => (h z hz).left.series),
    Series.integrate hg (fun z hz => (h z hz).right.series),?_⟩
  rw [← integral_sub (hg.continuousOn.integrableOn_compact (disk_compact a))
    (hf.continuousOn.integrableOn_compact (disk_compact a))]
  exact Series.integrate (hg.sub hf) (fun z hz => (h z hz).diff.series)

end FCI.Bose.Canonical.Arc
