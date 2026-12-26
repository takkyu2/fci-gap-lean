module

public import FCI.Bose.Arc.PriceBook

/-!
# An extensive decomposition with one uniform radius and a boundary-localized difference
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

namespace Chargeless

theorem add (h : Chargeless d x M N A A') (k : Chargeless d x C P B B') :
    Chargeless d x (M+C) (N+P) (A+B) (A'+B') := by
  refine ⟨h.left.plus k.left,h.right.plus k.right,?_⟩
  rw [add_sub_add_comm]; exact h.diff.plus k.diff

theorem mul (h : Chargeless d x M N A A') (z : ℂ) :
    Chargeless d x (‖z‖*M) (‖z‖*N) (z • A) (z • A') :=
  ⟨h.left.smul z,h.right.smul z,by rw [← smul_sub]; exact h.diff.smul _⟩

theorem sum {I : Type*} [Fintype I] {F G : I → EndD L H}
    (h : ∀ i, Chargeless d x M N (F i) (G i)) :
    Chargeless d x (Fintype.card I * M) (Fintype.card I * N) (∑ i, F i) (∑ i, G i) := by
  have ht (t : ℝ) : (Fintype.card I:ℝ)*t = ∑ _ : I, t := by simp
  rw [ht M,ht N]
  refine ⟨Series.sum fun i _ => (h i).left,Series.sum fun i _ => (h i).right,?_⟩
  rw [← sum_sub_distrib]
  exact Series.sum fun i _ => (h i).diff

theorem mono (h : Chargeless d x M N A A') (hm : M ≤ C) (hn : N ≤ P) :
    Chargeless d x C P A A' := ⟨h.left.mono hm,h.right.mono hm,h.diff.mono hn⟩

end Chargeless

variable [NeZero L] [NeZero H]

def Plan.site (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) :=
  (weight:ℂ) • p.test a s i + ∑ b : Bool, p.link a s (b,i)

def Plan.cell (p : Plan L H) (a : Site) (s : ℝ) (x : Cell L H) :=
  ∑ i : Fin 2, p.site a s (x,i)

omit [NeZero L] [NeZero H] in
theorem Plan.assemble (p : Plan L H) (a : Site) (s : ℝ) :
    ∑ x, p.cell a s x = p.ham a s := by
  have he : ∑ i, ∑ b : Bool, p.link a s (b,i) = boundedOp (hop (p.high a s)) := by
    rw [sum_comm,← Fintype.sum_prod_type (f:=p.link a s)]
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact (hop_rows _ _).symm
  rw [Plan.ham,← he,smul_sum,← sum_add_distrib]
  exact (Fintype.sum_prod_type (p.site a s)).symm

end FCI.Bose.Canonical.Arc

namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x : Cell L H} {a : Site}
variable {p : Plan L H} {m : Bool} {B s t l : ℝ}

namespace Book
variable (k : Book a)

def cellCost := 2*(‖(weight:ℂ)‖*k.cost + 2*k.cap)
theorem cellCost_nn : 0 ≤ k.cellCost := by
  have hn := k.nn
  have hh := k.cost_nn
  unfold cellCost
  positivity

theorem cell (h : Safe a p B) (g : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Cell L H) :
    Chargeless (fast L H k.pos) x k.cellCost (4*k.pace B s t c l x*k.cellCost)
      (p.cell a s x) (p.cell a t x) := by
  have he (i : Fin 2) (b : Bool) := k.link h g hs ht (b,(x,i))
  have hl (i : Fin 2) (b : Bool) :
      Chargeless (fast L H k.pos) x k.cap (k.pace B s t c l x*k.cap)
        (p.link a s (b,(x,i))) (p.link a t (b,(x,i))) :=
    ⟨(he i b).left.series,(he i b).right.series,(he i b).diff.series⟩
  have hh := Chargeless.sum (F:=fun i => p.site a s (x,i)) (G:=fun i => p.site a t (x,i))
    (x:=x) (d:=fast L H k.pos)
    (M:=‖(weight:ℂ)‖ * k.cost + Fintype.card Bool * k.cap)
    (N:=‖(weight:ℂ)‖ * (4*k.pace B s t c l x*k.cost) +
      Fintype.card Bool * (k.pace B s t c l x*k.cap)) fun i : Fin 2 =>
    ((k.test h g hs ht (x,i)).mul weight).add (Chargeless.sum (hl i))
  simp only [Fintype.card_bool,Fintype.card_fin,Nat.cast_ofNat] at hh
  apply hh.mono le_rfl
  unfold cellCost
  linarith only [mul_nonneg (k.pace_nn h.nn s t c l x) k.nn]
end Book

end FCI.Bose.Canonical.Arc
