module

public import FCI.Bose.Cap.Exact
public import FCI.Bose.Cap.PairLoad

/-!
# A contact detector for each node, with the square root of its weight
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
open Cooling
variable {i j : SiteId L H}
variable {p : Rule K t i}

structure Grid (L H K : ℕ) (t : Twist) where
  rule : ∀ i : SiteId L H, Rule K t i

def grid (L H K : ℕ) (t : Twist) : Grid L H K t :=
  ⟨fun i => Classical.choice (rule_exists K t i)⟩

def Rule.amp (p : Rule K t i) (u : p.I) : ℂ := √(p.price u)

theorem Rule.amp_sq (p : Rule K t i) (u : p.I) : ‖p.amp u‖^2 = p.price u := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (p.price_nn u)]

def Rule.word (p : Rule K t i) (u : p.I) : Word (SiteId L H) → ℂ :=
  p.amp u • twoWord (Canonical.probe L H t (p.point u))

theorem Rule.detect (p : Rule K t i) (u : p.I) (v : Full L H K) :
    Cap.detect K (p.word u) v = p.amp u • removed t v (p.point u) := by
  rw [word,detect_scale,detect_two,LinearMap.smul_apply]; rfl

theorem Rule.row (p : Rule K t i) (v : Full L H K) :
    (∑ u, ‖Cap.detect K (p.word u) v‖^2) = portion t v i := by
  rw [← p.portion_eq]
  exact sum_congr rfl fun u _ => by rw [p.detect,norm_smul,mul_pow,p.amp_sq]; rfl

variable (G : Grid L H K t)

abbrev Grid.Node := Σ i, (G.rule i).I
abbrev Grid.Idx := G.Node ⊕ SiteId L H

def Grid.pairs (z : G.Node) := (G.rule z.1).word z.2
def Grid.all : G.Idx → Word (SiteId L H) → ℂ :=
  Sum.elim G.pairs (fun i => oneWord (upper L H t i))

def Grid.anchor : G.Idx → Cell L H :=
  Sum.elim (fun z => z.1.1) (fun i => i.1)

theorem portion_total [NeZero L] [NeZero H] (t : Twist) (v : Full L H K) :
    ∑ i, portion t v i = contact t v := by
  have he := mosaic_shift (Canonical.mass t v) (mass_cont t v) (mass_move t v) 0
  simp only [add_zero] at he
  simp only [portion,atTile,←mul_sum,←he]
  rfl

theorem Grid.pair_sum [NeZero L] [NeZero H] (v : Full L H K) :
    (∑ z, ‖detect K (G.pairs z) v‖^2) = contact t v := by
  rw [Fintype.sum_sigma,← portion_total]
  exact sum_congr rfl fun i _ => (G.rule i).row v

theorem Grid.all_sum [NeZero L] [NeZero H] (v : Full L H K) :
    (∑ z, ‖detect K (G.all z) v‖^2) = cost t v := by
  simp only [Fintype.sum_sum_type,Grid.all,Sum.elim_inl,Sum.elim_inr,G.pair_sum,detect_one,cost,countQ]

end FCI.Bose.Cap
