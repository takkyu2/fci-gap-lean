module

public import FCI.Bose.Cap.Design

/-!
# A volume-independent finite-occupation square with every distant cascade intact
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

abbrev Grid.ChannelId (G : Grid L H K t) := G.Idx ⊕ SiteId L H

def Grid.center (G : Grid L H K t) : G.ChannelId → Cell L H :=
  Sum.elim G.anchor (fun i => i.1)

def Grid.apart [NeZero L] [NeZero H] (G : Grid L H K t) (R : ℝ) (x y : G.ChannelId) :=
  farAt R (G.center x) (G.center y)

variable [NeZero L] [NeZero H] (p : Design)

theorem Grid.apart_eq (G : Grid L H K t) (R : ℝ) :
    G.apart R = jointFlag (G.flag (farAt R)) (G.away R)
      (fun i j : SiteId L H => farAt R i.1 j.1) := by
  funext x y
  rcases x with x|x <;> rcases y with y|y <;> try rfl
  change farAt R x.1 (G.anchor y) = farAt R (G.anchor y) x.1
  simp only [farAt,sep_symm x.1]

theorem Design.square (hl : p.minimum ≤ L) (hh : p.minimum ≤ H)
    (hk : Fintype.card (SiteId L H)*p.c+1 < K)
    (G : Grid L H K t) (hv : Limited p.c v) :
    1/100 * ip v (shield p.c p.a (base t) v) +
      cascade (joint K G.all p.a) (G.apart p.R) v ≤ ‖shield p.c p.a (base t) v‖^2 := by
  have hf := p.fit L H t
  have hs := p.reserve L H hl hh K _ hk t v hv.below
  have hw := hf.near hv p.fund.pos (p.wrap L H hl hh) p.small
  have he := G.reserve_of_near (far_self p.nonneg) hv.below (by omega) hs hw
  rw [G.apart_eq]
  exact capped_square p.fund hv hv.below (by omega) G.rep (hf.light G p.attenuate)
    (fun _ => far_self p.nonneg _) he

theorem uniform_square :
    ∃ d : Design, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], d.minimum ≤ L → d.minimum ≤ H →
      ∀ K : ℕ, Fintype.card (SiteId L H)*d.c+1 < K → ∀ t : Twist,
        ∀ G : Grid L H K t, ∀ v : Full L H K, Limited d.c v →
        1/100 * ip v (shield d.c d.a (base t) v) +
          cascade (joint K G.all d.a) (G.apart d.R) v ≤ ‖shield d.c d.a (base t) v‖^2 :=
  ⟨design,fun _ _ _ _ hl hh _ hk _ G _ hv => design.square hl hh hk G hv⟩

end FCI.Bose.Cap
