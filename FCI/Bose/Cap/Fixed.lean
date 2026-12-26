module

public import FCI.Bose.Cap.Reduced

/-!
# A uniform square on the genuine fixed-dimensional product space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {c : ℕ} {a : ℝ} {u z : Full L H c} [NeZero L] [NeZero H]

theorem Design.fixed (p : Design) (hl : p.minimum ≤ L) (hh : p.minimum ≤ H)
    (hc : p.c = c) (hs : c < K) (hk : Fintype.card (SiteId L H)*c+1 < K)
    (G : Grid L H K t) (u : Full L H c) :
    1/100 * ip u (gramOp (joint c G.all p.a) u) +
      cascade (joint c G.all p.a) (G.apart p.R) u ≤ ‖gramOp (joint c G.all p.a) u‖^2 := by
  subst c
  have he := p.square hl hh hk G (pad_limited hs.le u)
  rw [G.rep.project p.a hs,ip,pad_inner,←ip,pad_norm,pad_cascade p.a hs] at he
  exact he

omit [NeZero L] [NeZero H] in
theorem pad_mode (hc : c < K) (u : Full L H c) (f : SiteId L H → ℂ) :
    mode K f (pad hc.le u) = pad hc.le (mode c f u) := by
  simpa only [detect_one] using pad_detect hc u (oneWord f)

omit [NeZero L] [NeZero H] in
theorem pad_cost (hc : c < K) (u : Full L H c) (t : Twist) :
    cost t (pad hc.le u) = cost t u := by
  have he (x : ℂ) : removed t (pad hc.le u) x = pad hc.le (removed t u x) := by
    simp only [removed,hitAt,pair_apply,pad_mode hc,map_smul]
  simp only [cost,Canonical.contact,he,pad_norm,countQ,pad_mode hc]

omit [NeZero L] [NeZero H] in
def fee (a : ℝ) (t : Twist) (u : Full L H c) := cost t u + ip u (deterrent c a u)

theorem Grid.fee (G : Grid L H K t) (hc : c < K) (a : ℝ) (u : Full L H c) :
    ip u (gramOp (joint c G.all a) u) = Cap.fee a t u := by
  have he := shield_ip a t (pad_limited hc.le u)
  rw [G.rep.project a hc,pad_cost hc,pad_deterrent,ip,ip,pad_inner,pad_inner] at he
  exact he

end FCI.Bose.Cap
