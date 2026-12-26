module

public import FCI.Bose.Cap.Joint

/-!
# Reduction of the capped square to the canonical pair reserve
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

variable {σ : Type} [Fintype σ] {D : σ → Word (SiteId L H) → ℂ}
    {f : σ → σ → Bool} {d : σ → SiteId L H → Bool} {g : SiteId L H → SiteId L H → Bool}
    {T a : ℝ} {c : ℕ}

def base (t : Twist) (v : Full L H K) := combined L H K t v

def Reserve (D : σ → Word (SiteId L H) → ℂ) (f : σ → σ → Bool) (t : Twist)
    (v : Full L H K) :=
  1/40 * cost t v + pairCount (upper L H t) v + cascade (fun z => detect K (D z)) f v ≤
    ‖base t v‖^2

theorem shield_ip (a : ℝ) (t : Twist) (hv : Limited c v) :
    ip v (shield c a (base t) v) = cost t v + ip v (deterrent K a v) := by
  rw [shield,ip,inner_add_right,hv.inner_clip,Complex.add_re,←ip,←ip,base,combined_ip]

theorem capped_square [NeZero L] [NeZero H] (h : Funded T a c)
    (hv : Limited c v) (hh : Below n v) (hn : n < K) (hr : Represents D (base (K:=K) t))
    (he : Light T c D d) (hg : ∀ i, g i i = false) (hs : Reserve D f t v) :
    1/100 * ip v (shield c a (base t) v) + cascade (joint K D a) (jointFlag f d g) v ≤
      ‖shield c a (base t) v‖^2 := by
  rw [shield_ip a t hv,joint_pairs,shield]
  have hu : 0 ≤ ip v (deterrent K a v) := by
    rw [deterrent_ip]
    exact sum_nonneg fun _ _ => sq_nonneg _
  unfold Reserve at hs
  linarith only [hs,hu,tolls_nn a v,pairCount_nn (upper L H t) v,cost_nn t v,
    h.absorb he.pos t hh hn, hr.save_high h.toCut hv he hg]

end FCI.Bose.Cap
