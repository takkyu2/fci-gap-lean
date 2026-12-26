module

public import FCI.Bose.Loss.Removal
public import FCI.PulseDecay

/-!
# Local erasure after each hit and the exact dissipative rate
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}
variable {p : Design}
open Cooling
namespace Buffer
variable (b : Buffer p ε)

abbrev Idx (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :=
  Σ z : p.Index L H t, (b.wash ((p.net L H t).center z)).I

def composed (z : b.Idx L H t) : Act (SiteId L H) p.depth :=
  ((b.wash ((p.net L H t).center z.1)).op z.2).comp (p.jump L H t z.1)

def bath (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) : Pulse (p.space L H) where
  I := b.Idx L H t
  finite := inferInstanceAs (Fintype (b.Idx L H t))
  a _ := 1
  pos _ := zero_le_one
  op z := LinearMap.toContinuousLinearMap (b.composed z)

theorem wash_inner (y : Cell L H) (v w : p.space L H) :
    ∑ u, ip ((b.wash y).op u v) ((b.wash y).op u w) = ip v w := by
  let q := b.wash y
  have hh (u : q.I) : ‖q.op u (v+w)‖^2 = ‖q.op u v‖^2 +
      2 * ip (q.op u v) (q.op u w) + ‖q.op u w‖^2 := by
    rw [map_add,norm_add_sq (𝕜:=ℂ)]; rfl
  have h := q.law (v+w)
  simp only [hh,sum_add_distrib,←mul_sum,q.law] at h
  rw [norm_add_sq (𝕜:=ℂ)] at h
  change _ = ‖v‖^2+2*ip v w+‖w‖^2 at h
  change (∑ u, ip (q.op u v) (q.op u w)) = ip v w
  linarith only [h]

theorem rate_re (t : Twist) (v w : p.space L H) :
    ip v ((b.bath L H t).rate w) = ip v (p.core L H t w) := by
  rw [ip,Pulse.rate_inner,Complex.re_sum,Design.core,gram_ip]
  change (∑ z : b.Idx L H t, ((↑(1:ℝ):ℂ) * ⟪b.composed z v,b.composed z w⟫_ℂ).re) = _
  rw [Fintype.sum_sigma]
  simp only [Complex.ofReal_one,one_mul,composed,LinearMap.comp_apply]
  exact sum_congr rfl fun z _ => b.wash_inner _ _ _

theorem rate_apply (t : Twist) (v : p.space L H) :
    (b.bath L H t).rate v = p.core L H t v := by
  let w := (b.bath L H t).rate v - p.core L H t v
  have he : ip w w = 0 := by
    change ip w ((b.bath L H t).rate v-p.core L H t v) = 0
    rw [ip,inner_sub_right,Complex.sub_re,←ip,←ip,b.rate_re,sub_self]
  rw [ip_self,sq_eq_zero_iff,norm_eq_zero] at he
  exact sub_eq_zero.mp he

theorem rate_val (t : Twist) (v : p.space L H) :
    val (b.bath L H t).rate v = Cap.fee p.a t v := by
  rw [Cooling.val,b.rate_apply,←ip,p.form]

end Buffer

end FCI.Bose.Loss
