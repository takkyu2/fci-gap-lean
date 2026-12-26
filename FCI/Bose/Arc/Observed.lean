module

public import FCI.Bose.Arc.DiskCost
public import FCI.ModeTerms
public import FCI.PulseSquare

/-!
# Operator on the full two-layer spin space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}
variable {X : Lift L H} {D : Drop L H} {b' : Bool}
open JetSeries Radial
variable {ψ φ : Double L H}
open Cooling

abbrev EndD (L H : ℕ) := Fock.BOp (SiteId L H)

def Plan.flash (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) (z : ℂ) :=
  boundedOp (p.pulse a s i z)

def Plan.test (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) :=
  ∫ z in disk a, star (p.flash a s i z) * p.flash a s i z

def Plan.ham (p : Plan L H) (a : Site) (s : ℝ) :=
  (weight:ℂ) • ∑ i, p.test a s i + boundedOp (hop (p.high a s))

omit [NeZero L] [NeZero H] in
theorem Plan.signal_cont (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H)
    (j : SiteId L H) : Continuous fun z => p.signal a s i z j := by
  have hv (t : Twist) (x y : Index L H) :
      Continuous fun z => veil L H t z x y := (Pour.beam_diff t x.1 y).continuous
  have ht (b : Bool) (x y : Index L H) : Continuous fun z => p.channel a s z b x y := by
    cases b
    · exact hv _ _ _
    change Continuous fun z => p.wrapMat a s (fun t => veil L H t z) x y
    simp only [wrapMat,phaseMat,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
    exact (continuous_const.mul (hv _ _ _)).mul continuous_const
  have he : Continuous envelope :=
    (Complex.continuous_ofReal.comp (env_cont.comp small_cont)).mul continuous_const
  simp only [Plan.signal,Pi.smul_apply,smul_eq_mul,probes,Matrix.mul_apply,receive,of_apply]
  exact he.mul (continuous_finsetSum _ fun k _ =>
    (continuous_finsetSum _ fun l _ => (ht _ _ _).mul continuous_const).mul continuous_const)

omit [NeZero L] [NeZero H] in
theorem Plan.flash_cont (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) :
    Continuous (p.flash a s i) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous fun z => p.pulse a s i z v
  simp only [pulse,LinearMap.smul_apply,LinearMap.comp_apply,Bose.row_apply,map_sum,map_smul]
  exact (continuous_const (y:=(coeff:ℂ))).smul (continuous_finsetSum _ fun j _ =>
    (p.signal_cont a s i j).smul (continuous_finsetSum _ fun k _ =>
      (p.signal_cont a s i k).smul (continuous_const (y:=Bose.lower k (Bose.lower j v)))))

omit [NeZero L] [NeZero H] in
theorem Plan.test_inner (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H)
    (v w : Double L H) :
    ⟪v,p.test a s i w⟫_ℂ = ∫ z in disk a, ⟪p.flash a s i z v,p.flash a s i z w⟫_ℂ := by
  let F := p.flash a s i
  have hc : Continuous fun z => star (F z) * F z :=
    (p.flash_cont a s i).star.mul (p.flash_cont a s i)
  rw [test,ContinuousLinearMap.integral_apply
    (hc.continuousOn.integrableOn_compact (disk_compact a)),← integral_inner
      ((hc.clm_apply (continuous_const (y:=w))).continuousOn.integrableOn_compact
        (μ:=volume) (disk_compact a)) v]
  exact integral_congr_ae (Eventually.of_forall fun z => square_inner _ _ _)

omit [NeZero L] [NeZero H] in
theorem Plan.test_self (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) :
    star (p.test a s i) = p.test a s i := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm,test_inner,test_inner,← integral_conj]
  simp only [inner_conj_symm]

omit [NeZero L] [NeZero H] in
theorem Plan.test_val (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) (v : Double L H) :
    Cooling.val (p.test a s i) v = ∫ z in disk a, ‖p.pulse a s i z v‖^2 := by
  have hc := (p.flash_cont a s i).clm_apply (continuous_const (y:=v))
  have hi := (hc.inner (𝕜:=ℂ) hc).continuousOn.integrableOn_compact (μ:=volume) (disk_compact a)
  rw [Cooling.val,test_inner]
  exact (integral_re hi).symm.trans (integral_congr_ae (Eventually.of_forall fun z =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (p.flash a s i z v)).symm))

end FCI.Bose.Canonical.Arc
