module

public import FCI.Bose.Arc.Observed
public import FCI.ExtendPath

/-!
# Kernel and spectral floor on the full spin path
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

omit [NeZero L] [NeZero H] in
theorem Plan.ham_val (p : Plan L H) (a : Site) (s : ℝ) (v : Double L H) :
    Cooling.val (p.ham a s) v = p.diskCost a s v := by
  have he (f : Index L H → EndD L H) :
      Cooling.val (∑ i, f i) v = ∑ i, Cooling.val (f i) v := by
    simp only [Cooling.val,_root_.sum_apply,_root_.inner_sum,Complex.re_sum]
  rw [ham,val_add,val_smul,he,diskCost]
  simp only [test_val]; rfl

omit [NeZero L] [NeZero H] in
theorem bounded_self {A : Fock.Op (SiteId L H)} (h : LinearMap.adjoint A = A) :
    star (boundedOp A) = boundedOp A := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  have he : (ContinuousLinearMap.adjoint (boundedOp A)).toLinearMap = A :=
    (ContinuousLinearMap.adjoint_toLinearMap _).symm.trans h
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x

theorem Safe.ham_self (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    star (p.ham a s) = p.ham a s := by
  have hi : (p.high a s)ᴴ = p.high a s := by
    rw [Plan.high,Plan.dual,conjTranspose_sub,conjTranspose_one,(h.line _ hs).recover.herm]
  have hh := bounded_self (A:=hop (p.high a s)) (by rw [hop_adj,hi])
  simp only [Plan.ham,star_add,star_smul,star_sum,Plan.test_self,Complex.star_def,
    Complex.conj_ofReal,hh]

theorem Safe.ham_zero (h : Safe a p B)
    (hf : Grounded p.t (p.frame a s) (p.dual a s) ψ) : p.ham a s ψ = 0 := by
  have hh : hop (p.high a s) ψ = 0 := by
    rw [hop_rows]
    exact sum_eq_zero fun i _ => by
      unfold Plan.high; rw [hf.1 i,map_zero]
  have ht (i) : p.test a s i ψ = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [Plan.test_inner,inner_zero_right]
    have hg (z) : p.flash a s i z ψ = 0 := h.pulse_zero hf i z
    simp only [hg,inner_zero_right,integral_zero]
  rw [Plan.ham,_root_.add_apply,_root_.smul_apply,
    _root_.sum_apply,sum_eq_zero (fun i _ => ht i),smul_zero,zero_add]
  exact hh

theorem Safe.ham_ground (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    p.ham a s ψ = 0 ↔ Grounded p.t (p.frame a s) (p.dual a s) ψ := by
  refine ⟨fun he => ?_,h.ham_zero⟩
  obtain ⟨φ,hφ,hf⟩ := h.gap hs ψ
  rw [← Plan.ham_val,Cooling.val,he,inner_zero_right,Complex.zero_re] at hf
  have hc : ψ = φ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ-φ)]))
  exact hc.symm ▸ hφ

def Plan.null (p : Plan L H) (a : Site) (s : ℝ) := LinearMap.ker (p.ham a s).toLinearMap

theorem Safe.floor (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Flow.Floor (p.null a s) (1/50) (p.ham a s) := by
  refine ⟨by norm_num,h.ham_self hs,fun v => ?_,fun _ hv => hv,fun v hv => ?_⟩
  · obtain ⟨φ,_,he⟩ := h.gap hs v
    rw [Plan.ham_val]
    exact (by positivity : (0:ℝ) ≤ 1/25*‖v-φ‖^2).trans he
  obtain ⟨φ,hφ,he⟩ := h.gap hs v
  have hw : φ ∈ p.null a s := h.ham_zero hφ
  rw [Submodule.mem_orthogonal] at hv
  have hz : ⟪v,-φ⟫_ℂ = 0 := by
    rw [inner_neg_right,← inner_conj_symm,hv φ hw,map_zero,neg_zero]
  rw [sub_eq_add_neg,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz] at he
  rw [Plan.ham_val]; linarith only [he,sq_nonneg ‖-φ‖]

end FCI.Bose.Canonical.Arc
