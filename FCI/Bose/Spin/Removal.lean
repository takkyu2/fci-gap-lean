module

public import FCI.Bose.Spin.Series

/-!
# Spin observables. Truncating the infinitesimal generator in a distance comparison
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

theorem anti_support (ha : Supported (sites S) 0 A) : Supported (sites S) 0 (anti A) :=
  (ha.sub (by simpa only [neg_zero] using ha.adj)).smul _

theorem action_error (ha : Supported (sites S) 0 A) (B : EndC L H) :
    ‖adjointAction A B‖ ≤ 2*‖A‖*error (away S) B := by
  obtain ⟨Y,hy,he⟩ := nearest (away S) B
  have hc := ha.commute (show Supported (sites Sᶜ) 0 Y from hy)
    (sites_disjoint disjoint_compl_right)
  have hh := (adjointAction A).le_opNorm (B-Y)
  rw [map_sub,(commutes_iff ..).mp hc,sub_zero,← he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (action_norm A)
    (show 0 ≤ error (away S) B from infDist_nonneg))

def Controlled (d : Scale L H r V) (c : Cell L H) (D : ℝ) (A : EndC L H) :=
  ∀ T : Finset (Cell L H), T.Nonempty → error (away T) A ≤ D*d.mass c T

theorem Series.remove (h : Series d x M K) (hd : 0 ≤ D) (hc : Controlled d c D B)
    (S : Finset (Cell L H)) :
    ∃ Z : EndC L H, Supported (sites Sᶜ) 0 Z ∧ star Z = -Z ∧
      ‖adjointAction (anti K - Z) B‖ ≤ 2*M*D*V*d.joint c x S := by
  have hp := d.size
  have hj := d.joint_nn c x S
  induction h with
  | @atom R K hr hk =>
    by_cases he : Disjoint (d.region x R) S
    · refine ⟨anti K,away_of_disjoint (anti_support hk) he,anti_skew _,?_⟩
      rw [sub_self,action,zero_mul,mul_zero,sub_self,norm_zero]
      positivity
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp he
    refine ⟨0,Supported.zero _ _,by rw [ContinuousLinearMap.star_eq_adjoint,map_zero,neg_zero],?_⟩
    rw [sub_zero]
    refine (action_error (anti_support hk) B).trans ?_
    have hb := (hc _ (d.region_ne x hr)).trans
      (mul_le_mul_of_nonneg_left (d.incidence c hz hy) hd)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (anti_norm K) (by norm_num)) hb
      infDist_nonneg (by positivity)).trans_eq (by ring)
  | @plus M N A A' _ _ hi hl =>
    obtain ⟨U,hu,hs,h₁⟩ := hi
    obtain ⟨W,hw,ht,h₂⟩ := hl
    refine ⟨U+W,hu.add hw,by rw [star_add U W,hs,ht,neg_add],?_⟩
    rw [anti_add,add_sub_add_comm,show adjointAction (anti A - U + (anti A' - W)) B =
        adjointAction (anti A-U) B + adjointAction (anti A'-W) B by
      simp only [action,add_mul,mul_add,add_sub_add_comm]]
    exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  | mono _ he hi =>
    obtain ⟨Z,hz,ht,hz'⟩ := hi
    refine ⟨Z,hz,ht,hz'.trans ?_⟩
    gcongr


end FCI.Bose.Spin
