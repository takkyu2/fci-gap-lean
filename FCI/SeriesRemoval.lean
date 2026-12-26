module

public import FCI.ScaleSeries

/-!
# Truncating the infinitesimal generator in a distance comparison
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]
variable {d : Scale L H r V}

def anti (A : EndC L H) := ((2:ℂ)⁻¹) • (A - star A)

theorem anti_skew (A : EndC L H) : star (anti A) = -anti A := by
  rw [anti,star_smul,star_sub A (star A),star_star A,star_inv₀,star_ofNat,← smul_neg ((2:ℂ)⁻¹) (A-star A),neg_sub]

theorem anti_norm (A : EndC L H) : ‖anti A‖ ≤ ‖A‖ := by
  rw [anti,norm_smul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [norm_adj]; linarith

theorem anti_fixed (ha : star A = -A) : anti A = A := by
  rw [anti,ha,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem anti_add (A B : EndC L H) : anti (A+B) = anti A + anti B := by
  rw [anti,anti,anti,star_add A B,add_sub_add_comm,smul_add]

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

end FCI.Radius
