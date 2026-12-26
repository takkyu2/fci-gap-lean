module

public import FCI.Bose.Arc.HamFloor
public import FCI.Bose.Spin.Supported
public import FCI.MeanRegion

/-!
# Finite sums of strictly supported interactions on the doubled spin lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius

section
variable {L H : ℕ} {S T : Finset (Cell L H)}

def towers (S : Finset (Cell L H)) : Finset (SiteId L H) := univ ×ˢ sites S

theorem towers_mono (h : S ⊆ T) : towers S ⊆ towers T :=
  product_subset_product (Subset.refl _) (sites_mono h)

theorem towers_disjoint (h : Disjoint S T) : Disjoint (towers S) (towers T) :=
  disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp (sites_disjoint h) (mem_product.mp hi).2 (mem_product.mp hj).2

end

section
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

inductive Series (d : Scale L H r V) (x : Cell L H) : ℝ → EndD L H → Prop
  | atom {R : ℝ} {A : EndD L H} (hr : 0 ≤ R)
      (ha : Spin.Supported (towers (d.region x R)) 0 A) : Series d x (‖A‖ * exp (4*r*R)) A
  | plus {M N : ℝ} {A B : EndD L H} (ha : Series d x M A) (hb : Series d x N B) :
      Series d x (M+N) (A+B)
  | mono {M N : ℝ} {A : EndD L H} (ha : Series d x M A) (he : M ≤ N) : Series d x N A

def away (S : Finset (Cell L H)) := Spin.Supported.space (towers Sᶜ) 0

theorem away_of_disjoint (ha : Spin.Supported (towers S) 0 A) (he : Disjoint S T) :
    A ∈ away T := ha.mono (towers_mono (fun _ hi => mem_compl.mpr (disjoint_left.mp he hi)))

namespace Series

theorem zero (d : Scale L H r V) (x : Cell L H) : Series d x 0 0 := by
  simpa only [norm_zero,zero_mul] using
    atom (d := d) (x := x) (R := 0) le_rfl (Spin.Supported.zero _ _)

theorem sum {I : Type*} {s : Finset I} {F : I → EndD L H} {m : I → ℝ}
    (h : ∀ i ∈ s, Series d x (m i) (F i)) : Series d x (∑ i ∈ s, m i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero ..
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem norm (h : Series d x M A) : ‖A‖ ≤ M := by
  induction h with
  | atom hr => exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (by norm_num) d.rate.le) hr))
  | plus _ _ hi hj => exact (norm_add_le ..).trans (add_le_add hi hj)
  | mono _ he hi => exact hi.trans he

theorem nn (h : Series d x M A) : 0 ≤ M := (norm_nonneg _).trans h.norm

theorem smul (h : Series d x M A) (z : ℂ) : Series d x (‖z‖*M) (z • A) := by
  induction h with
  | atom hr ha =>
    have he := atom (d := d) (x := x) hr (ha.smul z)
    rwa [norm_smul,mul_assoc] at he
  | plus _ _ hi hj => rw [mul_add,smul_add]; exact hi.plus hj
  | mono _ he hi => exact hi.mono (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem neg (h : Series d x M A) : Series d x M (-A) := by
  have he := h.smul (-1)
  rw [norm_neg,norm_one,one_mul,show (-1:ℂ) • A = -A from neg_one_smul ℂ A] at he
  exact he

theorem bound (h : Series d x M A) (S : Finset (Cell L H)) (hs : S.Nonempty) :
    error (away S) A ≤ M*d.mass x S := by
  have hp := (d.mass_pos x hs).le
  induction h with
  | @atom R A hr ha =>
    by_cases he : Disjoint (d.region x R) S
    · rw [error,infDist_zero_of_mem (show A ∈ (away S : Set _) from away_of_disjoint ha he)]
      exact mul_nonneg (by positivity) hp
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp he
    rw [mul_assoc,error_quotient]
    exact (Submodule.Quotient.norm_mk_le _ _).trans
      (le_mul_of_one_le_right (norm_nonneg _) (d.meets hz hy))
  | plus _ _ hi hj =>
    rw [add_mul,error_quotient,map_add]
    rw [error_quotient] at hi hj
    exact (norm_add_le ..).trans (add_le_add hi hj)
  | mono _ he hi => exact hi.trans (mul_le_mul_of_nonneg_right he hp)

end Series
end

section
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

def anti (A : EndD L H) := ((2:ℂ)⁻¹) • (A - star A)

theorem anti_skew (A : EndD L H) : star (anti A) = -anti A := by
  rw [anti,star_smul,star_sub A (star A),star_star A,star_inv₀,star_ofNat,← smul_neg ((2:ℂ)⁻¹) (A-star A),neg_sub]

theorem anti_norm (A : EndD L H) : ‖anti A‖ ≤ ‖A‖ := by
  rw [anti,norm_smul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [norm_adj]; linarith

theorem anti_fixed (ha : star A = -A) : anti A = A := by
  rw [anti,ha,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem anti_add (A B : EndD L H) : anti (A+B) = anti A + anti B := by
  rw [anti,anti,anti,star_add A B,add_sub_add_comm,smul_add]

theorem sum_anti {I : Type*} [Fintype I] (F : I → EndD L H) :
    anti (∑ i, F i) = ∑ i, anti (F i) := by
  classical
  suffices h : ∀ S : Finset I, anti (∑ i ∈ S, F i) = ∑ i ∈ S, anti (F i) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,anti,ContinuousLinearMap.star_eq_adjoint,map_zero,sub_zero,smul_zero]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,anti_add,ih]

theorem action_sum {I : Type*} [Fintype I] (F : I → EndD L H) (B : EndD L H) :
    adjointAction (∑ i, F i) B = ∑ i, adjointAction (F i) B := by
  simp only [action,sum_mul,mul_sum,sum_sub_distrib]

theorem anti_support (ha : Spin.Supported (towers S) 0 A) : Spin.Supported (towers S) 0 (anti A) :=
  (ha.sub (by simpa only [neg_zero] using ha.adj)).smul _

theorem action_error (ha : Spin.Supported (towers S) 0 A) (B : EndD L H) :
    ‖adjointAction A B‖ ≤ 2*‖A‖*error (away S) B := by
  obtain ⟨Y,hy,he⟩ := nearest (away S) B
  have hc := ha.commute (show Spin.Supported (towers Sᶜ) 0 Y from hy)
    (towers_disjoint disjoint_compl_right)
  have hh := (adjointAction A).le_opNorm (B-Y)
  rw [map_sub,(commutes_iff ..).mp hc,sub_zero,← he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (action_norm A)
    (show 0 ≤ error (away S) B from infDist_nonneg))

def Controlled (d : Scale L H r V) (c : Cell L H) (D : ℝ) (A : EndD L H) :=
  ∀ T : Finset (Cell L H), T.Nonempty → error (away T) A ≤ D*d.mass c T

theorem Series.remove (h : Series d x M K) (hd : 0 ≤ D) (hc : Controlled d c D B)
    (S : Finset (Cell L H)) :
    ∃ Z : EndD L H, Spin.Supported (towers Sᶜ) 0 Z ∧ star Z = -Z ∧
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
    refine ⟨0,Spin.Supported.zero _ _,by rw [ContinuousLinearMap.star_eq_adjoint,map_zero,neg_zero],?_⟩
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
end

end FCI.Bose.Canonical.Arc
