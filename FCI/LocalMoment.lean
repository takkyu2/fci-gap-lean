module

public import FCI.SiteWeight

/-!
# Exponential moment of a spatially decomposed generator
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Screen Cooling

variable {L H : ℕ} [NeZero L] [NeZero H]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {I : Type*} [Fintype I]

structure LocalMoment (K : I → Obs X) (S : I → Finset (Cell L H))
    (c : I → Cell L H) (ρ : I → ℝ) (r D : ℝ) : Prop where
  pos : 0 < r
  nn : 0 ≤ D
  active : ∀ i, (S i).Nonempty
  support : ∀ i, ∀ y ∈ S i, sep (c i) y ≤ ρ i
  mass : ∀ y, (∑ i, ‖K i‖ * exp (4*r*ρ i) * decay r (c i) y) ≤ D

namespace LocalMoment
variable {K : I → Obs X} {S : I → Finset (Cell L H)}
    {c : I → Cell L H} {ρ : I → ℝ} {r D : ℝ} {U : Finset (Cell L H)} {x : X}

def termWeight (K : I → Obs X) (S : I → Finset (Cell L H)) (φ : Cell L H → ℝ) (i : I) :=
  ‖K i‖ * ∑ y ∈ S i, φ y

theorem incidence_sum (h : LocalMoment K S c ρ r D)
    (U : Finset (Cell L H)) {a : ℝ} (ha : 0 ≤ a) (y : Cell L H) :
    ∑ i ∈ around S y, termWeight K S (siteWeight r a U) i ≤
      (D*volumeSum r) * siteWeight r a U y := by
  have hp : 0 ≤ siteWeight r a U y :=
    mul_nonneg ha (sum_nonneg fun _ _ => (decay_pos ..).le)
  have ht := sum_le_sum_of_subset_of_nonneg
    (f := fun i => ‖K i‖ * exp (4*r*ρ i) * decay r (c i) y)
    (subset_univ (around S y)) (fun i _ _ =>
      mul_nonneg (by positivity) (decay_pos ..).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.trans (h.mass y))
    (mul_nonneg (volumeSum_pos _) hp))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (ball_weight h.pos ha U (h.support i) (mem_filter.mp hi).2) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem influence (h : LocalMoment K S c ρ r D) (hu : U.Nonempty) (hx : x ≠ 0)
    (hl : ∀ i, Disjoint (S i) U → K i x = 0) :
    Influence K S x (termWeight K S (siteWeight r ‖x‖ U)) (siteWeight r ‖x‖ U)
      (D*volumeSum r) := by
  have hn (y) := siteWeight_pos r (norm_pos_iff.mpr hx) hu y
  have hp (i) : 0 < ∑ y ∈ S i, siteWeight r ‖x‖ U y :=
    sum_pos (fun _ _ => hn _) (h.active i)
  refine ⟨mul_nonneg h.nn (volumeSum_pos _),fun y => (hn y).le,fun i => ?_,fun i he => ?_,
    fun _ => le_rfl,h.incidence_sum U (norm_nonneg _)⟩
  · by_cases hd : Disjoint (S i) U
    · rw [hl i hd,norm_zero]
      exact mul_nonneg (norm_nonneg _) (hp i).le
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hd
    exact ((K i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((siteWeight_here r (norm_nonneg _) hy').trans
        (single_le_sum (fun z _ => (hn z).le) hy)) (norm_nonneg _))
  · exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hp i).ne')

end LocalMoment
end FCI.Box
