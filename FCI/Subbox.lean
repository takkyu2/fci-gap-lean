module

public import FCI.RouteLetters

/-!
# Selecting a square with many sites without making a cut through it
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {d : ℕ} {R : ℝ}

def natural (p : Cell L H) : Point := (p.1.val,p.2.val)
@[simp] theorem project_point (p : Cell L H) : cellOf L H (coords (natural p)) = p := cellOf_loc p

omit [NeZero L] [NeZero H] in
theorem populous {M : ℕ} (hm : 0 < M) {k : ι → Point} (h : ∀ i ∈ s, InBox M (k i)) :
    ∃ z, s.card ≤ (M*M)*(Routing.slice s k z).card := by
  let d := range M ×ˢ range M
  have hd : d.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hm⟩⟩
  obtain ⟨z,_,hz⟩ := exists_max_image d (fun z => (Routing.slice s k z).card) hd
  have he : Set.MapsTo k ↑s ↑d := fun i hi =>
    mem_product.mpr ⟨mem_range.mpr (h i hi).1,mem_range.mpr (h i hi).2⟩
  have hu := sum_le_card_nsmul d _ _ hz
  rw [show d.card = M*M by simp [d],smul_eq_mul] at hu
  exact ⟨z,(card_eq_sum_card_fiberwise he).le.trans hu⟩

theorem square {M : ℕ} (hm : 0 < M) (hd : 0 < d) (hs : max L H ≤ M*d)
    (s : Finset (Cell L H)) :
    ∃ t ⊆ s, s.card ≤ (M*M)*t.card ∧
      ∃ c : Cell L H, ∃ x : Cell L H → Point, ∀ i ∈ t, InBox d (x i) ∧ place c (x i) = i := by
  let k (i : Cell L H) := block d (natural i)
  have hk (i : Cell L H) (_ : i ∈ s) : InBox M (k i) :=
    ⟨(Nat.div_lt_iff_lt_mul hd).mpr (i.1.isLt.trans_le ((le_max_left ..).trans hs)),
     (Nat.div_lt_iff_lt_mul hd).mpr (i.2.isLt.trans_le ((le_max_right ..).trans hs))⟩
  obtain ⟨z,hz⟩ := populous hm hk
  refine ⟨Routing.slice s k z,filter_subset _ _,hz,cellOf L H (coords (Routing.scale d z)),
    fun i => Routing.offset d (natural i),fun i hi => ⟨InBox.offset_lt hd _,?_⟩⟩
  have he : k i = z := (mem_filter.mp hi).2
  dsimp only
  rw [place,← map_add,← coords_add,← he]
  change cellOf L H (coords (atBlock d (block d (natural i)) (Routing.offset d (natural i)))) = i
  rw [rebuild,project_point]

theorem grid_apart {s : Finset (Cell L H)} {x : Cell L H → Point}
    (hc : ∀ i ∈ s, place c (x i) = i) (h : Spaced s R) (hR : 0 ≤ R)
    (hd : 4*(d:ℝ) ≤ R^2) : Apart d s x := by
  intro i hi j hj he
  by_contra hne
  have ht := near_norm he c
  rw [hc i hi,hc j hj,← rootDist_sq] at ht
  exact (pow_lt_pow_left₀ (h i hi j hj hne) hR (by decide : (2:ℕ) ≠ 0)).not_ge (ht.trans hd)

end Motion
end FCI.Box
