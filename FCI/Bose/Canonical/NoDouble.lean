module

public import FCI.Bose.Canonical.Empty
public import FCI.Bose.Canonical.Distance

/-!
# Contact sampling excludes double occupancy in the auxiliary kernel
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

theorem Vacant.proj (h : Vacant θ v) (i : SiteId L H) :
    mode K (plane L H θ i) v = down K i v := by
  have he := h i
  simp only [mode_apply,upper,Matrix.sub_apply,sub_smul,sum_sub_distrib,Matrix.one_apply,ite_smul,
    zero_smul,one_smul,sum_ite_eq,mem_univ,ite_true] at he
  rw [mode_apply]
  exact (sub_eq_zero.mp he).symm

theorem mode_down (f : SiteId L H → ℂ) (v : Full L H K) (i : SiteId L H) :
    mode K f (down K i v) = down K i (mode K f v) := by
  simp only [mode_apply,map_sum,map_smul]
  exact sum_congr rfl fun j _ => by rw [down_down]

theorem Vacant.down (h : Vacant θ v) (i : SiteId L H) : Vacant θ (Canonical.down K i v) :=
  fun j => by rw [mode_down,h j,map_zero]

def sampleFactor (p : SiteId L H) :=
  (envelopeAt (small (Bose.tile p)):ℂ) * (contactScale * scalar (loc p.1) p.2)

theorem sampleFactor_ne (p : SiteId L H) : sampleFactor p ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (env_pos _).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by unfold contactScale; positivity)) (Bose.scalar_ne _ _))

theorem Vacant.sample (h : Vacant θ v) (p : SiteId L H) :
    row L H K θ (Bose.tile p) v = sampleFactor p • Canonical.down K p v := by
  have he : probe L H θ (Bose.tile p) = sampleFactor p • plane L H θ p := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,probe,assay_sample,sampleFactor]
    ring
  rw [row,he,mode_scale,LinearMap.smul_apply,h.proj]

theorem no_double [NeZero L] [NeZero H] (hc : cost θ v = 0) (p : SiteId L H) :
    down K p (down K p v) = 0 := by
  obtain ⟨he,hz⟩ := cost_zero.mp hc
  have hh := hz (Bose.tile p)
  change (coeff:ℂ) • row L H K θ (Bose.tile p) (row L H K θ (Bose.tile p) v) = 0 at hh
  have ha : (coeff:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold coeff; positivity)
  rwa [he.sample,map_smul,(he.down p).sample,smul_eq_zero,or_iff_right ha,smul_eq_zero,
    or_iff_right (sampleFactor_ne p),smul_eq_zero,or_iff_right (sampleFactor_ne p)] at hh

theorem near_kernel :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+3 < K → ∀ t : Twist, ∀ v : Full L H K, Below (n+2) v →
        ∃ w : Full L H K, cost t w = 0 ∧ 1/25 * ‖v-w‖^2 ≤ cost t v := by
  obtain ⟨r,hr⟩ := combined_square
  refine ⟨r,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have he (u : Full L H K) (_ : Below (n+2) u) : 0 ≤ ip u (combined L H K t u) :=
    (combined_ip t u).symm ▸ cost_nn t u
  have hs (u : Full L H K) (hu : Below (n+2) u) :
      1/25 * ip u (combined L H K t u) ≤ ‖combined L H K t u‖^2 := by
    rw [combined_ip]
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (twice_nn t u))).trans
      (hr L H hl hh K (n+2) hn t u hu)
  obtain ⟨w,_,hw,hd⟩ := on_space (S:=slab _ K (n+2)) (combined_symm t)
    (fun u hu => Below.combined hu t) he hs v hv
  exact ⟨w,combined_zero.mp hw,hd.trans_eq (combined_ip t v)⟩

end FCI.Bose.Canonical
