module

public import FCI.Bose.Arc.Square

/-!
# No double occupancy from possibly vanishing sample weights
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

open Box Matrix

structure Atlas (L H : ℕ) extends Panel L H where
  P : Matrix (SiteId L H) (SiteId L H) ℂ
  proj : Fock.Projector P
  orthogonal : ∀ x, probe L H toPanel x ᵥ* (1-P) = 0
  sample : ∀ i, ∃ x z, P i = (z:ℂ) • probe L H toPanel x

instance {L H : ℕ} : CoeOut (Atlas L H) (Panel L H) := ⟨Atlas.toPanel⟩

def plane (L H : ℕ) (t : Atlas L H) := t.P

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Atlas L H} {x y z u : ℂ}
variable {v : Full L H K}
open Matrix
variable [NeZero L] [NeZero H] {w : Full L H K}

def upper (L H : ℕ) (t : Atlas L H) := 1 - plane L H t

omit [NeZero L] [NeZero H] in
theorem upper_proj (t : Atlas L H) : Fock.Projector (upper L H t) :=
  t.proj.compl

theorem probe_upper (L H : ℕ) [NeZero L] [NeZero H] (t : Atlas L H) (x : ℂ) :
    probe L H t x ᵥ* upper L H t = 0 := by
  exact t.orthogonal x

theorem row_number (t : Atlas L H) (x : ℂ) (hv : Below n v) (hk : n < K) :
    row L H K t x (number K (upper L H t) v) =
      number K (upper L H t) (row L H K t x v) := by
  rw [row,mode_number (upper_proj t) _ hv hk,probe_upper]
  simp [mode_apply]

theorem remove_number (t : Atlas L H) (x : ℂ) (hv : Below n v) (hk : n < K) :
    removed t (number K (upper L H t) v) x = number K (upper L H t) (removed t v x) := by
  simp only [removed,hitAt,pair_apply,map_smul]
  rw [show mode K (probe L H t x) = row L H K t x from rfl,row_number t x hv hk,
    row_number t x (v:=row L H K t x v) (hv.mode _) hk]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Atlas L H} {x y z u : ℂ}
variable {v : Full L H K}
open Matrix


def combined (L H K : ℕ) (t : Atlas L H) : Act (SiteId L H) K :=
  interaction L H K t + number K (upper L H t)

def cost (t : Atlas L H) (v : Full L H K) := contact t v + countQ (upper L H t) v

theorem cost_nn (t : Atlas L H) (v : Full L H K) : 0 ≤ cost t v :=
  add_nonneg (contact_nn ..) (countQ_nn ..)

set_option maxHeartbeats 800000 in
theorem combined_symm (t : Atlas L H) : (combined L H K t).IsSymmetric :=
  (Arc.interaction_symm (K:=K) t.toPanel).add (number_symm (upper L H t))

theorem combined_apply (t : Atlas L H) (v : Full L H K) :
    combined L H K t v = fullOp t v + number K (upper L H t) v := rfl

theorem combined_ip (t : Atlas L H) (v : Full L H K) :
    ip v (combined L H K t v) = cost t v := by
  rw [combined_apply,ip,inner_add_right,Complex.add_re,cost,← full_diag,← number_ip]
  rfl

set_option maxHeartbeats 800000 in
theorem Below.combined (hv : Below (n+2) v) (t : Atlas L H) :
    Below (n+2) (Arc.combined L H K t v) :=
  (slab (SiteId L H) K (n+2)).add_mem (Arc.Below.interaction t.toPanel v hv) (hv.number (upper L H t))

theorem cross_nn [NeZero L] [NeZero H] (t : Atlas L H) (hv : Below n v) (hk : n < K) :
    0 ≤ ip (fullOp t v) (number K (upper L H t) v) := by
  rw [ip_swap,full_ip]
  refine mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet fun x _ => ?_)
  rw [remove_number t x hv hk,ip_swap,number_ip]
  exact countQ_nn ..

theorem combined_square :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Atlas L H, ∀ v : Full L H K, Below n v →
        1/25 * cost t v + 1/4 * twiceHit t v ≤ ‖combined L H K t v‖^2 := by
  obtain ⟨r,hr⟩ := square
  refine ⟨r,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hk : n < K := by omega
  have h := number_sq (upper_proj t) hv hk
  have hu : countQ (upper L H t) v ≤ ‖number K (upper L H t) v‖^2 :=
    h.symm ▸ le_add_of_nonneg_right (sum_nonneg fun i _ => countQ_nn ..)
  have he := cross_nn t hv hk
  unfold ip at he
  rw [cost,combined_apply,norm_add_sq (𝕜:=ℂ)]
  change _ ≤ _ + 2 * (⟪fullOp t v,number K (upper L H t) v⟫_ℂ).re + _
  linarith only [he,hu,countQ_nn (upper L H t) v,hr L H hl hh K n hn t v hv]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Atlas L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

def Vacant (t : Atlas L H) (v : Full L H K) := ∀ i, mode K (upper L H t i) v = 0

theorem countQ_zero : countQ (upper L H θ) v = 0 ↔ Vacant θ v := by
  rw [countQ,sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [Vacant]

set_option maxHeartbeats 800000 in
theorem contact_zero {θ : Panel L H} [NeZero L] [NeZero H] :
    contact θ v = 0 ↔ ∀ z, removed θ v z = 0 := by
  change weight * (∫ x in dom L H, mass θ v x) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right weight_pos.ne',integral_eq_zero_iff_of_nonneg
    (show ∀ x, 0 ≤ mass θ v x from fun _ => sq_nonneg _) (Arc.mass_int θ v)]
  constructor
  · intro h z
    have h0 := congrFun (Box.periodic_zero (L:=2*L) (H:=H) (mass_cont θ v) (mass_move θ v) h) z
    simpa [mass] using h0
  · intro h
    exact Eventually.of_forall fun z => by simp [mass,h]

theorem cost_zero [NeZero L] [NeZero H] :
    cost θ v = 0 ↔ Vacant θ v ∧ ∀ z, removed θ v z = 0 := by
  rw [cost,add_eq_zero_iff_of_nonneg (contact_nn ..) (countQ_nn ..),
    contact_zero,countQ_zero,and_comm]

theorem combined_zero [NeZero L] [NeZero H] :
    combined L H K θ v = 0 ↔ cost θ v = 0 := by
  constructor
  · intro h
    rw [← combined_ip,h,ip,inner_zero_right,Complex.zero_re]
  · intro h
    obtain ⟨hq,hb⟩ := cost_zero.mp h
    have hh : fullOp θ v = 0 := by
      change mean (dom L H) (source θ v) = 0
      simp only [mean,source,hb,map_zero,integral_zero,smul_zero]
    rw [combined_apply,hh]
    simp only [number,LinearMap.sum_apply,LinearMap.comp_apply,hq _,map_zero,sum_const_zero,add_zero]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Atlas L H} {x y z u : ℂ}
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

theorem no_double [NeZero L] [NeZero H] (hc : cost θ v = 0) (p : SiteId L H) :
    down K p (down K p v) = 0 := by
  obtain ⟨he,hz⟩ := cost_zero.mp hc
  obtain ⟨x,z,hs⟩ := θ.sample p
  have hh := hz x
  change (coeff:ℂ) • mode K (probe L H θ x) (mode K (probe L H θ x) v) = 0 at hh
  have ha : (coeff:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold coeff; positivity)
  replace hh := (smul_eq_zero.mp hh).resolve_left ha
  change plane L H θ p = z • probe L H θ x at hs
  rw [← (he.down p).proj, ← he.proj p, hs,mode_scale,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,hh,smul_zero,smul_zero]

theorem near_kernel :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+3 < K → ∀ t : Atlas L H, ∀ v : Full L H K, Below (n+2) v →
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
end

end FCI.Bose.Canonical.Arc
