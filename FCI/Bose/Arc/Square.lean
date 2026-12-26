module

public import FCI.Bose.Arc.Rows

/-!
# Square lower bound for contact alone, uniform in the moving frame
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def localContact (x : ℂ) := ∫ u, nearWeight u * mass t v (x+large u)
theorem localContact_nn (x : ℂ) : 0 ≤ localContact t v x :=
  integral_nonneg (fun _ => mul_nonneg (near_pos _).le (sq_nonneg _))

variable [NeZero L] [NeZero H]

theorem local_folding (x : ℂ) :
    localContact t v x = weight * ∫ y in dom L H, windowAt L H x y * mass t v y := by
  let f := fun y => 99/100 * bell (1/8192) (small (y-x)) * mass t v y
  have hi : Integrable f := by
    obtain ⟨M,hM,h⟩ := bound_removed t v
    have hc : Continuous f := (continuous_const.mul
      ((bell_cont _).comp (small_cont.comp (continuous_id.sub (continuous_const (y := x)))))).mul (mass_cont t v)
    refine ((((bell_int (show (0:ℝ) < 1/16384 by norm_num)).comp_sub_right x).const_mul
      (99/100)).mul_const (M^2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have he : bell (1/8192) (small (y-x)) = bell (1/16384) (y-x) := by
      rw [bell,bell,norm_small]; ring_nf
    simp only [f,he,mass,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bell_pos ..).le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h y) 2)
      (mul_nonneg (by norm_num) (bell_pos ..).le)
  have hs (y : ℂ) : HasSum (fun j => f (y+periods (2*L) H j)) (windowAt L H x y * mass t v y) := by
    refine (((wrapped_sum (show (0:ℝ)<1/8192 by norm_num) L H (small (y-x))).mul_left
      (99/100)).mul_right (mass t v y)).congr_fun fun j => ?_
    simp only [f,mass_move,add_sub_right_comm y _ x,small_add]
    rfl
  rw [dom,fold_plane (2*L) H hi hs,← integral_add_left_eq_self f x,
    integral_large (fun u => f (x+u)),smul_eq_mul,localContact]
  simp only [nearWeight,f,add_sub_cancel_left,small_large,mul_assoc,integral_const_mul]
  ring

theorem local_upper (h : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1) (x : ℂ) :
    localContact t v x ≤ contact t v := by
  rw [local_folding,contact]
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun y => mul_nonneg (windowAt_nn ..) (sq_nonneg _))
    (mass_int t v) (Eventually.of_forall fun _ =>
      mul_le_of_le_one_left (sq_nonneg _) (h _))
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

theorem next_contact_cont : Continuous (fun x => contact t (removed t v x)) := by
  have hh : Continuous (fun p : ℂ × ℂ => ‖removed t (removed t v p.1) p.2‖^2) :=
    (continuous_pair ((probe_cont L H t).comp continuous_snd)
      ((removed_cont t v).comp continuous_fst)).norm.pow 2
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => ‖removed t (removed t v x) y‖^2) hh (compact_dom L H)
  exact (continuous_const (y := weight)).mul h

theorem next_contact_int :
    IntegrableOn (fun x => contact t (removed t v x)) (dom L H) :=
  (next_contact_cont t v).continuousOn.integrableOn_compact (compact_dom ..)

variable [NeZero L] [NeZero H]

theorem near_joint : Integrable (Function.uncurry (fun x u => nearWeight u * dblDen t v x u))
    ((volume.restrict (dom L H)).prod volume) := by
  obtain ⟨M,hM,h⟩ := row_bound t K
  have hc : Continuous nearWeight := continuous_const.mul (bell_cont _)
  refine (((mass_int t v).mul_prod near_int).mul_const (M^4/2)).mono'
    (((hc.comp continuous_snd).mul (dblDen_cont t v)).aestronglyMeasurable)
      (Eventually.of_forall (fun p => ?_))
  obtain ⟨x,u⟩ := p
  have he : 0 ≤ dblDen t v x u := sq_nonneg _
  rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (near_pos _).le he),
    dblDen_eq,quadDen]
  have hh := (h (x+large u) _).trans (mul_le_mul_of_nonneg_left
    (h (x+large u) (removed t v x)) hM)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) (by norm_num))
    (near_pos u).le).trans_eq ?_
  simp only [mass]
  ring

theorem near_local :
    near t v = weight * ∫ x in dom L H, localContact t (removed t v x) x := by
  have h := integral_integral_swap (f := fun x u => nearWeight u * dblDen t v x u) (near_joint t v)
  simp only [integral_const_mul] at h
  rw [near,show (fun u => nearWeight u * dblMean t v u) =
    (fun u => weight * (nearWeight u * ∫ x in dom L H, dblDen t v x u)) by
      funext u; rw [dblMean,mul_left_comm]]
  rw [integral_const_mul,← h]
  rfl

theorem near_le (h : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1) : near t v ≤ twiceHit t v := by
  rw [near_local,twiceHit]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => localContact_nn ..) (next_contact_int ..)
    (Eventually.of_forall fun _ => local_upper _ _ h _)) weight_pos.le

theorem square :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Panel L H, ∀ v : Full L H K, Below n v →
        1/25 * contact t v + 1/4 * twiceHit t v ≤ ‖fullOp t v‖^2 := by
  obtain ⟨r,hr⟩ := square_reserve
  obtain ⟨s,hs⟩ := wrapped_le
  refine ⟨r+s, fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hu := near_le t v (hs L H (by omega) (by omega))
  exact le_trans (by linarith only [hu]) (hr L H (by omega) (by omega) K n hn t v hv)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}

variable (t : Panel L H) (v w : Full L H K)

def source (x : ℂ) := LinearMap.adjoint (hitAt L H K t x) (removed t v x)

theorem source_int : IntegrableOn (source t v) (dom L H) :=
  (continuous_make (probe_cont L H t) (removed_cont t v)).continuousOn.integrableOn_compact
    (compact_dom ..)

def interaction (L H K : ℕ) (t : Panel L H) : Act (SiteId L H) K where
  toFun := fullOp t
  map_add' u v := by
    have h : source t (u+v) = fun x => source t u x + source t v x := by
      funext x; simp only [source,removed,map_add]
    change mean _ (source t (u+v)) = mean (dom L H) (source t u) + mean (dom L H) (source t v)
    rw [h,mean,integral_add (source_int t u) (source_int t v),smul_add]
    rfl
  map_smul' a u := by
    have h : source t (a • u) = fun x => a • source t u x := by
      funext x; simp only [source,removed,map_smul]
    change mean (dom L H) (source t (a • u)) = a • mean (dom L H) (source t u)
    rw [h,mean,integral_smul,smul_comm]
    rfl

theorem interaction_apply : interaction L H K t v = fullOp t v := rfl

theorem full_inner :
    ⟪v,fullOp t w⟫_ℂ = (weight:ℂ) * ∫ x in dom L H, ⟪removed t v x,removed t w x⟫_ℂ := by
  change ⟪v,mean (dom L H) (source t w)⟫_ℂ = _
  rw [mean,inner_smul_right,← integral_inner (source_int t w) v]
  simp only [source,LinearMap.adjoint_inner_right,removed]

theorem full_ip :
    ip v (fullOp t w) = weight * ∫ x in dom L H, ip (removed t v x) (removed t w x) := by
  rw [ip,full_inner,Complex.re_ofReal_mul]
  congr 1
  exact (integral_re (((removed_cont t v).inner (𝕜:=ℂ) (removed_cont t w)).continuousOn.integrableOn_compact
    (compact_dom ..))).symm

theorem full_diag : ip v (fullOp t v) = contact t v := by
  simp only [full_ip,ip_self,contact]

theorem interaction_symm : (interaction L H K t).IsSymmetric := by
  intro a b
  rw [interaction_apply,interaction_apply,← inner_conj_symm,full_inner,full_inner,
    map_mul,Complex.conj_ofReal,← integral_conj]
  simp only [inner_conj_symm]

theorem Below.interaction (hv : Below (n+2) v) :
    Below (n+2) (Arc.interaction L H K t v) := by
  change Below (n+2) (mean (dom L H) (source t v))
  apply (slab ..).smul_mem
  intro s hs
  change EuclideanSpace.proj s (∫ x in dom L H, source t v x) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ (source_int t v)]
  have he (x : ℂ) : EuclideanSpace.proj s (source t v x) = 0 := by
    have hb : Below (n+2) (source t v x) := by
      rw [source,removed,hitAt,pair_adj]
      exact (slab ..).smul_mem _ (((hv.pair _).adj _).adj _)
    exact hb s hs
  simp only [he,integral_zero]
end

end FCI.Bose.Canonical.Arc
