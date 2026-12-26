module

public import FCI.Bose.Spin.SeamHops

/-!
# Charge offset and exact local reconstruction without onsite interaction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

def density (x : Cell L H) (i : Fin 2) : EndC L H := bilinear (x,i) (x,i)

def excess (x : Cell L H) := ∑ i, density x i - (2:ℂ)⁻¹ • (1 : EndC L H)

def perSite (μ : ℝ) (x : Cell L H) := -((μ:ℂ) • excess x)

omit [NeZero L] [NeZero H] in
theorem seam_density (x : Cell L H) (i : Fin 2) (t : Twist) :
    Flow.pull (seamUnit x t) (density x i) = density x i := by
  rw [density,wire_bilinear,wire_same,one_smul]

omit [NeZero L] [NeZero H] in
theorem seam_site (x : Cell L H) (μ : ℝ) (t : Twist) :
    phased seamUnit x (perSite μ x) t = perSite μ x := by
  simp only [phased,perSite,map_neg,excess,map_sub,map_smul,map_sum,
    seam_density,seam_one]

theorem site_radius (x : Cell L H) (μ : ℝ) : Disk x 0 (perSite μ x) := by
  have hs (i) : Supported (sites (inside x 0)) 0 (density x i) :=
    bilinear_support (inside_center le_rfl x) (inside_center le_rfl x) i i
  erw [perSite,← neg_smul (μ:ℂ) (excess x)]
  exact ((Supported.sum (fun i _ => hs i)).sub ((Supported.one _).smul _)).smul _

omit [NeZero L] [NeZero H] in
theorem site_cost (x : Cell L H) (μ : ℝ) : ‖perSite μ x‖ ≤ |μ| * 3 := by
  have hd (i) : ‖density x i‖ ≤ 1 := bilinear_bound ..
  have ht : ‖∑ i, density x i‖ ≤ 2 := by
    refine (norm_sum_le ..).trans ((sum_le_sum (s := univ) fun i _ => hd i).trans_eq ?_)
    simp
  have hu : ‖(1 : EndC L H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
  have he : ‖excess x‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    linarith
  rw [perSite,norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

omit [NeZero L] [NeZero H] in
theorem occupation_sum (L H : ℕ) :
    ∑ x : Cell L H, ∑ i, density x i = boundedOp (charge (Orb (Cell L H))) := by
  apply ContinuousLinearMap.ext
  intro v
  have hh : charge (Orb (Cell L H)) v = ∑ i, occ i v := by
    simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
  change _ = charge (Orb (Cell L H)) v
  rw [hh]
  simp only [sum_apply,Fintype.sum_prod_type,density,bilinear,mul_apply_eq_comp]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
    Bose.raise_lower ((x,y),i) v

omit [NeZero L] [NeZero H] in
theorem excess_sum (hn : L*H = 2*N) :
    ∑ x : Cell L H, excess x = boundedOp (charge (Orb (Cell L H))) - (N:ℂ) • 1 := by
  simp only [excess,sum_sub_distrib,occupation_sum]
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hn,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul,Nat.cast_ofNat,
    mul_right_comm, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

variable {E : Operators L H}

def pieces (L H R₀ : ℕ) (μ : ℝ) : Terms L H :=
  fun x => strand (fold L H 0 (Short.symbol R₀)) x + perSite μ x

def localCost (p : Short.Rate) (μ ε : ℝ) :=
  4*volumeSum p.r*(p.C+p.C)+(|μ| *3)+ε

theorem reconstruct (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (hn : L*H = 2*N) (μ : ℝ) (t : Twist) :
    total seamUnit (pieces L H R₀ μ) t = boundedOp (Short.truncated L H R₀ t μ N) := by
  have ha (x) : phased seamUnit x (pieces L H R₀ μ x) t =
      strand (fold L H t (Short.symbol R₀)) x + perSite μ x := by
    rw [← seam_strand hr x t]
    conv_rhs => rhs; rw [← seam_site x μ t]
    exact map_add (Flow.pull _) _ _
  rw [total]
  simp only [ha,sum_add_distrib,strands,perSite,sum_neg_distrib,← Finset.smul_sum,excess_sum hn]
  rw [← sub_eq_add_neg]
  rfl

theorem model_terms (p : Short.Rate) (hR : 2*(R₀:ℝ) ≤ R/16) (hr : r ≤ R/16)
    (hw : 2*(67*R) < (min L H:ℕ)) (hn : L*H = 2*N) (h : ThreadedChange r ε E) (μ : ℝ) :
    ∃ Y₁, Localized (R/16) (localCost p μ ε) Y₁ ∧
      hamiltonian (physical L H N R₀ μ E) = total seamUnit Y₁ := by
  obtain ⟨Y,hy,_,he⟩ := threaded h
  have h₀ : 0 ≤ R/16 := le_trans (by positivity) hR
  refine ⟨fun x => pieces L H R₀ μ x + Y x,⟨fun x => ?_,fun x => ?_⟩,?_⟩
  · exact Supported.add (Supported.add ((cut_disk R₀ x 0).enlarge hR)
      ((site_radius x μ).enlarge h₀)) ((hy.disk x).enlarge hr)
  · exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (cut_cost p R₀ x 0) (site_cost x μ))) (hy.norm x))
  funext t
  have h₁ : 4*(R₀:ℝ) < (min L H:ℕ) := by linarith
  change boundedOp (Short.truncated L H R₀ t μ N) + hamiltonian E t = _
  rw [← reconstruct h₁ hn μ t,he]
  simp only [total,phased,map_add,sum_add_distrib]
end

end Response

end FCI.Bose.Spin
