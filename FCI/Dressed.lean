module

public import FCI.PairPrice

/-!
# Physical covariant jets in the orthonormal Fourier basis
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock JetSeries

variable {L H m : ℕ} (t : Deformation)

def line (t : Deformation) (a : Index L H → ℂ) :=
  ∑ i, a i • down t i

theorem line_apply (a : Index L H → ℂ) (v : Space L H) :
    line t a v = ∑ i, a i • down t i v := by simp only [line,LinearMap.sum_apply,LinearMap.smul_apply]

theorem line_adj (a : Index L H → ℂ) (v : Space L H) :
    LinearMap.adjoint (line t a) v = ∑ i, conj (a i) • up t i v := by
  simp only [line,map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,up]

def dressed (L H : ℕ) (t : Deformation) (x : ℂ) (n : ℕ) : Endom L H :=
  line t (fun i => (atten t i:ℂ) * basisJet t x n i)

theorem dressed_shift (x : ℂ) (n : ℕ) (j : Site) :
    dressed L H t (x+periods L H j) n = windPhase L H t j x • dressed L H t x n := by
  simp only [dressed,line,basisJet_move,smul_sum,mul_smul]
  exact sum_congr rfl fun i _ => smul_comm ..

theorem dressed_zero (x : ℂ) (v : Space L H) :
    dressed L H t x 0 v = (envelopeAt x:ℂ) • mModes L H t x 0 v := by
  rw [dressed,line_apply,modes_expansion,smul_sum]
  exact sum_congr rfl fun i _ => by rw [basisJet_zero,mul_left_comm,mul_smul]

theorem dressed_one (x : ℂ) (v : Space L H) :
    dressed L H t x 1 v = (envelopeAt x:ℂ) •
      (mModes L H t x 1 v - conj x • mModes L H t x 0 v) := by
  rw [dressed,line_apply,modes_expansion_one,modes_expansion,smul_sum,← sum_sub_distrib,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [basisJet_one,← mul_smul,← sub_smul,← mul_smul]
  congr 1
  ring

theorem basisJet_cont (n : ℕ) (hn : n ≤ 1) (i : Index L H) :
    Continuous (fun x => basisJet t x n i) := by
  have h₀ := (basis_diff t i).continuous
  have h₁ := (basis_diff t i).deriv.continuous
  have h₂ := env_cont
  interval_cases n <;> simp only [basisJet_zero,basisJet_one] <;> fun_prop

theorem dressed_cont (n : ℕ) (hn : n ≤ 1) {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {g : X → Space L H} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => dressed L H t (f z) n (g z)) := by
  simp only [dressed,line_apply]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul ((basisJet_cont t n hn i).comp hf)).smul
      ((down t i).continuous_of_finiteDimensional.comp hg)

variable [NeZero L] [NeZero H]

theorem line_car (a b : Index L H → ℂ) (v : Space L H) :
    line t a (LinearMap.adjoint (line t b) v) + LinearMap.adjoint (line t b) (line t a v) =
      (∑ i, a i * conj (b i)) • v := by
  simp only [line_adj,line_apply,map_sum,map_smul,smul_sum]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  have he (j : Index L H) :
      conj (b j) • a i • down t i (up t j v) + a i • conj (b j) • up t j (down t i v) =
        if i = j then (a i * conj (b j)) • v else 0 := by
    rw [smul_comm (conj (b j)),← smul_add,← smul_add,up_down,mul_smul]
    split <;> simp
  refine (sum_congr rfl (fun j _ => he j)).trans ?_
  simp

theorem line_norm (a : Index L H → ℂ) (v : Space L H) :
    ‖line t a v‖^2 ≤ (∑ i, ‖a i‖^2) * ‖v‖^2 := by
  apply FCI.mode_sq (LinearMap.toContinuousLinearMap (line t a)) _ _ v
  intro w
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  change line t a (LinearMap.adjoint (line t a) w) + LinearMap.adjoint (line t a) (line t a w) = _
  rw [line_car]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem jet_mass (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (n : ℕ) :
    ∑ i : Index L H, ‖basisJet t x n i‖^2 ≤ (n.factorial:ℝ) + windingError m n n := by
  have h := overlap_error hl hh t x x n n
  simp only [overlapJet,carrier_self,sub_self,coeff_zero,ite_true,one_mul,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,exp_zero,mul_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).2]

theorem dressed_norm (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (n : ℕ) (v : Space L H) :
    ‖dressed L H t x n v‖^2 ≤ ((n.factorial:ℝ)+windingError m n n)*‖v‖^2 := by
  refine (line_norm _ _ _).trans (mul_le_mul_of_nonneg_right
    (le_trans (sum_le_sum (fun i _ => ?_)) (jet_mass t hl hh x n)) (sq_nonneg _))
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (atten_sq t i).2

end FCI.Box
