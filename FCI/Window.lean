module

public import FCI.Residue

/-!
# A circle separating exactly the three lowest levels
-/

@[expose] public section
noncomputable section
open Module Matrix Finset
namespace FCI.Level
open Box Berry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A : Module.End ℂ E} {δ R : ℝ}

def Window (ha : A.IsSymmetric) (R : ℝ) : Prop :=
  ∀ i, (i.rev.val < 3 → |ha.eigenvalues rfl i| < R) ∧
    (3 ≤ i.rev.val → R < ha.eigenvalues rfl i)

theorem Cluster.window (h : Cluster A (δ/8) (3*δ/4)) (hd : 0 < δ) :
    ∃ ha : A.IsSymmetric, Window ha (δ/2) := by
  obtain ⟨ha,hk,h₁,h₂,h₃,h₄,h₅⟩ := h
  let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
  have hm : Monotone e := fun _ _ h => ha.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)
  refine ⟨ha, fun i => ?_⟩
  rw [← show e i.rev = ha.eigenvalues rfl i by simp [e]]
  constructor
  · intro hi
    have hl : e ⟨0,by omega⟩ ≤ e i.rev := hm (Nat.zero_le _)
    have hu : e i.rev ≤ e ⟨2,by omega⟩ := hm (show i.rev.val ≤ 2 by omega)
    apply abs_lt.mpr
    dsimp only [e] at *
    constructor <;> linarith
  · intro hi
    have hl : e ⟨3,hk⟩ ≤ e i.rev := hm hi
    dsimp only [e] at *
    linarith

theorem Window.off {ha : A.IsSymmetric} (h : Window ha R)
    (i : Fin (finrank ℂ E)) : ‖(ha.eigenvalues rfl i:ℂ)‖ ≠ R := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases lt_or_ge i.rev.val 3 with hi|hi
  · exact ((h i).1 hi).ne
  · exact ((h i).2 hi).trans_le (le_abs_self _) |>.ne'

section
variable {L H : ℕ} {K : Module.End ℂ (Space L H)} {ha : K.IsSymmetric}

theorem Window.separated (h : Window ha R) : Separated R (matrixOf K) := by
  intro z hz
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro v w hvw
  have hh : pencil (matrixOf K) z *ᵥ (v-w) = 0 := by rw [mulVec_sub,hvw,sub_self]
  let x : Space L H := WithLp.toLp 2 (v-w)
  have he : K x = z • x := by
    rw [pencil,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hh
    apply PiLp.ext
    intro j
    exact congrFun ((matrixOf_apply K x).symm.trans hh.symm) j
  have hx : x = 0 := by
    apply (ha.eigenvectorBasis rfl).repr.injective
    rw [map_zero]
    apply PiLp.ext
    intro i
    have hne : (ha.eigenvalues rfl i:ℂ) ≠ z :=
      fun h' => h.off i (by rw [h',hz])
    have hi := ha.eigenvectorBasis_apply_self_apply rfl x i
    rw [he,map_smul,PiLp.smul_apply,smul_eq_mul] at hi
    exact (mul_eq_mul_right_iff.mp hi.symm).resolve_left hne
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hx)

theorem Window.action (h : Window ha R) (hr : 0 < R) (i : Fin (finrank ℂ (Space L H))) :
    let b := ha.eigenvectorBasis rfl
    (contour R (matrixOf K)).toEuclideanLin (b i) = if i.rev.val < 3 then b i else 0 := by
  let b := ha.eigenvectorBasis rfl
  have he : (matrixOf K) *ᵥ ⇑(b i) = (ha.eigenvalues rfl i:ℂ) • ⇑(b i) := by
    rw [matrixOf_apply,ha.apply_eigenvectorBasis rfl]
    rfl
  have hc := h.separated.eigen hr.le he (h.off i)
  rw [Complex.norm_real,Real.norm_eq_abs] at hc
  split
  next hi =>
    rw [ite_eq_left ((h i).1 hi)] at hc
    exact PiLp.ext (congrFun hc)
  next hi =>
    rw [ite_eq_right (not_lt.mpr (((h i).2 (le_of_not_gt hi)).le.trans (le_abs_self _)))] at hc
    exact PiLp.ext (congrFun hc)

theorem Window.repr (h : Window ha R) (hr : 0 < R) (v : Space L H)
    (i : Fin (finrank ℂ (Space L H))) :
    let b := ha.eigenvectorBasis rfl
    b.repr ((contour R (matrixOf K)).toEuclideanLin v) i =
      if i.rev.val < 3 then b.repr v i else 0 := by
  let b := ha.eigenvectorBasis rfl
  let Q := (contour R (matrixOf K)).toEuclideanLin
  let c := (EuclideanSpace.proj i).toLinearMap.comp b.repr.toLinearEquiv.toLinearMap
  have he : c.comp Q = if i.rev.val < 3 then c else 0 := by
    apply b.toBasis.ext
    intro j
    change c (Q (b j)) = (if i.rev.val < 3 then c else 0) (b j)
    rw [show Q (b j) = if j.rev.val < 3 then b j else 0 from h.action hr j]
    by_cases hij : i = j
    · subst j
      split <;> simp
    · have hz : c (b j) = 0 := by
        change b.repr (b j) i = 0
        rw [b.repr_self,PiLp.single_apply,ite_eq_right hij]
      split <;> split <;> simp [hz]
  change c.comp Q v = if _ then c v else 0
  rw [he]
  split <;> rfl

theorem Window.adj (h : Window ha R) (hr : 0 < R) :
    (contour R (matrixOf K))ᴴ = contour R (matrixOf K) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_eq_adjoint]
  apply LinearMap.IsSymmetric.adjoint_eq
  intro v w
  let b := ha.eigenvectorBasis rfl
  rw [← b.repr.inner_map_map,← b.repr.inner_map_map v,PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [h.repr hr,h.repr hr]
  split <;> simp [b]

theorem Window.idem (h : Window ha R) (hr : 0 < R) :
    contour R (matrixOf K) * contour R (matrixOf K) = contour R (matrixOf K) := by
  let Q := (contour R (matrixOf K)).toEuclideanLin
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  let x : Space L H := WithLp.toLp 2 v
  suffices Q (Q x) = Q x from congrArg WithLp.ofLp this
  apply (ha.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  rw [h.repr hr,h.repr hr]
  split <;> rfl

theorem Window.rank (h : Window ha R) (hr : 0 < R) :
    finrank ℂ (LinearMap.range (contour R (matrixOf K)).toEuclideanLin) ≤ 3 := by
  let b := ha.eigenvectorBasis rfl
  let W := LinearMap.range (contour R (matrixOf K)).toEuclideanLin
  by_contra! hk
  have hn := hk.trans_le W.finrank_le
  obtain ⟨v,⟨x,rfl⟩,hne,hz⟩ := skip W b hk (fun i => (i.castLE hn.le).rev)
  apply hne
  apply b.repr.injective
  rw [map_zero]
  apply PiLp.ext
  intro i
  by_cases hi : i.rev.val < 3
  · specialize hz ⟨i.rev.val,hi⟩
    change b.repr _ i.rev.rev = 0 at hz
    rwa [Fin.rev_rev] at hz
  · rw [h.repr hr,ite_eq_right hi]
    rfl

theorem Window.cost (h : Window ha R) (hr : 0 < R)
    (v : Space L H) (hv : (contour R (matrixOf K)).toEuclideanLin v = 0) :
    R * ‖v‖^2 ≤ form K v := by
  let b := ha.eigenvectorBasis rfl
  rw [expansion ha rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases lt_or_ge i.rev.val 3 with hi|hi
  · have hh := h.repr hr v i
    dsimp only at hh
    rw [hv,map_zero,ite_eq_left hi] at hh
    change _ * ‖b.repr v i‖^2 ≤ _ * ‖b.repr v i‖^2
    rw [← hh]
    simp
  · exact mul_le_mul_of_nonneg_right ((h i).2 hi).le (sq_nonneg _)

end
end FCI.Level
