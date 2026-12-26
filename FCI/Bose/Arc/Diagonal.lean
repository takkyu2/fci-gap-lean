module

public import FCI.Bose.Arc.Polar

/-!
# A spectral window on a dual sampling matrix suffices
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}

abbrev Mat (L H : ℕ) := Matrix (SiteId L H) (SiteId L H) ℂ
abbrev Rows (L H : ℕ) := ℂ → SiteId L H → ℂ

def target (L H : ℕ) (t : Twist) (z w : ℂ) :=
  2 * ∑ i : Fock.Orb (Cell L H), Bose.basisRow t i z * conj (Bose.basisRow t i w)

structure Dual (t : Twist) (P A : Mat L H) (a : Rows L H) : Prop where
  limits : Band A
  sheet : ∀ i, Sheet L H t (fun z => a z i)
  kernel : ∀ z w, a z ᵥ* A ⬝ᵥ star (a w) = target L H t z w
  proj : Fock.Projector P
  lower : ∀ z, a z ᵥ* P = a z
  sample : ∀ i, ∃ z u, P i = (u:ℂ) • a z

variable {A P V : Mat L H} {a : Rows L H} {e : SiteId L H → ℝ}

theorem sheet_dot {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ}
    (h : ∀ i, Sheet L H t (fun z => f z i)) (v : ι → ℂ) :
    Sheet L H t (fun z => f z ⬝ᵥ v) := by
  refine ⟨Differentiable.fun_sum fun i _ => (h i).entire.mul_const _,fun z j => ?_⟩
  have he (i : ι) := (h i).rule z j
  simp only [dotProduct,he,mul_assoc,mul_sum]

theorem sliced_kernel (hd : Dual t P A a)
    (he : ∀ i, reserve ≤ e i ∧ e i ≤ ceiling)
    (hs : A = V * Matrix.diagonal (fun i => (e i:ℂ)) * Vᴴ) (z w : ℂ) :
    (∑ i, ((√(e i/2):ℂ) * (a z ᵥ* V) i) * conj ((√(e i/2):ℂ) * (a w ᵥ* V) i)) =
      ∑ i : Fock.Orb (Cell L H), Bose.basisRow t i z * conj (Bose.basisRow t i w) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_sum,← target,← hd.kernel,hs,← vecMul_vecMul,← vecMul_vecMul,← dotProduct_mulVec,
    ← star_vecMul,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  have hp : 0 < e i := lt_of_lt_of_le (by unfold reserve; norm_num) (he i).1
  have hh : (√(e i/2):ℂ)^2 = (e i:ℂ)/2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [map_mul,Complex.conj_ofReal,vecMul_diagonal,Pi.star_apply,Complex.star_def]
  linear_combination 2 * (a z ᵥ* V) i * conj ((a w ᵥ* V) i) * hh

def envelope (z : ℂ) : ℂ := (envelopeAt (small z):ℂ) * factor

theorem envelope_ne (z : ℂ) : envelope z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (env_pos _).ne')
    (Complex.ofReal_ne_zero.mpr factor_pos.ne')

theorem Dual.realize (hd : Dual t P A a) :
    ∃ T : Atlas L H, T.P = P ∧ ∀ z, probe L H T z = envelope z • a z := by
  obtain ⟨V,e,hl,hr,he,hs⟩ := hd.limits.decompose
  let b := fun (i : SiteId L H) (z : ℂ) => (√(e i/2):ℂ) * (a z ᵥ* V) i
  have hb : ∀ i, Sheet L H t (b i) :=
    fun i => (sheet_dot hd.sheet (fun j => V j i)).const_mul _
  have ho (i j : SiteId L H) :
      (∑ p, Vᴴ i p * conj (Vᴴ j p)) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,conjTranspose_apply] using congrFun (congrFun hl i) j
  have hex (i : SiteId L H) (z : ℂ) :
      (contactScale:ℂ)*(change * a z i) = ∑ k, (shrinkage (e k):ℂ)*b k z * Vᴴ k i := by
    rw [← mul_assoc,change_rule]
    have hi : (a z ᵥ* V ᵥ* Vᴴ) i = a z i := by rw [vecMul_vecMul,hr,vecMul_one]
    conv_lhs => rw [← hi]
    rw [vecMul, dotProduct,mul_sum]
    exact sum_congr rfl fun k _ => by
      unfold b
      rw [← mul_assoc (shrinkage (e k):ℂ),shrinkage_cancel (he k).1,mul_assoc]
  let T : Panel L H := ⟨t,b,hb,sliced_kernel hd he hs,fun i => shrinkage (e i),
    fun i => shrinkage_bounds (he i),Vᴴ,ho,fun i z => change*a z i,hex⟩
  have hh (z : ℂ) : probe L H T z = envelope z • a z := by
    funext i
    change (envelopeAt (small z):ℂ) * ((contactScale:ℂ)*(change*a z i)) = envelope z * a z i
    rw [← mul_assoc (contactScale:ℂ),change_rule,← mul_assoc,envelope]
  have ho' (z : ℂ) : probe L H T z ᵥ* (1-P) = 0 := by
    rw [hh,smul_vecMul,vecMul_sub,vecMul_one,hd.lower,sub_self,smul_zero]
  have hs' (i : SiteId L H) : ∃ z u, P i = (u:ℂ) • probe L H T z := by
    obtain ⟨z,u,hu⟩ := hd.sample i
    exact ⟨z,u / envelope z,by rw [hu,hh,smul_smul,div_mul_cancel₀ _ (envelope_ne _)]⟩
  exact ⟨⟨T,P,hd.proj,ho',hs'⟩,rfl,hh⟩

end FCI.Bose.Canonical.Arc
