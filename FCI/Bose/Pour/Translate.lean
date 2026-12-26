module

public import FCI.Bose.Pour.Charge
public import FCI.Bose.Doublet
public import FCI.TorusShift

/-!
# Twist covariant translations of the hard-core zero modes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shuffle (σ : Equiv.Perm ι) (u : ι → ℂ) : Op ι where
  toFun v := WithLp.toLp 2 (fun s => (∏ i ∈ s, u i) * v (s.map σ.toEmbedding))
  map_add' := by intros; apply PiLp.ext; intro s; simp [mul_add]
  map_smul' := by intros; apply PiLp.ext; intro s; simp [mul_left_comm]

theorem shuffle_at (σ : Equiv.Perm ι) (u : ι → ℂ) (v : State ι) (s : Finset ι) :
    shuffle σ u v s = (∏ i ∈ s, u i) * v (s.map σ.toEmbedding) := rfl

theorem shuffle_lower (σ : Equiv.Perm ι) (u : ι → ℂ) (i : ι) (v : State ι) :
    Bose.lower i (shuffle σ u v) = u i • shuffle σ u (Bose.lower (σ i) v) := by
  apply PiLp.ext; intro s
  have hu : σ i ∈ s.map σ.toEmbedding ↔ i ∈ s := by simp
  by_cases h : i ∈ s
  · simp only [lower_at,shuffle_at,PiLp.smul_apply,smul_eq_mul,hu,h,
      ite_true,mul_zero]
  · simp only [lower_at,shuffle_at,ite_eq_right h,PiLp.smul_apply,smul_eq_mul,
      prod_insert h,hu,map_insert,Equiv.coe_toEmbedding]
    ring

theorem shuffle_norm (σ : Equiv.Perm ι) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (v : State ι) :
    ‖shuffle σ u v‖ = ‖v‖ := by
  let e : Equiv.Perm (Finset ι) :=
    ⟨fun s => s.map σ.toEmbedding,fun s => s.map σ.symm.toEmbedding,
      by intro s; ext; simp,by intro s; ext; simp⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,shuffle_at,norm_mul,norm_prod,hu,prod_const_one,one_mul]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem shuffle_row (σ : Equiv.Perm ι) (u : ι → ℂ) {f g : ι → ℂ} {a : ℂ}
    (he : ∀ j, f j * u j = a * g (σ j)) (v : State ι) :
    Bose.row f (shuffle σ u v) = a • shuffle σ u (Bose.row g v) := by
  rw [Bose.row_apply,Bose.row_apply,map_sum,smul_sum]
  apply Fintype.sum_equiv σ
  intro j
  rw [shuffle_lower,← mul_smul,he,mul_smul,map_smul]

theorem shuffle_sector (σ : Equiv.Perm ι) (u : ι → ℂ) {N : ℕ} {v : State ι}
    (hv : Sector N v) : Sector N (shuffle σ u v) := by
  intro s hs
  rw [shuffle_at] at hs
  simpa using hv _ (right_ne_zero_of_mul hs)

open Box
variable {L H N : ℕ} [NeZero L] [NeZero H]

def move (t : Twist) (u : Cell L H) := shuffle (shiftCell u) (border t u)

theorem moved {t : Twist} (hN : 3 ≤ N) (u : Cell L H) {v : Space L H}
    (hv : v ∈ Bose.ground L H t N) : move t u v ∈ Bose.ground L H t N := by
  have h : Dark t N v := hv
  have hs := shuffle_sector (shiftCell u) (border t u) h.sector
  have hl : Low (plane L H t) (move t u v) := by
    intro i
    have he (j) : (1-plane L H t) i j * border t u j =
        border t u i * (1-plane L H t) (shiftCell u i) (shiftCell u j) := by
      rw [Matrix.sub_apply,Matrix.sub_apply,sub_mul,mul_sub,plane,twisted_row]
      simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
      by_cases e : i = j <;> simp [e]
    rw [move,shuffle_row _ _ he,h.low,map_zero,smul_zero]
  exact (hard_iff hs hN 0).mp ((kernel_fixed hs 0).mpr hl)

end FCI.Bose.Pour
