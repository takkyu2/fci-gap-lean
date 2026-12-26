module

public import FCI.Bose.Canonical.Bracket

/-!
# Positive kernels in the physical two-site Fourier coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open MeasureTheory Hol
variable {S : Set ℂ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {F G : ℂ × ℂ → ℂ}
variable {b : ℂ → ι → ℂ}

def gram (b : ℂ → ι → ℂ) (a : ι → ℝ) (p : ℂ × ℂ) : ℂ :=
  ∑ i, (a i:ℂ) * (b p.1 i * conj (b p.2 i))

def PosOn (S : Set ℂ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : ℂ × ℂ → ℂ) : Prop :=
  ∀ v : ℂ → E, Continuous v → 0 ≤ bracket S (fun p => F p * ⟪v p.1,v p.2⟫_ℂ)

theorem pos_one (hs : IsCompact S) : PosOn S E (fun _ => 1) := by
  intro v hv
  simp only [one_mul]
  exact br_psd hs hv

theorem gram_cont (hb : Continuous b) (a : ι → ℝ) : Continuous (gram b a) := by
  unfold gram
  fun_prop

omit [CompleteSpace E] in
theorem pos_times (hs : IsCompact S) (hp : PosOn S E F) (hf : Continuous F)
    (hb : Continuous b) (ha : ∀ i, 0 ≤ a i) :
    PosOn S E (fun p => gram b a p * F p) := by
  intro v hv
  let w (i : ι) (x : ℂ) := conj (b x i) • v x
  have hw (i : ι) : Continuous (w i) := by unfold w; fun_prop
  let J (i : ι) (p : ℂ × ℂ) := F p * ⟪w i p.1,w i p.2⟫_ℂ
  have he : (fun p => gram b a p * F p * ⟪v p.1,v p.2⟫_ℂ) =
      (fun p => ∑ i, (a i:ℂ) * J i p) := by
    funext p
    simp only [gram,sum_mul,J,w,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => by ring
  have hc (i : ι) : Continuous (fun p => (a i:ℂ) * J i p) := by unfold J; fun_prop
  rw [he,br_sum hs _ (F := fun i p => (a i:ℂ) * J i p) hc]
  refine sum_nonneg fun i _ => ?_
  rw [br_scalar]
  exact mul_nonneg (ha i) (hp _ (hw i))

theorem pos_gram (hs : IsCompact S) (hb : Continuous b) (ha : ∀ i, 0 ≤ a i) :
    PosOn S E (gram b a) := by
  simpa using pos_times (E := E) hs (pos_one hs) continuous_const hb ha

theorem gram_sub (b : ℂ → ι → ℂ) (a c : ι → ℝ) (p : ℂ × ℂ) :
    gram b (fun i => a i - c i) p = gram b a p - gram b c p := by
  simp only [gram,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem gram_const (b : ℂ → ι → ℂ) (q : ℝ) (p : ℂ × ℂ) :
    gram b (fun _ => q) p = (q:ℂ) * kernel (b p.1) (b p.2) := by
  rw [gram,kernel,mul_sum]

end FCI.Bose.Canonical
