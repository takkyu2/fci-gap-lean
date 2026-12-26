module

public import FCI.Bose.Spin.Compress
public import FCI.Indistinguishable

/-!
# Operator norm bounds for all local complex spin observations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
variable {L H n : ℕ} {V : Submodule ℂ (Space L H)} {A B : EndC L H}
    {t : Twist} {x : Cell L H} {m ε : ℝ}

theorem deviation_two (h : ∀ w ∈ V, Cooling.val B w = 2*Cooling.val A w)
    {v : Space L H} (hv : v ∈ V) : Net.offsetMean V v B = 2*Net.offsetMean V v A := by
  have he (w : V) : expectation w.val B = 2*expectation w.val A := h w.val w.property
  have ht : Net.pairMean V B = 2*Net.pairMean V A := by
    simp only [Net.pairMean,smul_apply,sum_apply,he,← mul_sum,smul_eq_mul]
    ring
  rw [Net.offsetMean,sub_apply,smul_apply,sub_apply,smul_apply,ht,smul_eq_mul,smul_eq_mul,
    show expectation v B = 2*expectation v A from h v hv]
  ring

variable [NeZero L] [NeZero H]

theorem Blind.real_part (h : Blind (ground L H t n) m ε) (he : 0 ≤ ε)
    (ha : A ∈ spinSpace (sites (inside x m))) :
    BoundedBy (centeredPart (ground L H t n) A) (ε*‖A‖) := by
  let W := ground L H t n
  obtain ⟨B,hb,hs,hn,hd⟩ := symmetric_part ha
  have hh (v) (hv : v ∈ W) : Cooling.val B v = 2*Cooling.val A v :=
    hd n v (show Dark t n v from hv).sector
  intro v
  have hp := W.starProjection_apply_mem v
  have hi := h x B hb hs _ hp
  rw [deviation_two hh hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hi
  rw [centeredPart_form]
  have hj := hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn he)
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le v) 2)
    (sq_nonneg _) (by positivity))
  unfold W at hj
  linarith only [hj]

theorem Blind.operator (h : Blind (ground L H t n) m ε) (he : 0 ≤ ε)
    (ha : A ∈ spinSpace (sites (inside x m))) :
    ‖centeredPart (ground L H t n) A‖ ≤ 2*ε*‖A‖ := by
  have hi := h.real_part he ((spinSpace _).smul_mem Complex.I ha)
  rw [centeredPart_smul,norm_smul,Complex.norm_I,one_mul] at hi
  rw [mul_assoc]
  exact (h.real_part he ha).norm_le hi (by positivity)

theorem uniform_indistinguishable (K : ℝ) :
    ∃ ρ > 0, ∃ a > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
    ∀ (t : Twist) (x : Cell L H) (A : EndC L H),
      A ∈ spinSpace (sites (inside x (ρ*(min L H:ℕ)))) →
      ‖centeredPart (ground L H t N) A‖ ≤ 2*exp (-a*(min L H:ℕ))*‖A‖ := by
  obtain ⟨ρ,hρ,a,ha,m₀,h⟩ := uniform_blind K
  exact ⟨ρ,hρ,a,ha,m₀,fun L H N _ _ hl hk hm t _ _ hA =>
    (h L H N hl hk hm t).operator (exp_pos _).le hA⟩


end FCI.Bose.Spin
