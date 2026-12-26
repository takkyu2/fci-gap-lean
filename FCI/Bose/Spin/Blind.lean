module

public import FCI.Bose.Spin.Center
public import FCI.Bose.Spin.Large

/-!
# Exponential indistinguishability of the hard-core doublet on all disks
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

variable {U a D : ℝ}

theorem Interior.everywhere (hi : Interior D U a m) (hd : 1 ≤ D) (hm : L*H = 2*N)
    (hl : 30*(D*m) ≤ L) (hh : 30*(D*m) ≤ H)
    (hl' : (L:ℝ) ≤ U*m) (hh' : (H:ℝ) ≤ U*m) (ht : Test x m A)
    {v : Space L H} (hv : v ∈ ground L H t N) :
    |Net.offsetMean (ground L H t N) v A| ≤ exp (-a*m)*‖v‖^2 := by
  have hz := le_mul_of_one_le_left (zero_le_one.trans ht.size) hd
  have hr : 1 ≤ D*m+m+m := by linarith only [ht.size,hz]
  have hu : 10*(D*m+m+m) ≤ 30*(D*m) := by linarith only [hz]
  obtain ⟨b,hb⟩ := center_box hr (hu.trans hl) (hu.trans hh) x
  obtain ⟨B,hB,he⟩ := ht.translate hm t b
  rw [he v hv]
  exact hi L H N hm hl hh hl' hh' t _ B hB hb v hv

variable {V : Submodule ℂ (Space L H)}

def Blind (V : Submodule ℂ (Space L H)) (m ε : ℝ) :=
  ∀ (x : Cell L H) (A : EndC L H), Supported (sites (inside x m)) 0 A → star A = A →
    ∀ v ∈ V, |Net.offsetMean V v A| ≤ ε*‖A‖*‖v‖^2

theorem blind_of_unit (hm : 1 ≤ m)
    (h : ∀ (x : Cell L H) (A : EndC L H), Test x m A →
      ∀ v ∈ V, |Net.offsetMean V v A| ≤ ε*‖v‖^2) : Blind V m ε := by
  intro x A ha hs v hv
  by_cases he : A = 0
  · simp [he]
  have hp := norm_pos_iff.mpr he
  let c := ‖A‖⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have heq : c • A = (c:ℂ) • A := by
    apply ContinuousLinearMap.ext
    intro w
    rw [smul_apply,smul_apply,Complex.coe_smul]
  have ht : Test x m (c • A) := by
    refine ⟨hm,?_,?_,?_⟩
    · rw [heq]
      exact ha.smul _
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,show c = ‖A‖⁻¹ from rfl,inv_mul_cancel₀ hp.ne']
    · rw [heq,star_smul,Complex.star_def,Complex.conj_ofReal,hs]
  have hi := h x _ ht v hv
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc,show c = ‖A‖⁻¹ from rfl,inv_mul_le_iff₀ hp] at hi
  exact hi.trans_eq (by ring)

theorem uniform_blind (K : ℝ) :
    ∃ ρ > 0, ∃ a > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
    ∀ t : Twist, Blind (ground L H t N) (ρ*(min L H:ℕ)) (exp (-a*(min L H:ℕ))) := by
  obtain ⟨D,hd,a,ha,hi⟩ := interior (30*K)
  obtain ⟨m₁,h₁⟩ := eventually_atTop.mp (hi.and (eventually_ge_atTop 1))
  have hr := zero_lt_one.trans_le hd
  let ρ := (30*D)⁻¹
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m₀,h₀⟩ := exists_nat_ge (m₁/ρ)
  refine ⟨ρ,hp,a*ρ,mul_pos ha hp,m₀,?_⟩
  intro L H N hL hH hm hk hn t
  let M : ℝ := (min L H : ℕ)
  have hb : m₁ ≤ ρ*M := by
    rw [mul_comm,← div_le_iff₀ hp]
    exact h₀.trans (Nat.cast_le.mpr hm)
  obtain ⟨h,hs⟩ := h₁ _ hb
  have he : 30*(D*(ρ*M)) = M := by unfold ρ; field_simp
  have he' : 30*K*D*(ρ*M) = K*M := by linarith only [congrArg (K * ·) he]
  rw [← neg_mul a ρ,mul_assoc]
  apply blind_of_unit hs
  intro x A ht v hv
  exact h.everywhere hd hn (he.le.trans (Nat.cast_le.mpr (min_le_left _ _)))
    (he.le.trans (Nat.cast_le.mpr (min_le_right _ _)))
    ((Nat.cast_le.mpr (le_max_left L H)).trans (hk.trans he'.ge))
    ((Nat.cast_le.mpr (le_max_right L H)).trans (hk.trans he'.ge)) ht hv


end FCI.Bose.Spin
