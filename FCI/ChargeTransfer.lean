module

public import FCI.ChargeAccount

/-!
# The signed comparison gives (O5) and a full-Fock chemical potential

Constants precede the two side lengths. These are implications with
auxiliary hypotheses, separate from the unconditional fixed-box theorems.
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box
open Fock Refill Level

def Controls (A : ℕ) (k C : ℝ) (m₀ : ℕ) :=
  ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H], Region A m L H N →
    ∀ t (v : Space L H), k * aux t v ≤ signed N v + C * residual t v

def UniformO5 (A : ℕ) :=
  ∃ C ≥ (1:ℝ), ∃ m₀, ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
    Region A m L H N → ∀ t (v : Space L H), Low t v →
    contact t v ≤ C*(samples (lower L H t) v + deficit N v)

variable {A m₀ m₁ m L H N : ℕ} {k C β d b : ℝ}

theorem Controls.of_steps (hb : 0 ≤ b) (h : ChargeBound A m₀ b)
    {r s : ℝ} (hr : 0 < r) (hp : Step (feasible A) allErrors 1 r)
    (hs : 0 < s) (ht : TripleStep (feasible A) s) :
    ∃ k > 0, ∃ C > 0, ∃ m₁, Controls A k C m₁ := by
  obtain ⟨k,hk,he⟩ := two_stage hb h.feasible hr hp hs ht
  exact ⟨k,hk,signed_of_bound he⟩

theorem Controls.o5 (h : Controls A k C m₀) (hk : 0 < k) (hc : 0 < C) :
    UniformO5 A := by
  refine ⟨max 1 ((C+1)/k),le_max_left _ _,m₀,?_⟩
  intro m hm L H N hL hH hw t v hv
  have he := h m hm L H N hw t v
  have hu : excessCost t v = 0 := low_iff.mp hv
  rw [aux,residual,hu,zero_add,zero_add] at he
  have hg := samples_nonneg (lower L H t) v
  have hd := deficit_nonneg N v
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hg hd))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith [signed_le N v,mul_nonneg hc.le hd]

def penalized (N : ℕ) (β : ℝ) (t : Twist) (v : Space L H) := aux t v + β*signed N v

def AuxGap (A m₀ : ℕ) (β d : ℝ) :=
  ∀ m ≥ m₀, ∀ (L H N : ℕ) [NeZero L] [NeZero H], Region A m L H N →
    ∀ t, ∀ v ∈ (ground L H t N)ᗮ, d * ‖v‖^2 ≤ penalized N β t v

theorem Controls.energy (h : Controls A k C m₀) (hc : 0 < C) (β : ℝ) (hm : m₀ ≤ m)
    [NeZero L] [NeZero H] (hw : Region A m L H N) (t : Twist) (v : Space L H) :
    k / (7*C) * penalized N β t v ≤
      Fock.energy (parent L H t ((1+k*β)/(7*C)) N) v := by
  have he := (h m hm L H N hw t v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (residual_le t v) hc.le))
  rw [parent,physical_energy,penalized]
  unfold signed at *
  field_simp
  linarith only [he]

/-- The physical transfer uses an auxiliary estimate only on the
orthogonal complement. No physical gap is assumed in this implication. -/
theorem Controls.physical (h : Controls A k C m₀) (hk : 0 < k) (hc : 0 < C)
    (hβ : 0 < β) (hd : 0 < d) (hg : AuxGap A m₁ β d) :
    ∃ μ > 0, ∃ δ > 0, ∀ m ≥ max m₀ m₁, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      Region A m L H N → ∀ t : Twist,
        Cluster (parent L H t μ N) 0 δ ∧
        Cluster (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (parent L H t μ N)) 0 δ := by
  let μ := (1+k*β)/(7*C)
  let δ := k/(7*C)*d
  refine ⟨μ,by unfold μ; positivity,δ,by unfold δ; positivity,?_⟩
  intro m hm L H N hL hH hw t
  let K := parent L H t μ N
  have ha := Level.symm (parent_hermitian (L := L) (H := H) t μ N)
  have hr := ground_three hw.filling t
  have ht := charge_dimension hw.filling hw.large
  have hz (v) (hv : v ∈ ground L H t N) : K v = 0 :=
    parent_kills hw.filling hw.large hv μ
  have ho (v) (hv : v ∈ (ground L H t N)ᗮ) : δ*‖v‖^2 ≤ form K v := by
    rw [show δ = k/(7*C)*d from rfl,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hg m (le_of_max_le_right hm) L H N hw t v hv)
      (by positivity)).trans (h.energy hc β (le_of_max_le_left hm) hw t v)
  have hp (v) : 0 ≤ form K v := by
    let W := ground L H t N
    let w := W.starProjection v
    have hw' : w ∈ W := Submodule.starProjection_apply_mem _ _
    have hv : v-w ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
    have he : form K (v-w) = form K v := by
      rw [form,map_sub,hz w hw',sub_zero,inner_sub_left,← ha w v,hz w hw',inner_zero_left,
        sub_zero,form]
    rw [← he]
    exact (mul_nonneg (by unfold δ; positivity) (sq_nonneg _)).trans (ho _ hv)
  have h₁ := unperturbed ha (ht.trans_le (chargeSpace L H N).finrank_le) hr hp hz ho
  have h₂ := subspace_cluster ha (ground_sector _ _ _ _) ht hr (fun v _ => hp v) hz
    (fun v hv _ => ho v hv) (show (0 : Module.End ℂ (Space L H)).IsSymmetric by intro x y; simp)
    small_zero
  simpa only [add_zero,mul_zero,sub_zero] using And.intro h₁ h₂

end FCI.Box
