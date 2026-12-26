module

public import FCI.Bose.Spin.Supported
public import FCI.Bose.Net.Even

/-!
# Moving both endpoints away from a spin test with even translations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin

open Box Fock Screen Cooling _root_.FCI.Frame
open Box.Mesh (separate_shift readout)
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {R ε : ℝ}
    {x : Cell L H} {A B : EndC L H}

theorem avoid (hl : 30*R ≤ L) (hh : 30*R ≤ H) (hr : 1 ≤ R) (x y z : Cell L H) :
    ∃ a : Site, R < sep x (y+cellOf L H (2 • a)) ∧ R < sep x (z+cellOf L H (2 • a)) := by
  let k := ⌈R⌉₊ + 1
  let a : Site := (k,0)
  let b := cellOf L H (2 • a)
  have hk : R < (k:ℝ) := by unfold k; push_cast; linarith [Nat.le_ceil R]
  have hk' : (k:ℝ) < R+2 := by
    unfold k; push_cast; linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr)]
  have e₁ : b = cellOf L H (↑(2*k:ℕ),0) := by
    unfold b a
    congr 1
  have e₂ : b+b = cellOf L H (↑(4*k:ℕ),0) := by
    rw [e₁,← map_add]
    congr 1
    ext <;> simp
    ring
  have one (u : Cell L H) : 2*R < sep u (u+b) := by
    rw [e₁]
    exact separate_shift hl hh (by push_cast; linarith) (by push_cast; linarith) hr _
  have two (u : Cell L H) : 2*R < sep u (u+(b+b)) := by
    rw [e₂]
    exact separate_shift hl hh (by push_cast; linarith) (by push_cast; linarith) hr _
  have f (u v : Cell L H) (h : 2*R < sep u v) : R < sep x u ∨ R < sep x v := by
    by_contra! he
    linarith only [he.1,he.2,sep_tri u x v,sep_symm x u,h]
  have g (u : Cell L H) := f _ _ (one u)
  have q (u : Cell L H) := f _ _ (two u)
  have e (u : Cell L H) : R < sep x (u+b) ∨ R < sep x (u+(b+b)) := by
    rw [← add_assoc]
    exact g _
  have ht : (R < sep x y ∧ R < sep x z) ∨ (R < sep x (y+b) ∧ R < sep x (z+b)) ∨
      (R < sep x (y+(b+b)) ∧ R < sep x (z+(b+b))) := by
    by_cases hy : R < sep x y
    · by_cases hz : R < sep x z
      · exact Or.inl ⟨hy,hz⟩
      rcases e y with h|h
      · exact Or.inr (Or.inl ⟨h,(g z).resolve_left hz⟩)
      · exact Or.inr (Or.inr ⟨h,(q z).resolve_left hz⟩)
    rcases e z with h|h
    · exact Or.inr (Or.inl ⟨(g y).resolve_left hy,h⟩)
    · exact Or.inr (Or.inr ⟨(q y).resolve_left hy,h⟩)
  rcases ht with h|h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨a,h⟩
  · exact ⟨a+a,by rw [smul_add,map_add]; exact h⟩


omit [NeZero L] [NeZero H] in
theorem remote {V : Submodule ℂ (Space L H)} {S : Finset (Orb (Cell L H))}
    {i : Orb (Cell L H)} (hb : Supported S 0 B) (hi : i ∉ S)
    (he : ∀ v : V, ‖(readout V A v).val-B v.val‖ ≤ ε*‖v.val‖) (v : V) :
    ‖Bose.lower i (readout V A v).val - B (Bose.lower i v.val)‖ ≤ ε*‖v.val‖ := by
  have hh : Bose.lower i (B v.val) = B (Bose.lower i v.val) :=
    Body.disjoint (Body.lower (mem_singleton_self i)) hb (disjoint_singleton_left.mpr hi) _
  rw [← hh,← map_sub]
  exact (lower_contract _ _).trans (he _)

theorem all_hops (hm : L*H = 2*N) (hl : 30*R ≤ L) (hh : 30*R ≤ H) (hr : 1 ≤ R)
    (hb : Supported (sites (inside x R)) 0 B) (hs : star B = B) (he : 0 ≤ ε)
    (hc : ∀ v : ground L H t N, ‖(readout (ground L H t N) A v).val-B v.val‖ ≤ ε*‖v.val‖) :
    Net.CommutesAt (ground L H t N) A (2*ε) := by
  intro i j u v
  obtain ⟨a,hi,hj⟩ := avoid hl hh hr x i.1 j.1
  obtain ⟨c,hc',ha⟩ := Net.translated_hop hm t i j a
  let σ := shiftCell (cellOf L H (2 • a))
  have hz {k : Orb (Cell L H)} (hk : R < sep x (k.1+cellOf L H (2 • a))) :
      σ k ∉ sites (inside x R) :=
    fun h => (not_le_of_gt hk) (mem_filter.mp (mem_product.mp h).1).2
  have hx := ha (readout _ A u) v
  have hy := ha u (readout _ A v)
  rw [hx,hy,← mul_sub,norm_mul,hc',one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪B (Bose.lower (σ i) u.val),Bose.lower (σ j) v.val⟫_ℂ _).trans ?_
  rw [← inner_sub_left,symmetric_of_star hs,norm_sub_rev ⟪Bose.lower (σ i) u.val,B (Bose.lower (σ j) v.val)⟫_ℂ,
    ← inner_sub_right]
  have h₁ := mul_le_mul (remote hb (hz hi) hc u) (lower_contract (σ j) v.val)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (lower_contract (σ i) u.val) (remote hb (hz hj) hc v)
    (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add ((norm_inner_le_norm ..).trans h₁)
    ((norm_inner_le_norm ..).trans h₂)).trans_eq (by ring)


end FCI.Bose.Spin
