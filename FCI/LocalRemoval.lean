module

public import FCI.Removal
public import FCI.LocalValve

/-!
# Uniform support, charge and cardinality for the removal channel
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {u : Cell L H} {R K B ε : ℝ}

structure Wash (u : Cell L H) (R K B ε : ℝ) where
  J : Type
  finite : Fintype J
  op : J → Op (Orb (Cell L H))
  d : J → ℤ
  card : Fintype.card J ≤ 2^⌈K⌉₊
  grade : ∀ j, 0 ≤ d j
  localOp : ∀ j, Body (sites (inside u B)) (d j) (op j)
  contract : ∀ j v, ‖op j v‖ ≤ ‖v‖
  remove : Removal u R K ε (fun v j => op j v)

attribute [instance] Wash.finite

theorem local_removal (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ B ≥ R, ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (u : Cell L H),
      Nonempty (Wash u R K B ε) := by
  obtain ⟨P,hp⟩ := instrument
  obtain ⟨m,hm⟩ := exists_nat_gt (6*lossCost P * (1176*moment P.r) / ε)
  let n := m+1
  have hn : 0 < n := Nat.succ_pos _
  have hd : 6*lossCost P * (1176*moment P.r / n) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm ε]
    exact ((div_lt_iff₀ he).mp hm).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) he.le)
  let B := 2*shell R n
  have hb : R ≤ B := by unfold B; linarith [shell_ge (by linarith : 0 ≤ R) n]
  refine ⟨B,hb,98*B^2,by positivity,fun {L H} _ _ u => ?_⟩
  let f := base u R n
  have hf (y) : f y ∈ Set.Icc (0:ℝ) 1 := base_ok u y R hn
  have ht := transmit_ok hf
  let S := sites (inside u B)
  obtain ⟨p⟩ := valves _ ht S
  have hx : valve S (transmit f) = transmit f := by
    funext i
    rw [valve]
    split
    · rfl
    next h =>
      have hi : i.1 ∉ inside u B := fun hi => h (mem_product.mpr ⟨hi,mem_univ _⟩)
      simp [transmit,f,base_off (zero_lt_one.trans_le hR) hi]
  have hT := p.loss
  rw [hx] at hT
  refine ⟨p.J,p.finite,p.op,p.grade,?_,p.nonneg,p.body,p.contract,
    hT.norm,fun N v => ?_,fun t v => ?_⟩
  · have hu : (S.card:ℝ) ≤ 98*B^2 := by
      simp only [S,sites,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [inside_card u (hR.trans hb)]
    rw [p.card]
    exact Nat.pow_le_pow_right (by decide) (Nat.cast_le.mp (hu.trans (Nat.le_ceil _)))
  · exact (hT.charge ht v N).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (base_loss u hR n) (sq_nonneg _)) _)
  · apply (total_energy hp hf hT t (fun _ hx =>
      base_full (zero_lt_one.trans_le hR) hn hx) v).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (base_cost u P.pos hR hn)
        (mul_nonneg (by norm_num) (lossCost_nn _))).trans hd) (sq_nonneg _)) _

end FCI.Box
