module

public import FCI.FourMix
public import FCI.TracePrice

/-!
# Exact normalization and filtering of the integer four-body matrix
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

theorem total_append {α : Type} (f : α → ℤ) (x y : List α) :
    total f (x++y) = total f x + total f y := by
  induction x with
  | nil => simp [total]
  | cons a x ih => simp only [List.cons_append,total,ih,add_assoc]

theorem total_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) (x : List α) :
    total f (x.flatMap g) = total (fun i => total f (g i)) x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.flatMap_cons,total_append,ih,total]

theorem total_filtered (d h g t : ℕ) (b : Block) (l : List Block) :
    total (fun q : ℕ × Block × Block => scaledTerm d h g q.1 q.2.1 q.2.2)
      (l.filterMap (fun c => if d ≤ t+b.i+c.i then some (t,b,c) else none)) =
      total (fun c => scaledTerm d h g t b c) l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : d ≤ t+b.i+c.i
    · simp only [List.filterMap_cons,hc,ite_true,total,ih]
    · simp only [List.filterMap_cons,hc,ite_false,total,ih]
      rw [scaledTerm,ite_eq_right hc,zero_add]

theorem scaledC_acc (d h g : ℕ) :
    (scaledC rows d h g:ℝ) = acc rows (fun r => acc r.blocks (fun b =>
      acc r.blocks (fun c => (scaledTerm d h g r.t b c:ℝ)))) := by
  simp only [scaledC,pairs,total_flatMap,total_filtered,acc_cast]

def fourScale (d : ℕ) := (4:ℝ)^d/(2 * cDen)

theorem cDen_pos : (0:ℝ) < cDen := by exact_mod_cast (by decide : 0 < cDen)

theorem fourScale_pos (d : ℕ) : 0 < fourScale d :=
  div_pos (by positivity) (mul_pos (by norm_num) cDen_pos)

theorem signed_scale {T d : ℕ} (ht : T ≤ 26) (hd : d ≤ T) (t : ℕ) :
    fourScale d *
      ((2^(1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d)) : ℕ):ℝ) =
      unitScale t * centerMass T d := by
  have hm := Nat.factorial_dvd_factorial (show T-d ≤ 26 by omega)
  have he : (2:ℝ)^(1+t+2*(26-T)) = 2*2^t*4^(26-T) := by
    rw [pow_add,pow_add,pow_one,pow_mul]
    norm_num
  have hf : (4:ℝ)^26 = 4^d * 4^(T-d) * 4^(26-T) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le hd,Nat.add_sub_of_le ht]
  unfold fourScale unitScale centerMass cDen
  simp only [fact_eq,Nat.cast_mul]
  rw [Nat.cast_div_charZero hm]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [he,hf]
  have ha : (T-d).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hb : ((26:ℕ).factorial:ℝ) ≠ 0 := by positivity
  have hc := den_pos
  generalize ((26:ℕ).factorial:ℝ) = F at hb ⊢
  field_simp

theorem scaledTerm_eq {d T : ℕ} (ht : T ≤ 26) (hd : d ≤ T) (h g t : ℕ) (b c : Block)
    (he : t+b.i+c.i=T) :
    fourScale d * (scaledTerm d h g t b c:ℝ) =
      unitScale t * centerMass T d * vector d T h t b * vector d T g t c := by
  simp only [scaledTerm,he,ite_eq_left hd,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm _ (((2^(1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d)) : ℕ):ℝ)),
    ← mul_assoc,signed_scale ht hd]
  ring

theorem scaledU_eq {d h : ℕ} (hh : 2*h+1 ≤ d) :
    (scaledU d h:ℝ) = (d.factorial:ℝ) * u d (2*h+1) := by
  rw [scaledU,binom_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose ℝ hh,
    u,splitFact]
  ring

end FCI.Cert
