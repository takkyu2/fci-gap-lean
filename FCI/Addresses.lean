module

public import FCI.Packing

/-!
# Independent choices of addresses after separation
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096
variable {ι : Type} {s : Finset ι} {b D : ℕ} {x : ι → Point}

def addr (p : Point) (j : ℕ) : Point := (p.1+j,p.2)

theorem capacity (hb : 32768 ≤ b) (hd : D ≤ b^10) : D+2*b^2 ≤ b^40 := by
  have h : b^2 ≤ b^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 3*b^10 ≤ b^40 := calc
    _ ≤ b*b^10 := Nat.mul_le_mul_right _ (by omega)
    _ = b^11 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem addr_small {p : Point} {j : ℕ} (hb : 0 < b) (hd : j ≤ b^10) (hp : InBox (span b) p) :
    InBox (10*b^1024) (addr p j) := by
  have h : b^10 ≤ b^1024 := Nat.pow_le_pow_right hb (by decide)
  simp only [InBox,span,addr] at *
  omega

theorem addr_near {p q : Point} {i j : ℕ} (hb : 32768 ≤ b) (hd : D ≤ b^10)
    (hi : i ≤ D) (hj : j ≤ D) (h : Near (2*b^2) (addr p i) (addr q j)) :
    Near (b^40) p q := by
  have := capacity hb hd
  simp only [Near,Close,addr] at *
  omega

theorem addr_inj (hb : 32768 ≤ b) (hd : D ≤ b^10) (hx : Apart (b^40) s x) :
    Function.Injective (fun q : s × Fin D => addr (x q.1.val) q.2.val) := by
  rintro ⟨⟨i,hi⟩,k⟩ ⟨⟨j,hj⟩,l⟩ he
  dsimp only at he
  have ht := hx i hi j hj (addr_near hb hd k.isLt.le l.isLt.le (by rw [he]; simp [Near,Close]))
  subst j
  have hk : k = l := Fin.ext (Nat.add_left_cancel (congrArg Prod.fst he))
  subst l
  rfl

theorem Walk.address (hb : 32768 ≤ b) (hd : D ≤ b^10) (hx : Apart (b^40) s x)
    (f : ι → Fin D) :
    Walk s (List.replicate D b) x (fun i => addr (x i) (f i).val) := by
  let z (k : ℕ) (i : ι) := addr (x i) (min k (f i).val)
  have h (k : ℕ) (_ : k < D) : Tick b s (z k) (z (k+1)) := by
    let v (i : ι) : Point := (min (k+1) (f i).val - min k (f i).val,0)
    refine ⟨v,fun _ => (0,0),?_,?_⟩
    · intro i _
      have hh : 0 < span b := Nat.mul_pos (by decide) (pow_pos (by omega) _)
      refine ⟨?_,?_,⟨hh,hh⟩⟩
      · simp only [InBox,v]; omega
      · ext <;> simp only [z,addr,v,Prod.fst_add,Prod.snd_add] <;> omega
    · intro i hi j hj he
      have hs (i) : min (k+1) (f i).val ≤ D := (min_le_right ..).trans (f i).isLt.le
      obtain rfl := hx i hi j hj (addr_near hb hd (hs i) (hs j) he)
      exact ⟨rfl,rfl⟩
  refine ((run z h).source (z := x) ?_).target ?_
  · intro i _
    simp [z,addr]
  · intro i _
    simp only [z,min_eq_right (f i).isLt.le]

theorem addr_cost (hb : 32768 ≤ b) (hd : D ≤ b^10) :
    spend (List.replicate D b) ≤ 1/(b:ℝ) := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h₁ : (0:ℝ) < b := by linarith
  rw [spend_replicate,fee]
  field_simp
  exact_mod_cast hd.trans (Nat.pow_le_pow_right (by omega) (show 10 ≤ 1027 by decide))

end FCI.Routing
