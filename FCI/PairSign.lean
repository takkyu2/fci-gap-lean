module

public import FCI.SortPairs

/-!
# Sign of the discrete derivative on the first pair

The endpoint a=0 is handled by a vanishing binomial coefficient.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

theorem pair_sign {a b : ℕ} (hb : 0 < b) :
    (pair (a+b-1) a:ℝ) = ((a+b-1).choose b:ℝ) - (a+b-1).choose a := by
  unfold pair
  by_cases h : a=0
  · subst a
    simp [binom_eq,Nat.choose_eq_zero_of_lt (show b-1<b by omega)]
  · rw [ite_eq_right h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,binom_eq,binom_eq]
    rw [← Nat.choose_symm (show b ≤ a+b-1 by omega),show a+b-1-b=a-1 by omega]

theorem elementary_eq {a b c e d r : ℕ} (f : Quad) (hs : a+b+c+e=d+1) (hp : 0 < a+b) :
    elementary d r f a b c e =
      -(rot d d r (a+b-1) c * ((a+b-1).choose a:ℝ) * f a b c e) := by
  by_cases hb : 1 ≤ b
  · rw [elementary,ite_eq_left ⟨hs,hb⟩]
  · have : b=0 := by omega
    subst b
    simp [elementary,Nat.choose_eq_zero_of_lt (show a-1 < a by omega)]

variable {f : Quad}

theorem pair_sorted (h : Alternating f) (r : ℕ) {a b c e d : ℕ}
    (hab : a<b) (hs : a+b+c+e=d+1) :
    pairSort (elementary d r f) a b c e =
      (pair (a+b-1) a:ℝ) * rot d d r (a+b-1) c * f a b c e := by
  rw [pairSort,ite_eq_left hab,elementary_eq f hs (by omega),
    elementary_eq f (show b+a+c+e=d+1 by omega) (by omega),h.left,
    add_comm b a,pair_sign (by omega)]
  ring

def wedge (d i : ℕ) (f : Quad) : Quad := fun a b c e =>
  if a+b+c+e=d+1 then 2 * (wedgeTerm d i a b c:ℝ) * f a b c e else 0

def paired (g : Quad) : Quad := fun a b c e => if a<b ∧ c<e then g a b c e else 0

theorem wedge_eq (h : Alternating f) {d i : ℕ} (hd : d ≤ 26) (hi : 2*i+1 ≤ d) :
    rightSort (pairSort (elementary d (2*i+1) f)) = paired (wedge d i f) := by
  funext a b c e
  by_cases hab : a<b
  · by_cases hce : c<e
    · simp only [rightSort,paired,hab,hce,and_self,ite_true,wedge]
      by_cases hs : a+b+c+e=d+1
      · have hp : a+b-1+c+e=d := by omega
        rw [ite_eq_left hs,pair_sorted h _ hab hs,pair_sorted h _ hab (show a+b+e+c=d+1 by omega),
          h.right,rot_flip hp,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,
          rot_eq hi le_rfl hd (show a+b-1+c ≤ d by omega),wedgeTerm,Int.cast_mul]
        ring
      · have hs' : a+b+e+c≠d+1 := by omega
        have hu : b+a+c+e≠d+1 := by omega
        have hu' : b+a+e+c≠d+1 := by omega
        simp [hs,hs',hu,hu',pairSort,hab,elementary]
    · simp [hce,rightSort,paired]
  · simp [paired,hab,pairSort,rightSort]

theorem wedge_sum (h : Alternating f) (s : Finset ℕ) {d i : ℕ}
    (hd : d ≤ 26) (hi : 2*i+1 ≤ d) :
    sum4 s (elementary d (2*i+1) f) = sum4 s (paired (wedge d i f)) := by
  rw [sorted4_left s _ (fun a c e => by simp [elementary,h.ab]),
    sorted4_right s _ (fun a b c => by simp [elementary,pairSort,h.ce]),
    wedge_eq h hd hi]

end FCI.Cert
