module

public import FCI.Bose.Cert.Form
public import FCI.FourScale

/-!
# Scaling of the positive Bose exchange cost
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

open Hol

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

theorem scaledTerm_eq {d T : ℕ} (ht : T ≤ 26) (hd : d ≤ T) (h g t : ℕ) (b c : Block)
    (he : t+b.i+c.i=T) :
    fourScale d * (scaledTerm d h g t b c:ℝ) =
      unitScale t * centerMass T d * vector d T h t b * vector d T g t c := by
  simp only [scaledTerm,he,ite_eq_left hd,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm _ (((2^(1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d)) : ℕ):ℝ)),
    ← mul_assoc,signed_scale ht hd]
  ring

theorem scaledU_eq {d h : ℕ} (hh : 2*h ≤ d) :
    (scaledU d h:ℝ) = (d.factorial:ℝ) * u d (2*h) := by
  rw [scaledU,binom_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose ℝ hh,
    u,splitFact]
  ring


end FCI.EvenCert
