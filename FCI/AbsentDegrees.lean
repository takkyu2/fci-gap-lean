module

public import FCI.ExchangeTail

/-!
# The three relative coefficients absent from the integer certificate

At degree three the available Slater monomial has indices 0,1,3.
Its coefficient vanishes because the displacement is centered.
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Fock Hol Jets

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def relJet (x u : ℂ) : ℕ → ℕ → ℕ → ℕ → Space L H
  | 0, i, j, k => mModes L H t (x+(-2*u/3)) i (mModes L H t (x+u/3) j (mModes L H t (x+u/3) k v))
  | n+1, i, j, k => (-2/3:ℂ) • relJet x u n (i+1) j k +
    (1/3:ℂ) • relJet x u n i (j+1) k + (1/3:ℂ) • relJet x u n i j (k+1)

theorem relJet_diff (x u : ℂ) (n i j k : ℕ) :
    HasDerivAt (fun z => relJet t v x z n i j k) (relJet t v x u (n+1) i j k) u := by
  induction n generalizing i j k with
  | zero =>
    have ha : HasDerivAt (fun z => x+(-2*z/3)) (-2/3) u := by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' u).const_mul (-2)).div_const 3).const_add x)
    have hb : HasDerivAt (fun z => x+z/3) (1/3) u :=
      ((hasDerivAt_id' u).div_const 3).const_add x
    have h₁ := (derivative_mode (mRow_diff t (L := L) (H := H)) i (x+(-2*u/3))).scomp u ha
    have h₂ := (derivative_mode (mRow_diff t (L := L) (H := H)) j (x+u/3)).scomp u hb
    have h₃ := (single (mRow_diff t) k v (x+u/3)).scomp u hb
    have he := h₁.clm_apply (h₂.clm_apply h₃)
    simp only [smul_apply,LinearMap.coe_toContinuousLinearMap',map_add,
      map_smul,← add_assoc] at he
    exact he
  | succ n ih =>
    have he := (((ih (i+1) j k).const_smul (-2/3:ℂ)).add
      ((ih i (j+1) k).const_smul (1/3:ℂ))).add ((ih i j (k+1)).const_smul (1/3:ℂ))
    simpa only [relJet] using! he

theorem relativeThree_iter (x u : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => relativeThree t v z x) u = relJet t v x u n 0 0 1 := by
  induction n generalizing u with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    exact (relJet_diff t v x u n 0 0 1).deriv

theorem relJet_absent (x : ℂ) (n : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = 3) :
    relJet t v x 0 n 0 0 1 = 0 := by
  have ha : Anti (mModes L H t x) := anti _ _
  have hs := square ha
  have hd (i j : ℕ) : mModes L H t x i (mModes L H t x j (mModes L H t x i v)) = 0 := by
    rw [ha i j,hs,map_zero,neg_zero]
  rcases hn with rfl|rfl|rfl <;>
    norm_num only [relJet,mul_zero,zero_div,add_zero,Nat.reduceAdd,hs,hd,map_zero,
      smul_zero,zero_add]
  simp only [ha 3 0,ha 3 1,ha 1 0,map_neg]
  module

theorem fThree_absent (n : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = 3) :
    iteratedDeriv n (fThree t v) 0 = 0 := by
  let F := fun u => viewed 3 (relativeThree t v u) 0
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℂ × ℂ => viewed 3 (relativeThree t v p.1) 0 p.2)
    simp only [viewed_origin,relativeThree]
    exact ((Complex.continuous_ofReal.comp (env_cont.comp continuous_snd)).pow 3).smul
      (dyn_cont t 0 (by fun_prop) ((bx_diff t v).continuous.comp (by fun_prop)))
  have hd (x : ℂ) : Differentiable ℂ (fun u => relativeThree t v u x) :=
    fun u => (relJet_diff t v x u 0 0 0 1).differentiableAt
  have hg (x : ℂ) : Differentiable ℂ (fun u => F u x) := by
    simp only [F,viewed_origin]
    exact (hd x).const_smul ((envelopeAt x:ℂ)^3)
  have he : (fun x => iteratedDeriv n (fun u => F u x) 0) = fun _ => 0 := by
    funext x
    simp only [F,viewed_origin]
    rw [iteratedDeriv_fun_const_smul (hd x).contDiff.contDiffAt,
      relativeThree_iter,relJet_absent t v x n hn,smul_zero]
  change iteratedDeriv n (fun u => pack L H (F u)) 0 = 0
  rw [pack_iter L H hc hg n 0 (by rw [he]; exact continuous_const),he,pack,dite_eq_left continuous_const]
  exact map_zero (ContinuousMap.toLp 2 (onPatch L H) ℂ)

theorem threeMass_absent (n : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = 3) : threeMass t v n = 0 := by
  simp [threeMass,mass,tay,fThree_absent t v n hn]

end FCI.Box
