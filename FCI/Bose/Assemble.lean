module

public import FCI.Bose.Upper
public import FCI.Creation

/-!
# Integrating a family of hard-core annihilation data
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {ψ : State ι}
  {F : ι → State ι} {P : Matrix ι ι ℂ}

theorem Low.sub {φ : State ι} (h : Low P ψ) (k : Low P φ) : Low P (ψ-φ) := by
  intro i
  rw [map_sub,h i,k i,sub_zero]

theorem Low.smul (h : Low P ψ) (a : ℂ) : Low P (a • ψ) := by
  intro i
  rw [map_smul,h i,smul_zero]

theorem Low.sum {κ : Type} [Fintype κ] {V : κ → State ι} (h : ∀ i, Low P (V i)) :
    Low P (∑ i, V i) := by
  intro j
  rw [map_sum]
  exact sum_eq_zero fun i _ => h i j

theorem take_none (h : Sector 0 ψ) (i : ι) : lower i ψ = 0 := by
  apply PiLp.ext
  intro s
  rw [lower_at]
  split
  · rfl
  next hi =>
    by_contra h'
    have := h (insert i s) h'
    rw [card_insert_of_notMem hi] at this
    omega

theorem take_site (h : Sector (n+1) ψ) (i : ι) : Sector n (lower i ψ) := by
  apply Box.charge_iff.mp
  have he := lower_charge i ψ
  rw [h.charge_eq,map_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul] at he
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  exact (add_right_cancel he).symm

theorem put_site (h : Sector n ψ) (i : ι) : Sector (n+1) (raise i ψ) := by
  apply Box.charge_iff.mp
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,
    charge_raise,h.charge_eq,map_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

def assemble (n : ℕ) (F : ι → State ι) := ((n:ℂ)+1)⁻¹ • ∑ i, raise i (F i)

theorem assemble_sector (hn : ∀ i, Sector n (F i)) : Sector (n+1) (assemble n F) :=
  (Sector.sum (fun i => put_site (hn i) i)).smul _

theorem assemble_lower (hn : ∀ i, Sector n (F i))
    (h : ∀ i j, lower i (F j) = lower j (F i)) (h0 : ∀ i, lower i (F i) = 0) (i : ι) :
    lower i (assemble n F) = F i := by
  have ht (j : ι) : lower i (raise j (F j)) =
      raise j (lower j (F i)) + if j = i then F i else 0 := by
    by_cases hj : j = i
    · subst j
      rw [lower_raise,← raise_lower,h0,map_zero,sub_zero,ite_eq_left rfl,zero_add]
    rw [lower_raise_ne (Ne.symm hj),h i j,ite_eq_right hj,add_zero]
  have hs : ∑ j, raise j (lower j (F i)) = charge ι (F i) := by
    rw [← one_charge,hop_rows]
    simp [row_apply,Matrix.one_apply,ite_smul]
  have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [assemble,map_smul,map_sum]
  simp only [ht,sum_add_distrib,hs, (hn i).charge_eq,sum_ite_eq',mem_univ,ite_true]
  exact (congrArg (((n:ℂ)+1)⁻¹ • ·)
    (show (n:ℂ) • F i + F i = ((n:ℂ)+1) • F i by rw [add_smul,one_smul])).trans
      (inv_smul_smul₀ hne _)

end FCI.Bose
