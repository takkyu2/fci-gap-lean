module

public import FCI.Bose.Bridge.Scalar

/-!
# Extracting a single-site block as an operator on its complement
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}

structure Local (S : Finset ι) (d : ℤ) (A : Op ι) : Prop where
  off : Away S A
  grade : Grade d A

theorem local_of_body (h : Spin.Body S d A) : Local S d A := by
  refine ⟨fun i hi => ?_, h.charge_rule⟩
  have hd : Disjoint ({i} : Finset ι) S := disjoint_singleton_left.mpr hi
  exact ⟨(Spin.Body.lower (mem_singleton_self _)).disjoint h hd,
    (Spin.Body.raise (mem_singleton_self _)).disjoint h hd⟩

theorem Local.mul (h : Local S d A) (k : Local S e B) : Local S (d+e) (A*B) := by
  refine ⟨fun j hj => ?_,fun v => ?_⟩
  · exact ⟨fun v => by rw [mul_apply_eq_comp,(h.off j hj).1,(k.off j hj).1]; rfl,
      fun v => by rw [mul_apply_eq_comp,(h.off j hj).2,(k.off j hj).2]; rfl⟩
  simp only [mul_apply_eq_comp,k.grade _,map_add,map_smul,h.grade _,Int.cast_add,
    add_smul,add_assoc]

theorem Local.add (h : Local S d A) (k : Local S d B) : Local S d (A+B) := by
  refine ⟨fun j hj => ?_,fun v => ?_⟩
  · constructor <;> intro v <;> simp only [LinearMap.add_apply,map_add,
      (h.off j hj).1,(h.off j hj).2,(k.off j hj).1,(k.off j hj).2]
  simp only [LinearMap.add_apply,h.grade _,k.grade _,map_add,smul_add]
  abel

def peel (i : ι) (A : Op ι) : Op ι :=
  occ i*A*occ i + lower i*A*raise i

theorem peel_at (i : ι) (A : Op ι) (v : State ι) (s : Finset ι) :
    peel i A v s = if i ∈ s then A (occ i v) s else A (raise i v) (insert i s) := by
  by_cases hi : i ∈ s <;> simp [peel,occ_at,lower_at,hi]

theorem peel_comm (i : ι) (A : Op ι) :
    (∀ v, lower i (peel i A v) = peel i A (lower i v)) ∧
    (∀ v, raise i (peel i A v) = peel i A (raise i v)) := by
  have hlo (v : State ι) : occ i (lower i v) = 0 := by
    ext s
    by_cases hi : i ∈ s <;> simp [occ_at,lower_at,hi]
  have hhi (v : State ι) : occ i (raise i v) = raise i v := by
    ext s
    by_cases hi : i ∈ s <;> simp [occ_at,raise_at,hi]
  have hs (v : State ι) : raise i (raise i v) = 0 := by ext; simp [raise_at]
  constructor
  · intro v; ext s
    by_cases hi : i ∈ s <;> simp [lower_at,peel_at,hi,hlo,raise_lower]
  intro v; ext s
  by_cases hi : i ∈ s
  · simp [raise_at,peel_at,hi,insert_erase hi,hhi]
  simp [raise_at,peel_at,hi,hs]

theorem Local.peel (h : Local (insert i S) d A) : Local S d (peel i A) := by
  have h₀ := local_of_body (Spin.Body.occupation (mem_insert_self i S))
  have h₁ := local_of_body (Spin.Body.lower (mem_insert_self i S))
  have h₂ := local_of_body (Spin.Body.raise (mem_insert_self i S))
  have hb : Local (insert i S) d (Bridge.peel i A) :=
    (show Local _ d _ by simpa only [zero_add,add_zero] using (h₀.mul h).mul h₀).add
      (by simpa only [show 1+d+-1 = d by omega] using (h₁.mul h).mul h₂)
  refine ⟨fun j hj => ?_,hb.grade⟩
  by_cases he : j = i
  · subst j; exact peel_comm _ _
  exact hb.off _ (by simp [he,hj])

end FCI.Bose.Bridge
