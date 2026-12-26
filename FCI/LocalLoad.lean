module

public import FCI.TailComm

/-!
# The local supremum at one center for a fixed input vector

Only a finite-volume supremum is taken. The class allows every definite
charge and every root radius. Its elements need to annihilate the specified
space exactly. The local approximants have no such requirement.
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Cooling Fock Screen

variable {L H : ℕ} {V : Submodule ℂ (Space L H)}
    {x : Cell L H} {ν l M : ℝ} {q : ℕ} {A B : EndC L H} {d : ℤ}

def Kills (V : Submodule ℂ (Space L H)) (A : EndC L H) := ∀ w ∈ V, A w = 0

theorem Kills.smul (h : Kills V A) (c : ℂ) : Kills V (c • A) :=
  fun w hw => by rw [smul_apply,h _ hw,smul_zero]

theorem Kills.square (h : Kills V A) : Kills V (star A*A) :=
  fun w hw => by rw [mul_apply_eq_comp,h _ hw,map_zero]

theorem Kills.comm (h : Kills V A) (k : Kills V B) : Kills V (A*B-B*A) :=
  fun w hw => by rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,h _ hw,k _ hw,
    map_zero,map_zero,sub_self]

variable [NeZero L] [NeZero H]

def UnitTest (V : Submodule ℂ (Space L H)) (x : Cell L H) (ν : ℝ) (q : ℕ) (A : EndC L H) :=
  Kills V A ∧ ∃ d l M, SqrtTail x d ν l M A ∧ M*l^q ≤ 1

def loadSet (V : Submodule ℂ (Space L H)) (x : Cell L H) (ν : ℝ) (q : ℕ)
    (v : Space L H) : Set ℝ := {s | ∃ A, UnitTest V x ν q A ∧ ‖A v‖^2 = s}

def loadAt (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) (x : Cell L H) :=
  √(sSup (loadSet V x ν q v))

def loadTotal (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) :=
  √(∑ x, loadAt V ν q v x ^ 2)

theorem UnitTest.zero (V : Submodule ℂ (Space L H)) (x : Cell L H) (hv : 0 < ν) (q : ℕ) :
    UnitTest V x ν q 0 :=
  ⟨fun _ _ => rfl,0,1,0,SqrtTail.of_support hv le_rfl (Supported.zero _ _) (by simp),by simp⟩

theorem UnitTest.contract (h : UnitTest V x ν q A) : ‖A‖ ≤ 1 := by
  obtain ⟨_,d,l,M,ha,hb⟩ := h
  exact ha.norm.trans ((le_mul_of_one_le_right ha.nn (one_le_pow₀ ha.one)).trans hb)

theorem loadSet_bdd (V : Submodule ℂ (Space L H)) (x : Cell L H) (ν : ℝ) (q : ℕ)
    (v : Space L H) : BddAbove (loadSet V x ν q v) := by
  refine ⟨‖v‖^2,?_⟩
  rintro _ ⟨A,ha,rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg v) ha.contract)) _

theorem loadAt_nn (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) (x : Cell L H) :
    0 ≤ loadAt V ν q v x := sqrt_nonneg _

theorem UnitTest.le (h : UnitTest V x ν q A) (v : Space L H) :
    ‖A v‖ ≤ loadAt V ν q v x :=
  (sqrt_sq (norm_nonneg _)).symm.trans_le
    (sqrt_le_sqrt (le_csSup (loadSet_bdd ..) ⟨A,h,rfl⟩))

theorem SqrtTail.load (h : SqrtTail x d ν l M A) (ha : Kills V A) (q : ℕ) (v : Space L H) :
    ‖A v‖ ≤ M*l^q * loadAt V ν q v x := by
  rcases h.nn.eq_or_lt with he|he
  · have hz : A = 0 := norm_eq_zero.mp (le_antisymm (h.norm.trans he.ge) (norm_nonneg _))
    rw [hz,zero_apply,norm_zero,← he,zero_mul,zero_mul]
  have hp := mul_pos he (pow_pos (zero_lt_one.trans_le h.one) q)
  let c := ((M*l^q)⁻¹:ℝ)
  have hc : ‖(c:ℂ)‖ = (M*l^q)⁻¹ := by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  have ht : UnitTest V x ν q ((c:ℂ) • A) := by
    refine ⟨ha.smul _,d,l,_,h.smul _,?_⟩
    rw [hc,mul_assoc,inv_mul_cancel₀ hp.ne']
  have hi := ht.le v
  rwa [smul_apply,norm_smul,hc,inv_mul_le_iff₀ hp] at hi

end FCI.Box
