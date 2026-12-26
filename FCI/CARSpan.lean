module

public import FCI.Blind

/-!
# Arbitrary local observables, including sums of different charge grades
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B : BOp ι}
    {d : ℤ} {n : ℕ} {v w : State ι}

/-- The complex span of all local CAR words. -/
def carSpace (S : Finset ι) := Submodule.span ℂ {A : BOp ι | ∃ d, Supported S d A}

theorem Supported.mem (h : Supported S d A) : A ∈ carSpace S :=
  Submodule.subset_span ⟨_,h⟩

theorem Supported.off (h : Supported S d A) (hd : d ≠ 0) (hw : Sector n w) (hv : Sector n v) :
    ⟪w,A v⟫_ℂ = 0 := by
  have hc : ⟪charge ι w,A v⟫_ℂ = ⟪w,charge ι (A v)⟫_ℂ := by
    rw [← inner_conj_symm,charge_inner,charge_inner]
    simp only [map_sum,inner_conj_symm]
  have he := congrArg (inner ℂ w) (Body.charge_rule h v)
  change ⟪w,A (charge ι v)⟫_ℂ = ⟪w,charge ι (A v) + (d:ℂ) • A v⟫_ℂ at he
  rw [inner_add_right,← hc,hw.charge_eq,hv.charge_eq,map_smul,inner_smul_left,
    inner_smul_right,inner_smul_right,map_natCast] at he
  exact (mul_eq_zero.mp (left_eq_add.mp he)).resolve_left (by exact_mod_cast hd)

def SameSectors (A B : BOp ι) :=
  ∀ n, ∀ w v : State ι, Sector n w → Sector n v → ⟪w,A v⟫_ℂ = ⟪w,B v⟫_ℂ

theorem neutral_part (ha : A ∈ carSpace S) :
    ∃ B, Supported S 0 B ∧ SameSectors A B := by
  unfold carSpace at ha
  induction ha using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨d,hd⟩ := hx
    by_cases h : d = 0
    · exact ⟨X,h ▸ hd,fun _ _ _ _ _ => rfl⟩
    exact ⟨0,Supported.zero ..,fun _ _ _ hw hv => by rw [hd.off h hw hv,zero_apply,inner_zero_right]⟩
  | zero => exact ⟨0,Supported.zero ..,fun _ _ _ _ _ => rfl⟩
  | add X Y _ _ ih ik =>
    obtain ⟨B,hb,he⟩ := ih
    obtain ⟨D,hd,hf⟩ := ik
    refine ⟨_,hb.add hd,fun n w v hw hv => ?_⟩
    rw [add_apply,add_apply,inner_add_right,inner_add_right,he n w v hw hv,hf n w v hw hv]
  | smul c X _ ih =>
    obtain ⟨B,hb,he⟩ := ih
    refine ⟨_,hb.smul c,fun n w v hw hv => ?_⟩
    rw [smul_apply,smul_apply,inner_smul_right,inner_smul_right,he n w v hw hv]

end FCI.Fock
