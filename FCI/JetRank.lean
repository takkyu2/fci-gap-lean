module

public import FCI.GenericJets

/-!
# Pinned zero modes and the final three scalar tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Module
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} {θ : Twist} {α : Type} {t : α → ℂ} {b : α → ℕ}

def pinSpace (L H : ℕ) (θ : Twist) (n : ℕ) (t : α → ℂ) (b : α → ℕ) :
    Submodule ℂ (Space L H) where
  carrier := {v | ZeroMode θ n v ∧ Pinned θ t b v}
  zero_mem' := ⟨(ground L H θ n).zero_mem,fun _ _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    refine ⟨(ground L H θ n).add_mem hx hy,fun i k hk => ?_⟩
    rw [map_add,h i k hk,h' i k hk,add_zero]
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    refine ⟨(ground L H θ n).smul_mem a hx,fun i k hk => ?_⟩
    rw [map_smul,h i k hk,smul_zero]

def shiftedMarks (t : α → ℂ) (u : ℂ) := fun i => t i+u

theorem shiftedMarks_extend (t : α → ℂ) (z u : ℂ) :
    shiftedMarks (extend t z) u = extend (shiftedMarks t u) (z+u) := by
  funext i
  cases i <;> rfl

def recordJets (L H : ℕ) (θ : Twist) (t : α → ℂ) (b : α → ℕ) (u : ℂ) :
    ground L H θ 1 →ₗ[ℂ] ((Σ i, Fin (b i)) → ℂ) :=
  LinearMap.pi fun i => ((observe ∅).toLinearMap.comp
    (modes L H θ (t i.1 + u) i.2.val)).domRestrict _

theorem record_iff {u : ℂ} (v : ground L H θ 1) :
    recordJets L H θ t b u v = 0 ↔ Pinned θ (shiftedMarks t u) b v.val := by
  have hv : ZeroMode θ 1 v.val := v.prop
  constructor
  · intro h i k hk
    exact (hv.sector.mode _).vacuum (congrFun h ⟨i,k,hk⟩)
  · intro h
    funext i
    change observe ∅ (modes L H θ (shiftedMarks t u i.1) i.2.val v.val) = 0
    rw [h _ _ i.2.isLt,map_zero]

theorem record_diff [Fintype α] (v : ground L H θ 1) :
    Differentiable ℂ (fun u => recordJets L H θ t b u v) := by
  rw [differentiable_pi]
  intro i
  change Differentiable ℂ (fun u => observe ∅ (modes L H θ (t i.1+u) i.2.val v.val))
  simp only [← read_jet]
  have h := ContDiff.differentiable_iteratedDeriv i.2.val
    ((read_section θ v.val).entire.contDiff (n := ⊤)) (by simp)
  exact h.comp (differentiable_id.const_add (t i.1))

theorem record_injective {u : ℂ} (hb : ∀ x, b x ≤ 3)
    (hd : Determines L H θ (shiftedMarks t u) b) :
    Function.Injective (recordJets L H θ t b u) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv => ?_)
  have h : ZeroMode θ 1 v.val := v.prop
  exact Subtype.ext (read_injective h.low h.sector
    (hd _ (read_section θ v.val) (read_vanishes ((record_iff v).mp hv) hb)))

variable [NeZero L] [NeZero H] [Fintype α]

theorem record_near (θ : Twist) (ht : Distinct L H t)
    (hb : ∀ x, 0 < b x ∧ b x ≤ 3) (hs : ∑ i, b i = L*H) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), Function.Injective (recordJets L H θ t b u) := by
  classical
  apply full_near (fun v => record_diff v) (u := if _h : Determines L H θ t b then 0 else halfStep L H)
  apply record_injective (fun i => (hb i).2)
  split
  next h => simpa only [show shiftedMarks t 0 = t from funext fun _ => add_zero _] using h
  next h => exact (either_determines θ ht (fun i => (hb i).1) hs).resolve_left h

theorem last_rank (θ : Twist) (ht : Distinct L H t)
    (hb : ∀ x, 0 < b x ∧ b x ≤ 3) (hs : 3 + ∑ i, b i = L*H) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), finrank ℂ (pinSpace L H θ 1 (shiftedMarks t u) b) ≤ 3 := by
  obtain ⟨z,hz⟩ := (fresh_dense L H t).nonempty
  have hb' (i) : 0 < extend b 3 i ∧ extend b 3 i ≤ 3 := by
    cases i
    · simp [extend]
    · exact hb _
  have hs' : ∑ i, extend b 3 i = L*H := by simpa [Fintype.sum_option,extend] using hs
  filter_upwards [record_near θ (ht.extend hz) hb' hs'] with u hu
  let W := pinSpace L H θ 1 (shiftedMarks t u) b
  let A : W →ₗ[ℂ] (Fin 3 → ℂ) := LinearMap.pi fun k =>
    ((observe ∅).toLinearMap.comp (modes L H θ (z+u) k.val)).domRestrict W
  have hi : Function.Injective A := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv => ?_)
    have h : ZeroMode θ 1 v.val := v.prop.1
    let w : ground L H θ 1 := ⟨v.val,h⟩
    have he : recordJets L H θ (extend t z) (extend b 3) u w = 0 := by
      rw [record_iff,shiftedMarks_extend]
      rintro (_|i) k hk
      · exact (h.sector.mode _).vacuum (congrFun hv ⟨k,hk⟩)
      · exact v.prop.2 i k hk
    have hw := congrArg Subtype.val (hu (he.trans (map_zero _).symm))
    exact Subtype.ext hw
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end FCI.Box
