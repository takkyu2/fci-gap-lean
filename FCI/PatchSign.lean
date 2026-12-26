module

public import FCI.Outcome

/-!
# Splitting a fermionic configuration across an arbitrary patch

The exterior modes are placed before the interior ones. The formula
works for any ordering chosen by the occupation basis.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weave (B s : Finset ι) : ℂ :=
  ∏ j ∈ s \ B, phase j (s ∩ B)

theorem weave_sq (B s : Finset ι) : weave B s * weave B s = 1 := by
  simp [weave,← prod_mul_distrib]

omit [DecidableEq ι] in
theorem phase_norm (i : ι) (s : Finset ι) : ‖phase i s‖ = 1 := by
  simp [phase]

theorem weave_norm (B s : Finset ι) : ‖weave B s‖ = 1 := by
  simp [weave,norm_prod,phase_norm]

theorem phase_partition (i : ι) (s B : Finset ι) :
    phase i s = phase i (s \ B) * phase i (s ∩ B) := by
  have he : s.filter (key · < key i) =
      ((s \ B).filter (key · < key i)) ∪ ((s ∩ B).filter (key · < key i)) := by
    ext j
    simp
    tauto
  rw [phase,phase,phase,he,card_union_of_disjoint,pow_add]
  exact disjoint_left.mpr fun j ha hb => (mem_sdiff.mp (mem_filter.mp ha).1).2
    (mem_inter.mp (mem_filter.mp hb).1).2

theorem weave_out {i : ι} {s B : Finset ι} (hs : i ∉ s) (hi : i ∉ B) :
    phase i s * weave B (insert i s) = phase i (s \ B) * weave B s := by
  have h₁ : insert i s \ B = insert i (s \ B) := by ext; simp; grind
  have h₂ : insert i s ∩ B = s ∩ B := by ext; simp; grind
  rw [phase_partition i s B,weave,h₁,h₂,prod_insert (by simp [hs]),← mul_assoc,mul_assoc (phase i (s \ B)),
    phase_mul,mul_one]
  rfl

theorem weave_in {i : ι} {s B : Finset ι} (hs : i ∉ s) (hi : i ∈ B) :
    phase i s * weave B (insert i s) =
      (-1:ℂ)^(s \ B).card * phase i (s ∩ B) * weave B s := by
  have h₁ : insert i s \ B = s \ B := by ext; simp; grind
  have h₂ : insert i s ∩ B = insert i (s ∩ B) := by ext; simp; grind
  have ha : phase i (s \ B) = ∏ j ∈ s \ B, if key j < key i then (-1:ℂ) else 1 := by
    rw [← prod_filter]
    simp [phase]
  have he : phase i (s \ B) * weave B (insert i s) = (-1:ℂ)^(s \ B).card * weave B s := by
    rw [ha,weave,h₁,h₂,weave,← prod_mul_distrib,
      ← prod_const (s := s \ B) (b := (-1:ℂ)),← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := by rintro rfl; exact hs (mem_sdiff.mp hj).1
    rw [phase_insert (by simp [hs])]
    rcases lt_or_gt_of_ne (key_inj.ne hne) with h|h <;> simp [h,not_lt_of_ge h.le]
  rw [phase_partition i s B]
  linear_combination phase i (s ∩ B) * he

end FCI.Fock
