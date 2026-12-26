module

public import FCI.Bose.Loss.Shift

/-!
# Charge of a weighted shift without assuming absence of wrapping
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

def Grade (d : ℤ) (l : Digit K) (f : Digit K → ℂ) :=
  ∀ n, f n ≠ 0 → (((n+l).val:ℤ)) = n.val+d

theorem Grade.flip {l : Digit K} {f : Digit K → ℂ} (h : Grade d l f) :
    Grade (-d) (-l) (flipWeight l f) := by
  intro n hn
  have he := h (n-l) (fun hh => by simp [flipWeight,hh] at hn)
  rw [sub_add_cancel] at he
  rw [← sub_eq_add_neg]
  omega

omit [Fintype ι] in
theorem step_eq (s : Config ι K) (i : ι) (l : Digit K) : (s+stepAt i l) i = s i + l := by
  simp [stepAt]

omit [Fintype ι] in
theorem step_ne (s : Config ι K) (l : Digit K) (h : j ≠ i) :
    (s+stepAt i l) j = s j := by simp [stepAt,h]

theorem count_shift (s : Config ι K) (i : ι) (l : Digit K) :
    count (s+stepAt i l) + (s i).val = count s + ((s i+l).val) := by
  rw [Canonical.count,Canonical.count,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => (s j).val) (mem_univ i),step_eq]
  have he : (∑ j ∈ univ.erase i, ((s+stepAt i l) j).val) =
      ∑ j ∈ univ.erase i, (s j).val :=
    sum_congr rfl fun j hj => by rw [step_ne s l (mem_erase.mp hj).1]
  rw [he,add_right_comm]

theorem Grade.charge {l : Digit K} {f : Digit K → ℂ} (h : Grade d l f)
    (s : Config ι K) (i : ι) (he : f (s i) ≠ 0) :
    (count (s+stepAt i l):ℤ) = (count s:ℤ)+d := by
  have := h (s i) he
  have := count_shift s i l
  omega

theorem Grade.particles {l : Digit K} {f : Digit K → ℂ} (h : Grade d l f)
    (i : ι) (v : Ket ι K) :
    shift i l f (Canonical.particles ι K v) =
      Canonical.particles ι K (shift i l f v) + (d:ℂ) • shift i l f v := by
  apply PiLp.ext
  intro s
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,shift_at,particles_at]
  by_cases he : f (s i) = 0
  · simp [he]
  have hc : (count (s+stepAt i l):ℂ) = (count s:ℂ)+(d:ℂ) := by
    exact_mod_cast h.charge s i he
  rw [hc]
  ring

end FCI.Bose.Loss
