module

public import FCI.LogMass
public import FCI.Fourier
public import FCI.Wronskian

/-!
# A sharp upper bound on the total number of zeros per physical period

The scalar amplitude need only have the indicated growth and the indicated
minimum order at the translates. It need not be periodic. Constants in the
growth estimate are allowed to depend on the box, the twist and the vector.
-/

@[expose] public section
noncomputable section
open Finset Real Metric MeromorphicOn
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ}

def point (x : Cell L H) (j : Site) := Z (loc x) + Z (turn L H j)

theorem point_unique {x y : Cell L H} {i j : Site} (h : point x i = point y j) :
    x = y := by
  rw [point, point, ← Z_add, ← Z_add] at h
  have eq (N : ℕ) (p q : Fin N) (u v : ℤ)
      (hx : (p.val:ℤ)+N*u = q.val+N*v) : p = q := by
    have hd : (N:ℤ) ∣ ((p.val:ℤ)-q.val) := ⟨v-u, by linarith⟩
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp; omega)
    exact Fin.ext (by omega)
  have he := Z_injective h
  exact Prod.ext (eq _ _ _ i.1 j.1 (congrArg Prod.fst he))
    (eq _ _ _ i.2 j.2 (congrArg Prod.snd he))


/-- The translated copies of distinct marked points must be disjoint. -/
def Distinct {α : Type} (L H : ℕ) (t : α → ℂ) : Prop :=
  ∀ ⦃x y : α⦄ ⦃i j : Site⦄, t x + Z (turn L H i) = t y + Z (turn L H j) → x = y

theorem cells_distinct :
    Distinct L H (fun x : Cell L H => Z (loc x)) :=
  fun _ _ _ _ h => point_unique h

theorem finite_orbit (L H : ℕ) (c : ℂ) (R : ℝ) (t : ℂ) :
    {z | (∃ j, t + Z (turn L H j) = z) ∧ dist c z ≤ R}.Finite := by
  apply ((finite_disk (c-t) R).image (t + ·)).subset
  rintro z ⟨⟨j,rfl⟩,hj⟩
  refine ⟨Z (turn L H j), ⟨⟨_,rfl⟩,?_⟩,rfl⟩
  rwa [dist_eq_norm, sub_sub, ← dist_eq_norm]

def orbit (L H : ℕ) (c : ℂ) (R : ℝ) (t : ℂ) :=
  (finite_orbit L H c R t).toFinset

theorem mem_orbit {c z t : ℂ} {R : ℝ} :
    z ∈ orbit L H c R t ↔ (∃ j, t + Z (turn L H j) = z) ∧ dist c z ≤ R :=
  Set.Finite.mem_toFinset _

theorem orbits_disjoint {α : Type} [Fintype α] {t : α → ℂ} (heq : Distinct L H t)
    (c : ℂ) (R : ℝ) :
    Set.PairwiseDisjoint (↑(univ : Finset α) : Set α) (fun i => orbit L H c R (t i)) := by
  intro x _ y _ h
  apply disjoint_left.mpr
  intro z hx hy
  obtain ⟨⟨i,rfl⟩,_⟩ := mem_orbit.mp hx
  obtain ⟨⟨j,hj⟩,_⟩ := mem_orbit.mp hy
  exact h (heq hj.symm)

variable [NeZero L] [NeZero H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def AtMarks {α : Type} (L H : ℕ) (t : α → ℂ) (f : ℂ → E)
    (l : E →L[ℂ] ℂ) (b : α → ℕ) : Prop :=
  ∀ x j n, n < b x → l (iteratedDeriv n f (t x + Z (turn L H j))) = 0

def Zeros (f : ℂ → E) (l : E →L[ℂ] ℂ) (b : Cell L H → ℕ) : Prop :=
  ∀ x j n, n < b x → l (iteratedDeriv n f (point x j)) = 0

theorem mass_marks {α : Type} [Fintype α] {t : α → ℂ} (heq : Distinct L H t) {f : ℂ → E} {l : E →L[ℂ] ℂ} {b : α → ℕ} {c : ℂ}
    (hf : Differentiable ℂ f) (hc : l (f c) = 1)
    (hp : ∀ x, 0 < b x) (hz : AtMarks L H t f l b) {N : ℕ} (hn : 0 < N)
    {B : ℝ} (henv : ∀ z ∈ sphere c |span L H*N|, log ‖l (f z)‖ ≤ B) :
    (∑ x, (b x:ℝ)) * (((N:ℝ)^2-7*N)/2 * span L H^2) ≤ B*((L:ℝ)*H) := by
  classical
  let R := span L H * N
  let S := univ.biUnion (fun i => orbit L H c R (t i))
  have hR : 0 < R := mul_pos (span_pos L H) (by exact_mod_cast hn)
  have hS (z : ℂ) (h : z ∈ S) : z ∈ closedBall c |R| := by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    rw [mem_closedBall, dist_comm, abs_of_pos hR]
    exact (mem_orbit.mp hx).2
  have hc' : l (f c) ≠ 0 := by simp [hc]
  have ha : AnalyticOnNhd ℂ (fun z => l (f z)) (closedBall c |R|) :=
    fun z _ => (l.differentiable.comp hf).analyticAt z
  let d := fun z => (divisor (fun w => l (f w)) (closedBall c |R|) z : ℝ)
  have hu : ∑ z ∈ S, d z * FCI.logWeight c R z ≤ B :=
    (FCI.count_samples hR hS ha hc (m := d) (fun _ _ => le_rfl)).trans
      (circleAverage_mono_on_of_le_circle
        ((ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) henv)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
  unfold S
  rw [sum_mul, sum_biUnion (orbits_disjoint heq c R), sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hmem (z : ℂ) (hz' : z ∈ orbit L H c R (t x)) := hS z (mem_biUnion.mpr ⟨x,mem_univ _,hz'⟩)
  have hl := log_mass (L := L) (H := H) (c := c) (t := t x) (N := N)
    (S := orbit L H c R (t x)) (fun j hj => mem_orbit.mpr ⟨⟨j,rfl⟩,hj⟩) (by
      intro z h
      obtain ⟨⟨j,rfl⟩,hj⟩ := mem_orbit.mp h
      refine ⟨?_,hj⟩
      intro he
      apply hc'
      rw [he]
      simpa using hz x j 0 (hp x))
  apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun z hz' => ?_
  apply mul_le_mul_of_nonneg_right _ (FCI.logWeight_nonneg hR.le (hmem z hz'))
  obtain ⟨⟨j,rfl⟩,_⟩ := mem_orbit.mp hz'
  exact Jets.observation_order hf l (hmem _ hz') hc' (hz x j)

end FCI.Box
