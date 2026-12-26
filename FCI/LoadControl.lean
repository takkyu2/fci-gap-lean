module

public import FCI.FormComparison
public import FCI.GroupScale

/-!
# Bounding the local load by quadratic tests

The operator at each center may have its own charge and radius.
The grouped squared observable is neutral and has the same decay rate.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H]

def FormBound (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) (b : ℝ) :=
  ∀ (l M : ℝ) (Y : Cell L H → EndC L H), Tests V ν l M Y →
    |∑ x, Cooling.val (Y x) v| ≤ b * l^(q+8) * M

variable {V : Submodule ℂ (Space L H)} {ν b l M : ℝ} {q : ℕ}
    {v : Space L H} {Y : Cell L H → EndC L H}

theorem FormBound.square (h : FormBound V ν q v b)
    (hv : 0 < ν) (hl : 1 ≤ l) (hm : 0 ≤ M) (hy : ∀ x, Kills V (Y x))
    (s : Finset (Cell L H)) (ha : ∀ x ∈ s, ∃ d, SqrtTail x d ν l M (Y x)) :
    ∑ x ∈ s, ‖Y x v‖^2 ≤ b*l^(q+8)*(3*M*M) := by
  let A (x) := if x ∈ s then star (Y x)*Y x else 0
  have ht : Tests V ν l (3*M*M) A := by
    intro x
    by_cases he : x ∈ s
    · obtain ⟨_,hf⟩ := ha x he
      simp only [A,ite_eq_left he]
      exact ⟨hf.square,(hy x).square,by rw [star_mul,star_star]⟩
    · simp only [A,ite_eq_right he]
      exact ⟨SqrtTail.of_support hv hl (Supported.zero _ _) (by rw [norm_zero]; positivity),
        fun _ _ => rfl,by rw [ContinuousLinearMap.star_eq_adjoint,map_zero]⟩
  have he (x) : Cooling.val (A x) v = if x ∈ s then ‖Y x v‖^2 else 0 := by
    by_cases hk : x ∈ s
    · rw [show A x = _ from ite_eq_left hk,ite_eq_left hk,square_val]
    · simp [A,hk,Cooling.val]
  have hi := (le_abs_self _).trans (h _ _ A ht)
  simpa only [he,← sum_filter,filter_mem_eq_inter,univ_inter] using hi

theorem FormBound.collected (h : FormBound V ν q v b)
    (hv : 0 < ν) (hb : 0 ≤ b) (hq : 10 ≤ q)
    (hy : ∀ x, UnitTest V x ν q (Y x)) :
    (∑ x, ‖Y x v‖^2) ≤ scaleSum q*b := by
  choose n hn ha using fun x => (hy x).group
  let s := univ.image n
  rw [← sum_fiberwise_of_maps_to (t := s) (g := n)
    (fun x _ => mem_image_of_mem n (mem_univ _))]
  refine le_trans ?_ (scale_sum s hb)
  refine sum_le_sum fun k hk => ?_
  obtain ⟨y,_,rfl⟩ := mem_image.mp hk
  have hp := hn y
  have ht : 1 ≤ 2*(n y:ℝ) := by linarith [show 1 ≤ (n y:ℝ) by exact_mod_cast hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scaled_size hq hp) hb)
  rw [← mul_assoc b]
  exact h.square hv ht (by positivity) (fun x => (hy x).1) _ fun x hx => by
    have he := ha x
    rw [(mem_filter.mp hx).2] at he
    exact he

theorem FormBound.load (h : FormBound V ν q v b) (hv : 0 < ν) (hb : 0 ≤ b) (hq : 10 ≤ q) :
    loadTotal V ν q v ^ 2 ≤ scaleSum q*b :=
  loadTotal_bound hv (fun _ => h.collected hv hb hq)

end FCI.Box
