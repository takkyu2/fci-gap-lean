module

public import FCI.DarkDrift

/-!
# Exponential truncation used only for jumps outside the light cone
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Screen Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H} {d : ℤ}
    {r M W m R ε : ℝ} {A B : EndC L H} {p : Pulse (Space L H)} {v : Space L H}

theorem RadialTerms.truncate (a : RadialTerms y r d M A) (hr : 0 ≤ r) (m : ℝ) :
    ∃ K : EndC L H, Supported (sites (inside y m)) d K ∧ ‖A-K‖ ≤ M*exp (-r*m) := by
  let P := fun i => a.ρ i ≤ m
  refine ⟨∑ i ∈ univ.filter P, a.op i,Supported.sum (fun i hi =>
    (a.supported i).mono (sites_mono (inside_mono (mem_filter.mp hi).2 y))),?_⟩
  have he : A - ∑ i ∈ univ.filter P, a.op i = ∑ i ∈ univ.filter (fun i => ¬P i), a.op i :=
    sub_eq_iff_eq_add'.mpr ((sum_filter_add_sum_filter_not univ P a.op).trans a.total).symm
  rw [he]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖a.op i‖ * exp (r*a.ρ i))
    (subset_univ (univ.filter (fun i => ¬P i))) (fun _ _ _ => by positivity)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.trans a.cost) (exp_pos _).le))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,← exp_add]
  have hi' : m < a.ρ i := not_le.mp (mem_filter.mp hi).2
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hi'.le hr]))

theorem disjoint_inside (h : R+m < sep x y) : Disjoint (inside x R) (inside y m) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  have h1 : sep x z ≤ R := (mem_filter.mp hz).2
  have h2 : sep y z ≤ m := (mem_filter.mp hw).2
  linarith only [sep_tri x z y,sep_symm y z,h,h1,h2]

theorem JumpTerms.probe (b : JumpTerms p r M W) (hh : exp (-r*m) ≤ ε)
    (hn : ∀ i, sep x (b.center i) ≤ R+m → ‖p.op i v‖ ≤ M*ε)
    (hb : Supported (sites (inside x R)) 0 B) : Pulse.Probe p v B M ε := by
  intro i
  by_cases h : sep x (b.center i) ≤ R+m
  · exact Or.inl (hn i h)
  obtain ⟨K,hk,he⟩ := (b.terms i).truncate b.pos.le m
  have hm := (norm_nonneg _).trans ((b.terms i).norm b.pos.le)
  exact Or.inr ⟨K,he.trans (mul_le_mul_of_nonneg_left hh hm),
    hb.commute hk (sites_disjoint (disjoint_inside (not_le.mp h)))⟩

theorem JumpTerms.total (b : JumpTerms p r M W) : (∑ i, p.a i) ≤ L*(H:ℝ)*W := by
  have h := sum_le_sum (s := univ) fun y _ => b.price y
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_mul] at h
  refine le_trans (sum_le_sum fun i _ => ?_) h
  have he := single_le_sum (f := fun y => p.a i * decay (r/4) (b.center i) y)
    (fun y _ => mul_nonneg (p.pos _) (decay_pos ..).le) (mem_univ (b.center i))
  simpa only [decay,sep_self,mul_zero,exp_zero,mul_one] using he

end FCI.Box
