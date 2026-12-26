module

public import FCI.Bose.Arc.Plans

/-!
# Cancelling the absolute coordinate in a displaced sample
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}

theorem half_drift {x y : ℂ} (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖Complex.exp x - Complex.exp y‖ ≤ 2*‖x-y‖ := by
  have he {x y : ℂ} (ha : x.re ≤ y.re) (hb : y.re ≤ 0) :
      ‖Complex.exp x - Complex.exp y‖ ≤ 2*‖x-y‖ := by
    rw [show Complex.exp x - Complex.exp y = (Complex.exp (x-y)-1)*Complex.exp y by
      rw [Complex.exp_sub,sub_mul,div_mul_cancel₀ _ (Complex.exp_ne_zero _),one_mul],
      norm_mul,Complex.norm_exp]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr hb)).trans
      (exp_drift (by rw [Complex.sub_re]; exact sub_nonpos.mpr ha))
  rcases le_total x.re y.re with h|h
  · exact he h hy
  rw [norm_sub_rev,norm_sub_rev x y]; exact he h hx

def logRadial (a : Site) (p : Plan L H) (s : ℝ) (i : Index L H) :=
  s * (p.bias i.1 + skew (subsite i.2) (pos a)/2) - ((s:ℂ)*‖pos a‖)^2/4

omit [NeZero L] [NeZero H] in
theorem Safe.radial_re (h : Safe a p B) (s : ℝ) (i : Index L H) :
    (logRadial a p s i).re ≤ 0 := by
  simp only [logRadial,Complex.sub_re,Complex.div_ofNat_re,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.add_re,h.imag,skew_real]
  nlinarith [sq_nonneg (s*‖pos a‖)]

omit [NeZero L] [NeZero H] in
theorem full_entry (a : Site) (p : Plan L H) (hs : 0 ≤ s) (i j : Index L H) :
    p.full a s i j = Complex.exp (logRadial a p s i) * Net.core p.t i j (s * pos a) := by
  rw [Plan.full,phaseMat,diagonal_mul,shift,of_apply,Net.shifted_eq,Plan.light,phaseAt,
    Net.radial,← mul_assoc,← Complex.exp_add,skew_smul,Bose.tile,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hs,Complex.ofReal_mul]
  have he : skew (subsite i.2 + pos (loc i.1)) (pos a) =
      skew (subsite i.2) (pos a) + 2*skew (Z (loc i.1)) (Z a) := by
    rw [← Net.skew_pos]
    simp only [skew,map_add]; ring
  rw [he,logRadial]; congr 2; ring

def overhead (a : Site) := 1+2*‖pos a‖ + ‖pos a‖^2

theorem overhead_one (a : Site) : 1 ≤ overhead a := by
  unfold overhead; nlinarith [norm_nonneg (pos a)]

omit [NeZero L] [NeZero H] in
theorem Safe.radial_lip (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (i : Index L H) :
    ‖logRadial a p s i - logRadial a p d i‖ ≤ overhead a * ((1+B)*|s-d|) := by
  let y := skew (subsite i.2) (pos a)/2
  have hy : ‖y‖ ≤ 2*‖pos a‖ := by
    unfold y
    rw [norm_div,Complex.norm_ofNat]
    linarith only [skew_bound (subsite i.2) (pos a),
      mul_le_mul_of_nonneg_right (Net.subsite_norm i.2) (norm_nonneg (pos a))]
  have ht : ‖((s:ℂ)+d)*((‖pos a‖:ℂ)^2)/4‖ ≤ ‖pos a‖^2 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,norm_norm,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hs.1 hd.1)]
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hs.2 hd.2) (sq_nonneg ‖pos a‖),
      sq_nonneg ‖pos a‖]
  rw [show logRadial a p s i - logRadial a p d i =
      (p.bias i.1 + y - ((s:ℂ)+d)*((‖pos a‖:ℂ)^2)/4) * ((s-d:ℝ):ℂ) by
      unfold logRadial y; rw [Complex.ofReal_sub]; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add (h.bias _) hy)) ht).trans
  rw [mul_add,mul_one]
  have hh := mul_le_mul_of_nonneg_right (overhead_one a) h.nn
  unfold overhead at hh ⊢
  linarith only [hh]

end FCI.Bose.Canonical.Arc
