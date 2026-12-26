module

public import FCI.GramBound

/-!
# Positivity of a physical row and crossed four-body labels
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol
open Cert (Row Block Good acc)

variable {ι : Type*} [Fintype ι] {L H m : ℕ} [NeZero L] [NeZero H] (t : Deformation)

theorem line_adj_pair (a b : Index L H → ℂ) (v w : Space L H) :
    ip (LinearMap.adjoint (line t a) v) (LinearMap.adjoint (line t b) w) =
      ip v ((∑ k, a k * conj (b k)) • w) - ip (line t b v) (line t a w) := by
  unfold ip
  rw [LinearMap.adjoint_inner_left,eq_sub_of_add_eq (line_car t a b w),
    inner_sub_right,LinearMap.adjoint_inner_right,Complex.sub_re]

theorem line_sq (a : ι → Index L H → ℂ) (w : ι → Space L H) :
    ‖∑ i, LinearMap.adjoint (line t (a i)) (w i)‖^2 =
      gramCost a w - ∑ i, ∑ j, ip (line t (a j) (w i)) (line t (a i) (w j)) := by
  rw [← ip_self,ip_sum]
  simp only [ip_sum',line_adj_pair,sum_sub_distrib,gramCost]

omit [NeZero L] [NeZero H] in
theorem row_polar (A : ι → Endom L H) (w : ι → Space L H) (v : Space L H) (c : ℝ) :
    0 ≤ c^2 * ‖v‖^2 + ∑ i, 2*c*ip (w i) (A i v) +
      ‖∑ i, LinearMap.adjoint (A i) (w i)‖^2 := by
  let y := ∑ i, LinearMap.adjoint (A i) (w i)
  have he : ‖y + (c:ℂ) • v‖^2 = ‖y‖^2 + 2 * ip y ((c:ℂ) • v) + ‖(c:ℂ) • v‖^2 :=
    norm_add_sq (𝕜 := ℂ) _ _
  rw [ip_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at he
  have hh : ip y v = ∑ i, ip (w i) (A i v) := by
    rw [ip_sum]
    simp only [ip,LinearMap.adjoint_inner_left]
  rw [hh] at he
  rw [← mul_sum]
  change 0 ≤ _ + ‖y‖^2
  linarith only [sq_nonneg ‖y+(c:ℂ) • v‖,he]

theorem crossed_bound (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack m ε) (x : ℂ) (n : ι → ℕ) (hn : Function.Injective n) (hb : ∀ i, n i ≤ 9)
    (hc : Fintype.card ι ≤ 10) (w : ι → Space L H) (v : Space L H) (c : ℝ) :
    (∑ i, ∑ j, ip (uJet L H t x (n j) (w i)) (uJet L H t x (n i) (w j))) ≤
      c^2 * ‖v‖^2 + ∑ i, (2*c*ip (w i) (uJet L H t x (n i) v)
        + (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2) := by
  let a := fun i (k : Index L H) => (atten t k:ℂ) * jetEntry t x (n i) k
  have hp := row_polar (fun i => line t (a i)) w v c
  rw [line_sq t] at hp
  have hg : gramCost a w ≤ _ := uJet_gram t hl hh he hm x n hn hb hc w
  simp only [uJet_line,sum_add_distrib]
  unfold a at hp hg
  linarith only [hp,hg]

def quadKet (t : Deformation) (v : Space L H) (s : ℕ) (b d : Block) (x : ℂ) :=
  uJet L H t x d.i (blockKet t v s b x)

omit [NeZero L] [NeZero H] in
theorem quadKet_cont (v : Space L H) (s : ℕ) (b d : Block) :
    Continuous (quadKet t v s b d) :=
  uJet_cont t d.i (blockKet_cont t v s b)

theorem row_point (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack m ε) (v : Space L H) {r : Row} (hr : Good r) (x : ℂ) :
    acc r.blocks (fun b => acc r.blocks (fun d =>
      ip (quadKet t v r.t b d x) (quadKet t v r.t d b x))) ≤
    (r.ell:ℝ)^2 * ‖vJet t v r.t x‖^2 + acc r.blocks (fun b =>
      2*r.ell*ip (blockKet t v r.t b x) (triJet t v r.t b.i x) +
        ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockKet t v r.t b x‖^2) := by
  have hc : Fintype.card (Fin r.blocks.length) ≤ 10 := by simpa using hr.len
  exact crossed_bound t hl hh he hm x (fun i => (r.blocks.get i).i) hr.injective
    (fun i => hr.sizes _ (r.blocks.get_mem i)) hc
    (fun i => blockKet t v r.t (r.blocks.get i) x) (vJet t v r.t x) r.ell

end FCI.Box
