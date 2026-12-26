module

public import FCI.Bose.Canonical.Entry

/-!
# The positive bosonic cross term of a certificate row
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)

variable {ι : Type*} [Fintype ι]

theorem line_adj_pair (a b : SiteId L H → ℂ) (v w : Full L H K) (hw : Free w) :
    ip (LinearMap.adjoint (mode K a) v) (LinearMap.adjoint (mode K b) w) =
      ip v ((∑ k, a k * conj (b k)) • w) + ip (mode K b v) (mode K a w) := by
  unfold ip
  rw [LinearMap.adjoint_inner_left,mode_adjoint a b hw,
    inner_add_right,LinearMap.adjoint_inner_right,Complex.add_re,add_comm]

theorem line_sq (a : ι → SiteId L H → ℂ) (w : ι → Full L H K) (hw : ∀ i, Free (w i)) :
    ‖∑ i, LinearMap.adjoint (mode K (a i)) (w i)‖^2 =
      gramCost a w + ∑ i, ∑ j, ip (mode K (a j) (w i)) (mode K (a i) (w j)) := by
  rw [← ip_self,ip_sum]
  simp only [ip_sum',line_adj_pair _ _ _ _ (hw _),sum_add_distrib,gramCost]

theorem row_polar (A : ι → Act (SiteId L H) K) (w : ι → Full L H K) (v : Full L H K) (c : ℝ) :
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

theorem vJet_below (hv : Below n v) (x : ℂ) (p : ℕ) : Below n (vJet t v p x) := by
  rw [vJet,tay,pairField_iter]
  exact (slab ..).smul_mem _ ((slab ..).smul_mem _ ((slab ..).sum_mem fun i _ =>
    (slab ..).smul_mem _ ((slab ..).smul_mem _ ((hv.mode _).mode _))))

theorem block_below (hv : Below n v) (x : ℂ) (s : ℕ) (b : Block) :
    Below n (blockKet t v s b x) := by
  simp only [blockKet,Cert.mix,acc,triJet,uJet_mode]
  exact (slab ..).sum_mem fun _ _ => (slab ..).smul_mem _ ((vJet_below t v hv x _).mode _)

variable [NeZero L] [NeZero H]

theorem crossed_bound (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack (m/2) ε) (x : ℂ) (n : ι → ℕ) (hn : Function.Injective n) (hb : ∀ i, n i ≤ 9)
    (hc : Fintype.card ι ≤ 10) (w : ι → Full L H K) (hw : ∀ i, Free (w i)) (v : Full L H K) (c : ℝ) :
    -(∑ i, ∑ j, ip (uJet L H K t x (n j) (w i)) (uJet L H K t x (n i) (w j))) ≤
      c^2 * ‖v‖^2 + ∑ i, (2*c*ip (w i) (uJet L H K t x (n i) v)
        + (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2) := by
  let a := fun i => physEntry (L:=L) (H:=H) t x (n i)
  have hp := row_polar (fun i => mode K (a i)) w v c
  rw [line_sq _ w hw] at hp
  have hg : gramCost a w ≤ _ := uJet_gram t hl hh he hm x n hn hb hc w
  simp only [uJet_mode,sum_add_distrib]
  unfold a at hp hg
  linarith only [hp,hg]

end FCI.Bose.Canonical
