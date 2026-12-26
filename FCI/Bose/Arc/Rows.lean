module

public import FCI.Bose.Arc.Budget

/-!
# Derivative contraction and the signed three-body rows on two layers
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)

def jetEntry (t : Panel L H) (x : ℂ) (j : ℕ) (k : SiteId L H) :=
  (j.factorial:ℂ)⁻¹ * basisJet t x j k

def physEntry (t : Panel L H) (x : ℂ) (j : ℕ) (k : SiteId L H) :=
  (j.factorial:ℂ)⁻¹ * physicalJet t x j k

theorem uJet_mode (x : ℂ) (j : ℕ) :
    uJet L H K t x j = mode K (physEntry t x j) := by
  rw [uJet,dressed,← mode_scale]
  rfl

theorem entry_sum (x : ℂ) (j : ℕ) (k : SiteId L H) :
    physEntry t x j k = ∑ i, (t.r i:ℂ) * jetEntry t x j i * t.U i k := by
  have he (z : ℂ) : slide x (physical t k) z =
      ∑ i, ((t.r i:ℂ) * t.U i k) • slide x (basisRow t i) z := by
    simp only [slide,physical,row_decomp,basisRow,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  change tay (slide x (physical t k)) j = _
  rw [funext he,tay_sum_fin (f := fun i z => ((t.r i:ℂ) * t.U i k) •
    slide x (basisRow t i) z) (fun i _ => (slide_diff (basis_diff t i) x).const_smul ((t.r i:ℂ) * t.U i k))]
  refine sum_congr rfl fun i _ => ?_
  rw [tay_const (slide_diff (basis_diff t i) x),tay,smul_eq_mul,smul_eq_mul,jetEntry,basisJet]
  ring

theorem jetEntry_inner (x : ℂ) (i j : ℕ) :
    ∑ k : SiteId L H, jetEntry t x i k * conj (jetEntry t x j k) =
      ((i.factorial:ℂ)*(j.factorial:ℂ))⁻¹ * overlapJet L H t x x i j := by
  simp only [jetEntry,map_mul,map_inv₀,map_natCast,overlapJet,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_inv_rev]; ring

theorem jetEntry_error [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (i j : ℕ) :
    ‖(∑ k : SiteId L H, jetEntry t x i k * conj (jetEntry t x j k)) - approxJet i j‖ ≤
      windingError (m/2) i j := by
  have h := overlap_error hl hh t x x i j
  simp only [carrier_self,sub_self,JetSeries.coeff_zero,one_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,exp_zero,mul_one] at h
  push_cast at h
  rw [jetEntry_inner,scale_diag,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h
  rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))

theorem uJet_gram {ι : Type*} [Fintype ι] [NeZero L] [NeZero H]
    (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack (m/2) ε) (x : ℂ)
    (n : ι → ℕ) (hn : Function.Injective n) (hb : ∀ i, n i ≤ 9)
    (hc : Fintype.card ι ≤ 10) (w : ι → Full L H K) :
    gramCost (fun i => physEntry (L := L) (H := H) t x (n i)) w ≤
      ∑ i, (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2 := by
  have heq : gramCost (fun i => physEntry (L := L) (H := H) t x (n i)) w =
      gramCost (fun i (k : SiteId L H) => (t.r k:ℂ)*jetEntry t x (n i) k) w := by
    simp only [gramCost,entry_sum,ortho_split]
  rw [heq]
  refine (gramCost_le (fun i (k : SiteId L H) => jetEntry t x (n i) k)
    (t.r) (fun i => (t.bound i).2) w).trans (small_gram _ n hn w he hc ?_)
  exact fun i j => (jetEntry_error t hl hh x _ _).trans (hm _ (hb i) _ (hb j))
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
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
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def quadKet (t : Panel L H) (v : Full L H K) (s : ℕ) (b d : Block) (x : ℂ) :=
  uJet L H K t x d.i (blockKet t v s b x)

theorem quadKet_cont (v : Full L H K) (s : ℕ) (b d : Block) :
    Continuous (quadKet t v s b d) :=
  uJet_cont t d.i (blockKet_cont t v s b)

theorem row_point [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack (m/2) ε) (v : Full L H K) (hv : Below n v) (hn : n < K) {r : Row} (hr : Good r) (x : ℂ) :
    -acc r.blocks (fun b => acc r.blocks (fun d =>
      ip (quadKet t v r.t b d x) (quadKet t v r.t d b x))) ≤
    (r.ell:ℝ)^2 * ‖vJet t v r.t x‖^2 + acc r.blocks (fun b =>
      2*r.ell*ip (blockKet t v r.t b x) (triJet t v r.t b.i x) +
        ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockKet t v r.t b x‖^2) := by
  have hc : Fintype.card (Fin r.blocks.length) ≤ 10 := by simpa using hr.len
  exact crossed_bound t hl hh he hm x (fun i => (r.blocks.get i).i) hr.injective
    (fun i => hr.sizes _ (r.blocks.get_mem i)) hc
    (fun i => blockKet t v r.t (r.blocks.get i) x)
    (fun _ => (block_below t v hv x _ _).free hn) (vJet t v r.t x) r.ell
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open Cert (acc_cont)
variable (ε : ℝ)

def quadCloud (s : ℕ) (b d : Block) := pack L H (quadKet t v s b d)

def crossed (s : ℕ) (b d : Block) :=
  weight * ip (quadCloud t v s b d) (quadCloud t v s d b)

def rowCross (r : Row) := acc r.blocks fun b => acc r.blocks (crossed t v r.t b)

def rowDiag (r : Row) (b : Block) (x : ℂ) :=
  2*r.ell*ip (blockKet t v r.t b x) (triJet t v r.t b.i x) +
    ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockKet t v r.t b x‖^2

def crossTest (s : ℕ) (b d : Block) (x : ℂ) :=
  ip (quadKet t v s b d x) (quadKet t v s d b x)

theorem rowDiag_cont (r : Row) (b : Block) : Continuous (rowDiag t v ε r b) :=
  (continuous_const.mul (ip_cont (blockKet_cont t v r.t b) (triJet_cont t v r.t b.i))).add
    (continuous_const.mul ((blockKet_cont t v r.t b).norm.pow 2))

theorem crossTest_cont (s : ℕ) (b d : Block) : Continuous (crossTest t v s b d) :=
  ip_cont (quadKet_cont t v s b d) (quadKet_cont t v s d b)

theorem rowDiag_int (r : Row) (b : Block) :
    weight * (∫ x, rowDiag t v ε r b x ∂area L H) = blockSpend t v ε r b := by
  have h := blockKet_cont t v r.t b
  have g := triJet_cont t v r.t b.i
  unfold rowDiag blockSpend
  rw [integral_add ((patch_int L H (ip_cont h g)).const_mul _)
    ((patch_int L H (f := fun x => ‖blockKet t v r.t b x‖^2) (h.norm.pow 2)).const_mul _),integral_const_mul,integral_const_mul,
    pack_ip L H h g,blockCloud,patch_norm L H h,threeColumn,Nat.add_sub_cancel_left]

theorem rowCross_int (r : Row) :
    weight * (∫ x, acc r.blocks (fun b => acc r.blocks
      (fun d => crossTest t v r.t b d x)) ∂area L H) = rowCross t v r := by
  rw [patch_acc L H r.blocks (f := fun b x => acc r.blocks (fun d => crossTest t v r.t b d x))
    (fun b => acc_cont (f := crossTest t v r.t b) fun d _ => crossTest_cont t v _ b d),
    acc_left,rowCross]
  refine acc_congr fun b _ => ?_
  rw [patch_acc L H _ (crossTest_cont t v r.t b),acc_left]
  refine acc_congr fun d _ => ?_
  unfold crossed crossTest
  rw [pack_ip L H (quadKet_cont t v r.t b d) (quadKet_cont t v r.t d b)]
  rfl

theorem row_integral [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H)
    (he : 0 ≤ ε) (hm : JetSlack (m/2) ε) (hv : Below n v) (hn : n < K) {r : Row} (hr : Good r) :
    unitScale r.t * (-rowCross t v r) ≤ Cert.ellPrice r * contact t v +
      unitScale r.t * acc r.blocks (blockSpend t v ε r) := by
  let f := fun x => acc r.blocks (fun b => acc r.blocks (fun d => crossTest t v r.t b d x))
  let g := fun x => acc r.blocks (fun b => rowDiag t v ε r b x)
  have hf : Continuous f := acc_cont (f := fun b x => acc r.blocks
    (fun d => crossTest t v r.t b d x)) fun b _ =>
      acc_cont (f := crossTest t v r.t b) fun d _ => crossTest_cont t v _ b d
  have hg : Continuous g := acc_cont (f := rowDiag t v ε r) fun b _ => rowDiag_cont t v ε r b
  have hi := ((patch_int L H (f := fun x => ‖vJet t v r.t x‖^2) ((vJet_cont t v r.t).norm.pow 2)).const_mul ((r.ell:ℝ)^2))
  have hj := patch_int L H hg
  have hm' := integral_mono (patch_int L H hf).neg (hi.add hj) (row_point t hl hh he hm v hv hn hr)
  rw [Pi.neg_def,integral_neg,Pi.add_def,integral_add hi hj,integral_const_mul] at hm'
  have hc : 0 < weight := by unfold weight; positivity
  have ht := mul_le_mul_of_nonneg_left hm' hc.le
  unfold f g at ht
  rw [mul_neg,rowCross_int,mul_add,mul_left_comm weight,patch_norm L H (vJet_cont t v r.t),
    vJet_mass,patch_acc L H _ (rowDiag_cont t v ε r),acc_left] at ht
  simp only [rowDiag_int] at ht
  refine (mul_le_mul_of_nonneg_left ht (Cert.unitScale_pos _).le).trans_eq ?_
  rw [mul_add]
  congr 1
  rw [unitScale,Cert.ellPrice]
  have h : (r.t.factorial:ℝ) ≠ 0 := by positivity
  field_simp
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open EvenCert (triples rotation vector scaledTerm scaledC rows triples_mem)
open Cert (K₄ mix fourScale)

theorem quadCloud_eq {r : Row} (hr : Good r) {b : Block} (hb : b ∈ r.blocks)
    (c : Block) {T : ℕ} (hT : T = r.t+b.i+c.i) :
    quadCloud t v r.t b c = mix b (fun p => fourColumn t v T ⟨p,r.t+b.i-p⟩) := by
  have h (x : ℂ) : quadKet t v r.t b c x = mix b (fun p => fourJet t v p (r.t+b.i-p) c.i x) :=
    Cert.mix_map b (fun p => triJet t v p (r.t+b.i-p) x) (uJet L H K t x c.i)
  rw [quadCloud,funext h,pack_mix L H b (f := fun p => fourJet t v p (r.t+b.i-p) c.i)
    (fun p => fourJet_cont t v _ _ _)]
  unfold mix
  refine Cert.acc_congr fun a ha => ?_
  have hp := hr.entries _ hb _ ha
  simp only [fourColumn,show T-a.1-(r.t+b.i-a.1) = c.i by omega]

theorem crossed_eq [NeZero L] [NeZero H] {r : Row} (hr : Good r) {b c : Block}
    (hb : b ∈ r.blocks) (hc : c ∈ r.blocks) {T : ℕ} (hT : T = r.t+b.i+c.i) :
    crossed t v r.t b c =
      ∑ l ∈ triples T, (vector l.1 T l.2.1 r.t b:ℝ) * vector l.1 T l.2.2 r.t c *
        (Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) := by
  rw [crossed,quadCloud_eq t v hr hb c hT,quadCloud_eq t v hr hc b (show T = _ by omega)]
  refine Cert.mix_pair (s := triples T) (fun l p => K₄ l.1 T (2*l.2.1) p (r.t+b.i-p))
    (fun l p => K₄ l.1 T (2*l.2.2) p (r.t+c.i-p))
    (fun l => Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) weight ?_
  intro a ha d hd
  have hp := hr.entries _ hb _ ha
  have hq := hr.entries _ hc _ hd
  have ht : T ≤ 26 := by have := hr.bound; have := hr.sizes _ hb; have := hr.sizes _ hc; omega
  have hi : a.1+(r.t+b.i-a.1) ≤ T := by omega
  have hj : d.1+(r.t+c.i-d.1) ≤ T := by omega
  refine (fourGram t v (i := ⟨a.1,r.t+b.i-a.1⟩) (j := ⟨d.1,r.t+c.i-d.1⟩)
    (Cert.orders_mem.mpr hi) (Cert.orders_mem.mpr hj)).trans ?_
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hd,hh,hg⟩ := EvenCert.triples_mem.mp hl
  simp only [EvenCert.rotation,Cert.rot_eq hh hd ht hi,Cert.rot_eq hg hd ht hj]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open EvenCert (triples rotation vector scaledTerm scaledC rows triples_mem)
open Cert (K₄ mix fourScale)

def crossCost := acc rows fun r => unitScale r.t * rowCross t v r

variable [NeZero L] [NeZero H]

theorem block_matrix {r : Row} (hr' : r ∈ rows) {b c : Block}
    (hb : b ∈ r.blocks) (hc : c ∈ r.blocks) :
    unitScale r.t * crossed t v r.t b c =
      ∑ l ∈ triples 17, fourScale l.1 * (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ) *
        relGram t v l.1 l.2.1 l.2.2 := by
  let T := r.t+b.i+c.i
  have hr := EvenCert.good hr'
  have ht : T ≤ 17 := by
    unfold T
    have := (EvenCert.bounds hr').1
    have := ((EvenCert.bounds hr').2.2 b hb).1
    have := ((EvenCert.bounds hr').2.2 c hc).1
    omega
  have hi : triples T ⊆ triples 17 := by
    intro l hl
    rw [triples_mem] at hl ⊢
    exact ⟨hl.1.trans ht,hl.2⟩
  rw [crossed_eq t v hr hb hc (T := T) rfl,mul_sum,← sum_subset hi]
  · refine sum_congr rfl fun l hl => ?_
    rw [EvenCert.scaledTerm_eq (show T ≤ 26 by omega) (triples_mem.mp hl).1 _ _ _ _ _ rfl]
    ring
  · intro l hl hn
    have he : ¬l.1 ≤ T := fun h => hn (triples_mem.mpr ⟨h,(triples_mem.mp hl).2⟩)
    unfold T at he
    simp only [scaledTerm,ite_eq_right he,Int.cast_zero,mul_zero,zero_mul]

theorem row_matrix {r : Row} (hr' : r ∈ rows) :
    unitScale r.t * rowCross t v r =
      ∑ l ∈ triples 17, fourScale l.1 * acc r.blocks (fun b => acc r.blocks fun c =>
          (scaledTerm l.1 l.2.1 l.2.2 r.t b c:ℝ)) *
        relGram t v l.1 l.2.1 l.2.2 := by
  rw [rowCross,acc_left]
  simp only [acc,mul_sum,sum_mul]
  rw [sum_comm (s := triples 17)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := triples 17)]
  exact sum_congr rfl fun j _ => block_matrix t v hr' (r.blocks.get_mem i) (r.blocks.get_mem j)

theorem crossCost_eq :
    crossCost t v = ∑ d ∈ range 18, matrixCost t v d := by
  trans ∑ l ∈ triples 17, fourScale l.1 * (scaledC rows l.1 l.2.1 l.2.2:ℝ) *
      relGram t v l.1 l.2.1 l.2.2
  · simp only [EvenCert.scaledC_acc,crossCost,acc,mul_sum,sum_mul]
    rw [sum_comm (s := triples 17)]
    refine sum_congr rfl fun i _ => ?_
    simpa only [acc,mul_sum,sum_mul] using row_matrix t v (rows.get_mem i)
  rw [EvenCert.triples_sum]
  rfl
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open EvenCert (triples rotation vector scaledTerm scaledC rows triples_mem)
open Cert (K₄ mix fourScale)

theorem rows_combined [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) (hm : JetSlack (m/2) ε) (hv : Below n v) (hn : n < K) :
    -crossCost t v ≤ acc rows Cert.ellPrice * contact t v + threeSpend t v ε := by
  have h := Cert.acc_le (l := rows) fun r hr =>
    row_integral t v ε hl hh he hm hv hn (EvenCert.good hr)
  rw [Cert.acc_add,← acc_right] at h
  simpa only [crossCost,threeSpend,acc,mul_neg,sum_neg_distrib] using h

theorem transfer :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n < K → ∀ t : Panel L H, ∀ v : Full L H K, Below n v →
        0 ≤ acc rows Cert.ellPrice * contact t v + singleCost t v +
          EvenCert.tripleCost * third t v + EvenCert.quadCost * fourth t v + 9/10 * near t v := by
  obtain ⟨ε,he,hf⟩ := EvenCert.slack
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp (jet_slack he)
  refine ⟨2*m₀,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have h := rows_combined t v hl hh he.le (h₀ _ (by omega)) hv hn
  rw [crossCost_eq] at h
  linarith only [h,threeSpend_bound t v ε hf,budget t v]

theorem square_reserve :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Panel L H, ∀ v : Full L H K, Below n v →
        1/25 * contact t v + twiceHit t v - 3/4 * near t v ≤ ‖fullOp t v‖^2 := by
  obtain ⟨m₁,h₁⟩ := transfer
  obtain ⟨m₂,h₂⟩ := pairCost_lower
  obtain ⟨m₃,h₃⟩ := short_sample
  refine ⟨m₁+m₂+m₃,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hs : Sampled L H t := h₃ L H (by omega) (by omega) t
  have hn' : n < K := by omega
  exact (EvenCert.reserve (contact_nn ..) (near_nn ..) (h₂ L H (by omega) (by omega) K t v)
    (third_upper hs hn' hv) (fourth_upper hs hn' hv)
    (h₁ L H (by omega) (by omega) K n hn' t v hv)).trans (damped_square t hv hn)
end

end FCI.Bose.Canonical.Arc
