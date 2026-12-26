module

public import FCI.Bose.Canonical.Budget

/-!
# Three-mode block expenditure of the symmetric rows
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
open Cert (mix)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem pack_mix (L H : ℕ) (b : Block) {f : ℕ → ℂ → E} (hc : ∀ p, Continuous (f p)) :
    pack L H (fun x => mix b (fun i => f i x)) = mix b (fun i => pack L H (f i)) := by
  let c (i : Fin b.entries.length) : ℂ := (((b.entries.get i).2:ℝ):ℂ)
  unfold mix acc
  rw [pack_fin L H (f := fun i x => c i • f (b.entries.get i).1 x)
    (fun i _ => (hc _).const_smul (c i))]
  exact sum_congr rfl fun i _ => pack_smul L H (hc _) _

def blockKet (s : ℕ) (b : Cert.Block) (x : ℂ) :=
  Cert.mix b fun p => triJet t v p (s+b.i-p) x

def blockCloud (s : ℕ) (b : Cert.Block) := pack L H (blockKet t v s b)

theorem blockKet_cont (s : ℕ) (b : Cert.Block) : Continuous (blockKet t v s b) :=
  Cert.mix_cont (f := fun p => triJet t v p (s+b.i-p)) fun p => triJet_cont t v p (s+b.i-p)

theorem blockCloud_eq (s : ℕ) (b : Cert.Block) :
    blockCloud t v s b = Cert.mix b (threeColumn t v (s+b.i)) :=
  pack_mix L H b (f := fun p => triJet t v p (s+b.i-p)) (fun p => triJet_cont t v p (s+b.i-p))

variable [NeZero L] [NeZero H]

theorem mix_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks)
    {p : ℕ} (hp : p ≤ r.t+b.i) :
    weight * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) p) =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.I₃ z (r.t+b.i) p * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [threeGram t v _ hi hp]
  simp only [mul_assoc]

theorem norm_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks) :
    weight * ‖blockCloud t v r.t b‖^2 =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.threeVec r.t b z * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [← ip_self]
  conv_lhs => rhs; arg 1; rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [ip_swap,mix_three t v hr hb hi]
  exact sum_congr rfl fun z _ => by ring


variable (ε : ℝ)

def blockSpend (r : Row) (b : Block) :=
  weight * (2 * r.ell * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) r.t)
    + ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockCloud t v r.t b‖^2)

def threeSpend := acc EvenCert.rows fun r =>
  unitScale r.t * acc r.blocks (blockSpend t v ε r)

theorem blockSpend_eq {r : Row} (hr' : r ∈ EvenCert.rows) {b : Block} (hb : b ∈ r.blocks) :
    unitScale r.t * blockSpend t v ε r b =
      ∑ z ∈ range 12, Cert.blockPrice r b z ε * threeMass t v z := by
  have hr := EvenCert.good hr'
  have hu : r.t+b.i ≤ 11 := by
    have h₁ := (EvenCert.bounds hr').1
    have h₂ := ((EvenCert.bounds hr').2.2 b hb).1
    omega
  rw [← sum_subset (range_mono (Nat.succ_le_succ hu)) (by
    intro z hz hn
    simp only [mem_range] at hn
    simp only [Cert.blockPrice,ite_eq_right (show ¬ z ≤ r.t+b.i by omega),zero_mul])]
  rw [blockSpend,mul_add weight,mul_left_comm weight,
    mix_three t v hr hb (Nat.le_add_right _ _),mul_left_comm weight,norm_three t v hr hb]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [Cert.blockPrice,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hz))]
  ring

theorem threeSpend_eq :
    threeSpend t v ε = ∑ z ∈ range 12, EvenCert.threePrice z ε * threeMass t v z := by
  unfold threeSpend
  trans acc EvenCert.rows (fun r => acc r.blocks (fun b =>
    ∑ z ∈ range 12, Cert.blockPrice r b z ε * threeMass t v z))
  · refine acc_congr fun r hr => ?_
    rw [acc_left]
    exact acc_congr fun b hb => blockSpend_eq t v ε hr hb
  simp only [acc,sum_comm (s := univ) (t := range 12),EvenCert.threePrice,Cert.rowPrice,sum_mul]

theorem threeSpend_bound (he : EvenCert.Fits ε) :
    threeSpend t v ε ≤ singleCost t v + EvenCert.tripleCost * third t v := by
  rw [threeSpend_eq]
  exact price_bound t v he

end FCI.Bose.Canonical
