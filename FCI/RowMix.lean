module

public import FCI.ThreeMargin

/-!
# Applying the certificate blocks in the physical space

The coefficients are the signed integer entries, with no square roots.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert
open Box Hol

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ G]

def mix (b : Block) (f : ℕ → E) : E :=
  acc b.entries (fun a => ((a.2:ℝ):ℂ) • f a.1)

theorem mix_map (b : Block) (f : ℕ → E) (A : E →ₗ[ℂ] G) :
    A (mix b f) = mix b (fun i => A (f i)) := by
  simp only [mix,acc,map_sum,map_smul]

theorem mix_cont {b : Block} {f : ℕ → ℂ → E}
    (hc : ∀ p, Continuous (f p)) : Continuous (fun x => mix b (fun i => f i x)) := by
  unfold mix
  exact acc_cont (f := fun (a : ℕ × ℤ) x => ((a.2:ℝ):ℂ) • f a.1 x) fun a _ =>
    (hc a.1).const_smul ((a.2:ℝ):ℂ)

theorem pack_mix (L H : ℕ) (b : Block) {f : ℕ → ℂ → E} (hc : ∀ p, Continuous (f p)) :
    pack L H (fun x => mix b (fun i => f i x)) = mix b (fun i => pack L H (f i)) := by
  let c (i : Fin b.entries.length) : ℂ := (((b.entries.get i).2:ℝ):ℂ)
  unfold mix acc
  rw [pack_fin L H (f := fun i x => c i • f (b.entries.get i).1 x)
    (fun i _ => (hc _).const_smul (c i))]
  exact sum_congr rfl fun i _ => pack_smul L H (hc _) _

theorem mix_ip (b : Block) {T : ℕ} {f : ℕ → E} {w : E} {g : ℕ → ℕ → ℤ} {h : ℕ → ℝ}
    {s : Finset ℕ} {c : ℝ} (hb : ∀ a ∈ b.entries, a.1 ≤ T)
    (he : ∀ i ≤ T, c * ip (f i) w = ∑ z ∈ s, (g z i:ℝ) * h z) :
    c * ip (mix b f) w =
      ∑ z ∈ s, (total (fun a : ℕ × ℤ => a.2 * g z a.1) b.entries:ℝ) * h z := by
  simp only [mix,acc_cast,acc,ip_sum,ip_left,mul_sum,sum_mul,Int.cast_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,he _ (hb _ (b.entries.get_mem i)),mul_sum]
  simp only [mul_assoc]

end FCI.Cert

namespace FCI.Box
open Hol
variable {L H : ℕ} (t : Deformation) (v : Space L H)

def blockKet (s : ℕ) (b : Cert.Block) (x : ℂ) :=
  Cert.mix b fun p => triJet t v p (s+b.i-p) x

def blockCloud (s : ℕ) (b : Cert.Block) := pack L H (blockKet t v s b)

theorem blockKet_cont (s : ℕ) (b : Cert.Block) : Continuous (blockKet t v s b) :=
  Cert.mix_cont (f := fun p => triJet t v p (s+b.i-p)) fun p => triJet_cont t v p (s+b.i-p)

theorem blockCloud_eq (s : ℕ) (b : Cert.Block) :
    blockCloud t v s b = Cert.mix b (threeColumn t v (s+b.i)) :=
  Cert.pack_mix L H b (f := fun p => triJet t v p (s+b.i-p)) (fun p => triJet_cont t v p (s+b.i-p))

variable [NeZero L] [NeZero H]

theorem mix_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks)
    {p : ℕ} (hp : p ≤ r.t+b.i) :
    pairWeight * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) p) =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.I₃ z (r.t+b.i) p * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [threeGram t v _ hi hp]
  simp only [mul_assoc]

theorem norm_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks) :
    pairWeight * ‖blockCloud t v r.t b‖^2 =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.threeVec r.t b z * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [← ip_self]
  conv_lhs => rhs; arg 1; rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [ip_swap,mix_three t v hr hb hi]
  exact sum_congr rfl fun z _ => by ring

end FCI.Box
