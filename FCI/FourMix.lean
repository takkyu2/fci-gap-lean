module

public import FCI.FourGram

/-!
# The two blocks in a crossed pair of labels have the same total degree
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert
open Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mix_pair {ι : Type*} {u v : Block} {f g : ℕ → E} {s : Finset ι}
    (A B : ι → ℕ → ℤ) (M : ι → ℝ) (c : ℝ)
    (h : ∀ a ∈ u.entries, ∀ b ∈ v.entries,
      c * ip (f a.1) (g b.1) = ∑ i ∈ s, (A i a.1:ℝ) * B i b.1 * M i) :
    c * ip (mix u f) (mix v g) =
      ∑ i ∈ s, (total (fun a : ℕ × ℤ => a.2 * A i a.1) u.entries:ℝ) *
        total (fun a : ℕ × ℤ => a.2 * B i a.1) v.entries * M i := by
  unfold mix acc
  rw [ip_sum,mul_sum]
  simp only [ip_left,ip_sum',ip_right,mul_sum]
  simp only [acc_cast,acc,Int.cast_mul,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm c,mul_left_comm c,h _ (u.entries.get_mem i) _ (v.entries.get_mem j)]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end FCI.Cert

namespace FCI.Box
open Hol
open Cert (orders dim rot Index₂ triples form4 centerMass rotation jointFact u)
open Cert (Row Block Good mix vector K₄)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem quadCloud_eq {r : Row} (hr : Good r) {b : Block} (hb : b ∈ r.blocks)
    (c : Block) {T : ℕ} (hT : T = r.t+b.i+c.i) :
    quadCloud t v r.t b c = mix b (fun p => fourColumn t v T ⟨p,r.t+b.i-p⟩) := by
  have h (x : ℂ) : quadKet t v r.t b c x = mix b (fun p => fourJet t v p (r.t+b.i-p) c.i x) :=
    Cert.mix_map b (fun p => triJet t v p (r.t+b.i-p) x) (uJet L H t x c.i)
  rw [quadCloud,funext h,Cert.pack_mix L H b (f := fun p => fourJet t v p (r.t+b.i-p) c.i)
    (fun p => fourJet_cont t v _ _ _)]
  unfold mix
  refine Cert.acc_congr fun a ha => ?_
  have hp := hr.entries _ hb _ ha
  simp only [fourColumn,show T-a.1-(r.t+b.i-a.1) = c.i by omega]

theorem crossed_eq [NeZero L] [NeZero H] {r : Row} (hr : Good r) {b c : Block}
    (hb : b ∈ r.blocks) (hc : c ∈ r.blocks) {T : ℕ} (hT : T = r.t+b.i+c.i) :
    crossed t v r.t b c =
      ∑ l ∈ triples T, (vector l.1 T l.2.1 r.t b:ℝ) * vector l.1 T l.2.2 r.t c *
        (centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) := by
  rw [crossed,quadCloud_eq t v hr hb c hT,quadCloud_eq t v hr hc b (show T = _ by omega)]
  refine Cert.mix_pair (s := triples T) (fun l p => K₄ l.1 T (2*l.2.1+1) p (r.t+b.i-p))
    (fun l p => K₄ l.1 T (2*l.2.2+1) p (r.t+c.i-p))
    (fun l => centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) pairWeight ?_
  intro a ha d hd
  have hp := hr.entries _ hb _ ha
  have hq := hr.entries _ hc _ hd
  have ht : T ≤ 26 := by have := hr.bound; have := hr.sizes _ hb; have := hr.sizes _ hc; omega
  have hi : a.1+(r.t+b.i-a.1) ≤ T := by omega
  have hj : d.1+(r.t+c.i-d.1) ≤ T := by omega
  refine (fourGram t v (i := ⟨a.1,r.t+b.i-a.1⟩) (j := ⟨d.1,r.t+c.i-d.1⟩)
    (Cert.orders_mem.mpr hi) (Cert.orders_mem.mpr hj)).trans ?_
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hd,hh,hg⟩ := Cert.triples_mem.mp hl
  simp only [Cert.rotation,Cert.rot_eq hh hd ht hi,Cert.rot_eq hg hd ht hj]

end FCI.Box
