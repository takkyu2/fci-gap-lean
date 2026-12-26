module

public import FCI.Bose.Canonical.RowIntegral

/-!
# Both orders of spectator removal in a mixed Gram entry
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

end FCI.Bose.Canonical
