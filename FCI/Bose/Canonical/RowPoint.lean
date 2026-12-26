module

public import FCI.Bose.Canonical.RowSquare

/-!
# Pointwise row inequality and the normalized center measure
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

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def area (L H : ℕ) := (volume.restrict (dom L H)).map small

theorem patch_int (L H : ℕ) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable f (area L H) := by
  rw [area,integrable_map_measure hf.aestronglyMeasurable small_cont.aemeasurable]
  exact (hf.comp small_cont).continuousOn.integrableOn_compact (compact_dom ..)

theorem pack_ip (L H : ℕ) {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, ip (f x) (g x) ∂area L H) = ip (pack L H f) (pack L H g) := by
  rw [area,integral_map small_cont.aemeasurable (ip_cont hf hg).aestronglyMeasurable,
    ip,pack_inner L H hf hg]
  exact integral_re (((hf.inner (𝕜 := ℂ) hg).comp small_cont).continuousOn.integrableOn_compact
    (compact_dom ..))

theorem patch_norm (L H : ℕ) {f : ℂ → E} (hf : Continuous f) :
    (∫ x, ‖f x‖^2 ∂area L H) = ‖pack L H f‖^2 := by
  rw [area,integral_map small_cont.aemeasurable (show Continuous (fun z => ‖f z‖^2) from hf.norm.pow 2).aestronglyMeasurable]
  exact (pack_norm L H hf).symm

theorem patch_acc (L H : ℕ) (l : List α) {f : α → ℂ → ℝ} (hf : ∀ i, Continuous (f i)) :
    (∫ x, acc l (fun i => f i x) ∂area L H) = acc l (fun i => ∫ x, f i x ∂area L H) := by
  unfold acc
  exact integral_finsetSum _ (f := fun i => f (l.get i)) fun i _ => patch_int L H (hf _)

def quadKet (t : Twist) (v : Full L H K) (s : ℕ) (b d : Block) (x : ℂ) :=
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

end FCI.Bose.Canonical
