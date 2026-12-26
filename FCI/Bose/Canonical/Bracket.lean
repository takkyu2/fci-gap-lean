module

public import FCI.Bose.Canonical.Normal
public import FCI.TileVector
public import FCI.DampedSquare

/-!
# Two copies of the pair measure, in the doubled holomorphic coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open MeasureTheory Hol
variable {S : Set ℂ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def weight : ℝ := 1/π

theorem weight_pos : 0 < weight := by unfold weight; positivity

def mean (S : Set ℂ) (v : ℂ → E) : E := (weight:ℂ) • ∫ x in S, v x

def bracket (S : Set ℂ) (F : ℂ × ℂ → ℂ) :=
  weight^2 * (∫ p in S ×ˢ S, F p ∂(volume.prod volume)).re

theorem inner_avg {v : ℂ → E} (hs : IsCompact S) (hv : Continuous v) (u : E) :
    (∫ x in S, ⟪v x,u⟫_ℂ) = ⟪∫ x in S, v x,u⟫_ℂ := by
  simp_rw [← inner_conj_symm (v _) u]
  rw [integral_conj,integral_inner (hv.continuousOn.integrableOn_compact hs),inner_conj_symm]

theorem br_mean (hs : IsCompact S) {v w : ℂ → E} (hv : Continuous v) (hw : Continuous w) :
    bracket S (fun p => ⟪v p.1,w p.2⟫_ℂ) = ip (mean S v) (mean S w) := by
  have h : Continuous (fun p : ℂ × ℂ => ⟪v p.1,w p.2⟫_ℂ) := by fun_prop
  rw [bracket,setIntegral_prod _ (h.continuousOn.integrableOn_compact (hs.prod hs))]
  simp only [integral_inner (hw.continuousOn.integrableOn_compact hs)]
  rw [inner_avg hs hv,mean,mean,ip_left,ip_right,sq,mul_assoc,ip]

variable {F G : ℂ × ℂ → ℂ}

theorem br_add (hs : IsCompact S) (hf : Continuous F) (hg : Continuous G) :
    bracket S (fun p => F p + G p) = bracket S F + bracket S G := by
  rw [bracket,integral_add (hf.continuousOn.integrableOn_compact (hs.prod hs))
    (hg.continuousOn.integrableOn_compact (hs.prod hs)),Complex.add_re,mul_add]
  rfl

theorem br_sub (hs : IsCompact S) (hf : Continuous F) (hg : Continuous G) :
    bracket S (fun p => F p - G p) = bracket S F - bracket S G := by
  rw [bracket,integral_sub (hf.continuousOn.integrableOn_compact (hs.prod hs))
    (hg.continuousOn.integrableOn_compact (hs.prod hs)),Complex.sub_re,mul_sub]
  rfl

theorem br_scalar (S : Set ℂ) (a : ℝ) (F : ℂ × ℂ → ℂ) :
    bracket S (fun p => (a:ℂ) * F p) = a * bracket S F := by
  rw [bracket,integral_const_mul,Complex.re_ofReal_mul,bracket,mul_left_comm]

theorem br_sum {ι : Type*} (hs : IsCompact S) (s : Finset ι)
    {F : ι → ℂ × ℂ → ℂ} (hf : ∀ i, Continuous (F i)) :
    bracket S (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, bracket S (F i) := by
  rw [bracket,integral_finsetSum s (fun i _ =>
    (hf i).continuousOn.integrableOn_compact (hs.prod hs)),Complex.re_sum,mul_sum]
  rfl

theorem br_psd (hs : IsCompact S) {v : ℂ → E} (hv : Continuous v) :
    0 ≤ bracket S (fun p => ⟪v p.1,v p.2⟫_ℂ) := by
  rw [br_mean hs hv hv,ip_self]
  positivity

end FCI.Bose.Canonical
