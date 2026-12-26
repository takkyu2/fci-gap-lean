module

public import FCI.Bose.Cap.Expand

/-!
# The mixed square pays for both orders away from a site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

theorem ordered (h : Cut a c) (hv : Limited c v) (far : Bool) (i : ι) (X : Word ι → ℂ) :
    2*‖hit a far i v X‖^2 ≤
      2 * ip (detect K X v) (detect K X (mark K i (penalty a) v)) + mixedCost a c far i v X := by
  have hb := (Complex.abs_re_le_norm (form X (correction a far i v))).trans (form_error h hv far i X)
  rw [form_eq,Complex.sub_re,Complex.add_re,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,← ip,← ip,← ip,ip_self,ip_swap (detect K X (mark K i (penalty a) v))] at hb
  linarith only [(abs_le.mp hb).1]

def retained (a : ℝ) (far : Bool) (i : ι) (v : Ket ι K) (X : Word ι → ℂ) :=
  if far then ‖detect K X (mark K i (gate a) v)‖^2 + ‖mark K i (gate a) (detect K X v)‖^2
  else 0

theorem cross (h : Cut a c) (hv : Limited c v) (far : Bool) (i : ι) (X : Word ι → ℂ) :
    retained a far i v X ≤ 2 * ip (detect K X v) (detect K X (mark K i (penalty a) v)) +
      mixedCost a c far i v X := by
  have hu := ordered h hv false i X
  cases far
  · exact le_trans (by simp [retained]) hu
  have ht := ordered h hv true i X
  have he : mixedCost a c false i v X ≤ mixedCost a c true i v X := by
    have := ledger_nn a i v
    have := load_nn X i
    have := size_nn X
    have := tax_nn a
    have hc : (1:ℝ) ≤ c := by exact_mod_cast h.pos
    simp only [mixedCost,radiusLoss,Bool.false_eq_true,ite_false,ite_true]
    gcongr
    exact one_le_pow₀ hc
  simp only [hit,retained,Bool.false_eq_true,ite_false,ite_true] at hu ht ⊢
  linarith only [hu,ht,he]

end FCI.Bose.Cap
