module

public import FCI.RawContact

/-!
# The factorial-weighted column before applying the spectator rotation
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

abbrev Quad := ℕ → ℕ → ℕ → ℕ → ℝ

structure Alternating (f : Quad) : Prop where
  left : ∀ a b c e, f b a c e = -f a b c e
  middle : ∀ a b c e, f a c b e = -f a b c e
  right : ∀ a b c e, f a b e c = -f a b c e

end FCI.Cert

namespace FCI.Box
open Hol
open Cert (Index₂ orders jointFact splitFact)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def monomial4 (a b c e : ℕ) (x : ℂ) :=
  dressed L H t x a (dressed L H t x b (dressed L H t x c (dressed L H t x e v)))

theorem monomial4_cont (a b c e : ℕ) : Continuous (monomial4 t v a b c e) :=
  dressed_all_cont t a (dressed_all_cont t b
    (dressed_all_cont t c (dressed_all_cont t e (f := fun _ => v) continuous_const)))

def slaterTest (z : Cloud L H) (a b c e : ℕ) :=
  ip z (pack L H (monomial4 t v a b c e))

theorem pack_flip {f g : ℂ → Space L H} (hf : Continuous f) (z : Cloud L H)
    (h : ∀ x, g x = -f x) : ip z (pack L H g) = -ip z (pack L H f) := by
  have he : g = fun x => ((-1:ℝ):ℂ) • f x := funext fun x => by simp [h x]
  rw [he,pack_smul L H hf,ip_right,neg_one_mul]

theorem slater_alt (z : Cloud L H) : Cert.Alternating (slaterTest t v z) := by
  constructor <;> intro a b c e <;> apply pack_flip (monomial4_cont t v a b c e) z <;>
    intro x <;> unfold monomial4
  · rw [dressed_anti t x b a]
  · rw [dressed_anti t x c b,map_neg]
  · rw [dressed_anti t x e c,map_neg,map_neg]

theorem monomial4_order (x : ℂ) (a b j k : ℕ) :
    monomial4 t v k j a b x = -monomial4 t v a b j k x := by
  have h : Jets.Anti (dressed L H t x) := dressed_anti t x
  unfold monomial4
  rw [h k j,h k a,h k b]
  simp only [map_neg,neg_neg]
  rw [h j a,h j b]
  simp only [map_neg,neg_neg]

def pairDeriv (x : ℂ) (p : ℕ) :=
  iteratedDeriv p (fun z => pairField t v z x) 0

theorem raw_fourJet (x : ℂ) (p j k : ℕ) :
    (((2^p * p.factorial * ((j.factorial:ℝ) * k.factorial):ℝ):ℂ) • fourJet t v p j k x) =
      dressed L H t x k (dressed L H t x j (pairDeriv t v x p)) := by
  simp only [fourJet,triJet,uJet,LinearMap.smul_apply,vJet,tay,pairDeriv,
    map_smul,← mul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  conv_rhs => rw [← one_smul ℂ (dressed ..)]
  congr 1
  field_simp [fac_ne p,fac_ne j,fac_ne k]

theorem raw_column {d p j k : ℕ} (h : p+j+k=d) :
    (jointFact d ⟨p,j⟩:ℂ) • fourColumn t v d ⟨p,j⟩ =
      ∑ a ∈ range (p+1), -((p.choose a:ℂ) • pack L H (monomial4 t v a (p-a+1) j k)) := by
  simp only [fourColumn,jointFact,splitFact,show d-p-j=k by omega]
  rw [← pack_smul L H (fourJet_cont t v p j k)]
  simp only [raw_fourJet,pairDeriv,pairField_iter,map_sum,map_smul]
  change pack L H (fun x => ∑ a ∈ range (p+1), (p.choose a:ℂ) •
    monomial4 t v k j a (p-a+1) x) = _
  simp only [monomial4_order t v _ _ _ j k,smul_neg,← neg_smul]
  rw [pack_fin L H (f := fun a x => -(p.choose a:ℂ) • monomial4 t v a (p-a+1) j k x)
    (fun a _ => (monomial4_cont ..).const_smul (-(p.choose a:ℂ)))]
  exact sum_congr rfl fun a _ => by rw [pack_smul L H (monomial4_cont ..),neg_smul]

end FCI.Box
