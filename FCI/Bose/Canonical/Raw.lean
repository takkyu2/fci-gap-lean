module

public import FCI.Bose.Canonical.FourGram
public import FCI.Bose.Cert.Cost
public import FCI.Bose.Cert.Orders

/-!
# Raw four-mode probes in the symmetric image
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def monomial4 (a b c e : ℕ) (x : ℂ) :=
  (coeff:ℂ) • dressed L H K t x a (dressed L H K t x b
    (dressed L H K t x c (dressed L H K t x e v)))

theorem monomial4_cont (a b c e : ℕ) : Continuous (monomial4 t v a b c e) :=
  (dressed_all_cont t a (dressed_all_cont t b (dressed_all_cont t c
    (dressed_all_cont t e (f := fun _ => v) continuous_const)))).const_smul (coeff:ℂ)

def symTest (z : Cloud L H K) (a b c e : ℕ) :=
  ip z (pack L H (monomial4 t v a b c e))

theorem sym_test (z : Cloud L H K) : EvenCert.Symmetric (symTest t v z) := by
  constructor <;> intro a b c e <;> unfold symTest <;> congr 2 <;>
    funext x <;> unfold monomial4
  · rw [dressed_comm t x b a]
  · rw [dressed_comm t x c b]
  · rw [dressed_comm t x e c]

theorem monomial4_order (x : ℂ) (a b j k : ℕ) :
    monomial4 t v k j a b x = monomial4 t v a b j k x := by
  unfold monomial4
  have h := dressed_comm (K := K) (L := L) (H := H) t x
  rw [h k j,h k a,h k b,h j a,h j b]

def pairDeriv (x : ℂ) (p : ℕ) :=
  iteratedDeriv p (fun z => pairField t v z x) 0

theorem raw_fourJet (x : ℂ) (p j k : ℕ) :
    (((2^p * p.factorial * ((j.factorial:ℝ) * k.factorial):ℝ):ℂ) • fourJet t v p j k x) =
      dressed L H K t x k (dressed L H K t x j (pairDeriv t v x p)) := by
  simp only [fourJet,triJet,uJet,LinearMap.smul_apply,vJet,tay,pairDeriv,
    map_smul,← mul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  conv_rhs => rw [← one_smul ℂ (dressed ..)]
  congr 1
  field_simp [fac_ne p,fac_ne j,fac_ne k]

theorem raw_column {d p j k : ℕ} (h : p+j+k=d) :
    (jointFact d ⟨p,j⟩:ℂ) • fourColumn t v d ⟨p,j⟩ =
      ∑ a ∈ range (p+1), (p.choose a:ℂ) • pack L H (monomial4 t v a (p-a) j k) := by
  simp only [fourColumn,jointFact,splitFact,show d-p-j=k by omega]
  rw [← pack_smul L H (fourJet_cont t v p j k)]
  simp only [raw_fourJet,pairDeriv,pairField_iter,map_sum,map_smul]
  change pack L H (fun x => ∑ a ∈ range (p+1), (p.choose a:ℂ) •
    monomial4 t v k j a (p-a) x) = _
  simp only [monomial4_order t v _ _ _ j k]
  rw [pack_fin L H (f := fun a x => (p.choose a:ℂ) • monomial4 t v a (p-a) j k x)
    (fun a _ => (monomial4_cont ..).const_smul (p.choose a:ℂ))]
  exact sum_congr rfl fun a _ => pack_smul L H (monomial4_cont ..) _

theorem supported {d : ℕ} (hd : d ≤ 17) :
    EvenCert.Supported d (fun h => slaterColumn t v d (2*h)) := by
  intro z
  refine ⟨symTest t v z,sym_test t v z,fun h hh => ?_⟩
  change ip z (slaterColumn t v d (2*h)) = _
  rw [EvenCert.tested_sum,slaterColumn,ip_sum']
  refine sum_congr rfl fun i hi => ?_
  have hp := Cert.orders_mem.mp hi
  have he : i.1+i.2+(d-i.1-i.2)=d := by omega
  have hr : 2*h ≤ d := by simp only [mem_range,dim] at hh; omega
  rw [mul_comm (jointFact d i),Complex.ofReal_mul,mul_smul,raw_column t v he,ip_right,ip_sum',
    Cert.rot_eq hr le_rfl (by omega) hp]
  congr 1
  exact sum_congr rfl fun a _ => by rw [← Complex.ofReal_natCast,ip_right]; rfl

end FCI.Bose.Canonical
