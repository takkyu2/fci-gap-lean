module

public import FCI.RawFour

/-!
# Four free derivative labels with their charge selection rule
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

def sum4 (s : Finset ℕ) (F : Quad) :=
  ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ e ∈ s, F a b c e

abbrev QuadIndex := (ℕ × ℕ) × ℕ × ℕ

def legal4 (d : ℕ) (q : QuadIndex) :=
  q.1.1 + q.1.2 + q.2.1 + q.2.2 = d+1 ∧ 1 ≤ q.1.2

def box4 (d : ℕ) : Finset QuadIndex :=
  let s := range (d+2)
  (s ×ˢ s) ×ˢ (s ×ˢ s)

def fromOrder (d : ℕ) (i : Σ _ : Index₂, ℕ) : QuadIndex :=
  ((i.2,i.1.1-i.2+1),i.1.2,d-i.1.1-i.1.2)

def toOrder (q : QuadIndex) : Σ _ : Index₂, ℕ :=
  ⟨⟨q.1.1+q.1.2-1,q.2.1⟩,q.1.1⟩

def initial (d : ℕ) := (orders d).sigma fun i => range (i.1+1)

theorem initial_mem (d : ℕ) (i : Σ _ : Index₂, ℕ) :
    i ∈ initial d ↔ i.1.1+i.1.2 ≤ d ∧ i.2 ≤ i.1.1 := by
  simp [initial,orders_mem]

theorem box4_mem {d : ℕ} {q : QuadIndex} (h : legal4 d q) : q ∈ box4 d := by
  unfold legal4 at h
  simp only [box4,mem_product,mem_range]
  omega

theorem reindex4 (d : ℕ) (F : Quad) :
    (∑ i ∈ orders d, ∑ a ∈ range (i.1+1), F a (i.1-a+1) i.2 (d-i.1-i.2)) =
      sum4 (range (d+2)) (fun a b c e =>
        if a+b+c+e=d+1 ∧ 1 ≤ b then F a b c e else 0) := by
  classical
  let G (q : QuadIndex) := F q.1.1 q.1.2 q.2.1 q.2.2
  trans ∑ i ∈ initial d, G (fromOrder d i)
  · rw [initial,sum_sigma]; rfl
  trans ∑ q ∈ (box4 d).filter (legal4 d), G q
  · apply sum_bij' (fun i _ => fromOrder d i) (fun q _ => toOrder q)
    · intro i hi
      rw [initial_mem] at hi
      have h : legal4 d (fromOrder d i) := by simp only [legal4,fromOrder]; omega
      exact mem_filter.mpr ⟨box4_mem h,h⟩
    · intro q hq
      have hh := (mem_filter.mp hq).2
      unfold legal4 at hh
      simp only [initial_mem,toOrder]
      omega
    · rintro ⟨⟨p,j⟩,a⟩ hi
      simp only [initial_mem] at hi
      simp only [toOrder,fromOrder,show a+(p-a+1)-1=p by omega]
    · rintro ⟨⟨a,b⟩,c,e⟩ hq
      have hh := (mem_filter.mp hq).2
      simp only [legal4] at hh
      simp only [toOrder,fromOrder,show a+b-1-a+1=b by omega,show d-(a+b-1)-c=e by omega]
    · exact fun _ _ => rfl
  rw [sum_filter]
  simp only [box4,sum_product,sum4,legal4,G]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by split <;> first | apply ite_eq_left; assumption | apply ite_eq_right; assumption

def elementary (d r : ℕ) (f : Quad) : Quad := fun a b c e =>
  if a+b+c+e=d+1 ∧ 1 ≤ b then
    -(rot d d r (a+b-1) c * ((a+b-1).choose a:ℝ) * f a b c e)
  else 0

end FCI.Cert

namespace FCI.Box
open Hol
open Cert (Quad elementary sum4 orders jointFact rot)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem slater_sum (z : Cloud L H) (d r : ℕ) :
    ip z (slaterColumn t v d r) = sum4 (range (d+2)) (elementary d r (slaterTest t v z)) := by
  unfold elementary
  rw [← Cert.reindex4 d (fun a b c e =>
    -(rot d d r (a+b-1) c * ((a+b-1).choose a:ℝ) * slaterTest t v z a b c e)),
    slaterColumn,ip_sum']
  refine sum_congr rfl fun i hi => ?_
  have hp := Cert.orders_mem.mp hi
  have he : i.1+i.2+(d-i.1-i.2)=d := by omega
  rw [mul_comm,Complex.ofReal_mul,mul_smul,raw_column t v he,ip_right,ip_sum',mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h := mem_range.mp ha
  rw [show a+(i.1-a+1)-1=i.1 by omega,← Complex.ofReal_natCast]
  have hn (w : Cloud L H) : ip z (-w) = -ip z w := by simp only [ip,inner_neg_right,Complex.neg_re]
  rw [hn,ip_right,slaterTest]
  ring

end FCI.Box
