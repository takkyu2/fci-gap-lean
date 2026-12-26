module

public import FCI.Bose.Cert.Image

/-!
# From product derivatives to the tested symmetric column
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

def legal4 (d : ℕ) (q : QuadIndex) :=
  q.1.1 + q.1.2 + q.2.1 + q.2.2 = d

def box4 (d : ℕ) : Finset QuadIndex :=
  let s := range (d+1)
  (s ×ˢ s) ×ˢ (s ×ˢ s)

def fromOrder (d : ℕ) (i : Σ _ : Index₂, ℕ) : QuadIndex :=
  ((i.2,i.1.1-i.2),i.1.2,d-i.1.1-i.1.2)

def toOrder (q : QuadIndex) : Σ _ : Index₂, ℕ :=
  ⟨⟨q.1.1+q.1.2,q.2.1⟩,q.1.1⟩

theorem box4_mem {d : ℕ} {q : QuadIndex} (h : legal4 d q) : q ∈ box4 d := by
  unfold legal4 at h
  simp only [box4,mem_product,mem_range]
  omega

theorem reindex4 (d : ℕ) (F : Quad) :
    (∑ i ∈ orders d, ∑ a ∈ range (i.1+1), F a (i.1-a) i.2 (d-i.1-i.2)) =
      sum4 (range (d+1)) (fun a b c e =>
        if a+b+c+e=d then F a b c e else 0) := by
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
      simp only [toOrder,fromOrder,show a+(p-a)=p by omega]
    · rintro ⟨⟨a,b⟩,c,e⟩ hq
      have hh := (mem_filter.mp hq).2
      simp only [legal4] at hh
      simp only [toOrder,fromOrder,show a+b-a=b by omega,show d-(a+b)-c=e by omega]
    · exact fun _ _ => rfl
  rw [sum_filter]
  simp only [box4,sum_product,sum4,legal4,G]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by split <;> first | apply ite_eq_left; assumption | apply ite_eq_right; assumption

theorem tested_sum (d h : ℕ) (f : Quad) :
    tested d (range (d+1)) f h =
    ∑ i ∈ orders d, (K₄ d d (2*h) i.1 i.2:ℝ) *
       ∑ a ∈ range (i.1+1), (i.1.choose a:ℝ) * f a (i.1-a) i.2 (d-i.1-i.2) := by
  unfold tested picked
  rw [← reindex4 d (fun a b c e => f a b c e * product d a b c h)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h₁ : a ≤ i.1 := Nat.le_of_lt_succ (mem_range.mp ha)
  rw [product,Nat.add_sub_of_le h₁,binom_eq,Int.cast_mul,Int.cast_natCast]
  ring

end FCI.EvenCert
