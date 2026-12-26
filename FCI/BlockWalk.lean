module

public import FCI.Slide

/-!
# Unit-step implementation of three motions of integer strips
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

variable {ι : Type} {b w n m d : ℕ} {s : Finset ι} {a x : ι → Point}
  {f g k : ℕ → ℕ}

def block (w : ℕ) (p : Point) : Point := (p.1/w,p.2/w)
def offset (w : ℕ) (p : Point) : Point := (p.1%w,p.2%w)
def atBlock (w : ℕ) (i p : Point) := scale w i + p

@[simp] theorem rebuild (w : ℕ) (p : Point) :
    atBlock w (block w p) (offset w p) = p := by
  ext <;> exact Nat.div_add_mod _ _

theorem InBox.offset_lt (hw : 0 < w) (p : Point) : InBox w (offset w p) :=
  ⟨Nat.mod_lt _ hw,Nat.mod_lt _ hw⟩

theorem row_le (f) (w : ℕ) (i p : Point) :
    atBlock w i p ≤ atBlock w (row f i) p :=
  ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _,le_rfl⟩

theorem col_le (g) (w : ℕ) (i p : Point) :
    atBlock w i p ≤ atBlock w (col g i) p :=
  ⟨le_rfl,Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _⟩

theorem Walk.rows (hw : 0 < w) (hd : 2*b^2 < m)
    (hf : ∀ z, f z < n)
    (hr : ∀ i ∈ s, InBox (span b) (atBlock w (row f (a i)) (x i)))
    (hm : ∀ i ∈ s, m ≤ (x i).2 ∧ (x i).2 < w) :
    Walk s (List.replicate (w*n) b) (fun i => atBlock w (a i) (x i))
      (fun i => atBlock w (row f (a i)) (x i)) := by
  let y (i : ι) := atBlock w (a i) (x i)
  let v (i : ι) : Point := (w*f (a i).2,0)
  have e (i) : y i + v i = atBlock w (row f (a i)) (x i) := by
    ext <;> simp [y,v,atBlock,scale,row]; ring
  have hv (i : ι) (_ : i ∈ s) : (v i).1 ≤ w*n ∧ (v i).2 ≤ w*n :=
    ⟨Nat.mul_le_mul_left _ (hf _).le,Nat.zero_le _⟩
  have hb (i : ι) (hi : i ∈ s) : InBox (span b) (y i + v i) := by rw [e]; exact hr i hi
  refine (slide hv hb ?_).target (fun i _ => e i)
  intro i hi j hj k he
  have h : Close (2*b^2) ((x i).2+w*(a i).2) ((x j).2+w*(a j).2) := by
    simpa only [y,v,atBlock,scale,Prod.fst_add,Prod.snd_add,clip,Nat.min_zero,add_zero,
      add_comm] using he.2
  have hm' (l) (hl : l ∈ s) : m ≤ ((x l).2+w*(a l).2)%w := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hm l hl).2]
    exact (hm l hl).1
  have ha := h.index hd (hm' i hi) (hm' j hj) hw
  rw [Nat.add_mul_div_left _ _ hw,Nat.add_mul_div_left _ _ hw,
    Nat.div_eq_of_lt (hm i hi).2,Nat.div_eq_of_lt (hm j hj).2,zero_add,zero_add] at ha
  simp only [v,ha]

theorem Walk.columns (hw : 0 < w) (hd : 2*b^2 < m)
    (hf : ∀ z, f z < n)
    (hr : ∀ i ∈ s, InBox (span b) (atBlock w (col f (a i)) (x i)))
    (hm : ∀ i ∈ s, m ≤ (x i).1 ∧ (x i).1 < w) :
    Walk s (List.replicate (w*n) b) (fun i => atBlock w (a i) (x i))
      (fun i => atBlock w (col f (a i)) (x i)) := by
  let y (i : ι) := atBlock w (a i) (x i)
  let v (i : ι) : Point := (0,w*f (a i).1)
  have e (i) : y i + v i = atBlock w (col f (a i)) (x i) := by
    ext <;> simp [y,v,atBlock,scale,col]; ring
  have hv (i : ι) (_ : i ∈ s) : (v i).1 ≤ w*n ∧ (v i).2 ≤ w*n :=
    ⟨Nat.zero_le _,Nat.mul_le_mul_left _ (hf _).le⟩
  have hb (i : ι) (hi : i ∈ s) : InBox (span b) (y i + v i) := by rw [e]; exact hr i hi
  refine (slide hv hb ?_).target (fun i _ => e i)
  intro i hi j hj k he
  have h : Close (2*b^2) ((x i).1+w*(a i).1) ((x j).1+w*(a j).1) := by
    simpa only [y,v,atBlock,scale,Prod.fst_add,Prod.snd_add,clip,Nat.min_zero,add_zero,
      add_comm] using he.1
  have hm' (l) (hl : l ∈ s) : m ≤ ((x l).1+w*(a l).1)%w := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hm l hl).2]
    exact (hm l hl).1
  have ha := h.index hd (hm' i hi) (hm' j hj) hw
  rw [Nat.add_mul_div_left _ _ hw,Nat.add_mul_div_left _ _ hw,
    Nat.div_eq_of_lt (hm i hi).2,Nat.div_eq_of_lt (hm j hj).2,zero_add,zero_add] at ha
  simp only [v,ha]

def stripPlan (b w n : ℕ) :=
  List.replicate (w*n) b ++ List.replicate (w*n) b ++ List.replicate (w*n) b

theorem Walk.strips (hw : 0 < w) (hd : 2*b^2 < m)
    (hf : ∀ z, f z < n) (hg : ∀ z, g z < n) (hk : ∀ z, k z < n)
    (hr : ∀ i ∈ s, InBox (span b) (atBlock w (moved f g k (block w (x i))) (offset w (x i))))
    (hm : ∀ i ∈ s, margin w m (x i)) :
    Walk s (stripPlan b w n) x
      (fun i => atBlock w (moved f g k (block w (x i))) (offset w (x i))) := by
  let a (i : ι) := block w (x i)
  let y (i : ι) := offset w (x i)
  have u (i) (hi : i ∈ s) : InBox (span b) (atBlock w (col g (row f (a i))) (y i)) :=
    (hr i hi).mono (row_le k ..)
  have v (i) (hi : i ∈ s) : InBox (span b) (atBlock w (row f (a i)) (y i)) :=
    (u i hi).mono (col_le g ..)
  have hl (i) (hi : i ∈ s) : m ≤ (y i).1 ∧ (y i).1 < w := ⟨(hm i hi).1,Nat.mod_lt _ hw⟩
  have hj (i) (hi : i ∈ s) : m ≤ (y i).2 ∧ (y i).2 < w := ⟨(hm i hi).2,Nat.mod_lt _ hw⟩
  refine (((rows hw hd hf v hj).append (columns hw hd hg u hl)).append
    (rows (a := fun i => col g (row f (a i))) hw hd hk hr hj)).source ?_
  exact fun i _ => (rebuild w (x i)).symm

end FCI.Routing
