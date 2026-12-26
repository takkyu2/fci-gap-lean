module

public import FCI.RouteCost

/-!
# Retaining a separated family of occupied squares
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s t : Finset ι} {b d w n : ℕ} {x a : ι → Point}
  {o : Point → Point} {f g k : ℕ → ℕ}

theorem Near.add_right {u v : Point} (h : Near d u v) (r : Point) : Near d (u+r) (v+r) := by
  simp only [Near,Close,Prod.fst_add,Prod.snd_add] at *
  omega

theorem Near.cancel {u v r : Point} (h : Near d (r+u) (r+v)) : Near d u v := by
  simp only [Near,Close,Prod.fst_add,Prod.snd_add] at *
  omega

theorem slice_card (h : Set.InjOn x ↑s) (hw : ∀ i ∈ s, InBox w (x i)) :
    s.card ≤ w*w := by
  have he : s.card ≤ #((range w) ×ˢ (range w)) :=
    card_le_card_of_injOn x (fun i hi =>
      mem_product.mpr ⟨mem_range.mpr (hw i hi).1,mem_range.mpr (hw i hi).2⟩) h
  simpa using he

theorem moved_extent (hf : ∀ z, f z < n) (hg : ∀ z, g z < n) (hk : ∀ z, k z < n)
    {p : Point} (hx : InBox (2*(w*n)) p) :
    InBox (4*(w*n)) (atBlock w (moved f g k (block w p)) (offset w p)) := by
  let i := block w p
  have he (z) := Nat.mul_le_mul_left w (hf z).le
  have hu := Nat.mul_le_mul_left w (hg (row f i).1).le
  have hv := Nat.mul_le_mul_left w (hk (col g (row f i)).2).le
  have h₁ := he i.2
  have ha := Nat.div_add_mod p.1 w
  have hb := Nat.div_add_mod p.2 w
  simp only [InBox,atBlock,moved,scale,offset,row,col,block,Prod.fst_add,Prod.snd_add,
    Nat.mul_add,i] at hx h₁ hu hv ⊢
  omega

structure Clustered (b d : ℕ) (s : Finset ι) (a : ι → Point) (o : Point → Point)
    (x : ι → Point) : Prop where
  small : ∀ i ∈ s, InBox (b^40) (x i)
  origin : ∀ i ∈ s, InBox (4*b^1024) (o (a i))
  clear : ∀ i ∈ s, ∀ j ∈ s, Near (b^40*b^80) (o (a i)) (o (a j)) → a i = a j
  apart : ∀ z, Apart d (slice s a z) x

theorem regroup (hb : 32768 ≤ b) (hx : ∀ i ∈ s, InBox (b^1024) (x i))
    (hd : Apart d s x) (hs : s.card ≤ b^1664) :
    ∃ t ⊆ s, (s.card:ℝ)-t.card ≤ 1/(b:ℝ)^2*s.card ∧
      ∃ a o y, Clustered b d t a o y ∧ Walk t (front b) x (fun i => o (a i)+y i) := by
  let w := b^40
  let n := b^984
  have hpos : 0 < b := by omega
  have hw : 0 < w := pow_pos hpos _
  have hn : 0 < n := pow_pos hpos _
  have hw' : w ≤ b^1024 := Nat.pow_le_pow_right hpos (by decide)
  have hw'' : w*n = b^1024 := by unfold w n; rw [← pow_add]
  obtain ⟨r,hr,l,hl,el,hm⟩ := strips hw (b^3) s x
  let p (i) := x i+r
  let a (i) := block w (p i)
  let y (i) := offset w (p i)
  obtain ⟨f,g,k,hf,hg,hk,t,ht,et,he⟩ := select_blocks hn (b^80) l a
  let o (z) := scale w (moved f g k z)
  have hp (i) (hi : i ∈ s) : InBox (2*(w*n)) (p i) := by
    rw [hw'']
    have := hx i hi
    simp only [p,InBox,Prod.fst_add,Prod.snd_add] at this hr ⊢
    omega
  have ho (i) (hi : i ∈ s) : InBox (4*b^1024) (o (a i) + y i) := by
    have h := moved_extent (w := w) hf hg hk (hp i hi)
    rw [hw''] at h
    exact h
  have hts := ht.trans hl
  refine ⟨t,hts,?_,a,o,y,⟨fun i _ => InBox.offset_lt hw _,?_,?_,?_⟩,?_⟩
  · have hcount : (l.image a).card ≤ b^1664 := card_image_le.trans ((card_le_card hl).trans hs)
    have hb' := loss_bound hb hcount
    have hnn : 0 ≤ loss n (b^80) (l.image a).card := by unfold loss prob; positivity
    have hg' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card hl) : (l.card:ℝ) ≤ s.card) hnn
    have ha := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) s.card)
    dsimp only [w,n] at et el hg'
    rw [← mul_div_assoc] at el
    linarith only [et,el,hg',ha]
  · exact fun i hi => (ho i (hts hi)).mono ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · intro i hi j hj hnear
    by_contra hne
    exact he i hi j hj hne (hnear.scale_back hw)
  · intro z i hi j hj hnear
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    have h := hnear.add_right (scale w z)
    rw [add_comm (y i),add_comm (y j)] at h
    change Near d (atBlock w z (y i)) (atBlock w z (y j)) at h
    have ei : atBlock w z (y i) = p i := hi'' ▸ rebuild w (p i)
    have ej : atBlock w z (y j) = p j := hj'' ▸ rebuild w (p j)
    rw [ei,ej] at h
    unfold p at h
    rw [add_comm (x i),add_comm (x j)] at h
    exact hd i (hts hi') j (hts hj') h.cancel
  · have ha (i) (hi : i ∈ t) : InBox (span b) (x i+r) := by
      have hh := hp i (hts hi)
      rw [hw''] at hh
      change InBox (span b) (p i)
      unfold InBox span at *
      omega
    have hq (i) (hi : i ∈ t) : InBox (span b)
        (atBlock w (moved f g k (block w (p i))) (offset w (p i))) := by
      change InBox (span b) (o (a i)+y i)
      have := ho i (hts hi)
      unfold span InBox at *
      omega
    exact (Walk.shift r hr ha).append
      (Walk.strips hw (guard_lt hb) hf hg hk hq (fun i hi => hm i (ht hi)))

end FCI.Routing
