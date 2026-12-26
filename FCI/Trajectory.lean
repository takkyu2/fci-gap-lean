module

public import FCI.Retained

/-!
# Synchronous paths of droplets with compatible local gauges
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

variable {ι : Type} {b R : ℕ} {s t : Finset ι} {x y z : ι → Point}
  {p q : List ℕ}

def span (b : ℕ) := 8 * b^1024

/-- Relative coordinates `m` may be reset for each cluster. They specify the
origin for the affine part of the motion, so the torus size never enters it. -/
def Tick (b : ℕ) (s : Finset ι) (x y : ι → Point) :=
  ∃ a m : ι → Point, (∀ i ∈ s, InBox 2 (a i) ∧ y i = x i + a i ∧ InBox (span b) (m i)) ∧
    ∀ i ∈ s, ∀ j ∈ s, Near (2*b^2) (y i) (y j) →
      a i = a j ∧ y i + m j = y j + m i

inductive Walk (s : Finset ι) : List ℕ → (ι → Point) → (ι → Point) → Prop
  | nil {x y : ι → Point} (h : ∀ i ∈ s, x i = y i) : Walk s [] x y
  | cons {x y z : ι → Point} {b : ℕ} {p : List ℕ} (tick : Tick b s x y) (rest : Walk s p y z) : Walk s (b::p) x z

theorem Tick.mono (h : Tick b s x y) (i : ι) (hi : i ∈ s) : x i ≤ y i := by
  obtain ⟨a,_,ha,_⟩ := h
  rw [(ha i hi).2.1]
  exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem Walk.mono (h : Walk s p x y) (i : ι) (hi : i ∈ s) : x i ≤ y i := by
  induction h with
  | nil h => exact (h i hi).le
  | cons step _ ih => exact (step.mono i hi).trans ih

theorem Tick.sub (h : Tick b s x y) (ht : t ⊆ s) : Tick b t x y := by
  obtain ⟨a,m,ha,hm⟩ := h
  exact ⟨a,m,fun i hi => ha i (ht hi),fun i hi j hj => hm i (ht hi) j (ht hj)⟩

theorem Walk.sub (h : Walk s p x y) (ht : t ⊆ s) : Walk t p x y := by
  induction h with
  | nil h => exact .nil fun i hi => h i (ht hi)
  | cons step _ ih => exact .cons (step.sub ht) ih

theorem Walk.source (h : Walk s p x y) (he : ∀ i ∈ s, z i = x i) : Walk s p z y := by
  cases h with
  | nil h => exact .nil fun i hi => (he i hi).trans (h i hi)
  | cons step rest =>
    obtain ⟨a,m,ha,hm⟩ := step
    refine .cons ⟨a,m,?_,hm⟩ rest
    exact fun i hi => by rw [he i hi]; exact ha i hi

theorem Walk.target (h : Walk s p x y) (he : ∀ i ∈ s, y i = z i) : Walk s p x z := by
  induction h with
  | nil h => exact .nil fun i hi => (h i hi).trans (he i hi)
  | cons step _ ih => exact .cons step (ih he)

theorem Walk.append (h : Walk s p x y) (k : Walk s q y z) : Walk s (p++q) x z := by
  induction h with
  | nil h => exact k.source h
  | cons step _ ih => exact .cons step (ih k)

theorem Walk.uncons (h : Walk s (b::p) x y) : ∃ z, Tick b s x z ∧ Walk s p z y := by
  cases h with
  | cons step rest => exact ⟨_,step,rest⟩

theorem Walk.run (a : ℕ → ι → Point) {n : ℕ}
    (h : ∀ j < n, Tick b s (a j) (a (j+1))) : Walk s (List.replicate n b) (a 0) (a n) := by
  induction n generalizing a with
  | zero => exact .nil fun _ _ => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (h 0 (by omega)) (ih (fun j => a (j+1)) fun j hj => h (j+1) (by omega))

theorem InBox.mono {u v : Point} (h : InBox R v) (e : u ≤ v) : InBox R u :=
  ⟨lt_of_le_of_lt e.1 h.1,lt_of_le_of_lt e.2 h.2⟩

theorem Near.anchor {u v r t : Point} {B : ℕ}
    (hr : InBox R r) (ht : InBox R t) (hb : b ≤ B) (h : Near b (u+r) (v+t)) :
    Near (R+B) u v := by
  simp only [InBox,Near,Close,Prod.fst_add,Prod.snd_add] at *
  omega

def slice (s : Finset ι) (a : ι → Point) (u : Point) := s.filter (fun i => a i = u)

theorem own {i : ι} (hi : i ∈ s) (a : ι → Point) : i ∈ slice s a (a i) :=
  mem_filter.mpr ⟨hi,rfl⟩

theorem Walk.parallel {B : ℕ} {a : ι → Point} {o : Point → Point}
    {X Y : Point → ι → Point} (h : ∀ u, Walk (slice s a u) p (X u) (Y u))
    (hB : ∀ b ∈ p, b ≤ B) (hr : ∀ i ∈ s, InBox R (Y (a i) i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, Near (R+2*B^2) (o (a i)) (o (a j)) → a i = a j) :
    Walk s p (fun i => o (a i)+X (a i) i) (fun i => o (a i)+Y (a i) i) := by
  induction p generalizing X with
  | nil =>
    refine .nil fun i hi => ?_
    cases h (a i) with
    | nil he => rw [he i (own hi a)]
  | cons b p ih =>
    choose Z hz he using fun u => (h u).uncons
    choose v m hv hm using hz
    have hb := hB b (by simp)
    refine .cons ?_ (ih he (fun c hc => hB c (by simp [hc])))
    refine ⟨fun i => v (a i) i,fun i => m (a i) i,?_,?_⟩
    · intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := hv (a i) i (own hi a)
      exact ⟨h₁,by dsimp only; rw [h₂,add_assoc],h₃⟩
    · intro i hi j hj hnear
      have small (k : ι) (hk : k ∈ s) : InBox R (Z (a k) k) :=
        (hr k hk).mono ((he (a k)).mono k (own hk a))
      have hu := ho i hi j hj (hnear.anchor (small i hi) (small j hj) (by gcongr))
      dsimp only at hnear ⊢
      rw [hu] at hnear ⊢
      have hclose : Near (2*b^2) (Z (a j) i) (Z (a j) j) := by
        simp only [Near,Close,Prod.fst_add,Prod.snd_add] at hnear ⊢
        omega
      obtain ⟨ha,heq⟩ := hm (a j) i (mem_filter.mpr ⟨hi,hu⟩) j (own hj a) hclose
      exact ⟨ha,by rw [add_assoc,heq,add_assoc]⟩

end FCI.Routing
