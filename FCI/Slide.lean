module

public import FCI.Trajectory

/-!
# Padded unit steps for translations, dilations and strip shifts
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

variable {ι : Type} {b w n m d : ℕ} {s t : Finset ι} {x y v : ι → Point}

def Apart (d : ℕ) (s : Finset ι) (x : ι → Point) :=
  ∀ i ∈ s, ∀ j ∈ s, Near d (x i) (x j) → i = j

theorem Near.relax {u v : Point} (h : Near d u v) (hd : d ≤ n) : Near n u v := by
  simp only [Near,Close] at *
  omega

theorem Apart.sub (h : Apart d s x) (ht : t ⊆ s) : Apart d t x :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Apart.relax (h : Apart d s x) (hd : n ≤ d) : Apart n s x :=
  fun i hi j hj he => h i hi j hj (he.relax hd)

theorem Apart.inj (h : Apart d s x) : Set.InjOn x (s : Set ι) :=
  fun i hi j hj he => h i hi j hj (by rw [he]; simp [Near,Close])

def clip (j : ℕ) (u : Point) : Point := (min j u.1,min j u.2)

def bump (j : ℕ) (u : Point) : Point :=
  (min (j+1) u.1-min j u.1,min (j+1) u.2-min j u.2)

theorem Walk.slide (hv : ∀ i ∈ s, (v i).1 ≤ n ∧ (v i).2 ≤ n)
    (hr : ∀ i ∈ s, InBox (span b) (x i + v i))
    (he : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℕ, Near (2*b^2) (x i + clip k (v i)) (x j + clip k (v j)) →
      v i = v j) :
    Walk s (List.replicate n b) x (fun i => x i+v i) := by
  let z (k : ℕ) (i : ι) := x i+clip k (v i)
  have h (j : ℕ) (_ : j < n) : Tick b s (z j) (z (j+1)) := by
    refine ⟨fun i => bump j (v i),z (j+1),?_,?_⟩
    · intro i hi
      refine ⟨?_,?_,(hr i hi).mono ?_⟩
      · simp only [InBox,bump]; omega
      · ext <;> simp only [z,bump,clip,Prod.fst_add,Prod.snd_add] <;> omega
      · exact ⟨Nat.add_le_add_left (min_le_right ..) _,Nat.add_le_add_left (min_le_right ..) _⟩
    · intro i hi j' hj hnear
      exact ⟨congrArg (bump j) (he _ hi _ hj _ hnear),add_comm ..⟩
  refine ((run z h).source (z := x) ?_).target ?_
  · intro i _
    ext <;> simp [z,clip]
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hv i hi
    ext <;> simp [z,clip,min_eq_right h₁,min_eq_right h₂]

theorem Walk.shift (u : Point) (hu : InBox n u) (hr : ∀ i ∈ s, InBox (span b) (x i + u)) :
    Walk s (List.replicate n b) x (fun i => x i+u) :=
  slide (v := fun _ => u) (fun _ _ => ⟨hu.1.le,hu.2.le⟩) hr (fun _ _ _ _ _ _ => rfl)

theorem Close.recover {a c i j : ℕ}
    (h : Close d (a+i) (c+j)) (h₁ : a ≤ c → i ≤ j) (h₂ : c ≤ a → j ≤ i) :
    Close d a c := by
  unfold Close at *
  rcases le_total a c with e | e
  · specialize h₁ e; omega
  · specialize h₂ e; omega

def scale (w : ℕ) (p : Point) : Point := (w*p.1,w*p.2)

theorem Walk.expand (hw : 0 < w) (hx : Apart (2*b^2) s x)
    (hr : ∀ i ∈ s, InBox (span b) (scale w (x i))) :
    Walk s (List.replicate (span b) b) x (fun i => scale w (x i)) := by
  let u (i : ι) := scale (w-1) (x i)
  have e (i : ι) : x i + u i = scale w (x i) := by
    ext <;> simp only [u,scale,Prod.fst_add,Prod.snd_add,Nat.sub_mul,one_mul]
    · have := Nat.mul_le_mul_right (x i).1 hw
      omega
    · have := Nat.mul_le_mul_right (x i).2 hw
      omega
  have hb (i : ι) (hi : i ∈ s) : InBox (span b) (x i + u i) := by rw [e]; exact hr i hi
  have hu (i : ι) (hi : i ∈ s) : (u i).1 ≤ span b ∧ (u i).2 ≤ span b := by
    have h := hb i hi
    simp only [InBox,Prod.fst_add,Prod.snd_add] at h
    omega
  refine (slide hu hb ?_).target (fun i _ => e i)
  intro i hi j hj k he
  have h : Near (2*b^2) (x i) (x j) := by
    constructor
    · exact he.1.recover (fun e => min_le_min_left _ (Nat.mul_le_mul_left _ e))
        (fun e => min_le_min_left _ (Nat.mul_le_mul_left _ e))
    · exact he.2.recover (fun e => min_le_min_left _ (Nat.mul_le_mul_left _ e))
        (fun e => min_le_min_left _ (Nat.mul_le_mul_left _ e))
  exact congrArg u (hx i hi j hj h)

theorem Close.index {a c : ℕ} (h : Close d a c) (hd : d < m)
    (ha : m ≤ a%w) (hc : m ≤ c%w) (hw : 0 < w) : a/w = c/w := by
  have one (u v : ℕ) (e : u ≤ v+d) (hu : m ≤ u%w) : u/w ≤ v/w := by
    by_contra! h'
    have h₁ := Nat.mul_le_mul_left w (show v/w+1 ≤ u/w from h')
    rw [Nat.mul_add,Nat.mul_one] at h₁
    have h₂ := Nat.div_add_mod u w
    have h₃ := Nat.div_add_mod v w
    have h₄ := Nat.mod_lt v hw
    omega
  exact le_antisymm (one _ _ h.1 ha) (one _ _ h.2 hc)

end FCI.Routing
