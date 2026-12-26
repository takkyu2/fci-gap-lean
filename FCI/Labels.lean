module

public import FCI.CodeSpace
public import FCI.HoleRank

/-!
# Occupying independent candidate cells in a physical hole space
-/

@[expose] public section
noncomputable section
open Finset Module Real
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] {p : ℝ}

def Labelled (W : Submodule ℂ (Space L H)) (c : I × J ↪ Cell L H)
    (X : Cell L H → EndC L H) (p : ℝ) :=
  ∀ f : I → J, ∃ v ∈ W, ‖v‖ = 1 ∧ p*Fintype.card I ≤ ∑ i, ‖X (c (i,f i)) v‖^2

omit [Nonempty J] in
theorem Detects.cost (c : I × J ↪ Cell L H) (h : Detects V W ν l 1 (univ.map c) X)
    (hl : 1 ≤ l) (hw : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) :
    (∑ i, ∑ j, ‖X (c (i,j)) v‖^2) ≤ 3*l^q*demand V W ν q := by
  simpa only [sum_map,Fintype.sum_prod_type] using h.second hl hw hn q

theorem Labelled.bound {c : I × J ↪ Cell L H} (h : Labelled W c X p)
    (hd : Detects V W ν l 1 (univ.map c) X) (hl : 1 ≤ l) (q b : ℕ) :
    exp ((b:ℝ)/3 * (p*Fintype.card I) - Signal.fee b J * (3*l^q*demand V W ν q)) ≤ finrank ℂ W := by
  refine dimension_sq (s := univ) (X := fun i a => X (c (i,a))) b
    (fun i _ j => (hd _ (mem_map.mpr ⟨(i,j),mem_univ _,rfl⟩)).tail.norm) fun f => ?_
  obtain ⟨v,hv,hn,he⟩ := h f
  exact ⟨v,hv,hn,he,hd.cost c hl hv hn q⟩

theorem Labelled.holes {c : I × J ↪ Cell L H} {N n : ℕ} {t : Twist}
    (h : Labelled (ground L H t n) c X p) (hm : L*H = 3*N) (hn : n < N)
    (hd : Detects V (ground L H t n) ν l 1 (univ.map c) X) (hl : 1 ≤ l) (q b : ℕ) :
    (b:ℝ)/3 * (p*Fintype.card I) - Signal.fee b J * (3*l^q*demand V (ground L H t n) ν q) ≤
      3*((N-n:ℕ):ℝ)*log ((L:ℝ)*H) := by
  have he := (h.bound hd hl q b).trans (Nat.cast_le.mpr (ground_holes t hm hn) :
    (finrank ℂ (ground L H t n) : ℝ) ≤ (((L*H)^(3*(N-n)):ℕ):ℝ))
  have hf := log_le_log (exp_pos _) he
  rw [log_exp,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at hf
  exact hf

end FCI.Box
