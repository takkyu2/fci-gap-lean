module

public import FCI.Bose.Spin.Selection
public import FCI.Bose.Spin.HoleRank
public import FCI.LabelledCost

/-!
# Counting packed signals in hard-core hole sectors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Signal

section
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
    (h : Labelled (ground L H t n) c X p) (hm : L*H = 2*N) (hn : n < N)
    (hd : Detects V (ground L H t n) ν l 1 (univ.map c) X) (hl : 1 ≤ l) (q b : ℕ) :
    (b:ℝ)/3 * (p*Fintype.card I) - Signal.fee b J * (3*l^q*demand V (ground L H t n) ν q) ≤
      3*((N-n:ℕ):ℝ)*log ((L:ℝ)*H) := by
  have he := (h.bound hd hl q b).trans (Nat.cast_le.mpr (ground_holes t hm hn) :
    (finrank ℂ (ground L H t n) : ℝ) ≤ (((L*H)^(3*(N-n)):ℕ):ℝ))
  have hf := log_le_log (exp_pos _) he
  rw [log_exp,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at hf
  exact hf
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] {p : ℝ}

theorem Labelled.rate {c : I × J ↪ Cell L H} {N n : ℕ} {t : Twist} {b q : ℕ} {a : ℝ}
    (h : Labelled (ground L H t n) c X p) (hm : L*H = 2*N) (hn : n < N)
    (hd : Detects V (ground L H t n) ν l 1 (univ.map c) X) (hl : 1 ≤ l)
    (hp : 0 < p) (hb : a * log ((L:ℝ)*H) ≤ b) (hb' : 1 ≤ b)
    (hj : 18*(2:ℝ)^b * (l^q*demand V (ground L H t n) ν q) ≤
      p*Fintype.card I*Fintype.card J) :
    a*p*Fintype.card I ≤ 18*((N-n:ℕ):ℝ) := by
  have ht : 1 < (L:ℝ)*H := by
    exact_mod_cast (show 1 < L*H by omega)
  have hr : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := (demand_bounds V (ground L H t n) ν q).1
  have he : Signal.fee b J * (3*l^q*demand V (ground L H t n) ν q) ≤
      p*Fintype.card I/6 := by
    rw [Signal.fee,div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [hj,mul_nonneg (pow_nonneg (by positivity : 0 ≤ l) q) hs]
  have hk : (1:ℝ) ≤ b := by exact_mod_cast hb'
  have hu := le_mul_of_one_le_left (by positivity : 0 ≤ p*Fintype.card I) hk
  have hf := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ p*Fintype.card I)
  apply le_of_mul_le_mul_right _ (log_pos ht)
  linarith only [he,hu,hf,h.holes hm hn hd hl q b]

/-- A dimension comparison after retaining at least half the original sites. -/
theorem Labelled.after_packing {c : I × J ↪ Cell L H} {N n : ℕ} {t : Twist}
    {b q : ℕ} {a D : ℝ}
    (h : Labelled (ground L H t n) c X p) (hm : L*H = 2*N) (hn : n < N)
    (hd : Detects V (ground L H t n) ν l 1 (univ.map c) X) (hl : 1 ≤ l)
    (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a) (hD : 1 ≤ D)
    (hb : a * log ((L:ℝ)*H) ≤ b) (hb' : 1 ≤ b)
    (hS : δ*demand V (ground L H t n) ν q*l^q ≤ 196*(D*l^20)^4*s.card)
    (hi : s.card ≤ 2*Fintype.card I)
    (hj : 7056*(2:ℝ)^b * (D*l^20)^4 ≤ δ*p*Fintype.card J) (hq : 80 ≤ q) :
    demand V (ground L H t n) ν q ≤ (7056*D^4/(a*p*δ))*((N-n:ℕ):ℝ) := by
  let K := demand V (ground L H t n) ν q
  have hK : 0 ≤ K := (demand_bounds ..).1
  have hn' : (s.card:ℝ) ≤ 2*Fintype.card I := by exact_mod_cast hi
  have hs : δ*K*l^q ≤ 392*(D*l^20)^4*Fintype.card I := by
    refine hS.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ (D*l^20)^4 by positivity)]
  have he : 18*(2:ℝ)^b * (l^q*K) ≤ p*Fintype.card I*Fintype.card J := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^b by positivity),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ (Fintype.card I:ℝ) by positivity)]
  have hr := h.rate hm hn hd hl hp hb hb' he
  have hf : δ*K ≤ 392*D^4*Fintype.card I := by
    apply le_of_mul_le_mul_right _ (pow_pos (show 0 < l by positivity) 80)
    have hl' := pow_le_pow_right₀ hl hq
    rw [mul_pow,← pow_mul] at hs
    exact (mul_le_mul_of_nonneg_left hl' (by positivity)).trans (by convert hs using 1; ring)
  change K ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ a*p by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ D^4 by positivity)]
end

end FCI.Bose.Spin
