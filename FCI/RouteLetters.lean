module

public import FCI.Ready
public import FCI.Addresses

/-!
# An embedding of the labelled candidate positions with uniform response
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {θ} {r l : ℝ} {m D n N : ℕ} {w : Space L H}

theorem candidates (hf : Fits L H B) (hb : 32768 ≤ B) (hd : D ≤ B^10)
    (hy : ∀ i ∈ s, InBox (Routing.span B) (y i)) (ha : Apart (B^40) s y)
    (c : Cell L H) :
    ∃ e : s × Fin D ↪ Cell L H, ∀ i j, e (i,j) = place c (addr (y i.val) j.val) := by
  let a (q : s × Fin D) := addr (y q.1.val) q.2.val
  have h (q) : InBox (side B) (a q) := addr_small hf.pos (q.2.isLt.le.trans hd) (hy _ q.1.property)
  exact ⟨⟨fun q => place c (a q),fun i j he => addr_inj hb hd ha (hf.inject (h i) (h j) he)⟩,
    fun _ _ => rfl⟩

def Sends (θ : Twist) (c : Cell L H) (s : Finset ι) (x : ι → Point)
    (e : s × Fin D ↪ Cell L H) (r l ε : ℝ) :=
  ∀ f : s → Fin D, ∃ U ∈ _root_.unitary (EndC L H),
    (∀ {n w}, w ∈ ground L H θ n → U w ∈ ground L H θ n) ∧
    ∀ i : s, ∀ {n w}, w ∈ ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
      SqrtTail (place c (x i.val)) 0 r l 1 A →
      |‖A w‖^2 - ‖translate θ (e (i,f i)-place c (x i.val)) A (U w)‖^2| ≤ ε

theorem Ready.send [NeZero D] (h : Ready L H θ B m r) (hf : Fits L H B)
    (hm : 32768 ≤ m) (hu : m ≤ b) (hb : b ≤ B) (hl : 512*l ≤ b)
    (hd : D ≤ B^10) (hs : s.card ≤ B^1664) (hx : ∀ i ∈ s, InBox (B^1024) (x i))
    (ha : Apart (b^640) s x) (c : Cell L H) :
    ∃ t ⊆ s, s.card ≤ 2*t.card ∧
      ∃ e : t × Fin D ↪ Cell L H, Sends θ c t x e r l (3/(b:ℝ)) := by
  classical
  have h₁ := hm.trans hu
  have h₂ := h₁.trans hb
  obtain ⟨t,ht,hc,p,y,hw,hy,ha',hp,he⟩ := Routing.packing h₁ hb hs hx ha
  obtain ⟨e,he'⟩ := candidates hf h₂ hd hy ha' c
  refine ⟨t,ht,hc,e,?_⟩
  intro f
  let g : ι → Fin D := fun i => if hi : i ∈ t then f ⟨i,hi⟩ else 0
  have hg (i : t) : g i.val = f i := by simp [g]
  have hz (i : ι) (hi : i ∈ t) : InBox (side B) (addr (y i) (g i).val) :=
    addr_small hf.pos ((g i).isLt.le.trans hd) (hy _ hi)
  have hb' : ∀ a ∈ p++List.replicate D B, m ≤ a ∧ a ≤ B ∧ 512*l ≤ a := by
    intro a hk
    have hq : b ≤ a ∧ a ≤ B := by
      rcases List.mem_append.mp hk with hk|hk
      · exact hp a hk
      · rw [(List.mem_replicate.mp hk).2]; exact ⟨hb,le_rfl⟩
    exact ⟨hu.trans hq.1,hq.2,hl.trans (Nat.cast_le.mpr hq.1)⟩
  obtain ⟨U,hU,hu',hw'⟩ := h.walk (hw.append (Walk.address h₂ hd ha' g)) hb' hz c
  refine ⟨U,hU,hu',?_⟩
  intro i n w hw hn A hA
  have ht' := hw' i.val i.property hw hn _ hA
  dsimp only at ht'
  rw [hg,← he',spend_append] at ht'
  have h₃ : 1/(B:ℝ) ≤ 1/b := by
    have : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    gcongr
  refine ht'.trans ((add_le_add he ((addr_cost h₂ hd).trans h₃)).trans_eq ?_)
  ring

theorem Sends.label {ε p : ℝ} {e : s × Fin D ↪ Cell L H} {X : ι → EndC L H}
    (h : Sends θ c s x e r l ε)
    (hd : ∀ i ∈ s, Detector (ground L H θ N) (ground L H θ n) (place c (x i)) r l 1 (X i))
    (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1)
    (hs : ∀ i ∈ s, p+ε ≤ ‖X i w‖^2) :
    ∃ Y : Cell L H → EndC L H,
      Detects (ground L H θ N) (ground L H θ n) r l 1 (univ.map e) Y ∧
      Labelled (ground L H θ n) e Y p := by
  let Z (q : s × Fin D) := translate θ (e q-place c (x q.1.val)) (X q.1.val)
  let Y := Function.extend e Z (fun _ => 0)
  have he (q : s × Fin D) : Y (e q) = Z q := e.injective.extend_apply ..
  refine ⟨Y,?_,?_⟩
  · intro i hi
    obtain ⟨q,_,rfl⟩ := mem_map.mp hi
    rw [he]
    have ht := shift_signal (represents θ (e q-place c (x q.1.val))) (hd _ q.1.property)
    rw [add_sub_cancel] at ht
    exact ht
  · intro f
    obtain ⟨U,hu,hk,ht⟩ := h f
    refine ⟨U w,hk hw,(unit_vec hu _).trans hn,?_⟩
    have h₁ : p*(Fintype.card s:ℝ) = ∑ _i : s, p := by simp [mul_comm]
    rw [h₁]
    refine sum_le_sum fun i _ => ?_
    rw [he]
    change p ≤ ‖translate θ (e (i,f i)-place c (x i.val)) (X i.val) (U w)‖^2
    have h₂ := (abs_le.mp (ht i hw hn _ (hd _ i.property).tail)).2
    linarith only [h₂,hs i.val i.property]

end Motion
end FCI.Box
