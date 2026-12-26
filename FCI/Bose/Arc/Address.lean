module

public import FCI.Bose.Arc.Schedule
public import FCI.SparseAlternative
public import FCI.Bose.Spin.Labels

/-!
# Sending sparse spin tests to independently chosen addresses
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}
open Box.Motion (Chart candidates square grid_apart spacing spacing_sq expense from_count
  code_fee rateCost choose_spacing coverSize dyadic_box cover_pos per_site)

section
variable {r l : ℝ} {m D n N : ℕ} {w : Space L H}

def Sends (θ : Twist) (c : Cell L H) (s : Finset ι) (x : ι → Point)
    (e : s × Fin D ↪ Cell L H) (r l ε : ℝ) :=
  ∀ f : s → Fin D, ∃ U ∈ _root_.unitary (EndC L H),
    (∀ {n w}, w ∈ Bose.ground L H θ n → U w ∈ Bose.ground L H θ n) ∧
    ∀ i : s, ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
      Spin.SqrtTail (place c (x i.val)) 0 r l 1 A →
      |‖A w‖^2 - ‖translate θ (e (i,f i)-place c (x i.val)) A (U w)‖^2| ≤ ε

theorem Ready.send [NeZero D] (h : Ready L H θ B m r) (hf : Motion.Fits L H B)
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
    (hd : ∀ i ∈ s, Spin.Detector (Bose.ground L H θ N) (Bose.ground L H θ n) (place c (x i)) r l 1 (X i))
    (hw : w ∈ Bose.ground L H θ n) (hn : ‖w‖ = 1)
    (hs : ∀ i ∈ s, p+ε ≤ ‖X i w‖^2) :
    ∃ Y : Cell L H → EndC L H,
      Spin.Detects (Bose.ground L H θ N) (Bose.ground L H θ n) r l 1 (univ.map e) Y ∧
      Spin.Labelled (Bose.ground L H θ n) e Y p := by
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
end

end FCI.Bose.Canonical.Arc
