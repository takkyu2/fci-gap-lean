module

public import FCI.DyadicBox
public import FCI.SignalSelection

/-!
# Placing independent letters in one chart of the physical torus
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

variable {θ} {R δ l r K A : ℝ} {N n m M j q : ℕ}
  {S : Finset (Cell L H)} {X : Cell L H → EndC L H} {w : Space L H}

def spacing (b : ℕ) := 2*(b:ℝ)^320

theorem spacing_sq (b : ℕ) : 4*((b^640:ℕ):ℝ) ≤ spacing b ^2 := by
  rw [spacing,mul_pow,← pow_mul,Nat.cast_pow]
  norm_num

theorem choose_spacing (m : ℕ) (h : 0 < δ) (R₀ : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ {l : ℝ} {B : ℕ}, 1 ≤ l → l^2048 ≤ B → A^2 ≤ B →
    ∃ b : ℕ, m ≤ b ∧ (m:ℝ)*l ≤ b ∧ b ≤ B ∧ (b:ℝ) ≤ A*l ∧ 512*l ≤ b ∧ 3/(b:ℝ) ≤ δ/8 ∧
      R₀ ≤ spacing b ∧ 4*l ≤ spacing b := by
  let a := max (m:ℝ) (max (24/δ) (max R₀ 512))
  have ha : m ≤ a ∧ 24/δ ≤ a ∧ R₀ ≤ a ∧ 512 ≤ a := by
    unfold a
    exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
      (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))⟩
  refine ⟨a+1,by linarith [ha.2.2.2],?_⟩
  intro l B hl hs hB
  let b := ⌈a*l⌉₊
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
  have h₅ : 0 < a := by linarith
  have hu : (b:ℝ) ≤ (a+1)*l := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a*l)).le.trans
    (by linarith)
  have hl' : a*l ≤ b := Nat.le_ceil _
  have hb := (le_mul_of_one_le_right h₅.le hl).trans hl'
  have hv : (1:ℝ) ≤ b := by linarith
  have ht := (mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ l)).trans hl'
  have hg : (b:ℝ) ≤ spacing b := by
    have := le_self_pow₀ hv (by decide : (320:ℕ) ≠ 0)
    unfold spacing; linarith
  refine ⟨b,Nat.cast_le.mp (h₁.trans hb),(mul_le_mul_of_nonneg_right h₁ (by linarith)).trans hl',?_,hu,ht,?_,h₃.trans (hb.trans hg),by linarith⟩
  · have hs' := (pow_le_pow_right₀ hl (by decide : 2 ≤ 2048)).trans hs
    apply (Nat.cast_le (α := ℝ)).mp
    refine hu.trans (le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) ?_)
    rw [mul_pow,sq (B:ℝ)]
    exact mul_le_mul hB hs' (sq_nonneg _) (by positivity)
  · have ht' := (div_le_iff₀ h).mp (h₂.trans hb)
    rw [div_le_iff₀ (by linarith : 0 < (b:ℝ))]
    linarith

theorem Ready.sparse {D : ℕ} [NeZero D] (h : Ready L H θ B m r)
    (hf : Chart L H M B) (hp : 0 < M) (hm : 32768 ≤ m) (hu : m ≤ b) (hb : b ≤ B)
    (hl : 512*l ≤ b) (he : 3/(b:ℝ) ≤ δ/8) (hd : D ≤ B^10)
    (hv : Spots (ground L H θ N) (ground L H θ n) r l (spacing b) δ S X w)
    (hs : S.card ≤ B^1664) :
    ∃ T ⊆ S, S.card ≤ 2*(M*M)*T.card ∧ ∃ e : T × Fin D ↪ Cell L H, ∃ Y : Cell L H → EndC L H,
      Detects (ground L H θ N) (ground L H θ n) r l 1 (univ.map e) Y ∧
      Labelled (ground L H θ n) e Y (δ/8) := by
  classical
  obtain ⟨t,ht,hk,c,y,hy⟩ := square hp (pow_pos hf.pos _) hf.cover S
  have ha : Apart (b^640) t y := grid_apart (c := c) (fun i hi => (hy i hi).2)
    (hv.apart.mono ht) (by unfold spacing; positivity) (spacing_sq b)
  obtain ⟨T,hT,hT',e,he'⟩ := h.send hf.toFits hm hu hb hl hd ((card_le_card ht).trans hs)
    (fun i hi => (hy i hi).1) ha c
  refine ⟨T,hT.trans ht,hk.trans ((Nat.mul_le_mul_left _ hT').trans_eq (by ring)),e,?_⟩
  exact he'.label (X := X) (fun i hi => by rw [(hy i (hT hi)).2]; exact hv.family i (ht (hT hi)))
    hv.mem hv.norm fun i hi => by linarith only [he,hv.hit i (ht (hT hi))]

end Motion
end FCI.Box
