module

public import FCI.SparseMove

/-!
# Recovering a bound linear in the number of holes from the sparse code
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

def expense (A : ℝ) (M : ℕ) (δ : ℝ) := 196*16*A^1280*(2*(M:ℝ)*M)/δ

def rateCost (A : ℝ) (M : ℕ) (δ : ℝ) := 302400*expense A M δ/δ

theorem from_count {v k : ℝ} (hd : 0 < δ) (hl : 1 ≤ l) (hb : (b:ℝ) ≤ A*l)
    (hc : δ*v*l^q ≤ 196*(spacing b)^4*k) {t : ℝ} (hk : 0 ≤ k)
    (ht : k ≤ 2*((M:ℝ)*M)*t) :
    l^q*v ≤ expense A M δ*l^1280*t := by
  have he : (spacing b)^4 ≤ 16*A^1280*l^1280 := by
    unfold spacing
    rw [mul_pow,← pow_mul]
    norm_num
    convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 1280)
      (by norm_num : (0:ℝ) ≤ 16) using 1
    rw [mul_pow,mul_assoc]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 196)) ht hk
    (show 0 ≤ 196*(16*A^1280*l^1280) by positivity)
  unfold expense
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [hc,hh]

theorem code_fee {v t g : ℝ} (hd : 0 < δ) (hl : 1 ≤ l) (hb : (1:ℝ) ≤ B)
    (hs : l^2048 ≤ B) (ht : 0 ≤ t)
    (hg : 144*g/δ ≤ B) (h : l^q*v ≤ g*l^1280*t) :
    18*(B:ℝ)*(l^q*v) ≤ δ/8*t*(B:ℝ)^10 := by
  have hu := (div_le_iff₀ hd).mp hg
  have he := (pow_le_pow_right₀ hl (by decide : 1280 ≤ 2048)).trans hs
  calc
    _ ≤ 18*(B:ℝ)*(g*l^1280*t) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ δ/8*t*((B:ℝ)^2*l^1280) := by
      linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (B:ℝ)*l^1280*t by positivity)]
    _ ≤ δ/8*t*((B:ℝ)^2*B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ]
      gcongr; norm_num

theorem Ready.count (h : Ready L H θ B m r) (hf : Chart L H M B) (hj : B = 2^j)
    (hp : 0 < M) (hm : 32768 ≤ m) (hu : m ≤ b) (hb : b ≤ B) (hl' : 512*l ≤ b)
    (he : 3/(b:ℝ) ≤ δ/8) (hd : 0 < δ) (hl : 1 ≤ l)
    (hA : 1 ≤ A) (ha : (b:ℝ) ≤ A*l) (hg : 144*expense A M δ/δ ≤ B)
    (hq : 1280 ≤ q) (hlB : l^2048 ≤ B)
    (hv : Spots (ground L H θ N) (ground L H θ n) r l (spacing b) δ S X w)
    (hs : S.card ≤ B^1664) (hN : L*H = 3*N) (hn : n < N)
    (hc : δ*demand (ground L H θ N) (ground L H θ n) r q*l^q ≤ 196*(spacing b)^4*S.card) :
    demand (ground L H θ N) (ground L H θ n) r q ≤ rateCost A M δ*(N-(n:ℝ)) := by
  let v := demand (ground L H θ N) (ground L H θ n) r q
  have h₀ : 0 ≤ v := (demand_bounds ..).1
  have hb₁ : (1:ℝ) ≤ B := by exact_mod_cast hf.pos
  let : NeZero (B^10) := ⟨(pow_pos hf.pos 10).ne'⟩
  obtain ⟨T,_,ht,e,Y,hd',hY⟩ := h.sparse hf hp hm hu hb hl' he (le_refl _) hv hs
  have ht' : (S.card:ℝ) ≤ 2*((M:ℝ)*M)*Fintype.card T := by
    rw [Fintype.card_coe]
    exact_mod_cast ht
  have hz : l^q*v ≤ expense A M δ*l^1280*Fintype.card T :=
    from_count hd hl ha hc (Nat.cast_nonneg _) ht'
  have he' := code_fee hd hl hb₁ hlB (Nat.cast_nonneg _) hg hz
  obtain ⟨hj₁,hj₂⟩ := Chart.info (hj ▸ hf : Chart L H M (2^j))
  have hr := hY.rate hN hn hd' hl (by positivity) hj₂ hj₁ (q := q) (by
    rw [Fintype.card_fin,Nat.cast_pow]
    rw [show (2:ℝ)^j = B by exact_mod_cast hj.symm]
    exact he')
  have hk : v ≤ expense A M δ*Fintype.card T := by
    apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < l) 1280)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hq) h₀).trans
      (hz.trans_eq (by ring))
  rw [Nat.cast_sub hn.le] at hr
  change v ≤ _
  unfold rateCost
  have hp' : 0 ≤ expense A M δ := by unfold expense; positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hk hd.le,mul_le_mul_of_nonneg_right hr hp']

end Motion
end FCI.Box
