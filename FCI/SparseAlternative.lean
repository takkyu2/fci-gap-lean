module

public import FCI.SparseCost
public import FCI.DemandBound

/-!
# Reduction of the volume-independent detector bound to dense configurations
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

abbrev score (L H : ℕ) [NeZero L] [NeZero H] (N n : ℕ) (θ : Twist) (r : ℝ) (q : ℕ) :=
  demand (ground L H θ N) (ground L H θ n) r q

structure Many (L H : ℕ) [NeZero L] [NeZero H] (N n : ℕ) (θ : Twist) (r δ : ℝ)
    (B m b : ℕ) (l : ℝ) (S : Finset (Cell L H)) (X : Cell L H → EndC L H)
    (w : Space L H) : Prop where
  one : 1 ≤ l
  slow : l^2048 ≤ B
  start : (m:ℝ)*l ≤ b
  stop : b ≤ B
  spots : Spots (ground L H θ N) (ground L H θ n) r l (spacing b) δ S X w
  count : B^1664 < S.card

theorem per_site {v k : ℝ} (hd : 0 < δ) (hl : 1 ≤ l) (hq : 1280+16 ≤ q)
    (ha : (b:ℝ) ≤ A*l) (hp : 0 ≤ v) (hk : 0 ≤ k)
    (hc : δ*v*l^q ≤ 196*(spacing b)^4*k) :
    v*l^16 ≤ expense A 1 δ*k := by
  have he := from_count (M := 1) (t := k) hd hl ha hc hk (by push_cast; linarith)
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < l) 1280)
  have ht := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hq) hp).trans he
  rw [pow_add] at ht
  linarith only [ht]

theorem sparse_alternative (hk : 1 ≤ K) (hr : 0 < r) (hq : 2048*2051 ≤ q) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, ∀ m : ℕ, ∃ C ≥ (1:ℝ), ∀ T : ℕ, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
    L*H = 3*N → ∀ θ n, n < N →
    score L H N n θ r q ≤ C*(N-(n:ℝ)) ∨
      ∃ B ≥ T, Chart L H (coverSize K) B ∧
      ∃ b l S X w, Many L H N n θ r δ B m b l S X w ∧
        (∃ j : ℕ, B = 2^j) ∧ score L H N n θ r q*l^16 ≤ C*S.card := by
  obtain ⟨δ,hd,R₀,_,spots⟩ := strong_sites hr q
  obtain ⟨u,hu,move⟩ := uniform_motion hk hr
  refine ⟨δ,hd,fun m => ?_⟩
  obtain ⟨A,hA,hstep⟩ := choose_spacing (u+m) hd.1 R₀
  let M := coverSize K
  let C := max 1 (max (expense A 1 δ) (rateCost A M δ))
  have hc : 1 ≤ C := le_max_left ..
  have hc' : expense A 1 δ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hc'' : rateCost A M δ ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hc,fun T => ?_⟩
  obtain ⟨m₀,hbox⟩ := dyadic_box K (T+⌈A^2⌉₊+⌈144*expense A M δ/δ⌉₊)
  refine ⟨m₀,?_⟩
  intro L H N _ _ hlo hK hN θ n hn
  let v := score L H N n θ r q
  have hh : 1 ≤ (N:ℝ)-n := by
    have : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
    linarith
  by_cases hv : v ≤ 1
  · exact Or.inl (hv.trans (one_le_mul_of_one_le_of_one_le hc hh))
  have h₀ := lt_of_not_ge hv
  obtain ⟨j,hj,hf⟩ := hbox hlo hK
  let B := (2:ℕ)^j
  change T+_+_ ≤ B at hj
  have ha : A^2 ≤ (B:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hg : 144*expense A M δ/δ ≤ (B:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hv' : 0 < v := zero_lt_one.trans h₀
  obtain ⟨l,hl,hs,choose⟩ := spots _ _ hv'
  have hslow : l^2048 ≤ (B:ℝ) := hf.slow hl hq
    ((le_mul_of_one_le_left (by positivity) h₀.le).trans hs)
  obtain ⟨b,hb,hstart,hstop,hb',hl',he,hr₀,h₄⟩ := hstep hl hslow ha
  obtain ⟨S,X,w,hse,hcount⟩ := choose _ hr₀ h₄
  have hq' : 1280 ≤ q := by omega
  by_cases hS : S.card ≤ B^1664
  · have hm : Ready L H θ B u r := move L H B (by omega) hf.toFits hK θ
    have h := hm.count hf rfl (cover_pos hk) hu (by omega) hstop hl' he hd.1 hl hA hb' hg
      hq' hslow hse hS hN hn hcount
    exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hc'' (by linarith)))
  refine Or.inr ⟨B,by omega,hf,b,l,S,X,w,
    ⟨hl,hslow,?_,hstop,hse,not_le.mp hS⟩,⟨j,rfl⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left m u))
      (by linarith : 0 ≤ l)).trans hstart
  · exact (per_site hd.1 hl (by omega) hb' hv'.le (Nat.cast_nonneg _) hcount).trans
      (mul_le_mul_of_nonneg_right hc' (by positivity))

end Motion
end FCI.Box
