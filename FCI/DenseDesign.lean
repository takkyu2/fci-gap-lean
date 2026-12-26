module

public import FCI.DenseCooling

/-!
# Constants chosen before the torus and before the multiscale routing
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}

structure Design (r δ : ℝ) where
  R : Resources
  τ : ℝ
  pos : 0 < τ
  threshold : 768*τ = δ/4
  c : ℝ
  one : 1 ≤ c
  localize : ∀ l ≥ (1:ℝ), 3*attenuation r (c*l-l) ≤ δ/16
  a : ℝ
  scale : Stretches R.P a
  u : ℕ
  large : 32768 ≤ u
  guarded : ∀ {D W : ℕ} [NeZero D], u ≤ W → Motion.Fits D D (W^2) →
    Guarded D D 0 (W^2) u R.P.ν
  m : ℕ
  start : u ≤ m
  motion : 512*a*c ≤ m
  charge : 6/τ^2 ≤ m
  T : ℕ
  size : R.m₀ ≤ T
  entropy : 36/τ^2 ≤ T
  delay : 4*R.P.shift ≤ T
  bath : ∀ {W D J : ℕ} [NeZero D], T ≤ W → W^2 ≤ D → D*D = 3*J →
    ∃ p : Pulse (Space D D), Bath R W J τ p
  guards : ∀ W ≥ T, ratePrice τ*(W:ℝ)^2*guardLoss R.P W ≤ τ

theorem design (hr : 0 < r) (hd : 0 < δ) : Nonempty (Design r δ) := by
  obtain ⟨R⟩ := resources
  let τ := δ/3072
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨c,hc,he⟩ := range_choice hr hd
  obtain ⟨a,ha⟩ := stretch R.P
  obtain ⟨u,hu,hg⟩ := uniform_guarded (K := 1) le_rfl R.P.decay
  obtain ⟨m,hm⟩ := exists_nat_ge (max (512*a*c) (6/τ^2))
  obtain ⟨m₁,h₁⟩ := uniform_bath R ht
  obtain ⟨m₂,h₂⟩ := guard_size R.P (ratePrice τ) ht
  obtain ⟨m₃,h₃⟩ := exists_nat_ge (max (36/τ^2) (4*R.P.shift))
  let T := R.m₀+m₁+m₂+m₃
  have hm' : (m:ℝ) ≤ ((u+m:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have ht' : (m₃:ℝ) ≤ T := Nat.cast_le.mpr (by unfold T; omega)
  refine ⟨R,τ,ht,by unfold τ; ring,c,hc,he,a,ha,u,hu,?_,u+m,by omega,
    (le_of_max_le_left hm).trans hm',(le_of_max_le_right hm).trans hm',T,by unfold T; omega,
    (le_of_max_le_left h₃).trans ht',(le_of_max_le_right h₃).trans ht',?_,?_⟩
  · intro D W _ h hf
    exact hg D D (W^2) (h.trans (le_self_pow₀ (by omega) (by decide))) hf (by simp) 0
  · exact fun {_ _ _} _ hW hD hJ => h₁ (by unfold T at hW; omega) hD hJ
  · exact fun W hW => h₂ W (by unfold T at hW; omega)

end FCI.Box.Dense
