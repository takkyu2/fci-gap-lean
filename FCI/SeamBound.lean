module

public import FCI.SeamPeriod

/-!
# The polynomial charge budget in the spectral response estimate
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

theorem Control.deviation (h : Control δ r M ρ b a m n) (hK : (max L H:ℕ) ≤ κ*m) (hm : 1 ≤ m)
    (hd : 0 < δ) (hu : 0 ≤ M) (hℓ : 3*(ρ*m) ≤ ℓ) (hw : 2*(67*(ρ*m)) < (min L H:ℕ))
    (hs : OccupiedTriple N E S) (p : Bulk N E S hr M δ (exp (-b*m)) ℓ)
    (hy : Localized (ρ*m/16) ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hx : 16*(600*(factor κ r ρ δ ν*m^4)^8*exp (-a*m)) ≤ η) :
    ∀ t, Deviation S η t := by
  have hv : 0 ≤ ν := (norm_nonneg _).trans (hy.norm 0)
  obtain ⟨hb,hc⟩ := cover h hK hm hd hr hv
  have hp := h.phase p hℓ hu hd
  rw [he] at hp
  have hw' := seam_flat hy hp.radius hw hc
  have hi := current_cost hv hc
  have hz := pointwise p.smooth p.mean hp hw' hb (seam_current hy (Or.inl rfl) hi)
    (seam_current hy (Or.inr rfl) hi)
  exact all_twists hs (fun t ht => ⟨(hz t ht).1.trans hx,(hz t ht).2.trans hx⟩)

/-- Common scales for radius, time and strength bounds. -/
structure Scope (κ δ r M ℓ b ν s a ρ : ℝ) (R₀ m : ℕ) : Prop where
  large : 1 ≤ (m:ℝ)
  inside : 3*(ρ*m) ≤ ℓ*m
  clear : 2*(67*(ρ*m)) < (m:ℝ)
  range : 2*(R₀:ℝ) ≤ ρ*m/16
  radius : s ≤ ρ*m/16
  decay : 16*(600*(factor κ r ρ δ ν*m^4)^8*exp (-a*m)) ≤ exp (-(a/2)*m)
  time : ∃ n, Control δ r M ρ b a m n

theorem scope (hδ : 0 < δ) (h : 0 < r) (hu : 0 ≤ M) (hℓ : 0 < ℓ) (hb : 0 < b) (κ : ℝ) :
    ∃ a > 0, ∃ ρ > 0, ∀ (ν s : ℝ) (R₀ : ℕ), ∀ᶠ m : ℕ in atTop, Scope κ δ r M ℓ b ν s a ρ R₀ m := by
  let ρ := min (ℓ/4) (1/512)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨a,ha,ht⟩ := controls h hu hδ hρ hb
  refine ⟨a,ha,ρ,hρ,fun ν s R₀ => ?_⟩
  have hw : ρ ≤ 1/512 := min_le_right ..
  have hl : 3*ρ ≤ ℓ := by linarith [show ρ ≤ ℓ/4 from min_le_left ..]
  have hz := error_drop ha (factor κ r ρ δ ν)
  have he : ∀ᶠ m : ℝ in atTop, 1 ≤ m ∧ 2*(R₀:ℝ) ≤ ρ*m/16 ∧ s ≤ ρ*m/16 := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (32*R₀/ρ),
      eventually_ge_atTop (16*s/ρ)] with m h1 h2 h3
    rw [div_le_iff₀ hρ] at h2 h3
    exact ⟨h1,by linarith,by linarith⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (he.and (hz.and ht))] with m hm
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := hm
  refine ⟨h₁,?_,?_,h₂,h₃,h₄,h₅⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  linarith only [h₁,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) m)]

end Flux
end FCI.Box
