module

public import FCI.CoherentMean

/-!
# A single length scale and prefactor for the two finite-rate statements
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

open Radius
variable {D N₁ C : ℝ}

variable {ζ : ℝ} (w : Filtering.Window (δ/2))

theorem model_local (p : HopRate) (hR : 2*(R₀:ℝ) ≤ D) (hs : s ≤ D)
    (hw : 2*(67*(16*D)) < (min L H:ℕ)) (hn : L*H = 3*N)
    (h : TwistedChange s ε E) (μ : ℝ) :
    ∃ Y₁, Localized D (localCost p μ ε) Y₁ ∧
      hamiltonian (physical L H N R₀ μ E) = total seamUnit Y₁ := by
  have he : 16*D/16 = D := by ring
  simpa only [he] using model_terms (R₀ := R₀) p (by rwa [he]) (by rwa [he]) hw hn h μ

theorem Scope.responses (h : Scope κ δ r M ℓ b ν D a ρ R₀ (min L H))
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ))
    (hδ : 0 < δ) (hu : 0 ≤ M) (hD : 1 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hs : OccupiedTriple N E S)
    (p : Bulk N E S hr M δ (exp (-b*(min L H:ℕ))) (ℓ*(min L H:ℕ)))
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hd : let m := ((min L H:ℕ):ℝ)
          exp (-(a/2)*m) + 144*exp (-b*m)*(extensive w κ (196*D^2*ν)*m^2)^6 ≤
            2*exp (-(min (a/2) b / 2)*m)) (t : Twist) :
    let e := exp (-(min (a/2) b / 2)*(min L H:ℕ))
    let C := simultaneous w D ν r M
    Deviation S e t ∧ ∀ η > (0:ℝ),
      (∀ u : (E t).IsSymmetric, ‖rateHall E t u η - equalHall S t‖ ≤ C*η^2) ∧
      (η ≤ 1 → ‖readout E S t η - (1/3:ℂ) • field S t‖ ≤ C*(η^2 + e/η^2)) := by
  have hc : 2*D < (min L H:ℕ) := by linarith only [hD,h.radius,h.clear]
  have hy' : Localized (ρ*(min L H:ℕ)/16) ν Y₁ :=
    ⟨fun x => (hy.disk x).enlarge h.radius,hy.norm⟩
  obtain ⟨_,hz⟩ := h.time
  have ht := hz.deviation hk h.large hδ hu h.inside h.clear hs p hy' he h.decay t
  have hh := half_lt_self (lt_min (half_pos ha) hb)
  have hp := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (hh.trans_le (min_le_left ..)).le) (Nat.cast_nonneg (α := ℝ) (min L H)))
  refine ⟨⟨ht.1.trans hp,ht.2.trans hp⟩,fun η hi => ⟨fun u => ?_,fun hj => ?_⟩⟩
  · exact p.mean_rate w hu hD hc hy he hs
      (ht.1.trans (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))) u hi
  exact (h.coherent w hk hδ hu hD hs p hy he hd t ⟨hi,hj⟩).trans
    (mul_le_mul_of_nonneg_right (simultaneous_le ..) (by positivity))

end Flux
end FCI.Box
