module

public import FCI.Bose.Spin.FullCost
public import FCI.Bose.Spin.EqualRate

/-!
# Positive-rate estimates for a threaded local hard-core current
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)
open Box.Flux (unitHall rotation_periodic period_cell factor cover current_cost Scope scope)
open Box.Flux (act_star axis_bound Edge crossed coneCost coneBase currentPiece piece_ne current_along
    cross_decay cross_sum orbit_cross crossCost extensive extensive_one extensive_card derivative
    actual actual_eq readout size_drop coherentCost coherent_pos simultaneous simultaneous_le unit_norm)

section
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

theorem Bulk.rate (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hm : 1 ≤ m)
    (hK : (max L H:ℕ) ≤ κ*m) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ)) (hd : D ≤ ℓ)
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (ht : Deviation S ζ t) (hi : η ∈ Set.Ioc (0:ℝ) 1) :
    ‖readout E S t η - (1/2:ℂ) • field S t‖ ≤
      Switch.factor w (crossCost w D (196*D^2*ν) r M)*η^2 +
        (ζ + 144*ε*(extensive w κ (196*D^2*ν) * m^2)^6)/η^2 := by
  obtain ⟨V,hv,hn⟩ := p.band t
  have h := p.currents w hu hm hK hD hc hd hy he hn
  have hx := p.variation dx t
  have hz := p.variation dy t
  have hp := ht.2
  rw [hv] at hx hz hp
  rw [readout,hv,actual_eq,actual_eq,
    ← show hamiltonian E t = Box.Flux.hamiltonian E t from rfl,Switch.change_sign (p.self t) hi.1]
  exact currents_rate h hn.gap hi.1 hi.2 hx hz hp
end

section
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

theorem scope_coherent (h : Scope κ δ r M ℓ b ν D a ρ R₀ (min L H))
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ))
    (hδ : 0 < δ) (hu : 0 ≤ M) (hD : 1 ≤ D)
    (hs : Short.OccupiedPair N E S)
    (p : Bulk N E S hr M δ (exp (-b*(min L H:ℕ))) (ℓ*(min L H:ℕ)))
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hd : let m := ((min L H:ℕ):ℝ)
          exp (-(a/2)*m) + 144*exp (-b*m)*(extensive w κ (196*D^2*ν)*m^2)^6 ≤
            2*exp (-(min (a/2) b / 2)*m))
    (t : Twist) (hi : η ∈ Set.Ioc (0:ℝ) 1) :
    ‖readout E S t η - (1/2:ℂ) • field S t‖ ≤ coherentCost w D ν r M *
      (η^2 + exp (-(min (a/2) b / 2)*(min L H:ℕ))/η^2) := by
  have hc : 2*D < (min L H:ℕ) := by linarith only [hD,h.radius,h.clear]
  have hl : D ≤ ℓ*(min L H:ℕ) := by linarith only [hD,h.radius,h.inside]
  have hy' : Localized (ρ*(min L H:ℕ)/16) ν Y₁ :=
    ⟨fun x => (hy.disk x).enlarge h.radius,hy.norm⟩
  obtain ⟨_,hz⟩ := h.time
  have ht := control_deviation hz hk h.large hδ hu h.inside h.clear hs p hy' he h.decay t
  refine (p.rate w hu h.large hk hD hc hl hy he ht hi).trans ?_
  rw [mul_add,← mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) ?_
  exact div_le_div_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)) (sq_nonneg _)
end

section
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

theorem Bulk.mean_rate (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hD : 1 ≤ D)
    (hc : 2*D < (min L H:ℕ)) (hy : Localized D ν Y₁)
    (he : hamiltonian E = total seamUnit Y₁) (hs : Short.OccupiedPair N E S)
    (ht : ‖Bose.equalHall S t-1/2‖ ≤ 1) (ha : (E t).IsSymmetric) (hi : 0 < η) :
    ‖Short.pairRate E t ha η - Bose.equalHall S t‖ ≤ simultaneous w D ν r M * η^2 := by
  obtain ⟨V,hv,hn⟩ := p.band t
  have hx := p.variation dx t
  have hz := p.variation dy t
  rw [hv] at hx hz
  rw [rotation_eq,hv] at ht
  have h := current_growth w (p.budget t) hu (p.self t) hD hc hy t
  rw [← p.derivative_eq he,← p.derivative_eq he] at h
  have hr : Short.pairRate E t ha η = tr2 (readout E S t η) := rate_trace hs t ha hi
  rw [hr,readout,actual_eq,actual_eq,
    ← show hamiltonian E t = Box.Flux.hamiltonian E t from rfl,Switch.change_sign (p.self t) hi,rotation_eq,hv]
  refine (trace_all w hn.gap hi hn.rank h hx hz ht).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (le_max_left ..) le_rfl) (sq_nonneg _)
end

section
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

theorem model_local (p : Short.Rate) (hR : 2*(R₀:ℝ) ≤ D) (hs : s ≤ D)
    (hw : 2*(67*(16*D)) < (min L H:ℕ)) (hn : L*H = 2*N)
    (h : ThreadedChange s ε E) (μ : ℝ) :
    ∃ Y₁, Localized D (localCost p μ ε) Y₁ ∧
      hamiltonian (physical L H N R₀ μ E) = total seamUnit Y₁ := by
  have he : 16*D/16 = D := by ring
  simpa only [he] using model_terms (R₀ := R₀) p (by rwa [he]) (by rwa [he]) hw hn h μ

theorem scope_responses (h : Scope κ δ r M ℓ b ν D a ρ R₀ (min L H))
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ))
    (hδ : 0 < δ) (hu : 0 ≤ M) (hD : 1 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hs : Short.OccupiedPair N E S)
    (p : Bulk N E S hr M δ (exp (-b*(min L H:ℕ))) (ℓ*(min L H:ℕ)))
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hd : let m := ((min L H:ℕ):ℝ)
          exp (-(a/2)*m) + 144*exp (-b*m)*(extensive w κ (196*D^2*ν)*m^2)^6 ≤
            2*exp (-(min (a/2) b / 2)*m)) (t : Twist) :
    let e := exp (-(min (a/2) b / 2)*(min L H:ℕ))
    let C := simultaneous w D ν r M
    Deviation S e t ∧ ∀ η > (0:ℝ),
      (∀ u : (E t).IsSymmetric, ‖Short.pairRate E t u η - Bose.equalHall S t‖ ≤ C*η^2) ∧
      (η ≤ 1 → ‖readout E S t η - (1/2:ℂ) • field S t‖ ≤ C*(η^2 + e/η^2)) := by
  have hc : 2*D < (min L H:ℕ) := by linarith only [hD,h.radius,h.clear]
  have hy' : Localized (ρ*(min L H:ℕ)/16) ν Y₁ :=
    ⟨fun x => (hy.disk x).enlarge h.radius,hy.norm⟩
  obtain ⟨_,hz⟩ := h.time
  have ht := control_deviation hz hk h.large hδ hu h.inside h.clear hs p hy' he h.decay t
  have hh := half_lt_self (lt_min (half_pos ha) hb)
  have hp := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (hh.trans_le (min_le_left ..)).le) (Nat.cast_nonneg (α := ℝ) (min L H)))
  refine ⟨⟨ht.1.trans hp,ht.2.trans hp⟩,fun η hi => ⟨fun u => ?_,fun hj => ?_⟩⟩
  · exact p.mean_rate w hu hD hc hy he hs
      (ht.1.trans (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))) u hi
  exact (scope_coherent w h hk hδ hu hD hs p hy he hd t ⟨hi,hj⟩).trans
    (mul_le_mul_of_nonneg_right (simultaneous_le ..) (by positivity))
end

end Response

end FCI.Bose.Spin
