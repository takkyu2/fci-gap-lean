module

public import FCI.AuxVacuum
public import FCI.MinimalLevel

/-!
# A local square inequality suffices on the unprojected Fock space

The distant normal-ordered term can be used once at the true minimum
and a second time at zero. In neither application is its sign discarded.
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock Level

def FarSquare (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (R γ : ℝ) :=
  ∀ v : Space L H, γ * aux t v + retained t R v ≤ ‖auxOp L H t v‖^2

def SquareBound (A m₀ : ℕ) (R γ : ℝ) :=
  ∀ m ≥ m₀, ∀ L H N [NeZero L] [NeZero H], Region A m L H N →
    ∀ t : Twist, FarSquare L H t R γ

variable {L H N A m₀ : ℕ} {a b s R γ K ε : ℝ}
  [NeZero L] [NeZero H] {t : Twist} {v : Space L H}

theorem aux_mixed (he : shiftedAux L H N s t v = (a:ℂ) • v) :
    ‖auxOp L H t v‖^2 + s * (⟪v,auxOp L H t (debt L H N v)⟫_ℂ).re = a*aux t v := by
  have hh := congrArg (fun u : Space L H => (⟪v,auxOp L H t u⟫_ℂ).re) he
  simp only [shiftedAux,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul] at hh
  rw [← aux_symm t v (auxOp L H t v)] at hh
  rw [← aux_energy,energy,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact hh

theorem FarSquare.separate (h : FarSquare L H t R γ) (hm : L*H = 3*N) (hl : 36 < L*H)
    (hs : 0 < s) (hd : ε+s*(K+2)+s ≤ γ)
    (hu : ∀ u : Cell L H, ∃ (J : Type) (_ : Fintype J) (T : Space L H → J → Space L H),
      Removal u R K ε T) :
    (∀ v : Space L H, 0 ≤ penalized N s t v) ∧
      (∀ v ∈ (ground L H t N)ᗮ, s*‖v‖^2 ≤ penalized N s t v) := by
  simp_rw [← shifted_energy]
  apply improve_min (shifted_symm s t) hs
  intro b hb a w hw hn
  by_cases hz : aux t w = 0
  · exact (aux_vacuum hm hl hs hw hn hz).imp_right Or.inl
  right; right
  have ht : 0 < aux t w := lt_of_le_of_ne (aux_nn t w) (Ne.symm hz)
  have hb' : ∀ v : Space L H, b*‖v‖^2 ≤ penalized N s t v := by
    simp_rw [← shifted_energy]
    exact hb
  apply le_of_mul_le_mul_right _ ht
  linarith only [h w,aux_mixed hw,lower_retained hu hs.le hb' w,
    mul_le_mul_of_nonneg_right hd ht.le]

theorem SquareBound.gap (h : SquareBound A m₀ R γ) (hR : 1 ≤ R) (hg : 0 < γ) :
    ∃ s > 0, AuxGap A m₀ s s := by
  obtain ⟨C,hC,hu⟩ := removal hR (show 0 < γ/2 by positivity)
  let s := γ/2/(C+3)
  have hs : 0 < s := by unfold s; positivity
  have he : γ/2+s*(C+2)+s ≤ γ := by
    have hh : s*(C+3) = γ/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh]
  refine ⟨s,hs,fun m hm L H N _ _ hw t => ?_⟩
  exact ((h m hm L H N hw t).separate hw.filling hw.large hs he hu).2

theorem SquareBound.o5 (h : SquareBound A m₀ R γ) (hR : 1 ≤ R) (hg : 0 < γ) :
    UniformO5 A := by
  obtain ⟨s,hs,he⟩ := h.gap hR hg
  exact (he.charge_bound hs hs).o5 (by positivity)

theorem SquareBound.physical (h : SquareBound A m₀ R γ) (hR : 1 ≤ R) (hg : 0 < γ) :
    ∃ μ > 0, ∃ δ > 0, ∃ m₁, ∀ m ≥ m₁, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      Region A m L H N → ∀ t : Twist,
        Cluster (parent L H t μ N) 0 δ ∧
        Cluster (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (parent L H t μ N)) 0 δ := by
  obtain ⟨s,hs,he⟩ := h.gap hR hg
  exact he.physical hs hs

end FCI.Box
