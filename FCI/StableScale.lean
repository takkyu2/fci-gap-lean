module

public import FCI.IslandLevels
public import FCI.Uniform

/-!
# Box-independent choices of the interaction strength and the stretched error
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

variable {K b δ F j w : ℝ}

theorem strength (hc : 0 ≤ C) (hf : 0 ≤ F) :
    ∃ j > 0, j ≤ 1 ∧ C*(8*(j*F)) ≤ 1/4 := by
  let u := 1+32*C*F
  have hu : 0 < u := by unfold u; positivity
  refine ⟨1/u,by positivity,(div_le_one hu).mpr (le_add_of_nonneg_right (by positivity)),?_⟩
  field_simp
  unfold u
  linarith

theorem large_errors (hk : 1 ≤ K) (hb : 0 < b) (hδ : 0 < δ) (hf : 0 ≤ F) :
    ∃ m₀ : ℕ, ∀ L H : ℕ, m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
      let w := √(min L H:ℕ)
      L*(H:ℝ)*(12*F*attenuation b w) ≤ attenuation (b/2) w ∧
      attenuation (b/2) w ≤ δ/128 := by
  have hx : ∀ᶠ y : ℝ in atTop, attenuation (b/2) y ≤ δ/128 :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -(b/2) < 0 by linarith))).eventually (ge_mem_nhds (by positivity))
  obtain ⟨y₀,hy⟩ := eventually_atTop.mp
    ((Mesh.poly_drop (K^2*(12*F)) 4 (show b/2 < b by linarith)).and hx)
  obtain ⟨m₀,hm⟩ := large_scale y₀
  refine ⟨m₀,fun L H hl hh => ?_⟩
  let w := √(min L H:ℕ)
  have hw : w^2 = (min L H:ℕ) := sq_sqrt (by positivity)
  obtain ⟨he,ht⟩ := hy w (hm _ hl)
  have hi := (aspect_sizes (L := L) (H := H) hk (show 0 ≤ w from sqrt_nonneg _) (by rwa [hw])).2
  refine ⟨?_,ht⟩
  refine (mul_le_mul_of_nonneg_right hi
    (mul_nonneg (by positivity : 0 ≤ 12*F) (attenuation_pos b w).le)).trans ?_
  exact le_trans (le_of_eq (by unfold attenuation; ring)) he

theorem HopRate.guided (p : HopRate) (hm : L*H = 3*N) (hs : 36 < L*H)
    (hd : 0 < δ) (hp : ParentLower L H N μ (2*δ))
    (f : Filtering.Window δ) (hj : 0 < j) (hj' : j ≤ 1)
    (hh : Readable (ground L H t N) (Radius.finalRate f.κ p.r (p.base μ)) a ε)
    (he : 0 ≤ η) (hl : η ≤ δ/128)
    (hi : L*(H:ℝ)*(12*(j*Radius.finalCost f p.r (p.base μ))*ε) ≤ η)
    {q : ℕ} (hC : C*(8*(j*Radius.finalCost f p.r (p.base μ))) ≤ 1/4)
    (ht : Relative (ground L H t N) t N μ a q C)
    {W : Op (Orb (Cell L H))} (hw : PathLocal p.pos j W) :
    Guided f p.pos N t (p.base μ) j a ε η
      (boundedOp (parent L H t μ N)) (boundedOp W) := by
  have hx := parent_floor hd hm hs hp t
  exact ⟨⟨p.physical hm t μ,hw.2,hx.self,hw.self,p.base_nn μ,hj.le,hj'⟩,
    hx,hh,he,by linarith,hi,C,q,hC,ht⟩

end FCI.Box
