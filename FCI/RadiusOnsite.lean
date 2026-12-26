module

public import FCI.RadiusDecay

/-!
# Arbitrary onsite rotations incur no propagation speed
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]

variable {d : Scale L H r V} {f G : ℝ → EndC L H} {t : ℝ}

def Onsite (B : EndC L H) : Prop :=
  star B = -B ∧ ∀ {S : Finset (Cell L H)} {A : EndC L H}, Supported (sites S) 0 A →
    Supported (sites S) 0 (adjointAction B A)

theorem action_add (A B K : EndC L H) :
    adjointAction (A+B) K = adjointAction A K + adjointAction B K := by
  simp only [action,add_mul,mul_add]
  abel

theorem Distributed.with_onsite (h : Distributed d M K) (hm : 0 ≤ M)
    (hb : Onsite B) (hs : star (B+K) = -(B+K)) (c : Cell L H) (A : EndC L H) :
    Comparison (spaces L H) (cost d c) (speed V M) A (adjointAction (B+K) A) := by
  have hk : star K = -K := by
    rw [star_add B K,hb.1,neg_add] at hs
    exact add_left_cancel hs
  intro D hd hc S
  obtain ⟨Z,hz,hz',he⟩ := h.remove hk hm hd (c := c) (B := A)
    (fun T ht => hc ⟨T,ht⟩) S.val
  refine ⟨adjointAction (B+Z),fun X hx => ?_,action_contracts ?_,?_⟩
  · rw [action_add]
    exact (hb.2 hx).add (action_preserves hz hx)
  · rw [star_add B Z,hb.1,hz',neg_add]
  rw [action_add,action_add,add_sub_add_left_eq_sub]
  exact he

theorem onsite_region (hd : ∀ s, HasDerivAt f (adjointAction (G s) (f s)) s)
    (ht : 0 ≤ t) (hm : 0 ≤ M) (hb : Onsite B)
    (hk : ∀ s ∈ Set.Icc 0 t, star (G s) = -G s)
    (hg : ∀ s ∈ Set.Icc 0 t, ∃ K, Distributed d M K ∧ G s = B+K)
    (he : Series d c N (f 0)) (R : ℝ) :
    error (Supported.space (sites (d.region c R)) 0) (f t) ≤
      N*V*exp ((speed V M+1)*t-(r/2)*R) := by
  have hf : error (Supported.space (sites univ) 0) (f t) = 0 := by
    refine le_antisymm (le_trans (cone (S := fun _ : Unit => Supported.space (sites univ) 0)
      (w := fun _ => 1) (C := 0) ht (M := 0) le_rfl (fun _ => zero_lt_one)
      hd (fun _ => ?_) (fun s hs => ?_) ()) (by rw [zero_mul,zero_mul])) infDist_nonneg
    · rw [error,infDist_zero_of_mem (show f 0 ∈ (Supported.space
        (sites (univ : Finset (Cell L H))) 0 : Set (EndC L H)) from he.full),zero_mul]
    · intro D _ _ _
      refine ⟨adjointAction (G s),fun X hx => ?_,action_contracts (hk s hs),
        by rw [sub_self,norm_zero,zero_mul,zero_mul]⟩
      obtain ⟨Y,hy,e⟩ := hg s hs
      rw [e,action_add]
      exact (hb.2 hx).add (action_preserves hy.full hx)
  have hp (S : Finset (Cell L H)) :
      error (away S) (f t) ≤ N * exp ((speed V M+1)*t) * d.mass c S := by
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [away,compl_empty,hf,Scale.mass,sum_empty,mul_zero]
    refine cone (S := spaces L H) (w := cost d c) ht he.nn (fun T => d.mass_pos c T.property)
      hd (fun T => he.bound T.val T.property) (fun s hs => ?_) ⟨S,hs⟩
    obtain ⟨Y,hy,e⟩ := hg s hs
    rw [e]
    exact hy.with_onsite hm hb (e ▸ hk s hs) c (f s)
  have hi := hp (d.region c R)ᶜ
  rw [away,compl_compl] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left (d.mass_outside c R)
    (mul_nonneg he.nn (exp_pos _).le)).trans_eq ?_)
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

end FCI.Radius
