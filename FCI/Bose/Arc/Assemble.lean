module

public import FCI.Bose.Arc.Blend
public import FCI.Bose.Arc.Reading

/-!
# A uniform family of displacement paths for arbitrary labels
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x y : Cell L H} {a : Site}
variable {mark : Cell L H → Bool} {m : Bool} {δ R s t l : ℝ}
variable {q : Cell L H → ℂ} {B : ℝ} {θ : Twist}

def design (θ : Twist) (δ : ℝ) (a : Site) (mark : Cell L H → Bool)
    (q : Cell L H → ℂ) : Plan L H :=
  ⟨θ,fun x => ((q x).im : ℂ) * Complex.I,curtains δ mark a,mark⟩

theorem design_im (θ : Twist) (δ : ℝ) (a : Site) (mark : Cell L H → Bool)
    (q : Cell L H → ℂ) (x : Cell L H) : ((design θ δ a mark q).bias x).re = 0 := by
  simp [design]

theorem solid (hd : 0 < δ) (m : Bool) :
    Balanced (L:=L) (H:=H) δ (fun _ => if m then 0 else 1) (fun _ => if m then 1 else 0) := by
  have hl (u : ℝ) (h : |u| ≤ 1) : Gentle (L:=L) (H:=H) δ (fun _ => u) :=
    ⟨fun _ => h,fun i j => by rw [sub_self,abs_zero]; exact mul_nonneg hd.le (sep_nn i j)⟩
  cases m <;> refine ⟨hl _ (by norm_num),hl _ (by norm_num),fun i => ?_⟩ <;>
    norm_num [tiny]

theorem Control.design (C : Control R)
    (hl : C.side ≤ L) (hh : C.side ≤ H) (ha : ‖Bose.pos a‖ ≤ R)
    (hd : 0 < δ) (hc : δ ≤ C.δ) (hu : 2*(δ*‖Z a‖) ≤ tiny)
    (θ : Twist) (mark : Cell L H → Bool) (hq : ∀ x, ‖q x‖ ≤ B) :
    Passage a (Arc.design θ δ a mark q) B := by
  let p := Arc.design θ δ a mark q
  have hg (s : ℝ) (i : Index L H) : ‖p.light a s i‖ = 1 :=
    phase_unit (design_im θ δ a mark q) a s i.1
  refine Safe.passage ?_ (curtains_first δ mark a) (curtains_last δ mark a)
  refine ⟨(norm_nonneg _).trans (hq 0),fun x => ?_,design_im θ δ a mark q,
    fun b s hs => (curtains_gentle hd mark a hs b).unit,
    fun b s t _ _ => curtains_lip δ mark a b s t,fun s hs => ?_,fun s hs m => ?_⟩
  · change ‖((q x).im:ℂ)*Complex.I‖ ≤ B
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hq x)
  · rw [Plan.frame_eq]
    exact C.line hl hh a ha θ s hs ((curtains_balanced hd mark hu hs).weak hc) _ (hg s)
  · have he := C.line hl hh a ha θ s hs (solid C.pos m) _ (hg s)
    have h₀ : cut (L:=L) (H:=H) (fun _ => 0) = 0 := by
      ext i j; simp [cut,Matrix.diagonal_apply]
    have h₁ : cut (L:=L) (H:=H) (fun _ => 1) = 1 := by
      ext i j; simp [cut,Matrix.diagonal_apply,Matrix.one_apply]
    change Assured θ (p.pure a s m)
    cases m <;> simpa only [layers,Plan.pure,Plan.full,Bool.false_eq_true,↓reduceIte,
      h₀,h₁,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_zero] using! he

theorem design_width (C : Control R) (a : Site) :
    ∃ δ, 0 < δ ∧ δ ≤ C.δ ∧ 2*(δ*‖Z a‖) ≤ tiny := by
  let δ := min C.δ (tiny/(2*(1+‖Z a‖)))
  have hd : 0 < δ := lt_min C.pos (div_pos tiny_pos (by positivity))
  refine ⟨δ,hd,min_le_left ..,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+‖Z a‖))).mp
    (show δ ≤ tiny/(2*(1+‖Z a‖)) from min_le_right ..)
  linarith

end FCI.Bose.Canonical.Arc
