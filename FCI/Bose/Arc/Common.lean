module

public import FCI.Bose.Arc.Interiors

/-!
# One decay rate for both layers, both regimes, and all positions in the probe disk
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows _root_.FCI.Frame
variable {Ω : Type} [Windows Ω] {v w : Ω → ℝ} {s r C B : ℝ} {a b : Bool}
variable {A T M N : Bool → ArrayM Ω}

structure PanelRate (C : ℝ) (A : Bool → ArrayM Ω) : Prop where
  value : ∀ k, Spread false 1 C⁻¹ C (A k)
  diff : Spread true speed C⁻¹ C (A true-A false)

theorem Rapid.eventually {F : ArrayM Ω} (h : Rapid b w F) :
    ∀ᶠ D : ℝ in atTop, Spread b w D⁻¹ D F := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop r⁻¹] with D hd he
  have hh : D⁻¹ ≤ r := (inv_anti₀ (inv_pos.mpr hr) he).trans_eq (inv_inv r)
  intro u i j
  exact (h.mono hh hc hw u i j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (hw u)) (exp_pos _).le)

theorem Calm.rates (h : Calm A) :
    ∀ᶠ D : ℝ in atTop, PanelRate D A := by
  filter_upwards [eventually_all.mpr fun i => (h.main.value i).eventually,
    h.diff.eventually] with D hv he
  exact ⟨hv,he⟩

structure Common (a : Site) (R C : ℝ) : Prop where
  pos : 0 < C
  band : ∀ m b d, PanelRate C (View.bandBlock b d : Bool → ArrayM (View a m R))
  rows : ∀ m b, PanelRate C (View.rows b : Bool → ArrayM (View a m R))

theorem common (a : Site) (R : ℝ) : ∃ C, Common a R C := by
  have he : ∀ᶠ C : ℝ in atTop, Common a R C := by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr fun m =>
      eventually_all.mpr fun b => eventually_all.mpr fun d =>
        (View.band_calm (a:=a) (m:=m) (R:=R) b d).rates,
      eventually_all.mpr fun m => eventually_all.mpr fun b =>
        (View.rows_calm (a:=a) (m:=m) (R:=R) b).rates] with C hc ht hg
    exact ⟨hc,ht,hg⟩
  exact he.exists

def inFactor {L H : ℕ} [NeZero L] [NeZero H] (r : ℝ) (c : Cell L H)
    (l : ℝ) (x : Cell L H) := exp (-r * max (l - sep c x) 0)

structure Price (w M : ℝ) (x y : ℂ) : Prop where
  left : ‖x‖ ≤ M
  right : ‖y‖ ≤ M
  diff : ‖y-x‖ ≤ w * M

theorem PanelRate.price (h : PanelRate C A) (hc : 0 < C) (u : Ω) (i j : Ix u) :
    Price (speed u * inFactor (C⁻¹/2) (center u) (width u) i.1)
      (C * decay (C⁻¹/2) i.1 j.1) (A false u i j) (A true u i j) := by
  have hi := inv_pos.mpr hc
  have hv (k) : ‖A k u i j‖ ≤ C * decay (C⁻¹/2) i.1 j.1 := by
    have he := h.value k u i j
    rw [Pi.one_apply,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (decay_mono (half_le_self hi.le) _ _) hc.le)
  refine ⟨hv false,hv true,?_⟩
  have ht := h.diff u i j
  rw [Pi.sub_apply,Matrix.sub_apply] at ht
  apply ht.trans
  have he : exp (-C⁻¹ * reach true u i.1 j.1) ≤
      inFactor (C⁻¹/2) (center u) (width u) i.1 * decay (C⁻¹/2) i.1 j.1 := by
    rw [inFactor,Box.decay,← exp_add,exp_le_exp]
    change _ ≤ -(C⁻¹/2)*depth u i.1 + _
    linarith only [mul_le_mul_of_nonneg_left (reach_ge true u i.1 j.1) hi.le,
      mul_le_mul_of_nonneg_left (reach_first u i.1 j.1) hi.le]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le (speed_nn u))).trans_eq (by ring)

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Plan L H} {c : Cell L H}
  {a₀ : Site} {m : Bool} {l d R : ℝ}

def localCost (r B s d : ℝ) (c : Cell L H) (l : ℝ) (x : Cell L H) :=
  (1+B)*|d-s| * inFactor r c l x

def sampleView (h : Safe a₀ p B) (g : Inside a₀ p m c l) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (z : ℂ) (hz : ‖z‖ ≤ R) : View a₀ m R :=
  ⟨L,H,p,B,h,c,l,g,(fun i : Bool => if i then d else s),
    fun i => by cases i; exact hs; exact hd,z,hz⟩

theorem Common.high (hc : Common a₀ R C) (hr : 0 ≤ R) (h : Safe a₀ p B)
    (g : Inside a₀ p m c l) (hs : s ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (i j : SiteId L H) :
    Price (localCost (C⁻¹/2) B s d c l i.2.1) (C * decay (C⁻¹/2) i.2.1 j.2.1)
      (p.high a₀ s i j) (p.high a₀ d i j) :=
  (hc.band m i.1 j.1).price hc.pos (sampleView h g hs hd 0 (by simpa using hr)) i.2 j.2

theorem Common.probes (hc : Common a₀ R C) (h : Safe a₀ p B)
    (g : Inside a₀ p m c l) (hs : s ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (z : ℂ) (hz : ‖z‖ ≤ R) (i : Index L H) (j : SiteId L H) :
    Price (localCost (C⁻¹/2) B s d c l i.1) (C * decay (C⁻¹/2) i.1 j.2.1)
      (p.probes a₀ s z i j) (p.probes a₀ d z i j) :=
  (hc.rows m j.1).price hc.pos (sampleView h g hs hd z hz) i j.2

end FCI.Bose.Canonical.Arc
