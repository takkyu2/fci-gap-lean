module

public import FCI.Bose.Arc.DenseSetup

/-!
# A common exterior observable and an interior charge estimate
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc.Dense
open Box Cooling Fock Screen Routing
open Box.Patch (embed orb guardLoss range_choice Stretches stretch)
open Box.Motion (place natural project_point grid_apart spacing spacing_sq guard_size ratePrice price_ge)
open Box.Dense (Host sizes dimensions embedding retain)
set_option exponentiation.threshold 12000

section
variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}
variable [NeZero L] [NeZero H] {t : Twist} {S : Finset (Cell L H)}
    {X : Cell L H → EndC L H} {v : Space L H}
    {d : Design r δ}
variable [NeZero D] {s : Finset (Cell L H)} {y : Cell L H → Point}
    {p : Spin.Station D D} {w : Space D D} {hL : L ≤ D} {hH : H ≤ D}
    (f : Spin.Fibres (orb (embed hL hH)))

omit [NeZero L] [NeZero H] in
theorem center (hL : L ≤ D) (hH : H ≤ D) (i : Cell L H) :
    embed hL hH i = place 0 (natural i) := by
  rw [place,zero_add,← Patch.embed_eq]; rfl

omit [NeZero L] [NeZero H] in
theorem reading (h : Host B W D j d.τ) (hf : Motion.Chart L H M B) (ht : d.T ≤ B)
    (hw : Window d B W b l) (hl : 1 ≤ l) (hp : Bath d.R W J d.τ p)
    (hg : w ∈ Bose.ground D D 0 J) (hn : ‖w‖ = 1)
    (hr : Routes 0 (0 : Cell D D) s natural y W d.R.P.ν (d.a*(d.c*l)) (3/(b:ℝ)))
    {Y : Cell L H → EndC D D} (hy : ∀ i ∈ s, Spin.Patch.LocalTest (embed hL hH i) (d.c*l) (Y i)) :
    ∃ Z : EndC D D, Spin.Patch.Reading p 0 J (embed hL hH) s Y Z (d.c*l) d.τ (ratePrice d.τ) ∧
      ∀ v : Space L H, ‖v‖ = 1 → ratePrice d.τ*Spin.finalValue (f.replace v w) p Z ≤ d.τ*s.card := by
  let A (i) := Spin.Patch.meter p 0 J (Y i)
  have hx (i) (hi : i ∈ s) : Spin.SqrtTail (place (0 : Cell D D) (natural i)) 0 d.R.P.ν
      (d.a*(d.c*l)) 1 (A i) := by
    rw [← center hL hH]
    exact Spin.Patch.meter_tail hp.data d.scale (hl.trans hw.test) hw.width (hy i hi)
  have hk (i) (hi : i ∈ s) : Spin.Kills (Bose.ground D D 0 J) (A i) :=
    Spin.Patch.meter_kills hp.data (hy i hi)
  have hW := h.large.trans (sizes h).1
  have he := hr.reading hx hW hp.data.physical d.pos h.positive h.info h.fee hw.error
    (p := p) hy (fun i => rfl)
  refine ⟨_,he,fun v hv => watch_final 0 f hp.data.localMix hp.cooled h.fits hW hv hn hg
    ?_ hr.1 hx hk hw.exterior (zero_le_one.trans (price_ge _)) (d.guards W (ht.trans (sizes h).1))⟩
  intro i
  have hi := (embedding h hf).2.2.1 i
  refine ⟨natural i,?_,center hL hH i⟩
  unfold InBox Routing.span at *
  omega
end

section
variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}
variable [NeZero L] [NeZero H] {t : Twist} {S : Finset (Cell L H)}
    {X : Cell L H → EndC L H} {v : Space L H}
    {d : Design r δ}
variable [NeZero D] {s : Finset (Cell L H)} {y : Cell L H → Point}
    {p : Spin.Station D D} {w : Space D D} {hL : L ≤ D} {hH : H ≤ D}


theorem pay (h : Host B W D j d.τ) (hf : Motion.Chart L H M B) (ht : d.T ≤ B)
    (hw : Window d B W b l) (hp : Bath d.R W J d.τ p)
    (hn : n < N) (hm : L*H = 2*N) (hs : s ⊆ S)
    (hi : ∀ i ∈ s, Mesh.Clear i ((B:ℝ)^2))
    (hr : Routes 0 (0 : Cell D D) s natural y W d.R.P.ν (d.a*(d.c*l)) (3/(b:ℝ)))
    (ha : Many L H N n t r δ B d.m b l S X v) :
    d.τ*s.card ≤ (Patch.loss d.R.P d.τ+48*ratePrice d.τ)*(d.c*l)^16*
      (d.R.budget*((N-(n:ℝ))+(L+(H:ℝ)))) := by
  obtain ⟨w,hg,hg'⟩ := ground_unit hp.data.physical 0
  obtain ⟨u,hu,hu'⟩ := ground_unit hm t
  have hv := ha.spots.norm
  have hl := ha.one
  have hh := d.size.trans (ht.trans (dimensions hf).2.2)
  obtain ⟨hL,hH,_⟩ := embedding h hf
  obtain ⟨f⟩ := Spin.fibres (orb (embed hL hH))
  have one (i) (h : i ∈ s) : ∃ Y : EndC D D,
      Spin.Patch.LocalTest (embed hL hH i) (d.c*l) Y ∧
        768*d.τ ≤ averageValue (f.replace v w) Y - averageValue (f.replace u w) Y := by
    rw [d.threshold]
    exact Spin.Patch.contrast f (ha.spots.family i (hs h)) hv hu' hu hg' (ha.spots.hit i (hs h))
      hw.test (d.localize l hl) (hi i h) hw.radius
  choose! Y hY hc using one
  obtain ⟨Z,he,hz⟩ := reading f h hf ht hw hl hp hg hg' hr hY
  have hj := d.R.paid f hv hg' ha.spots.mem hg hn.le hm hh hp.cooled
  have hk := d.R.paid f hu' hg' hu hg (le_refl N) hm hh hp.cooled
  refine he.count hp.data d.scale hp.cooled (hl.trans hw.test) hw.width d.pos
    (zero_le_one.trans (price_ge _)) hp.small (by rw [f.replace_norm,hv,hg',one_pow,one_mul])
    (by rw [f.replace_norm,hu',hg',one_pow,one_mul]) (hz v hv) (hz u hu') hj
    (hk.trans ?_) hc
  exact mul_le_mul_of_nonneg_left
    (by linarith only [(Nat.cast_le.mpr hn.le : (n:ℝ) ≤ N)]) d.R.budget_pos.le
end

end FCI.Bose.Canonical.Arc.Dense
