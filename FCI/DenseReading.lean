module

public import FCI.DensePack

/-!
# Building the common exterior observable for both implanted states
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}
variable [NeZero L] [NeZero H] {t : Twist} {S : Finset (Cell L H)}
    {X : Cell L H → EndC L H} {v : Space L H}
    {d : Design r δ}
variable [NeZero D] {s : Finset (Cell L H)} {y : Cell L H → Point}
    {p : Pulse (Space D D)} {w : Space D D} {hL : L ≤ D} {hH : H ≤ D}
    (f : Fibres (orb (embed hL hH)))

omit [NeZero L] [NeZero H] in
theorem center (hL : L ≤ D) (hH : H ≤ D) (i : Cell L H) :
    embed hL hH i = place 0 (natural i) := by
  rw [place,zero_add,← embed_eq]; rfl

omit [NeZero L] [NeZero H] in
theorem reading (h : Host B W D j d.τ) (hf : Motion.Chart L H M B) (ht : d.T ≤ B)
    (hw : Window d B W b l) (hl : 1 ≤ l) (hp : Bath d.R W J d.τ p)
    (hg : w ∈ ground D D 0 J) (hn : ‖w‖ = 1)
    (hr : Routes 0 (0 : Cell D D) s natural y W d.R.P.ν (d.a*(d.c*l)) (3/(b:ℝ)))
    {Y : Cell L H → EndC D D} (hy : ∀ i ∈ s, LocalTest (embed hL hH i) (d.c*l) (Y i)) :
    ∃ Z : EndC D D, Reading p 0 J (embed hL hH) s Y Z (d.c*l) d.τ (ratePrice d.τ) ∧
      ∀ v : Space L H, ‖v‖ = 1 → ratePrice d.τ*finalValue (f.replace v w) p Z ≤ d.τ*s.card := by
  let A (i) := Patch.meter p 0 J (Y i)
  have hx (i) (hi : i ∈ s) : SqrtTail (place (0 : Cell D D) (natural i)) 0 d.R.P.ν
      (d.a*(d.c*l)) 1 (A i) := by
    rw [← center hL hH]
    exact meter_tail hp.data d.scale (hl.trans hw.test) hw.width (hy i hi)
  have hk (i) (hi : i ∈ s) : Kills (ground D D 0 J) (A i) :=
    meter_kills hp.data (hy i hi)
  have hW := h.large.trans (sizes h).1
  have he := hr.reading hx hW hp.data.physical d.pos h.positive h.info h.fee hw.error
    (p := p) hy (fun i => rfl)
  refine ⟨_,he,fun v hv => watch_final f hp.data.localMix hp.cooled h.fits hW hv hn hg
    ?_ hr.1 hx hk hw.exterior (zero_le_one.trans (price_ge _)) (d.guards W (ht.trans (sizes h).1))⟩
  intro i
  have hi := (embedding h hf).2.2.1 i
  refine ⟨natural i,?_,center hL hH i⟩
  unfold InBox Routing.span at *
  omega

end FCI.Box.Dense
