module

public import FCI.DenseReading

/-!
# Charging retained interior readings to particle debt and the original perimeter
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


theorem pay (h : Host B W D j d.τ) (hf : Motion.Chart L H M B) (ht : d.T ≤ B)
    (hw : Window d B W b l) (hp : Bath d.R W J d.τ p)
    (hn : n < N) (hm : L*H = 3*N) (hs : s ⊆ S)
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
  obtain ⟨f⟩ := fibres (orb (embed hL hH))
  have one (i) (h : i ∈ s) : ∃ Y : EndC D D,
      LocalTest (embed hL hH i) (d.c*l) Y ∧
        768*d.τ ≤ averageValue (f.replace v w) Y - averageValue (f.replace u w) Y := by
    rw [d.threshold]
    exact contrast f (ha.spots.family i (hs h)) hv hu' hu hg' (ha.spots.hit i (hs h))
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

end FCI.Box.Dense
