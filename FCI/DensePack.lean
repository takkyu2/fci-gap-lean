module

public import FCI.DenseDesign

/-!
# Selecting interior sites and encoding on the enlarged physical square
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

structure Window (d : Design r δ) (B W b : ℕ) (l : ℝ) : Prop where
  start : d.u ≤ b
  bounded : 512*(d.a*(d.c*l)) ≤ b
  error : 3/(b:ℝ) ≤ d.τ^2/2
  test : l ≤ d.c*l
  radius : (d.c*l)^2 ≤ (B:ℝ)^2
  width : (d.c*l)^2 ≤ W
  exterior : d.a*(d.c*l)+d.R.P.shift ≤ W/2

omit [NeZero L] [NeZero H] in
theorem window (h : Host B W D j d.τ) (ht : d.T ≤ B)
    (hl : 1 ≤ l) (hm : (d.m:ℝ)*l ≤ b) (hb : b ≤ B) :
    Window d B W b l := by
  have hu : d.m ≤ b := (Nat.cast_le (α := ℝ)).mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans hm)
  have hk := d.start.trans hu
  have hh := d.large.trans hk
  have hg : 512*(d.a*(d.c*l)) ≤ b :=
    le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right d.motion (zero_le_one.trans hl)).trans hm)
  have hx : l ≤ d.c*l := le_mul_of_one_le_left (zero_le_one.trans hl) d.one
  have hz : d.c*l ≤ d.a*(d.c*l) := le_mul_of_one_le_left
    (zero_le_one.trans (hl.trans hx)) d.scale.1
  have hb' : (b:ℝ) ≤ B := Nat.cast_le.mpr hb
  have hw : (B:ℝ) ≤ W := Nat.cast_le.mpr (sizes h).1
  have hr := pow_le_pow_left₀ (zero_le_one.trans (hl.trans hx))
    (show d.c*l ≤ (B:ℝ) by linarith) 2
  refine ⟨hk,hg,?_,hx,hr,hr.trans_eq (by rw [h.scale,Nat.cast_pow]),?_⟩
  · have hi := (div_le_iff₀ (pow_pos d.pos 2)).mp (d.charge.trans (Nat.cast_le.mpr hu))
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith only [hi]
  · have hi := d.delay.trans (Nat.cast_le.mpr ht)
    linarith

variable [NeZero D]

theorem packed (h : Host B W D j d.τ) (hf : Motion.Chart L H M B)
    (hw : Window d B W b l)
    (ha : Many L H N n t r δ B d.m b l S X v) :
    ∃ s ⊆ S, S.card ≤ 4*s.card ∧ (∀ i ∈ s, Mesh.Clear i ((B:ℝ)^2)) ∧
    ∃ y, Routes 0 (0 : Cell D D) s natural y W d.R.P.ν (d.a*(d.c*l)) (3/(b:ℝ)) := by
  obtain ⟨u,hu,hc,hd⟩ := retain hf ha.count
  have hx : Apart (b^640) u natural := grid_apart (c := 0)
    (fun i _ => by rw [place,project_point,zero_add]) (ha.spots.apart.mono hu)
    (by unfold spacing; positivity) (spacing_sq b)
  obtain ⟨_,_,he,hs⟩ := embedding h hf
  have hg := ha.stop.trans (sizes h).1
  obtain ⟨s,ht,hk,hy⟩ := Guarded.send (d.guarded (hw.start.trans hg) h.fits)
    d.large hw.start hg hw.bounded (hs u) (fun i _ => he i) hx 0
  exact ⟨s,ht.trans hu,by omega,fun i hi => hd i (ht hi),hy⟩

end FCI.Box.Dense
