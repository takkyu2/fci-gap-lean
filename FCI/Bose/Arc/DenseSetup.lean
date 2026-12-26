module

public import FCI.Bose.Arc.Reservoir

/-!
# Choosing the transport and cooling scales before the size of the box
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

structure Design (r δ : ℝ) where
  R : Spin.Patch.Resources
  τ : ℝ
  pos : 0 < τ
  threshold : 768*τ = δ/4
  c : ℝ
  one : 1 ≤ c
  localize : ∀ l ≥ (1:ℝ), 3*attenuation r (c*l-l) ≤ δ/16
  a : ℝ
  scale : Stretches R.P a
  u : ℕ
  large : 32768 ≤ u
  guarded : ∀ {D W : ℕ} [NeZero D], u ≤ W → Motion.Fits D D (W^2) →
    Guarded D D 0 (W^2) u R.P.ν
  m : ℕ
  start : u ≤ m
  motion : 512*a*c ≤ m
  charge : 6/τ^2 ≤ m
  T : ℕ
  size : R.m₀ ≤ T
  entropy : 36/τ^2 ≤ T
  delay : 4*R.P.shift ≤ T
  bath : ∀ {W D J : ℕ} [NeZero D], T ≤ W → W^2 ≤ D → D*D = 2*J →
    ∃ p : Spin.Station D D, Bath R W J τ p
  guards : ∀ W ≥ T, ratePrice τ*(W:ℝ)^2*guardLoss R.P W ≤ τ

theorem design (hr : 0 < r) (hd : 0 < δ) : Nonempty (Design r δ) := by
  obtain ⟨R⟩ := Spin.Patch.resources
  let τ := δ/3072
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨c,hc,he⟩ := range_choice hr hd
  obtain ⟨a,ha⟩ := stretch R.P
  obtain ⟨u,hu,hg⟩ := uniform_guarded R.P.decay
  obtain ⟨m,hm⟩ := exists_nat_ge (max (512*a*c) (6/τ^2))
  obtain ⟨m₁,h₁⟩ := uniform_bath R ht
  obtain ⟨m₂,h₂⟩ := guard_size R.P (ratePrice τ) ht
  obtain ⟨m₃,h₃⟩ := exists_nat_ge (max (36/τ^2) (4*R.P.shift))
  let T := R.m₀+m₁+m₂+m₃
  have hm' : (m:ℝ) ≤ ((u+m:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have ht' : (m₃:ℝ) ≤ T := Nat.cast_le.mpr (by unfold T; omega)
  refine ⟨R,τ,ht,by unfold τ; ring,c,hc,he,a,ha,u,hu,?_,u+m,by omega,
    (le_of_max_le_left hm).trans hm',(le_of_max_le_right hm).trans hm',T,by unfold T; omega,
    (le_of_max_le_left h₃).trans ht',(le_of_max_le_right h₃).trans ht',?_,?_⟩
  · intro D W _ h hf
    exact hg D D (W^2) (h.trans (le_self_pow₀ (by omega) (by decide))) hf 0
  · exact fun {_ _ _} _ hW hD hJ => h₁ (by unfold T at hW; omega) hD hJ
  · exact fun W hW => h₂ W (by unfold T at hW; omega)
end

section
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
end

end FCI.Bose.Canonical.Arc.Dense
