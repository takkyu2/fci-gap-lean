module

public import FCI.Bose.Relax.Decay

/-!
# From terminal bounds on capped observables to physical form estimates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling

section
variable {L H : ℕ} [NeZero L] [NeZero H]

structure LocalCooling (P : LocalRates) (p : Pulse (Chamber L H)) : Prop where
  mix : MixingData p P.r₀ P.D P.C
  jumps : Nonempty (JumpTerms p P.r P.M P.W)

def Tests (V : Submodule ℂ (Chamber L H)) (ν l N : ℝ) (Y : Cell L H → Action L H) :=
  ∀ x, SqrtTail x 0 ν l N (Y x) ∧ Kills V (Y x) ∧ star (Y x) = Y x
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {P : LocalRates} {V : Submodule ℂ (Chamber L H)}
    {l N t : ℝ} {Y : Cell L H → Action L H}

theorem loadTotal_nn (V : Submodule ℂ (Chamber L H)) (ν : ℝ) (q : ℕ) (v : Chamber L H) :
    0 ≤ loadTotal V ν q v := sqrt_nonneg _

theorem LocalCooling.transient (h : LocalCooling P p) (hd : Quiet p V)
    (hy : Tests V P.ν l N Y) (ht : 0 ≤ t) :
    Tests V P.ν (l+P.shift+t) (transientCost P.r₀ P.D P.C*l^4*N*attenuation P.ν t)
      (fun x => p.transient t (Y x)) := by
  intro x
  exact ⟨h.mix.transient_tail P.time (hy x).1 ht,
    fun w hw => h.mix.gap.transient_kill (hd w hw) ((hy x).2.1 w hw) _,
    h.mix.gap.transient_star (hy x).2.2 t⟩

theorem LocalCooling.form_decay (h : LocalCooling P p) (hd : Quiet p V)
    (hy : Tests V P.ν l N Y) (ht : 0 ≤ t) (q : ℕ) (v : Chamber L H) :
    (∑ x, |Cooling.val (p.gen (p.transient t (Y x))) v|) ≤
      P.cost q * l^(q+8) * N * loadTotal V P.ν q v *
        √(Cooling.val p.rate v) * attenuation (P.ν/2) t := by
  obtain ⟨b⟩ := h.jumps
  have ha := h.transient hd hy ht
  have ht' := (ha 0).1
  have hl := (hy 0).1.one
  have hn := (hy 0).1.nn
  refine (b.family_form hd P.decay P.space ht'.one ht'.nn P.size
    (fun x => (ha x).1) (fun x => (ha x).2.1) (fun x => (ha x).2.2) q v).trans ?_
  have he := momentTime_bound P.decay P.shift_pos.le hl ht (show 0 < q+4 by omega)
  have hh : 0 ≤ 6*transientCost P.r₀ P.D P.C * l^4*N*P.M*√P.W*
      commTotal P.ν q * loadTotal V P.ν q v * √(Cooling.val p.rate v) := by
    have := transientCost_pos (r := P.r₀) (D := P.D) P.ceiling
    have := P.size
    have := commTotal_nn P.ν q
    have := loadTotal_nn V P.ν q v
    positivity
  have hm := mul_le_mul_of_nonneg_left he hh
  unfold LocalRates.cost
  rw [show q+8 = q+4+4 by omega,pow_add l (q+4)]
  exact le_trans (le_of_eq (by ring)) (hm.trans_eq (by ring))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {P : LocalRates} {V : Submodule ℂ (Chamber L H)}
    {l N : ℝ} {Y : Cell L H → Action L H}

theorem LocalCooling.form_comparison (h : LocalCooling P p) (hd : Quiet p V)
    (hy : Tests V P.ν l N Y) (q : ℕ) (v : Chamber L H) :
    |(∑ x, Cooling.val (Y x) v) - ∑ x, p.limit (Y x) v| ≤
      P.factor q * l^(q+8) * N * loadTotal V P.ν q v * √(Cooling.val p.rate v) := by
  have hf (s : ℝ) := HasDerivAt.fun_sum (u := univ)
    (fun x _ => h.mix.gap.transient_derivative (Y x) v s)
  have ht := tendsto_finsetSum univ (fun x _ => h.mix.gap.tends (Y x) v)
  have hn := (hy 0).1.nn
  have hl := zero_le_one.trans (hy 0).1.one
  have hp := P.cost_nn q
  have hx := loadTotal_nn V P.ν q v
  have he := decaying_derivative (b := P.cost q*l^(q+8)*N*loadTotal V P.ν q v*√(Cooling.val p.rate v)) (by positivity) (half_pos P.decay)
    hf ht (fun s hs => (abs_sum_le_sum_abs _ _).trans (h.form_decay hd hy hs q v))
  simp only [Pulse.initial,one_apply_eq_self] at he
  refine he.trans_eq ?_
  unfold LocalRates.factor
  ring
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V : Submodule ℂ (Chamber L H)}
    {x : Cell L H} {ν b : ℝ} {q : ℕ} {v : Chamber L H}

theorem zero_load (V : Submodule ℂ (Chamber L H)) (x : Cell L H) (hv : 0 < ν)
    (q : ℕ) (v : Chamber L H) : 0 ∈ loadSet V x ν q v :=
  ⟨0,UnitTest.zero V x hv q,by simp⟩

theorem loadTotal_bound (hv : 0 < ν)
    (h : ∀ Y : Cell L H → Action L H, (∀ x, UnitTest V x ν q (Y x)) →
      (∑ x, ‖Y x v‖^2) ≤ b) :
    loadTotal V ν q v ^ 2 ≤ b := by
  have hn (x) : 0 ≤ sSup (loadSet V x ν q v) :=
    le_csSup (loadSet_bdd ..) (zero_load V x hv q v)
  rw [loadTotal,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [loadAt,sq_sqrt (hn _)]
  refine sum_sup_le univ (fun i => ⟨_,zero_load _ i hv q v⟩) fun f hf => ?_
  have he (x) : ∃ A, UnitTest V x ν q A ∧ ‖A v‖^2 = f x := hf x (mem_univ _)
  choose Y hy hh using he
  simpa only [hh] using h Y hy
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V : Submodule ℂ (Chamber L H)}
    {x : Cell L H} {ν b : ℝ} {q n : ℕ} {A : Action L H}

theorem UnitTest.group (h : UnitTest V x ν q A) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ d, SqrtTail x d ν (2*n) (((n:ℝ)^q)⁻¹) A := by
  obtain ⟨_,d,l,M,ha,hb⟩ := h
  have hs := ha.one
  let n := ⌊l⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hs
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ l := Nat.floor_le (zero_le_one.trans hs)
  refine ⟨n,hn,d,ha.mono ?_ ?_⟩
  · have he : l < (n:ℝ)+1 := Nat.lt_floor_add_one l
    linarith
  · rw [← one_div,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) q)]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hp) ht _) ha.nn).trans hb
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]

def FormBound (V : Submodule ℂ (Chamber L H)) (ν : ℝ) (q : ℕ) (v : Chamber L H) (b : ℝ) :=
  ∀ (l M : ℝ) (Y : Cell L H → Action L H), Tests V ν l M Y →
    |∑ x, Cooling.val (Y x) v| ≤ b * l^(q+8) * M

variable {V : Submodule ℂ (Chamber L H)} {ν b l M : ℝ} {q : ℕ}
    {v : Chamber L H} {Y : Cell L H → Action L H}

theorem FormBound.square (h : FormBound V ν q v b)
    (hv : 0 < ν) (hl : 1 ≤ l) (hm : 0 ≤ M) (hy : ∀ x, Kills V (Y x))
    (s : Finset (Cell L H)) (ha : ∀ x ∈ s, ∃ d, SqrtTail x d ν l M (Y x)) :
    ∑ x ∈ s, ‖Y x v‖^2 ≤ b*l^(q+8)*(3*M*M) := by
  let A (x) := if x ∈ s then star (Y x)*Y x else 0
  have ht : Tests V ν l (3*M*M) A := by
    intro x
    by_cases he : x ∈ s
    · obtain ⟨_,hf⟩ := ha x he
      simp only [A,ite_eq_left he]
      exact ⟨hf.square,(hy x).square,by rw [star_mul,star_star]⟩
    · simp only [A,ite_eq_right he]
      exact ⟨SqrtTail.of_support hv hl (Supported.zero _ _) (by rw [norm_zero]; positivity),
        fun _ _ => rfl,by rw [ContinuousLinearMap.star_eq_adjoint,map_zero]⟩
  have he (x) : Cooling.val (A x) v = if x ∈ s then ‖Y x v‖^2 else 0 := by
    by_cases hk : x ∈ s
    · rw [show A x = _ from ite_eq_left hk,ite_eq_left hk,square_val]
    · simp [A,hk,Cooling.val]
  have hi := (le_abs_self _).trans (h _ _ A ht)
  simpa only [he,← sum_filter,filter_mem_eq_inter,univ_inter] using hi

theorem FormBound.collected (h : FormBound V ν q v b)
    (hv : 0 < ν) (hb : 0 ≤ b) (hq : 10 ≤ q)
    (hy : ∀ x, UnitTest V x ν q (Y x)) :
    (∑ x, ‖Y x v‖^2) ≤ scaleSum q*b := by
  choose n hn ha using fun x => (hy x).group
  let s := univ.image n
  rw [← sum_fiberwise_of_maps_to (t := s) (g := n)
    (fun x _ => mem_image_of_mem n (mem_univ _))]
  refine le_trans ?_ (scale_sum s hb)
  refine sum_le_sum fun k hk => ?_
  obtain ⟨y,_,rfl⟩ := mem_image.mp hk
  have hp := hn y
  have ht : 1 ≤ 2*(n y:ℝ) := by linarith [show 1 ≤ (n y:ℝ) by exact_mod_cast hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scaled_size hq hp) hb)
  rw [← mul_assoc b]
  exact h.square hv ht (by positivity) (fun x => (hy x).1) _ fun x hx => by
    have he := ha x
    rw [(mem_filter.mp hx).2] at he
    exact he

theorem FormBound.load (h : FormBound V ν q v b) (hv : 0 < ν) (hb : 0 ≤ b) (hq : 10 ≤ q) :
    loadTotal V ν q v ^ 2 ≤ scaleSum q*b :=
  loadTotal_bound hv (fun _ => h.collected hv hb hq)
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]

def TerminalBound (p : Pulse (Chamber L H)) (V : Submodule ℂ (Chamber L H))
    (ν : ℝ) (q : ℕ) (v : Chamber L H) (b : ℝ) :=
  ∀ (l M : ℝ) (Y : Cell L H → Action L H), Tests V ν l M Y →
    |∑ x, p.limit (Y x) v| ≤ b * l^(q+8) * M

variable {p : Pulse (Chamber L H)} {P : LocalRates} {V : Submodule ℂ (Chamber L H)}
    {v : Chamber L H} {b c ν : ℝ} {q : ℕ}

theorem FormBound.mono (h : FormBound V ν q v b) (he : b ≤ c) :
    FormBound V ν q v c := by
  intro l M Y hy
  exact (h _ _ _ hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans (hy 0).1.one) _)) (hy 0).1.nn)

theorem LocalCooling.absorb (h : LocalCooling P p) (hd : Quiet p V)
    (hq : 10 ≤ q) (hb : 0 ≤ b) (ht : TerminalBound p V P.ν q v b) :
    FormBound V P.ν q v (2*b + P.overhead q * Cooling.val p.rate v) := by
  let u := loadTotal V P.ν q v
  have hu : 0 ≤ u := loadTotal_nn ..
  have hf := P.factor_nn q
  have he : FormBound V P.ν q v (b + P.factor q*u*√(Cooling.val p.rate v)) := by
    intro l M Y hy
    have hi := (abs_sub_abs_le_abs_sub _ _).trans (h.form_comparison hd hy q v)
    have hj := ht _ _ _ hy
    unfold u
    linarith only [hi,hj]
  exact he.mono (scale_absorb (scaleSum_pos q) (p.rate_nn v)
    (he.load P.decay (by positivity) hq))
end

def rates : LocalRates :=
  ⟨Cap.design.P.r,budget,intensity speed,ceiling,min (Cap.design.P.r) (1/3200),
    Cap.design.P.pos,mul_nonneg (by positivity) price_ge,intensity_nn _,ceiling_nn,
    lt_min Cap.design.P.pos (by norm_num),min_le_left ..,min_le_right ..⟩

theorem cooling {L H : ℕ} [NeZero L] [NeZero H]
    (hl : Cap.design.minimum ≤ L) (hh : Cap.design.minimum ≤ H) (t : Twist) :
    LocalCooling rates (flow L H t) :=
  ⟨uniform_data hl hh t,⟨terms L H t⟩⟩

end FCI.Bose.Relax
