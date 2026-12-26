module

public import FCI.Bose.Spin.Twisted

/-!
# Finite-step transport from the untruncated hard-core doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Level Berry Fock Matrix
open scoped ContDiff

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


variable [NeZero L] [NeZero H] {μ : ℝ}

theorem zero_center (hp : ∀ t, Flow.Floor (Bose.ground L H t N) δ (boundedOp (hard L H t μ N))) (hm : L*H = 2*N)
    (hd : 0 < δ) (he : η ≤ δ/128) (t : Twist)
    (h : Slice N η δ (hard L H t μ N) c) : |c - 0| ≤ δ/16 := by
  obtain ⟨v,hv,hv'⟩ := Canonical.Arc.Dense.ground_unit hm t
  have h₁ := h.levels.bottom h.symm v
  rw [form,Bose.parent_kills hv μ,inner_zero_right,Complex.zero_re,hv',one_pow,mul_one] at h₁
  obtain ⟨w,_,hw⟩ := h.test
  have h₂ : 0 ≤ form (hard L H t μ N) w :=
    (hp t).positive w
  rw [abs_le]
  constructor <;> linarith

theorem start (hp : ∀ t, Flow.Floor (Bose.ground L H t N) δ (boundedOp (hard L H t μ N))) (hm : L*H = 2*N)
    (h : IsolatedPair N η δ (fun t => hard L H t μ N)) :
    CarriesFrame N η δ (fun t => hard L H t μ N) := by
  obtain ⟨T,hT⟩ := h.of_center (f := fun _ => 0) contDiff_const
    (fun t _ hc => zero_center hp hm h.gap h.thin t hc)
  refine ⟨T,_,(twisted_columns hm (basis₂ hm)).apply hT ?_⟩
  intro t
  rw [column_range hm]
  intro u hu v hv he
  by_contra hne
  obtain ⟨c,hc⟩ := (hT.physical t).data
  have hz := (abs_le.mp (zero_center hp hm h.gap h.thin t hc)).1
  have hl := (hT.physical t).toLowest.outside hc.levels
    (show (T t).toEuclideanLin (u-v) = 0 by rw [map_sub,he,sub_self])
  rw [form,Bose.parent_kills ((Bose.ground L H t N).sub_mem hu hv) μ,inner_zero_right,
    Complex.zero_re] at hl
  exact (mul_pos (show 0 < c+δ by linarith [h.gap])
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)).not_ge hl
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


theorem subdivision {C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    {F : ℝ → Operators L H}
    (hi : ∀ s ∈ Set.Icc (0:ℝ) 1, IsolatedPair N η δ (F s))
    (hb : ∀ s t : ℝ, ∀ u, Small (F t u - F s u) (|t-s| * C))
    (h₀ : CarriesFrame N η δ (F 0)) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    CarriesFrame N η δ (F s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(δ/64))
  have hr : 0 < δ/64 := by positivity
  have hn' : 0 < (n:ℝ) := (div_nonneg hc hr.le).trans_lt hn
  have hh : s/n*C ≤ δ/64 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn']
    have h := (div_lt_iff₀ hr).mp hn
    linarith only [h,mul_le_mul_of_nonneg_right hs.2 hc]
  let f := fun j : ℕ => (j:ℝ)*s/n
  have hf (i : ℕ) (hi : i ≤ n) : f i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (by positivity) hs.1) hn'.le,?_⟩
    unfold f
    rw [div_le_iff₀ hn',one_mul]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg i) hs.2).trans (Nat.cast_le.mpr hi)
  have carry (i : ℕ) (h : i ≤ n) : CarriesFrame N η δ (F (f i)) := by
    induction i with
    | zero => simpa [f] using h₀
    | succ i ih =>
      refine (ih (by omega)).step (hi _ (hf _ h)) (fun t => (hb _ _ t).mono ?_)
      rw [show f (i+1) - f i = s/n by simp only [f,Nat.cast_add,Nat.cast_one]; ring,
        abs_of_nonneg (div_nonneg hs.1 hn'.le)]
      exact hh
  simpa only [show f n = s by unfold f; field_simp] using carry n le_rfl

theorem distributed_small [NeZero L] [NeZero H] {r M : ℝ} {hr : 0 < r} (h : PathLocal hr M A) :
    Small A (((Fintype.card (Cell L H)):ℝ)*M) := by
  obtain ⟨Y,hy,he⟩ := h.2
  have hn : ‖boundedOp A‖ ≤ ((Fintype.card (Cell L H)):ℝ)*M := by
    rw [← he]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => (hy i).norm)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul]))
  exact fun v => (Cooling.val_bound (boundedOp A) v).trans
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}

variable [NeZero L] [NeZero H] {κ μ r ε s : ℝ} {R : ℕ}
    {D : FixedData κ μ δ}

theorem frame_path (ht : D.Tolerance r ε) (hm : D.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ)) (hn : L*H = 2*N) (hR : D.R₀ ≤ R)
    (hw : Smooth (fun t => matrixOf (J t)))
    (hp : ∀ t, J (turnX t) = J t ∧ J (turnY t) = J t ∧ BallPerturbation r ε (J t))
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    CarriesFrame N (width D.b L H) δ (fun t => Short.path L H R t μ N (J t) s) := by
  let F := fun (u : ℝ) t => Short.path L H R t μ N (J t) u
  have hd := D.gap
  have hq := D.large hm hn
  obtain ⟨he,hg⟩ := D.initial hm hk hn
  have hi (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : IsolatedPair N (width D.b L H) δ (F u) := by
    refine ⟨hd,he,(Bose.charge_dimension hn hq).trans_le (chargeSpace L H N).finrank_le,
      Short.path_smooth _ _ _ _ hw,fun t => Short.path_eq (gridX L H t) (hp t).1 u,
      fun t => Short.path_eq (gridY L H t) (hp t).2.1 u,?_⟩
    exact fun t => D.island ht hm hk hn t hR (hp t).2.2 hu
  have hf : F 0 = fun t => hard L H t μ N := funext fun t => by simp [F,Short.path]
  have h₀ : CarriesFrame N (width D.b L H) δ (F 0) := by
    rw [hf]
    exact start hg hn (hf ▸ hi 0 (by simp))
  have hj := D.threshold
  let C := (Fintype.card (Cell L H):ℝ)*D.j
  refine subdivision hd (show 0 ≤ C by unfold C; positivity) hi ?_ h₀ s hs
  intro u v t
  have hl := ((truncate D.p L H N R t μ).add (ht L H (J t) (hp t).2.2))
  have hh : PathLocal D.p.pos D.j
      (Short.truncated L H R t μ N - hard L H t μ N + J t) :=
    ⟨hl.1,hl.2.mono (by linarith only [D.radius R hR])⟩
  have hc := (distributed_small hh).smul (v-u)
  rw [Complex.ofReal_sub,sub_smul] at hc
  unfold F Short.path
  rw [add_sub_add_left_eq_sub]
  exact hc
end

end FCI.Bose.Spin
