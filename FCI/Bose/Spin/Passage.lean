module

public import FCI.Bose.Spin.Slice

/-!
# Moving the physical doublet by local contour steps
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


open Flow
open scoped InnerProductSpace

theorem form_sub (A B : Module.End ℂ (Space L H)) (v : Space L H) :
    form (B-A) v = form B v - form A v := by
  rw [form,LinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  rfl

theorem Slice.test (h : Slice N η δ A c) : ∃ v : Space L H, ‖v‖ = 1 ∧ form A v ≤ c+η := by
  obtain ⟨V,_,hr,hb⟩ := h.bounds
  let i : Fin (finrank ℂ V) := ⟨0,by omega⟩
  let v := stdOrthonormalBasis ℂ V i
  have hv : ‖v.val‖ = 1 := (stdOrthonormalBasis ℂ V).norm_eq_one i
  have he := hb.upper v.val v.property
  rw [centered_val,hv,one_pow,mul_one,mul_one] at he
  refine ⟨v.val,hv,?_⟩
  change Cooling.val (boundedOp A) _ ≤ _
  linarith only [he]

theorem Slice.distance (h : Slice N η δ A c) (g : Slice N η δ B d)
    (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) : |d-c| ≤ δ/32 := by
  obtain ⟨v,hv,h₁⟩ := h.test
  obtain ⟨w,hw',h₂⟩ := g.test
  have hl := g.levels.bottom g.symm v
  have hk := h.levels.bottom h.symm w
  have hv' := (abs_le.mp (hw v)).2
  have hh := (abs_le.mp (hw w)).1
  rw [hv,one_pow,mul_one] at hl
  rw [hw',one_pow,mul_one] at hk
  rw [form_sub,hv,one_pow,mul_one] at hv'
  rw [form_sub,hw',one_pow,mul_one] at hh
  rw [abs_le]
  constructor <;> linarith only [hl,hk,hv',hh,h₁,h₂,he]

theorem Physical.next (h : Physical N η δ A P) (g : Slice N η δ B d)
    (hd : 0 < δ) (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) :
    |d - mean A P| ≤ δ/16 := by
  obtain ⟨c,hc⟩ := h.data
  have hz := h.toLowest.mean_near hc.levels
  have hf := hc.distance g he hw
  rw [abs_le] at hz hf ⊢
  constructor <;> linarith

theorem Physical.injective (h : Physical N η δ A P) (g : Physical N η δ B Q)
    (hd : 0 < δ) (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) :
    Set.InjOn Q.toEuclideanLin (LinearMap.range P.toEuclideanLin) := by
  obtain ⟨c,hc⟩ := h.data
  obtain ⟨d,hg⟩ := g.data
  have hl : c+η+δ/64 < d+δ := by linarith [(abs_le.mp (hc.distance hg he hw)).1]
  intro v hv w hw' heq
  by_contra hne
  have h₁ := h.toLowest.upper hc.levels (h.fix ((LinearMap.range P.toEuclideanLin).sub_mem hv hw'))
  have h₂ := g.toLowest.outside hg.levels (show Q.toEuclideanLin (v-w) = 0 by
    rw [map_sub,heq,sub_self])
  have h₃ := (abs_le.mp (hw (v-w))).2
  rw [form_sub] at h₃
  have hz := mul_lt_mul_of_pos_right hl (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  linarith only [h₁,h₂,h₃,hz]
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


structure IsolatedPair (N : ℕ) (η δ : ℝ) (K : Operators L H) : Prop where
  gap : 0 < δ
  thin : η ≤ δ/128
  large : 2 < finrank ℂ (Space L H)
  smooth : Smooth (fun t => matrixOf (K t))
  first : ∀ t, K (turnX t) = K t
  second : ∀ t, K (turnY t) = K t
  island : ∀ t, Island N η δ (K t)

structure BandFamily (N : ℕ) (η δ : ℝ) (K : Operators L H) (T : Family L H) : Prop where
  path : IsolatedPair N η δ K
  smooth : Smooth T
  physical : ∀ t, Physical N η δ (K t) (T t)

theorem BandFamily.first (h : BandFamily N η δ K T) (t : Twist) : T (turnX t) = T t := by
  have h' := (h.physical (turnX t)).toLowest
  rw [h.path.first] at h'
  exact h'.unique (h.physical t).toLowest

theorem BandFamily.second (h : BandFamily N η δ K T) (t : Twist) : T (turnY t) = T t := by
  have h' := (h.physical (turnY t)).toLowest
  rw [h.path.second] at h'
  exact h'.unique (h.physical t).toLowest

theorem IsolatedPair.of_center (h : IsolatedPair N η δ K) {f : Twist → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : ∀ t c, Slice N η δ (K t) c → |c - f t| ≤ δ/16) :
    ∃ T, BandFamily N η δ K T := by
  let A := fun t => offset (K t) (f t)
  have ha := offset_smooth h.smooth hf
  choose c hs using fun t => slice (h.island t) h.large
  have hw := fun t => (hs t).window h.gap h.thin (hc _ _ (hs t))
  refine ⟨circleBand A (δ/2),h,?_,fun t => (hs t).physical h.gap h.thin (hc _ _ (hs t))⟩
  exact smooth_contour (half_pos h.gap).le ha fun t => (hw t).choose_spec.separated

theorem BandFamily.step (h : BandFamily N η δ K T) (g : IsolatedPair N η δ J)
    (hw : ∀ t, Small (J t-K t) (δ/64)) :
    ∃ U, BandFamily N η δ J U ∧ ∀ t,
      Set.InjOn (U t).toEuclideanLin (LinearMap.range (T t).toEuclideanLin) := by
  have hh := smooth_mean h.path.smooth h.smooth (fun t => (h.physical t).positive)
  obtain ⟨U,hu⟩ := g.of_center hh
    (fun t _ hc => (h.physical t).next hc g.gap g.thin (hw t))
  exact ⟨U,hu,fun t => (h.physical t).injective (hu.physical t) g.gap g.thin (hw t)⟩
end

end FCI.Bose.Spin
