module

public import FCI.Bose.Net.Edge
public import FCI.MeshTwist

/-!
# A half-flux mesh excludes an isolated eigenline
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Matrix
open Box.Mesh (phase phase_error phase_mul phase_norm compare_products walk coordinate)
section
variable {I : Type*} {a b : I → ℂ} {ε : ℝ}

theorem compare_products (s : Finset I) (ha : ∀ i, ‖a i‖ = 1)
    (hb : ∀ i, ‖b i‖ = 1) (he : ∀ i, ‖a i-b i‖ ≤ ε) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ s.card*ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i * ∏ j ∈ s, a j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_prod,hb]
    simp only [ha,prod_const_one,one_mul,mul_one]
    linarith only [ih,he i]

variable [Fintype I] {ω : ℂ}

theorem obstruction (X Y : Equiv.Perm I) (hw : ‖ω‖ = 1) (hw' : ω ^ Fintype.card I = (-1:ℂ))
    (ha : ∀ i, 1/4 ≤ ‖a i‖) (hb : ∀ i, 1/4 ≤ ‖b i‖)
    (he : ∀ i, ‖a (Y i)*b i - ω*(b (X i)*a i)‖ ≤ ε) :
    1 ≤ Fintype.card I * (32*ε) := by
  let A i := phase (a (Y i)*b i)
  let B i := phase (ω*(b (X i)*a i))
  have h₁ (i) : 1/16 ≤ ‖a (Y i)*b i‖ := by
    rw [norm_mul]
    exact le_trans (by norm_num) (mul_le_mul (ha _) (hb _) (by norm_num) (norm_nonneg _))
  have h₂ (i) : 0 < ‖ω*(b (X i)*a i)‖ := by
    rw [norm_mul,hw,one_mul,norm_mul]
    exact mul_pos (lt_of_lt_of_le (by norm_num) (hb _)) (lt_of_lt_of_le (by norm_num) (ha _))
  have h₃ (i) : ‖A i‖ = 1 := phase_norm (lt_of_lt_of_le (by norm_num) (h₁ i))
  have h₄ (i) : ‖B i‖ = 1 := phase_norm (h₂ i)
  have h := compare_products univ h₃ h₄ (fun i => (phase_error (h₁ i) (h₂ i)).trans
    (mul_le_mul_of_nonneg_left (he _) (by norm_num)))
  have hi : phase ω = ω := by rw [phase,hw,Complex.ofReal_one,div_one]
  have hh : (∏ i, B i) = (-1:ℂ) * ∏ i, A i := by
    simp only [A,B,phase_mul,hi,prod_mul_distrib,prod_const,card_univ,hw']
    rw [Equiv.prod_comp X (fun i => phase (b i)),Equiv.prod_comp Y (fun i => phase (a i))]
    ring
  rw [hh,← one_sub_mul,norm_mul,norm_prod,card_univ] at h
  simp only [h₃,prod_const_one,mul_one] at h
  refine le_trans ?_ h
  rw [sub_neg_eq_add,one_add_one_eq_two]
  norm_num

end

structure Grid (k : ℕ) [NeZero k] (ε : ℝ) where
  val : Cell k k → Levels
  X : Cell k k → M₂
  Y : Cell k k → M₂
  ω : ℂ
  norm : ‖ω‖ = 1
  flux : ω ^ (k*k) = (-1:ℂ)
  order : ∀ p, Antitone (val p)
  east : ∀ p, Edge (val p) (val (p+(1,0))) (X p) ε
  north : ∀ p, Edge (val p) (val (p+(0,1))) (Y p) ε
  faces : ∀ p, X (p+(0,1)) * Y p = ω • (Y (p+(1,0)) * X p)

variable {k : ℕ} [NeZero k] {ε : ℝ}

theorem Grid.travel (g : Grid k ε) (he : 0 < ε) (p : Cell k k) (i : Fin 2) :
    |g.val p i-g.val 0 i| ≤ 4096*k*ε := by
  let f := fun x => g.val x i
  have hx := walk f 0 (1,0) (fun z => (g.east z).spectrum (g.order _) (g.order _) i) p.1.val
  rw [zero_add] at hx
  have hy := walk f (p.1.val • ((1,0) : Cell k k)) (0,1)
    (fun z => (g.north z).spectrum (g.order _) (g.order _) i) p.2.val
  rw [coordinate p] at hy
  have hi : (p.1.val:ℝ) ≤ k := by exact_mod_cast p.1.isLt.le
  have hj : (p.2.val:ℝ) ≤ k := by exact_mod_cast p.2.isLt.le
  refine ((abs_sub_le _ _ _).trans (add_le_add hy hx)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hi he.le,mul_le_mul_of_nonneg_right hj he.le]

theorem Grid.compare (g : Grid k ε) (he : 0 < ε) {i j : Fin 2}
    (hg : 10000*k*ε ≤ |g.val 0 i-g.val 0 j|) (p q : Cell k k) :
    128*k*ε ≤ |g.val p i-g.val q j| := by
  have hx := g.travel he p i
  rw [abs_sub_comm] at hx
  linarith only [hx,g.travel he q j,hg,abs_sub_le (g.val 0 i) (g.val p i) (g.val 0 j),
    abs_sub_le (g.val p i) (g.val q j) (g.val 0 j),mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]

variable {k : ℕ} [NeZero k] {ε : ℝ} {i : Fin 2}

theorem Grid.off (g : Grid k ε) (he : 0 < ε)
    (hg : ∀ j ≠ i, 10000*k*ε ≤ |g.val 0 i-g.val 0 j|)
    {A : M₂} {p q : Cell k k} (h : Edge (g.val p) (g.val q) A ε) :
    Off A i (1/(128*k)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  intro j hj
  have hb (a b : Fin 2) (ha : 128*k*ε ≤ |g.val q a-g.val p b|) :
      ‖A a b‖ ≤ 1/(128*k) := by
    apply le_of_mul_le_mul_left _ (show 0 < 128*k*ε by positivity)
    exact ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (h.error a b)).trans_eq
      (by field_simp)
  exact ⟨hb _ _ (g.compare he (hg j hj) q p),
    hb _ _ (by rw [abs_sub_comm]; exact g.compare he (hg j hj) p q)⟩

theorem Grid.no_line (g : Grid k ε) (he : 0 < ε)
    (hg : ∀ j ≠ i, 10000*k*ε ≤ |g.val 0 i-g.val 0 j|) : False := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hp := zero_lt_one.trans_le hk
  have hd : 1/(128*(k:ℝ)) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx (p) := g.off he hg (g.east p)
  have hy (p) := g.off he hg (g.north p)
  have hi := obstruction (Equiv.addRight ((1,0) : Cell k k)) (Equiv.addRight (0,1))
    g.norm (by simpa only [Cell,Fintype.card_prod,Fintype.card_fin] using g.flux)
    (a := fun p => g.X p i i) (b := fun p => g.Y p i i)
    (fun p => (g.east p).diagonal (hx p) hd) (fun p => (g.north p).diagonal (hy p) hd)
    (fun p => face (hx _) (hy _) (hy _) (hx _) g.norm (g.faces p))
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hi
  field_simp at hi
  nlinarith only [hi,hp]

theorem Grid.width (g : Grid k ε) (he : 0 < ε) :
    g.val 0 0 - g.val 0 1 ≤ 10000*k*ε := by
  by_contra! hn
  apply g.no_line he (i := 0)
  intro j hj
  rw [show j = 1 by omega]
  exact hn.le.trans (le_abs_self _)


end FCI.Bose.Net
