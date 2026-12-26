module

public import FCI.Bose.Spin.Relative
public import FCI.Simultaneous

/-!
# The signed local detector supremum for hard-core spins
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling

section
variable {L H : ℕ} {V W : Submodule ℂ (Space L H)} {A B : EndC L H} {c : ℝ}

structure Preserves (V W : Submodule ℂ (Space L H)) (A : EndC L H) : Prop where
  kills : Kills V A
  acts : ∀ v ∈ W, A v ∈ W

theorem Preserves.sub (ha : Preserves V W A) (hb : Preserves V W B) : Preserves V W (A-B) :=
  ⟨fun v hv => by rw [sub_apply,ha.kills v hv,hb.kills v hv,sub_zero],
    fun v hv => W.sub_mem (ha.acts v hv) (hb.acts v hv)⟩

theorem Preserves.smul (ha : Preserves V W A) (r : ℂ) : Preserves V W (r • A) :=
  ⟨ha.kills.smul r,fun v hv => W.smul_mem _ (ha.acts v hv)⟩

theorem Preserves.mul (ha : Preserves V W A) (hb : Preserves V W B) : Preserves V W (A*B) :=
  ⟨fun v hv => by rw [mul_apply_eq_comp,hb.kills v hv,map_zero],
    fun v hv => ha.acts _ (hb.acts v hv)⟩

variable [NeZero L] [NeZero H] {x : Cell L H} {ν l m M : ℝ}

structure Detector (V W : Submodule ℂ (Space L H)) (x : Cell L H) (ν l M : ℝ)
    (A : EndC L H) : Prop extends Preserves V W A where
  symm : star A = A
  tail : SqrtTail x 0 ν l M A

namespace Detector

theorem scale (h : Detector V W x ν l M A) (r : ℝ) :
    Detector V W x ν l (|r| * M) ((r:ℂ) • A) := by
  refine ⟨h.toPreserves.smul _,by rw [star_smul,Complex.star_def,Complex.conj_ofReal,h.symm],?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.tail.smul (r:ℂ)

theorem square (h : Detector V W x ν l M A) :
    Detector V W x ν l (3*M*M) (A*A) := by
  refine ⟨h.toPreserves.mul h.toPreserves,by rw [star_mul,h.symm],?_⟩
  simpa only [zero_add] using h.tail.mul h.tail

theorem sub {N : ℝ} (h : Detector V W x ν l M A) (k : Detector V W x ν l N B) :
    Detector V W x ν l (M+N) (A-B) :=
  ⟨h.toPreserves.sub k.toPreserves,by simpa only [h.symm,k.symm] using! (star_sub A B),h.tail.sub k.tail⟩

theorem mono {N : ℝ} (h : Detector V W x ν l M A) (hl : l ≤ m) (hn : M ≤ N) :
    Detector V W x ν m N A :=
  ⟨h.toPreserves,h.symm,h.tail.mono hl hn⟩

theorem normalize (h : Detector V W x ν l M A) (hm : 0 < M) :
    Detector V W x ν l 1 (((M⁻¹:ℝ):ℂ) • A) := by
  have he := h.scale M⁻¹
  rwa [abs_of_pos (inv_pos.mpr hm),inv_mul_cancel₀ hm.ne'] at he

theorem square_val (h : Detector V W x ν l M A) (v : Space L H) :
    Cooling.val (A*A) v = ‖A v‖^2 := by
  simpa only [h.symm] using Cooling.square_val A v

end Detector
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν M l K : ℝ} {q : ℕ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

def Detects (V W : Submodule ℂ (Space L H)) (ν l M : ℝ) (s : Finset (Cell L H))
    (X : Cell L H → EndC L H) :=
  ∀ x ∈ s, Detector V W x ν l M (X x)

def signals (V W : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) : Set ℝ :=
  insert 0 {b | ∃ l ≥ (1:ℝ), ∃ s X, Detects V W ν l 1 s X ∧ ∃ v ∈ W, ‖v‖ = 1 ∧
    (∑ x ∈ s, Cooling.val (X x) v)/l^q = b}

def demand (V W : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) := sSup (signals V W ν q)

theorem signals_le {a : ℝ} (ha : a ∈ signals V W ν q) : a ≤ L*(H:ℝ) := by
  rcases ha with rfl|⟨l,hl,s,X,h,v,_,hn,rfl⟩
  · positivity
  apply (div_le_iff₀ (by positivity)).mpr
  have he : (s.card:ℝ) ≤ L*(H:ℝ) := by
    simpa [Cell] using (Nat.cast_le.mpr (card_le_univ s) :
      (s.card:ℝ) ≤ Fintype.card (Cell L H))
  refine le_trans ?_ (he.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)))
  have hx (x) (hx : x ∈ s) : Cooling.val (X x) v ≤ 1 := by
    refine ((le_abs_self _).trans (val_bound _ _)).trans ?_
    rw [hn,one_pow,mul_one]
    exact (h x hx).tail.norm
  simpa using sum_le_sum hx

theorem demand_bounds (V W : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) :
    demand V W ν q ∈ Set.Icc (0:ℝ) (L*(H:ℝ)) := by
  have hz : (0:ℝ) ∈ signals V W ν q := Or.inl rfl
  exact ⟨le_csSup ⟨_,fun _ h => signals_le h⟩ hz,
    csSup_le ⟨_,hz⟩ fun _ h => signals_le h⟩

theorem high_signal (hp : 0 < demand V W ν q) :
    ∃ l ≥ (1:ℝ), ∃ s X, Detects V W ν l 1 s X ∧ ∃ v ∈ W, ‖v‖ = 1 ∧
      demand V W ν q*l^q/2 < ∑ x ∈ s, Cooling.val (X x) v := by
  have hz : (0:ℝ) ∈ signals V W ν q := Or.inl rfl
  obtain ⟨b,hb,he⟩ := exists_lt_of_lt_csSup (s := signals V W ν q) ⟨_,hz⟩ (half_lt_self hp)
  rcases hb with rfl|⟨l,hl,s,X,h,v,hv,hn,rfl⟩
  · exact (not_lt_of_ge (half_pos hp).le he).elim
  exact ⟨l,hl,s,X,h,v,hv,hn,by unfold demand; linarith only [(lt_div_iff₀ (by positivity)).mp he]⟩

theorem Detects.sum (h : Detects V W ν l M s X) (hl : 1 ≤ l) (hm : 0 < M)
    (hv : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) :
    (∑ x ∈ s, Cooling.val (X x) v) ≤ M*l^q*demand V W ν q := by
  let Y := fun x => ((M⁻¹:ℝ):ℂ) • X x
  have hy : Detects V W ν l 1 s Y := fun x hx => (h x hx).normalize hm
  have hs : (∑ x ∈ s, Cooling.val (Y x) v)/l^q ∈ signals V W ν q :=
    Or.inr ⟨l,hl,s,Y,hy,v,hv,hn,rfl⟩
  have he : (∑ x ∈ s, Cooling.val (Y x) v)/l^q ≤ demand V W ν q :=
    le_csSup ⟨_,fun _ hz => signals_le hz⟩ hs
  simp only [Y,val_smul,← mul_sum] at he
  rw [div_le_iff₀ (by positivity),inv_mul_le_iff₀ hm] at he
  exact he.trans_eq (by ring)
end

end FCI.Bose.Spin
