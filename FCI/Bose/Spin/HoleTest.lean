module

public import FCI.Bose.Spin.Sectors
public import FCI.HoleSector
public import FCI.Bose.Net.Obstruction

/-!
# Transferring an estimate on strictly local hole probes to arbitrary tails
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Net

section
variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {d : ℤ}
    {A : EndC L H} {ν l M : ℝ}

theorem SqrtTail.shells (h : SqrtTail x d ν l M A) :
    ∃ Y : ℕ → EndC L H, Y 0 = 0 ∧ Tendsto Y atTop (𝓝 A) ∧
      ∀ n : ℕ, Supported (sites (inside x ((l+1+n)^2))) d (Y (n+1)-Y n) ∧
        ‖Y (n+1)-Y n‖ ≤ 2*M*attenuation ν n := by
  let S (n : ℕ) := sites (inside x ((l+(n:ℝ))^2))
  have ha (n : ℕ) : ∃ Y, Supported (S n) d Y ∧
      ‖A-Y‖ ≤ M * attenuation ν n ∧ (n = 0 → Y = 0) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨0,Supported.zero ..,by simpa [attenuation] using h.norm,fun _ => rfl⟩
    obtain ⟨Y,hy,he⟩ := h.approx (l+n) (by simp)
    rw [add_sub_cancel_left] at he
    exact ⟨Y,hy,he,fun he => (hn he).elim⟩
  choose Y hy he hz using ha
  refine ⟨Y,hz 0 rfl,tendsto_iff_norm_sub_tendsto_zero.mpr ?_,fun n => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (attenuation_tends h.pos).const_mul M)
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev]
    exact he n
  · rw [show l+1+n = l+↑(n+1:ℕ) by push_cast; ring]
    refine ⟨(hy (n+1)).sub ((hy n).mono (sites_mono (inside_mono (pow_le_pow_left₀
      (by linarith [h.one, Nat.cast_nonneg (α := ℝ) n]) (by simp) _) x))),?_⟩
    have hh := norm_sub_le_norm_sub_add_norm_sub (Y (n+1)) A (Y n)
    rw [norm_sub_rev (Y (n+1)) A] at hh
    have hi := (he (n+1)).trans (mul_le_mul_of_nonneg_left
      (attenuation_mono h.pos.le (show (n:ℝ) ≤ ↑(n+1:ℕ) by simp)) h.nn)
    linarith only [hi,hh,he n]

theorem SqrtTail.global (h : SqrtTail x d ν l M A) : Supported univ d A := by
  obtain ⟨Y,hz,ht,hs⟩ := h.shells
  refine (Supported.closed _ d).mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  change Supported univ d (Y n)
  rw [← sub_zero (Y n),← hz,← sum_range_sub]
  exact Supported.sum (fun i _ => (hs i).1.mono (subset_univ _))
end

section
variable {L H : ℕ} {V : Submodule ℂ (Space L H)} {B : EndC L H}
theorem Kills.mean (h : Kills V B) : pairMean V B = 0 := by
  rw [pairMean,smul_apply,sum_apply]
  suffices ∀ w ∈ V, expectation w B = 0 by
    rw [sum_eq_zero (fun _ _ => this _ (Subtype.property _)),smul_zero]
  intro w hw
  change Cooling.val B w = 0
  rw [Cooling.val,h w hw,inner_zero_right,Complex.zero_re]

theorem Kills.deviation (h : Kills V B) (v : Space L H) :
    Net.offsetMean V v B = Cooling.val B v := by
  rw [Net.offsetMean,sub_apply,smul_apply,h.mean,smul_zero,sub_zero]
  rfl

theorem Kills.total {ι : Type*} [Fintype ι] {Y : ι → EndC L H} (h : ∀ i, Kills V (Y i)) :
    Kills V (∑ i, Y i) := by
  intro v hv
  rw [sum_apply,sum_eq_zero fun i _ => h i v hv]

variable [NeZero L] [NeZero H]

def HoleTest (L H N : ℕ) [NeZero L] [NeZero H] (t : Twist) (d : ℕ) (Z : ℝ) :=
  ∀ n < N, ∀ v ∈ Bose.ground L H t n, ∀ l ≥ (1:ℝ), ∀ M ≥ (0:ℝ), ∀ Y : Cell L H → EndC L H,
    (∀ x, Supported (sites (inside x (l^2))) 0 (Y x) ∧ ‖Y x‖ ≤ M) →
    |offsetMean (Bose.ground L H t N) v (∑ x, Y x)| ≤ Z * (N-(n:ℝ)) * ‖v‖^2 * l^d * M
end

section
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {d : ℕ}
    {Z ν l M : ℝ} {v : Space L H} {Y : Cell L H → EndC L H}

theorem HoleTest.shells (h : HoleTest L H N t d Z) (hd : 0 < d) (hz : 0 ≤ Z)
    (hn : n < N) (hv : v ∈ Bose.ground L H t n) (hy : ∀ x, SqrtTail x 0 ν l M (Y x)) :
    |offsetMean (Bose.ground L H t N) v (∑ x, Y x)| ≤
    holeFactor ν d * (Z * (N-(n:ℝ)) * ‖v‖^2) * l^d * M := by
  choose A ha ht hs using fun x => (hy x).shells
  let F := offsetMean (Bose.ground L H t N) v
  have hl := (hy 0).one
  have hm := (hy 0).nn
  have hp := (hy 0).pos
  have hc : 0 ≤ (N:ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn.le)
  refine hole_shells (f := fun i => F (∑ x, A x i)) hp hl hm (by positivity) hd
    (by simp [ha]) (F.continuous.continuousAt.tendsto.comp (tendsto_finsetSum univ
      (fun x _ => ht x))) ?_
  intro i
  rw [← map_sub,← sum_sub_distrib]
  exact h n hn v hv _ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ (mul_nonneg (by positivity) (attenuation_pos ..).le) _ (fun x => hs x i)

theorem HoleTest.defect (h : HoleTest L H N t d Z) (hd : 0 < d) (hz : 0 ≤ Z)
    (hy : Tests (Bose.ground L H t N) ν l M Y) :
    DefectBound t N (∑ x, Y x) (holeFactor ν d * Z * l^d * M) := by
  intro n hn v hv
  have hk := Kills.total (fun x => (hy x).2.1)
  rcases hn.eq_or_lt with rfl|h₁
  · rw [Cooling.val,hk _ hv,inner_zero_right,Complex.zero_re,abs_zero,sub_self,mul_zero,zero_mul]
  rw [← hk.deviation]
  exact (h.shells hd hz h₁ hv (fun x => (hy x).1)).trans_eq (by ring)

theorem Tests.conserves {V : Submodule ℂ (Space L H)} (hy : Tests V ν l M Y) :
    Conserves (∑ x, Y x : EndC L H).toLinearMap :=
  (Supported.sum fun x _ => (hy x).1.global).conserves
end

end FCI.Bose.Spin
