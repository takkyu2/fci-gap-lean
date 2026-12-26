module

public import FCI.Absorption

/-!
# Relative bound for local tests vanishing on all auxiliary zero modes

There is no restriction on the filling or the aspect ratio in this result.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {P : LocalRates} {p : Pulse (Space L H)}
    {q : ℕ} {t : Twist} {c : ℝ}

theorem LocalCooling.kernel_form (h : LocalCooling P p)
    (hr : Relaxation p t (1/400) c) (hq : 10 ≤ q) (v : Space L H) :
    FormBound (LinearMap.ker (auxOp L H t)) P.ν q v (P.overhead q * aux t v) := by
  have hd : Dark p (LinearMap.ker (auxOp L H t)) :=
    fun w hw => (hr.1 w).trans (LinearMap.mem_ker.mp hw)
  rw [← hr.form,← zero_add (P.overhead q * _),← mul_zero (2:ℝ)]
  refine h.absorb hd hq le_rfl ?_
  intro l M Y hy
  have he (x) : p.limit (Y x) v = 0 := by
    have hz (w : Space L H) (hw : p.rate w = 0) : Cooling.val (Y x) w = 0 := by
      have hj := (hy x).2.1 w (LinearMap.mem_ker.mpr ((hr.1 w).symm.trans hw))
      rw [Cooling.val,hj,inner_zero_right,Complex.zero_re]
    refine le_antisymm (h.mix.gap.signed (fun w hw => (hz w hw).le) _) ?_
    have hi := h.mix.gap.signed (A := -Y x)
      (fun w hw => by rw [val_neg,hz w hw,neg_zero]) v
    rwa [h.mix.gap.neg,neg_nonpos] at hi
  simp only [he,sum_const_zero,abs_zero,zero_mul,le_refl]

theorem kernel_cooling :
    ∃ T : LocalRates, ∃ c : ℝ, ∃ m₀ : ℕ,
    ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
    ∀ t : Twist, ∃ p : Pulse (Space L H), LocalCooling T p ∧ Relaxation p t (1/400) c := by
  obtain ⟨R,hR,B,hB,K,_,m₀,h⟩ := cooling
  obtain ⟨P,hP⟩ := instrument
  obtain ⟨C,hC,hc⟩ := aux_upper
  have hm := P.Mpos
  let T : LocalRates := ⟨P.r,1*exp (P.r*B)*P.M^4,6*2^⌈K⌉₊*volumeSum (P.r/4),
    C,min P.r (1/3200),P.pos,by positivity,mul_nonneg (by positivity) (volumeSum_pos _),
    hC,lt_min P.pos (by norm_num),min_le_left ..,min_le_right ..⟩
  refine ⟨T,400*(K+2),m₀,?_⟩
  intro L H hL hH hl hh t
  obtain ⟨b,hf,hr⟩ := h L H hl hh t
  let j := b.terms (zero_le_one.trans (hR.trans hB)) hP
  exact ⟨b.channel,⟨⟨T.r₀_pos,T.D_nn,hr.gapped hf (by norm_num) (by norm_num),
    ⟨hC,fun v => by rw [b.rate_val]; exact hc t v⟩,j.light⟩,⟨j⟩⟩,hr⟩

theorem uniform_kernel_relative :
    ∃ ν > 0, ∃ C ≥ (0:ℝ), ∃ m₀ : ℕ,
    ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
    ∀ (t : Twist) (v : Space L H),
      FormBound (LinearMap.ker (auxOp L H t)) ν 10 v (C * aux t v) := by
  obtain ⟨T,c,m₀,h⟩ := kernel_cooling
  refine ⟨T.ν,T.decay,T.overhead 10,T.overhead_nn _,m₀,?_⟩
  intro L H hL hH hl hh t v
  obtain ⟨_,hp,hr⟩ := h L H hl hh t
  exact hp.kernel_form hr le_rfl v

end FCI.Box
