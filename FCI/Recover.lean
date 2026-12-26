module

public import FCI.SmoothWave

/-!
# Recovering smooth physical states from a smooth family of waves

Only values and first derivatives with respect to the first particle
are necessary. The induction keeps the other particle variables free.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ContDiff ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} {v : Twist → Space L H}

def WaveSmooth (n : ℕ) (v : Twist → Space L H) :=
  ContDiff ℝ ∞ (fun p : Twist × Points n => wave L H p.1 n (v p.1) p.2)

theorem smooth_cons {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {x : T → ℂ} {w : T → Points n} (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun t => cons (x t) (w t)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa
  | succ i => simpa using contDiff_pi.mp hw i

theorem WaveSmooth.consider (hf : WaveSmooth (n+1) v) :
    ContDiff ℝ ∞ (Function.uncurry (fun (p : Twist × Points n) z =>
      wave L H p.1 (n+1) (v p.1) (cons z p.2))) := by
  exact ContDiff.comp hf (contDiff_fst.fst.prodMk (smooth_cons contDiff_snd contDiff_fst.snd))

theorem WaveSmooth.value (hf : WaveSmooth (n+1) v) (x : ℂ) :
    WaveSmooth n (fun t => modes L H t x 0 (v t)) := by
  have he := hf.consider.comp (contDiff_id.prodMk (contDiff_const (c := x)))
  simpa only [Function.comp_def,Function.uncurry, id_eq,wave_cons,oneRow,WaveSmooth] using he

theorem WaveSmooth.derivative (hf : WaveSmooth (n+1) v) (x : ℂ) :
    WaveSmooth n (fun t => modes L H t x 1 (v t)) := by
  let f := fun (p : Twist × Points n) z => wave L H p.1 (n+1) (v p.1) (cons z p.2)
  have he (p) : fderiv ℝ (f p) x 1 = wave L H p.1 n (modes L H p.1 x 1 (v p.1)) p.2 := by
    let b := (measureRow L H p.1 n p.2).toContinuousLinearMap
    have hd : HasDerivAt (f p) (wave L H p.1 n (modes L H p.1 x 1 (v p.1)) p.2) x := by
      simp only [f,wave_cons]
      exact b.hasFDerivAt.comp_hasDerivAt x (single (row_diff p.1) 0 (v p.1) x)
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  unfold WaveSmooth
  simp_rw [← he]
  exact hf.consider.fderiv_apply contDiff_const contDiff_const (by simp)

theorem recover_ann (hl : ∀ t, Low t (v t)) (x : Cell L H)
    (h0 : ContDiff ℝ ∞ (fun t => modes L H t (Z (loc x)) 0 (v t)))
    (h1 : ContDiff ℝ ∞ (fun t => modes L H t (Z (loc x)) 1 (v t))) (i : Fin 2) :
    ContDiff ℝ ∞ (fun t => ann (x,i) (v t)) := by
  let z := Z (loc x)
  have h (t) := hl t
  fin_cases i
  · have he := contDiff_const (c := (factor (loc x) 0)⁻¹) |>.smul h0
    change ContDiff ℝ ∞ (fun t => (factor (loc x) 0)⁻¹ •
      modes L H t (Z (loc x)) 0 (v t)) at he
    simp only [fun t => (h t).base x, inv_smul_smul₀ (factor_ne _ _)] at he
    exact he
  · have hu := h1.sub ((contDiff_const (c := conj z)).smul h0)
    have he := (contDiff_const (c := (factor (loc x) 1)⁻¹)).smul hu
    change ContDiff ℝ ∞ (fun t => (factor (loc x) 1)⁻¹ •
      (modes L H t z 1 (v t) - conj z • modes L H t z 0 (v t))) at he
    simp only [fun t => (h t).next x,z,add_sub_cancel_right,
      inv_smul_smul₀ (factor_ne _ _)] at he
    exact he

theorem recover_smooth (hf : WaveSmooth n v)
    (hl : ∀ t, Low t (v t)) (hn : ∀ t, Sector n (v t)) : ContDiff ℝ ∞ v := by
  induction n generalizing v with
  | zero =>
    apply (contDiff_piLp 2).mpr
    intro s
    by_cases hs : s = ∅
    · subst s
      exact ContDiff.comp hf (contDiff_id.prodMk (contDiff_const (c := (0 : Points 0))))
    · have he (t) : v t s = 0 := by
        by_contra h
        exact hs (card_eq_zero.mp (hn t s h))
      simp_rw [he]
      exact contDiff_const
  | succ n ih =>
    have ha (i : Orb (Cell L H)) : ContDiff ℝ ∞ (fun t => ann i (v t)) := by
      obtain ⟨x,i⟩ := i
      apply recover_ann hl
      · exact ih (hf.value _) (fun t => (hl t).jet _ _) (fun t => (hn t).mode _)
      · exact ih (hf.derivative _) (fun t => (hl t).jet _ _) (fun t => (hn t).mode _)
    apply (contDiff_piLp 2).mpr
    intro s
    by_cases hs : s = ∅
    · have he (t) : v t s = 0 := by
        by_contra h
        have hh := hn t s h
        simp [hs] at hh
      simp_rw [he]
      exact contDiff_const
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    have hu := (contDiff_const (c := Fock.phase i (s.erase i))).mul
      (smooth_observe (ha i) (s.erase i))
    simpa only [ann_at,ite_eq_right (notMem_erase _ _),insert_erase hi,
      ← mul_assoc,Fock.phase_mul,one_mul] using hu

end FCI.Box
