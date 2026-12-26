module

public import FCI.Curvature

/-!
# Jump of the trace connection across a side of the twist cell
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Matrix
namespace FCI.Berry
open Box

variable {U V : Type*}

theorem D_translate {Y : Twist → Matrix U V ℂ} (ha : Smooth Y) (d u t : Twist) :
    D d (fun x => Y (x+u)) t = D d Y (t+u) := by
  ext i j : 1
  have hh := ((ha i j).differentiable (by simp) (t+u)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜 := ℝ) t).add_const u)
  exact congrArg (fun L : Twist →L[ℝ] ℂ => L d) hh.fderiv

def gauge (a : Twist →L[ℝ] ℂ) (r : ℂ) (S : Matrix V V ℂ) (t : Twist) :=
  Complex.exp (a t * r) • S

theorem smooth_gauge (a : Twist →L[ℝ] ℂ) (r : ℂ) (S : Matrix V V ℂ) :
    Smooth (gauge a r S) := fun _ _ =>
  (a.contDiff.mul contDiff_const).cexp.mul contDiff_const

theorem D_gauge {d : Twist} {a : Twist →L[ℝ] ℂ} (ha : a d = 1)
    (r : ℂ) (S : Matrix V V ℂ) (t : Twist) :
    D d (gauge a r S) t = r • gauge a r S t := by
  ext i j : 1
  simp only [D,gauge,of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [((((a.hasFDerivAt (x := t)).mul_const r).cexp).mul_const (S i j)).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,ha]
  ring

variable [Fintype U] [Fintype V] [DecidableEq V] {Y : Twist → Matrix U V ℂ}

theorem Frame.edge (h : Frame Y) (u : Twist) {d : Twist} {a : Twist →L[ℝ] ℂ}
    (ha : a d = 1) (r : ℂ) (S : Matrix V V ℂ)
    (ht : ∀ t, Y (t+u) = Y t * gauge a r S t)
    (hp : ∀ t, proj Y (t+u) = proj Y t) (t : Twist) :
    connection Y d (t+u) - connection Y d t = r * Fintype.card V := by
  have hh : gauge a r S t * dual Y (t+u) = dual Y t := by
    calc
      _ = (dual Y t * Y t) * gauge a r S t * dual Y (t+u) := by
        rw [h.left,Matrix.one_mul]
      _ = dual Y t * proj Y (t+u) := by
        rw [Matrix.mul_assoc (dual Y t) (Y t),← ht,Matrix.mul_assoc,proj]
      _ = _ := by rw [hp,h.right_proj]
  have hd : D d Y (t+u) = D d Y t * gauge a r S t + r • Y (t+u) := by
    rw [← D_translate h.smooth,funext ht,D_mul h.smooth (smooth_gauge a r S),
      D_gauge ha,Matrix.mul_smul,← ht]
  rw [connection,connection,hd,Matrix.mul_add,Matrix.mul_smul,h.left,trace_add,
    trace_smul,trace_one,smul_eq_mul,← Matrix.mul_assoc,trace_mul_cycle,hh]
  abel

def fstC := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
def sndC := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

open Real in
theorem Frame.edgeX {F : Twist → Matrix U (Fin 3) ℂ} (h : Frame F)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (ht : ∀ t, F (turnX t) = cis (t.2/6) • (F t * S))
    (hp : ∀ t, proj F (turnX t) = proj F t) (t : Twist) :
    connection F dy (turnX t) - connection F dy t = Complex.I / 2 := by
  have he (x : Twist) : x + (2*π,0) = turnX x := by simp [turnX,Prod.ext_iff]
  have hj (x : Twist) : F (x+(2*π,0)) = F x * gauge sndC (Complex.I/6) S x := by
    rw [he,ht,gauge,Matrix.mul_smul,cis]
    congr 2
    change ((x.2/6:ℝ):ℂ) * Complex.I = (x.2:ℂ)*(Complex.I/6)
    push_cast
    ring
  rw [← he,h.edge _ (show sndC dy = 1 by simp [sndC,dy]) _ S hj (by simpa only [he])]
  simp
  ring

open Real in
theorem Frame.edgeY {F : Twist → Matrix U (Fin 3) ℂ} (h : Frame F)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (ht : ∀ t, F (turnY t) = cis (-t.1/6) • (F t * S))
    (hp : ∀ t, proj F (turnY t) = proj F t) (t : Twist) :
    connection F dx (turnY t) - connection F dx t = -(Complex.I / 2) := by
  have he (x : Twist) : x + (0,2*π) = turnY x := by simp [turnY,Prod.ext_iff]
  have hj (x : Twist) : F (x+(0,2*π)) = F x * gauge fstC (-Complex.I/6) S x := by
    rw [he,ht,gauge,Matrix.mul_smul,cis]
    congr 2
    change ((-x.1/6:ℝ):ℂ) * Complex.I = (x.1:ℂ)*(-Complex.I/6)
    push_cast
    ring
  rw [← he,h.edge _ (show fstC dx = 1 by simp [fstC,dx]) _ S hj (by simpa only [he])]
  simp
  ring

end FCI.Berry
