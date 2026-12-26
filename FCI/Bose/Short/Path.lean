module

public import FCI.Bose.Short.Rotated
public import FCI.Bose.Grid
public import FCI.Bose.Current
public import FCI.Bose.Parent
public import FCI.LogRadius

/-!
# Charged, smooth periodic interpolation and logarithmic range control
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short

open Fock Box Harmonic Matrix _root_.FCI.Frame Berry
variable {L H R N : ℕ} {θ : Twist} {r μ ε δ : ℝ}

open Level

theorem hop_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Bose.hop (A-B) = Bose.hop A - Bose.hop B := by
  simp only [Bose.hop,Matrix.sub_apply,sub_smul,sum_sub_distrib]

theorem truncated_symm (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    (truncated L H R t μ N).IsSymmetric :=
  Level.symm (spin_adj (fold_adjoint _ _ (fun x y => symbol_symm R (x,y))) _ _)

theorem truncate_diff (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    truncated L H R t μ N - hard L H t μ N =
      Bose.hop (Box.fold L H t (fun x y => symbol R x y - kinetic x y)) := by
  rw [fold_sub,hop_sub]
  unfold truncated hard kin spinHamiltonian
  abel

theorem truncated_smooth (L H R N : ℕ) (μ : ℝ) :
    Berry.Smooth (fun t => matrixOf (truncated L H R t μ N)) :=
  spin_smooth (fold_smooth _ _ (symbol_smooth R)) μ N

variable {B : Operators L H}

theorem symbol_fibre (R : ℕ) (t : Twist) (k : Cell L H) (i j : Fin 2) :
    fibre t (symbol R) k i j = ∑ z ∈ ball R, chi t k (-z) * edge z i j := by
  rw [fibre,symbol_entry R i j (freq t.1 k.1,freq t.2 k.2)]
  simp only [character_cis,chi,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]

theorem truncated_eq {t u : Twist} (hh : SameGrid L H t u) :
    truncated L H R t μ N = truncated L H R u μ N := by
  unfold truncated
  congr 1
  apply hh.fold_eq
  intro k l he
  ext i j : 1
  rw [symbol_fibre,symbol_fibre,he]

theorem path_eq {t u : Twist} (hh : SameGrid L H t u) (hb : B t = B u) (s : ℝ) :
    path L H R t μ N (B t) s = path L H R u μ N (B u) s := by
  have hp : hard L H t μ N = hard L H u μ N := by rw [hard,hard,kin_same hh]
  rw [path,path,truncated_eq hh,hp,hb]

theorem path_smooth (R : ℕ) (μ : ℝ) (N : ℕ) (s : ℝ)
    (hb : Smooth (fun t => matrixOf (B t))) :
    Smooth (fun t => matrixOf (path L H R t μ N (B t) s)) := by
  intro i j
  have hp := hard_smooth L H μ N i j
  have hc := truncated_smooth L H R N μ i j
  simp only [path,matrixOf,map_add,map_sub,map_smul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact hp.add (contDiff_const.mul (((hc.sub hp).add (hb i j))))

theorem path_one (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) (B : Module.End ℂ (Space L H)) :
    path L H R t μ N B 1 = truncated L H R t μ N + B := by
  simp only [path,Complex.ofReal_one,one_smul]
  abel

theorem path_charge (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ)
    {B : Module.End ℂ (Space L H)} (hb : Conserves B) (s : ℝ) :
    Conserves (path L H R t μ N B s) :=
  (spin_conserves _ _ _).add ((((spin_conserves _ _ _).sub
    (spin_conserves _ _ _)).add hb).smul _)

variable [NeZero L] [NeZero H]

theorem cutoff_bound {R : ℕ} {ε : ℝ}
    (he : ∀ x y i j, ‖kinetic x y i j - symbol R x y i j‖ ≤ ε)
    (t : Twist) (μ : ℝ) (N : ℕ) :
    Small (truncated L H R t μ N - hard L H t μ N) (4*(L:ℝ)*H*ε) := by
  have hh (x y i j) : ‖(symbol R x y - kinetic x y) i j‖ ≤ ε := by
    rw [Matrix.sub_apply,norm_sub_rev]
    exact he x y i j
  rw [truncate_diff]
  intro ψ
  exact (Complex.abs_re_le_norm _).trans (form_bound hh t ψ)

omit [NeZero L] [NeZero H] in
theorem cutoff_all :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      ∀ (L H : ℕ) [NeZero L] [NeZero H] (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ),
      Small (truncated L H R t μ N - hard L H t μ N) (errorScale L H R r C) := by
  obtain ⟨r,C,hr,hc,_,hs,he⟩ := estimates
  exact ⟨r,C,hr,hc,hs,fun _ _ _ _ R => cutoff_bound (he R)⟩

theorem path_small {R : ℕ} {t : Twist} {μ δ : ℝ} (hd : 0 < δ)
    {B : Module.End ℂ (Space L H)} (hb : B.IsSymmetric) (he : Small B (δ/16))
    (hc : Small (truncated L H R t μ N - hard L H t μ N) (δ/16))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let W := (s:ℂ) • (truncated L H R t μ N - hard L H t μ N + B)
    W.IsSymmetric ∧ Small W (δ/8) := by
  have hp := Level.symm (hard_hermitian (L := L) (H := H) t μ N)
  refine ⟨(((truncated_symm R t μ N).sub hp).add hb).smul (Complex.conj_ofReal s),
    ((hc.add he).smul s).mono ?_⟩
  rw [abs_of_nonneg hs.1]
  nlinarith [hs.2]


end FCI.Bose.Short
