module

public import FCI.Coefficient

/-!
# Exact finite-range truncation before periodization

The matrix of a hop is computed on the infinite lattice. All paths
that become identical in a finite box retain their winding phases.
-/

@[expose] public section
noncomputable section
open Real Matrix Finset
open scoped ComplexConjugate
namespace FCI.Harmonic
open Box _root_.FCI.Frame Berry

def ball (R : ℕ) : Finset Site :=
  ((Icc (-(R:ℤ)) R) ×ˢ (Icc (-(R:ℤ)) R)).filter (fun z => radius z ≤ R)

def hop (z : Site) : Two := .of fun i j =>
  avg (fun t => cis (z.1*t.1+z.2*t.2) * h t.1 t.2 i j)

def cut (R : ℕ) (x y : ℝ) : Two := .of fun i j =>
  ∑ z ∈ ball R, cis (-(z.1*x+z.2*y)) * hop z i j

theorem in_ball (z : Site) (R : ℕ) : z ∈ ball R ↔ radius z ≤ R := by
  rw [ball,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,radius]
  omega

theorem ball_neg (z : Site) (R : ℕ) : -z ∈ ball R ↔ z ∈ ball R := by
  rw [in_ball,in_ball,radius_neg]

theorem char_cis (z : Site) (t : Twist) :
    character z t = cis (-(z.1*t.1+z.2*t.2)) := by
  rw [character,linear_apply,cis,Complex.ofReal_neg]

theorem hop_eq (z : Site) (i j : Fin 2) :
    hop z i j = fourier (fun t => h t.1 t.2 i j) z := by
  simp [hop,fourier,char_cis,add_comm]

theorem cut_entry (R : ℕ) (i j : Fin 2) (t : Twist) :
    cut R t.1 t.2 i j = ∑ z ∈ ball R, character z t * hop z i j := by
  simp only [cut,of_apply,char_cis]

theorem hop_series :
    ∃ r : ℝ, 0 < r ∧ ∀ i j,
      Expands r (fun t => h t.1 t.2 i j) (fun z => hop z i j) := by
  obtain ⟨r,hr,_,_,hh,_⟩ := symbol_local
  refine ⟨r,hr,fun i j => ?_⟩
  simp only [hop_eq]
  exact (hh i j).canonical

theorem h_symm (t : Twist) : (h t.1 t.2)ᴴ = h t.1 t.2 := by
  rw [h,conjTranspose_smul,← starRingEnd_apply,Complex.conj_ofReal,
    (P_proj _ _).compl.symm]

theorem hop_symm (z : Site) : (hop (-z))ᴴ = hop z := by
  ext i j : 1
  rw [conjTranspose_apply,← starRingEnd_apply,hop_eq,hop_eq,fourier,fourier,
    avg,avg,map_div₀,map_pow,map_mul,Complex.conj_ofReal,Complex.conj_natCast,← integral_conj]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he : conj (h t.1 t.2 j i) = h t.1 t.2 i j := congrFun (congrFun (h_symm t) i) j
  simp only [map_mul,neg_neg,character_conj,he]

theorem cut_symm (R : ℕ) (t : Twist) : (cut R t.1 t.2)ᴴ = cut R t.1 t.2 := by
  ext i j : 1
  rw [conjTranspose_apply,← starRingEnd_apply,cut_entry,cut_entry,map_sum]
  apply sum_equiv (Equiv.neg Site) (fun z => (ball_neg z R).symm)
  intro z _
  have he : conj (hop z j i) = hop (-z) i j := by
    have hh := hop_symm (-z)
    rw [neg_neg] at hh
    exact congrFun (congrFun hh i) j
  rw [map_mul,character_conj,he]
  rfl

theorem cut_smooth (R : ℕ) : Smooth (fun t => cut R t.1 t.2) := by
  intro i j
  simp only [cut_entry]
  exact ContDiff.sum fun z _ => (character_smooth z).mul contDiff_const

end FCI.Harmonic
