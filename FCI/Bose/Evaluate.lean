module

public import FCI.Bose.Reproduce

/-!
# Coherent kernel at the two sample points
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}
theorem translate_coherentSeed (x y : ℝ) (s i : Site) (u w : ℂ) :
    coherentSeed x y (s+i) u (w+pos s) = multiplier x y s w * coherentSeed x y i u w := by
  have hh : ((conj (Z s)*Z i).im:ℂ)*Complex.I + expo (pos s + pos i) (w + pos s)/2 =
      (conj (pos s)*w+((‖pos s‖^2:ℝ):ℂ)/2)/2 + expo (pos i) w/2 := by
    have he := translate_expo (pos s) (pos i) w
    rw [wide_area] at he
    push_cast at he ⊢
    linear_combination he/2
  unfold coherentSeed blochTerm multiplier gaussian
  rw [phase_add,pos_add,show w+pos s-(pos s+pos i) = w-pos i by ring,
    mul_assoc (phase x y s * phase x y i) (Complex.exp _) (Complex.exp _),← Complex.exp_add,hh,Complex.exp_add]
  ring

theorem translate_source (x y : ℝ) (s : Site) (u w : ℂ) :
    source x y u (w+pos s) = multiplier x y s w * source x y u w := by
  unfold source
  rw [← (Equiv.addLeft s).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  exact fun i => translate_coherentSeed x y s i u w

theorem coherentSeed_reverse (x y : ℝ) (i : Site) (w z : ℂ) :
    coherentSeed x y i w z = conj (coherentSeed x y (-i) z w) := by
  simp only [coherentSeed,blochTerm,gaussian,expo,map_mul,map_sub,map_div₀,map_ofNat,
    Complex.conj_ofReal,starRingEnd_self_apply,← Complex.exp_conj,
    pos_neg,norm_neg,map_neg,Frame.phase_conj]
  rw [mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

theorem source_reverse (x y : ℝ) (w z : ℂ) :
    source x y w z = conj (source x y z w) := by
  rw [source,source,Complex.conj_tsum,← tsum_comp_neg (fun i => conj (coherentSeed x y i z w))]
  exact tsum_congr fun i => coherentSeed_reverse ..

theorem source_basis (x y : ℝ) (α : Fin 2) (z : ℂ) :
    periodize α x y z = gaussian (subsite α) 0 * source x y (subsite α) z := by
  rw [periodize,source,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [atom,coherentSeed,mul_left_comm]
  congr 1
  rw [gaussian,gaussian,← Complex.exp_add]
  congr 1
  unfold expo
  ring

theorem source_value (x y : ℝ) (α : Fin 2) (w : ℂ) :
    weightAt α * source x y w (subsite α) = conj (periodize α x y w) / 2 := by
  rw [source_reverse,source_basis,map_mul,weightAt,
    show conj (gaussian (subsite α) 0) = gaussian (subsite α) 0 by
      simp [gaussian,expo,← Complex.exp_conj,map_ofNat]]
  ring

theorem source_sheet (θ : Twist) (w : ℂ) :
    Sheet 1 1 θ (source θ.1 θ.2 w) := by
  refine ⟨source_diff _ _ _,fun z j => ?_⟩
  rw [offset,← pos_turn,translate_source,← seam_common θ (0 : Cell 1 1)]
  simp [freq]

end FCI.Bose
