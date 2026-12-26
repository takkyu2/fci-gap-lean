module

public import FCI.Bose.Canonical.Pair

/-!
# The positive single contraction and the squared double contraction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

theorem normal (f g : ι → ℂ) (hv : Below n v) (hn : n+1 < K) :
    pair K f (LinearMap.adjoint (pair K g) v) =
      LinearMap.adjoint (pair K g) (pair K f v) +
      (2*kernel f g) • LinearMap.adjoint (mode K g) (mode K f v) +
      kernel f g ^ 2 • v := by
  have he : (coeff:ℂ)*(coeff:ℂ) = 1/2 := by
    rw [← sq,← Complex.ofReal_pow,coeff_sq]
    norm_num
  have hl : n < K := by omega
  rw [pair_adj,pair_apply,pair_adj,pair_apply,map_smul,map_smul,
    twice f g (hv.free hl) ((hv.adj g).free hn),map_add,map_smul,
    twice f g ((hv.mode f).free hl) (((hv.mode f).adj g).free hn),
    mode_adjoint f g (hv.free hl),map_smul,map_smul,← mul_smul,he,← mul_smul,he]
  unfold kernel
  module

theorem pair_inner (f g : ι → ℂ) (u : Ket ι K) (hv : Below n v) (hn : n+1 < K) :
    ⟪LinearMap.adjoint (pair K f) u,LinearMap.adjoint (pair K g) v⟫_ℂ =
      ⟪pair K g u,pair K f v⟫_ℂ +
      2 * kernel f g * ⟪mode K g u,mode K f v⟫_ℂ + kernel f g^2 * ⟪u,v⟫_ℂ := by
  rw [LinearMap.adjoint_inner_left,normal f g hv hn,inner_add_right,inner_add_right,
    inner_smul_right,inner_smul_right,LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_right]

theorem single_inner (f g : ι → ℂ) (u : Ket ι K) (hv : Free v) :
    ⟪LinearMap.adjoint (mode K f) u,LinearMap.adjoint (mode K g) v⟫_ℂ =
      ⟪mode K g u,mode K f v⟫_ℂ + kernel f g * ⟪u,v⟫_ℂ := by
  rw [LinearMap.adjoint_inner_left,mode_adjoint f g hv,inner_add_right,
    inner_smul_right,LinearMap.adjoint_inner_right,kernel]

end FCI.Bose.Canonical
