module

public import FCI.Bose.Canonical.Two

/-!
# A normalized canonical contact and its two commutations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

def coeff : ℝ := (√2)⁻¹

theorem coeff_sq : coeff^2 = 1/2 := by
  rw [coeff,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

def pair (K : ℕ) (f : ι → ℂ) : Act ι K :=
  (coeff:ℂ) • ((mode K f).comp (mode K f))

theorem pair_apply (f : ι → ℂ) (v : Ket ι K) :
    pair K f v = (coeff:ℂ) • mode K f (mode K f v) := rfl

theorem pair_adj (f : ι → ℂ) (v : Ket ι K) :
    LinearMap.adjoint (pair K f) v = (coeff:ℂ) • LinearMap.adjoint (mode K f)
      (LinearMap.adjoint (mode K f) v) := by
  rw [pair,map_smulₛₗ,LinearMap.adjoint_comp,LinearMap.smul_apply,LinearMap.comp_apply]
  simp

theorem pair_hit (f : ι → ℂ) (v : Ket ι K) : ‖pair K f v‖^2 = hit f v := by
  rw [pair_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,coeff_sq,hit]
  ring

theorem Below.pair (hv : Below (n+2) v) (f : ι → ℂ) :
    Below n (Canonical.pair K f v) :=
  (slab ..).smul_mem _ ((hv.ann f).ann f)

theorem Below.hit (hv : Below n v) (f : ι → ℂ) : Below n (Canonical.pair K f v) :=
  (slab ..).smul_mem _ ((hv.mode f).mode f)

theorem mode_pair (f g : ι → ℂ) (v : Ket ι K) :
    mode K f (pair K g v) = pair K g (mode K f v) := by
  rw [pair_apply,pair_apply,map_smul,mode_mode f g,mode_mode f g]

theorem pair_pair (f g : ι → ℂ) (v : Ket ι K) :
    pair K f (pair K g v) = pair K g (pair K f v) := by
  rw [pair_apply f,pair_apply f,mode_pair,mode_pair,map_smul]

def kernel (f g : ι → ℂ) := ∑ i, f i * conj (g i)

theorem twice (f g : ι → ℂ) (hv : Free v)
    (ha : Free (LinearMap.adjoint (mode K g) v)) :
    mode K f (LinearMap.adjoint (mode K g) (LinearMap.adjoint (mode K g) v)) =
      LinearMap.adjoint (mode K g) (LinearMap.adjoint (mode K g) (mode K f v)) +
        (2*kernel f g) • LinearMap.adjoint (mode K g) v := by
  rw [mode_adjoint f g ha,mode_adjoint f g hv,map_add,map_smul,kernel,two_mul,add_smul,add_assoc]

end FCI.Bose.Canonical
