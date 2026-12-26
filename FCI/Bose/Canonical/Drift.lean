module

public import FCI.Bose.Canonical.Total

/-!
# Local drift identities without restricting the occupation of a site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}
open Matrix Hol
variable {Q : Matrix ι ι ℂ}

theorem pair_create (f g : ι → ℂ) (hv : Below n v) (hk : n < K) :
    pair K f (LinearMap.adjoint (mode K g) v) =
      LinearMap.adjoint (mode K g) (pair K f v) +
        (2:ℂ) • ((coeff:ℂ) • (kernel f g • mode K f v)) := by
  rw [pair_apply,mode_adjoint f g (hv.free hk),map_add,mode_adjoint f g ((hv.mode f).free hk),
    map_smul,pair_apply,map_smul,add_assoc,smul_add,smul_add,two_smul,kernel]

def drift (f g : ι → ℂ) (v : Ket ι K) :=
  ip (pair K f (density K g v)) (pair K f v) - ‖pair K f (mode K g v)‖^2

theorem drift_eq (f g : ι → ℂ) (hv : Below n v) (hk : n < K) :
    drift f g v =
      2 * ip ((coeff:ℂ) • (kernel f g • mode K f (mode K g v))) (pair K f v) := by
  rw [drift,density,LinearMap.comp_apply,pair_create f g (hv.mode g) hk,
    ip,inner_add_left,LinearMap.adjoint_inner_left,mode_pair,Complex.add_re,two_smul,inner_add_left,
    Complex.add_re,← ip_self (pair K f (mode K g v))]
  unfold ip
  ring

theorem density_number (hQ : Fock.Projector Q) (g : ι → ℂ) (hv : Below n v) (hk : n < K) :
    ip (density K g v) (number K Q v) =
      countQ Q (mode K g v) + ip (mode K g v) (mode K (g ᵥ* Q) v) := by
  rw [ip,density,LinearMap.comp_apply,LinearMap.adjoint_inner_left,mode_number hQ g hv hk,
    inner_add_right,Complex.add_re]
  exact congrArg (· + _) (number_ip Q _)

theorem density_total (g : ι → ℂ) (hv : Below n v) (hk : n < K) :
    ip (density K g v) (particles ι K v) =
      ip (mode K g v) (particles ι K (mode K g v)) + ‖mode K g v‖^2 := by
  rw [particles,density_number id_proj g hv hk,vecMul_one,ip_self,number_ip]

end FCI.Bose.Canonical
