module

public import FCI.Bose.Canonical.Window
public import FCI.Bose.GramImages

/-!
# The two-site contraction acts diagonally on the Fourier modes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
abbrev SiteId (L H : ℕ) := Fock.Orb (Cell L H)
abbrev Full (L H K : ℕ) := Ket (SiteId L H) K
variable {v : Full L H K}

def scaleArg : ℂ := (√2:ℝ)
def small (x : ℂ) := x / scaleArg
def large (x : ℂ) := scaleArg * x

theorem scale_sq : scaleArg^2 = 2 := by
  rw [scaleArg,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem scale_ne : scaleArg ≠ 0 := by
  intro h
  have hh := scale_sq
  rw [h] at hh
  norm_num at hh

@[simp] theorem scale_real : conj scaleArg = scaleArg := Complex.conj_ofReal _

@[simp] theorem norm_scale : ‖scaleArg‖ = √2 := by
  rw [scaleArg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

@[simp] theorem large_small (x : ℂ) : large (small x) = x := mul_div_cancel₀ _ scale_ne
@[simp] theorem small_large (x : ℂ) : small (large x) = x := mul_div_cancel_left₀ _ scale_ne

theorem norm_small (x : ℂ) : ‖small x‖^2 = ‖x‖^2/2 := by
  rw [small,norm_div,div_pow,norm_scale,Real.sq_sqrt (by norm_num)]

theorem norm_large (x : ℂ) : ‖large x‖^2 = 2*‖x‖^2 := by
  rw [large,norm_mul,mul_pow,norm_scale,Real.sq_sqrt (by norm_num)]

@[fun_prop] theorem small_cont : Continuous small := by unfold small; fun_prop
@[fun_prop] theorem large_cont : Continuous large := by unfold large; fun_prop

def basis (L H : ℕ) (θ : Twist) (x : ℂ) (p : SiteId L H) :=
  (envelopeAt (small x):ℂ) * Bose.basisRow θ p x

def probe (L H : ℕ) (θ : Twist) (x : ℂ) (p : SiteId L H) :=
  (envelopeAt (small x):ℂ) * (contactScale * assay θ p x)

theorem probe_sum (θ : Twist) (x : ℂ) (p : SiteId L H) :
    probe L H θ x p = ∑ i, (Bose.shrink θ i:ℂ) * basis L H θ x i * packet θ i p := by
  rw [probe,Bose.row_decomp,mul_sum]
  exact sum_congr rfl fun i _ => by rw [basis]; ring

@[fun_prop] theorem probe_cont (L H : ℕ) (θ : Twist) : Continuous (probe L H θ) := by
  apply continuous_pi
  intro p
  exact (Complex.continuous_ofReal.comp (env_cont.comp small_cont)).mul
    (continuous_const.mul (assay_diff θ p).continuous)

@[fun_prop] theorem basis_cont (L H : ℕ) (θ : Twist) : Continuous (basis L H θ) :=
  continuous_pi fun p => (Complex.continuous_ofReal.comp (env_cont.comp small_cont)).mul (Bose.basis_diff θ p).continuous

theorem ortho_split [NeZero L] [NeZero H] (θ : Twist) (g h : SiteId L H → ℂ) :
    (∑ p, (∑ i, g i * packet θ i p) * conj (∑ j, h j * packet θ j p)) =
      ∑ i, g i * conj (h i) := by
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  trans ∑ j, (g j * conj (h i)) * ∑ p, packet θ j p * conj (packet θ i p)
  · simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  simp only [packet_orth,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem window (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    Window (basis L H θ) (pristine (probe L H θ)) := by
  refine ⟨basis_cont L H θ,fun i => Bose.shrink θ i ^ 2,fun i => Bose.damping_sq _,?_⟩
  funext p
  simp only [pristine,kernel,probe_sum]
  rw [ortho_split,gram]
  exact sum_congr rfl fun i _ => by rw [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]; ring

end FCI.Bose.Canonical
