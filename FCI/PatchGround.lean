module

public import FCI.PatchSite
public import FCI.TerminalTest

/-!
# Chemical energy of a patch taken from any zero-mode sector
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D n N : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {f : Cell L H ↪ Cell D D} {v : Space L H} {s : Twist}

theorem chemical (hg : v ∈ ground L H s n) (hv : ‖v‖ = 1) (μ : ℝ) (N : ℕ) :
    Cooling.val (boundedOp (parent L H s μ N)) v = μ*(N-(n:ℝ)) := by
  have hm : ZeroMode s n v := hg
  have hz : samples (lower L H s) v = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [← sample_norm,hm.pair,norm_zero]; ring
  rw [empty_upper (lower_proj _) (low_iff.mp hm.low),div_eq_zero_iff,
    or_iff_left scale_pos.ne'] at hz
  have he := (energy_zero s v).mpr ⟨hm.low,(noDouble_iff v).mpr hz⟩
  change energy (physical _ μ N) v = _
  rw [physical_energy,he,zero_add,← mul_sub,← signed,signed_sector N hm.sector,hv,one_pow,mul_one]

omit [NeZero L] [NeZero H] [NeZero D] in
theorem included_nn (a : Fibres (orb f)) (A : EndC L H) (ha : ∀ v, 0 ≤ Cooling.val A v)
    (w : Space D D) : 0 ≤ Cooling.val (a.includeOp A) w := by
  rw [Cooling.val,← a.inner w (a.includeOp A w),Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [a.read_include]
  exact ha _

end FCI.Box.Patch
