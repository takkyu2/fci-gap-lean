module

public import FCI.TerminalTest

/-!
# Uniform relative estimates for the physical Hamiltonian

A local perturbation is tested at any positive stretched exponential
rate. The constant may depend on that rate. The two vanishing conditions
are separated, with the hole-sector input needed only for the second.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

def LocalRates.reduce (P : LocalRates) (ν : ℝ) (h : 0 < ν) : LocalRates where
  r := P.r
  M := P.M
  W := P.W
  C := P.C
  ν := min P.ν ν
  pos := P.pos
  size := P.size
  weight := P.weight
  ceiling := P.ceiling
  decay := lt_min P.decay h
  space := (min_le_left ..).trans P.space
  time := (min_le_left ..).trans P.time

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist}
    {ν a l M μ b : ℝ} {p : Pulse (Space L H)} {P : LocalRates} {q : ℕ}
    {V : Submodule ℂ (Space L H)} {v : Space L H}

theorem SqrtTail.slower {x : Cell L H} {d : ℤ} {A : EndC L H}
    (h : SqrtTail x d ν l M A) (ha : 0 < a) (he : a ≤ ν) : SqrtTail x d a l M A := by
  refine ⟨ha,h.one,h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,hi⟩ := h.approx z hz
  exact ⟨Y,hy,hi.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg he) (sub_nonneg.mpr hz))) h.nn)⟩

theorem FormBound.faster (h : FormBound V a q v b) (ha : 0 < a) (he : a ≤ ν) :
    FormBound V ν q v b :=
  fun _ _ _ hy => h _ _ _ fun x => ⟨(hy x).1.slower ha he,(hy x).2⟩

theorem LocalCooling.reduce (h : LocalCooling P p) (hv : 0 < ν) :
    LocalCooling (P.reduce ν hv) p := ⟨h.mix,h.jumps⟩

def Relative (V : Submodule ℂ (Space L H)) (t : Twist) (N : ℕ)
    (μ ν : ℝ) (q : ℕ) (C : ℝ) :=
  ∀ v, FormBound V ν q v (C * energy (parent L H t μ N) v)

theorem uniform_relative :
    ∃ μ₀ > 0, ∃ m₀ : ℕ, ∀ ν > 0, ∀ q ≥ 10, ∀ Z ≥ (0:ℝ),
      ∃ C ≥ (0:ℝ), ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
      ∀ t : Twist, ∀ μ ∈ Set.Ioc 0 μ₀,
      Relative (LinearMap.ker (auxOp L H t)) t N μ ν q (C/μ) ∧
      (HoleTest L H N t (q+8) Z → Relative (ground L H t N) t N μ ν q (C/μ)) := by
  obtain ⟨P,μ₀,hμ,c,hc,D,hD,m₀,h⟩ := uniform_local_cooling
  refine ⟨μ₀,hμ,m₀,fun ν hν q hq Z hZ => ?_⟩
  let T := P.reduce ν hν
  refine ⟨T.tripletCost q Z*D,mul_nonneg (T.tripletCost_nn q hZ) hD.le,?_⟩
  intro L H N hL hH hl hh hm t μ hu
  obtain ⟨p,hp,he⟩ := h L H N hl hh hm t
  have ht : LocalCooling T p := hp.reduce hν
  have hk := he μ hu
  have hi : T.ν ≤ ν := min_le_right ..
  rw [mul_div_assoc]
  constructor
  · intro v
    have hj := hk.initial hc v
    rw [hk.relax.form] at hj
    refine ((ht.kernel_form hk.relax hq v).faster T.decay hi).mono ?_
    rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (mul_nonneg (holeFactor_nn T.decay _) hZ))) hj (aux_nn t v) (T.tripletCost_nn _ hZ)
  · intro hz v
    rw [mul_assoc]
    exact (ht.triplet hk hc hq hZ hz v).faster T.decay hi

end FCI.Box
