module

public import FCI.Bose.Cap.Uniform

/-!
# The canonical zero-padding isometry between occupation boxes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}
variable {u : Ket ι c} {d : ℕ}

def widen (h : c ≤ K) (s : Config ι c) : Config ι K := fun i => ⟨(s i).val, by omega⟩

def narrow {s : Config ι K} (hs : Within c s) : Config ι c := fun i => ⟨(s i).val, Nat.lt_succ_of_le (hs i)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem widen_within (h : c ≤ K) (s : Config ι c) : Within c (widen h s) :=
  fun i => Nat.le_of_lt_succ (s i).isLt

omit [Fintype ι] [DecidableEq ι] in
theorem widen_inj (h : c ≤ K) : Function.Injective (widen (ι:=ι) h) := by
  intro s t he
  exact funext fun i => Fin.ext (congrArg (@Fin.val (K+1)) (congrFun he i))

open scoped Classical in
def pad (_h : c ≤ K) : Ket ι c →ₗ[ℂ] Ket ι K where
  toFun u := WithLp.toLp 2 (fun s => if hs : Within c s then u (narrow hs) else 0)
  map_add' u v := by apply PiLp.ext; intro s; by_cases hs : Within c s <;> simp [hs]
  map_smul' b u := by apply PiLp.ext; intro s; by_cases hs : Within c s <;> simp [hs]

omit [DecidableEq ι] in
theorem pad_at (h : c ≤ K) (u : Ket ι c) (s : Config ι c) :
    pad h u (widen h s) = u s := by
  simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,dite_eq_left (widen_within h s)]
  rfl

omit [DecidableEq ι] in
theorem pad_limited (h : c ≤ K) (u : Ket ι c) : Limited c (pad h u) := by
  intro s hs
  by_contra hn
  simp [pad,hn] at hs

omit [DecidableEq ι] in
theorem Limited.ext (hv : Limited c v) (hw : Limited c w) (h : c ≤ K)
    (he : ∀ s, v (widen h s) = w (widen h s)) : v = w := by
  apply PiLp.ext
  intro s
  by_cases hh : Within c s
  · exact he (narrow hh)
  rw [not_ne_iff.mp (mt (hv s) hh),not_ne_iff.mp (mt (hw s) hh)]

theorem pad_inner (h : c ≤ K) (u v : Ket ι c) :
    ⟪pad h u,pad h v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective (widen h) (widen_inj h) _ _ ?_ ?_
  · intro s hs
    have he : ¬Within c s := fun hh => hs ⟨narrow hh,rfl⟩
    rw [not_ne_iff.mp (mt (pad_limited h u s) he),inner_zero_left]
  · intro b; rw [pad_at,pad_at]

theorem pad_norm (h : c ≤ K) (u : Ket ι c) : ‖pad h u‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (pad h u)),← ip_self,ip,pad_inner,←ip,ip_self,
    Real.sqrt_sq (norm_nonneg u)]

end FCI.Bose.Cap
