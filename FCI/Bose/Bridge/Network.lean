module

public import FCI.Bose.Bridge.Clean
public import FCI.Bose.Bridge.RinseLocal
public import FCI.Bose.Bridge.ReadLocal

/-!
# Tensoring the reset without paying a volume-dependent norm
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

structure Network (S : Finset ι) where
  op : Channel (Room ι)
  unital : op 1 = 1
  contract : ∀ X, ‖op X‖ ≤ ‖X‖
  star_eq : ∀ X, op (star X) = star (op X)
  support : ∀ {T d X}, Relax.Supported T d X → Relax.Supported T d (op X)
  act : ∀ {X} {Z : BOp ι}, (∀ ψ, X (put ι ψ) = put ι (Z ψ)) →
    ∀ ψ, op X (put ι ψ) = put ι (Z ψ)
  ext : ∀ {X Y : Bounded ι}, (∀ v, Clean S v → ∀ w, Clean S w →
    ⟪v,X w⟫_ℂ = ⟪v,Y w⟫_ℂ) → op X = op Y

theorem network_exists (S : Finset ι) : Nonempty (Network S) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨1,rfl,fun X => le_rfl,fun _ => rfl,fun h => h,fun h => h,?_⟩⟩
    intro X Y h
    change X = Y
    have hc (v : Room ι) : Clean ∅ v := fun i hi => (notMem_empty i hi).elim
    exact ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => h v (hc v) w (hc w)
  | @insert i S hi ih =>
    obtain ⟨p⟩ := ih
    refine ⟨⟨p.op.comp (rinse i),by rw [ContinuousLinearMap.comp_apply,rinse_one,p.unital],
      fun X => (p.contract _).trans (rinse_le i X),
      fun X => ?_,fun h => p.support (rinse_local i h),
      fun h => p.act (rinse_put i h),?_⟩⟩
    · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rinse_star,p.star_eq]
    intro X Y h
    apply p.ext (X:=rinse i X) (Y:=rinse i Y)
    intro v hv w hw
    rw [rinse_inner,rinse_inner]
    exact sum_congr rfl fun a _ => h _ (hv.enlarge hi a) _ (hw.enlarge hi a)

def network (ι : Type) [Fintype ι] [DecidableEq ι] : Network (univ : Finset ι) :=
  Classical.choice (network_exists univ)

theorem read_ext (h : read X = read Y) : (network ι).op X = (network ι).op Y := by
  apply (network ι).ext
  intro v hv w hw
  obtain ⟨φ,rfl⟩ := hv.range
  obtain ⟨ψ,rfl⟩ := hw.range
  rw [← read_inner,h,read_inner]

end FCI.Bose.Bridge
