module

public import FCI.PulseRestrict
public import FCI.DisjointTerms
public import FCI.Invariant
public import FCI.Supply

/-!
# Graded pieces of a physical cooling channel

The same grade is imposed on components of a jump. Different jumps may
have different grades, including odd grades from local particle losses.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Cooling Fock

variable {L H : ℕ} {U V : Finset (Cell L H)}

theorem sites_mono (h : U ⊆ V) : sites U ⊆ sites V := by
  intro x hx
  exact mem_product.mpr ⟨h (mem_product.mp hx).1,mem_univ _⟩

theorem sites_disjoint (h : Disjoint U V) : Disjoint (sites U) (sites V) := by
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp h (mem_product.mp hx).1 (mem_product.mp hy).1

structure LocalPieces (p : Pulse (Space L H)) where
  b : Pieces p
  area : ∀ i, b.J i → Finset (Cell L H)
  d : p.I → ℤ
  body : ∀ i j, Supported (sites (area i j)) (d i) (b.op i j)

namespace LocalPieces
variable {p : Pulse (Space L H)} (a : LocalPieces p)

abbrev support := a.b.region a.area

theorem left (u : a.b.Index) :
    Supported (sites (a.support u)) (a.d u.1) (a.b.op u.1 u.2.1) :=
  (a.body ..).mono (sites_mono subset_union_left)

theorem right (u : a.b.Index) :
    Supported (sites (a.support u)) (a.d u.1) (a.b.op u.1 u.2.2) :=
  (a.body ..).mono (sites_mono subset_union_right)

theorem switch (i j : a.b.Index) (h : Disjoint (a.support i) (a.support j)) :
    Commute (a.b.increment i) (a.b.increment j) := by
  have he := dissipator_commute (a.left i) (a.right i) (a.left j) (a.right j)
    (sites_disjoint h)
  exact super_smul (super_smul he.symm _).symm _

theorem dynamics : LocalDynamics p.gen a.b.increment a.support :=
  ⟨a.b.total_gen,a.switch,a.b.contract a.area⟩

theorem vanishes {X : EndC L H} (hx : Supported (sites U) 0 X)
    (i : a.b.Index) (h : Disjoint (a.support i) U) : a.b.increment i X = 0 := by
  rw [Pieces.increment,smul_apply,dissipator_vanish
    (hx.commute (a.left i).adj (sites_disjoint h.symm))
    (hx.commute (a.right i) (sites_disjoint h.symm)),smul_zero]

theorem stable (U : Finset (Cell L H)) {e : ℤ} (X : EndC L H) (hx : Supported (sites U) e X) :
    Supported (sites U) e (withinOp a.b.increment a.support U X) := by
  rw [withinOp,sum_apply]
  apply Supported.sum
  intro i hi
  have he := sites_mono (show a.support i ⊆ U from (mem_filter.mp hi).2)
  rw [Pieces.increment,smul_apply]
  exact (((a.left i).mono he).dissipate ((a.right i).mono he) hx).smul _

theorem confined {e : ℤ} {X : EndC L H} (hx : Supported (sites U) e X) (t : ℝ) :
    Supported (sites U) e (evolve (withinOp a.b.increment a.support U) t X) :=
  Supported.evolve (a.stable U) t hx

end LocalPieces
end FCI.Box
