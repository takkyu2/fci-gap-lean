module

public import FCI.Bose.Canonical.Weighted
public import FCI.Bose.Canonical.Total

/-!
# Variational minima of the tilted contact on the unsaturated slab
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}

def tilted (L H K : ℕ) (t : Twist) (hp : Mild p) (s : ℝ) : Act (SiteId L H) K :=
  gradedOp L H K t hp + number K (upper L H t) - (s:ℂ) • particles (SiteId L H) K

def balance (t : Twist) (p : ℂ → ℝ) (s : ℝ) (v : Full L H K) :=
  graded t p v + countQ (upper L H t) v - s * ip v (particles (SiteId L H) K v)

theorem tilted_ip (t : Twist) (hp : Mild p) (s : ℝ) (v w : Full L H K) :
    ip w (tilted L H K t hp s v) =
      ip w (gradedOp L H K t hp v) + ip w (number K (upper L H t) v) -
        s * ip w (particles (SiteId L H) K v) := by
  simp only [tilted,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,ip,
    inner_sub_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul]

theorem tilted_diag (t : Twist) (hp : Mild p) (s : ℝ) (v : Full L H K) :
    ip v (tilted L H K t hp s v) = balance t p s v := by
  rw [tilted_ip,graded_diag,number_ip,balance]

theorem tilted_symm (t : Twist) (hp : Mild p) (s : ℝ) : (tilted L H K t hp s).IsSymmetric := by
  intro v w
  simp only [tilted,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    inner_sub_right,inner_add_right,inner_smul_right,inner_sub_left,inner_add_left,
    inner_smul_left,Complex.conj_ofReal,graded_symm t hp v w,particles,number_symm _ v w]

theorem Below.tilted (hv : Below (n+2) v) (t : Twist) (hp : Mild p) (s : ℝ) :
    Below (n+2) (Canonical.tilted L H K t hp s v) :=
  (slab ..).sub_mem ((slab ..).add_mem (Below.graded t hp _ hv) (hv.number _))
    ((slab ..).smul_mem _ (hv.number _))

structure Least (t : Twist) (hp : Mild p) (n : ℕ) (s a : ℝ) (v : Full L H K) : Prop where
  ne : v ≠ 0
  below : Below (n+2) v
  eigen : tilted L H K t hp s v = (a:ℂ) • v
  floor : ∀ w : Full L H K, Below (n+2) w → a * ‖w‖^2 ≤ balance t p s w

theorem lowest_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : End ℂ E) (W : Submodule ℂ E) [Nontrivial W]
    (ha : A.IsSymmetric) (hi : ∀ v ∈ W, A v ∈ W) :
    ∃ (a : ℝ) (v : E), v ≠ 0 ∧ v ∈ W ∧ A v = (a:ℂ) • v ∧
      ∀ w ∈ W, a * ‖w‖^2 ≤ ip w (A w) := by
  have he : (A.restrict hi).IsSymmetric := fun u w => ha u w
  obtain ⟨a,u,hu,hn,hb⟩ := Level.bottom he
  exact ⟨a,u,fun h => hn (Subtype.ext h),u.2,congrArg Subtype.val hu,fun w hw => hb ⟨w,hw⟩⟩

theorem exists_least (L H K n : ℕ) (t : Twist) (hp : Mild p) (s : ℝ) :
    ∃ (a : ℝ) (v : Full L H K), Least t hp n s a v := by
  let W := slab (SiteId L H) K (n+2)
  let e : Full L H K := EuclideanSpace.single 0 1
  have he : e ∈ W := by
    intro b hb
    have hn : b ≠ 0 := by intro hz; simp [hz,count] at hb
    simp [e,hn]
  have hz : e ≠ 0 := by simp [e]
  have : Nontrivial W := ⟨⟨⟨e,he⟩,0,fun h => hz (congrArg Subtype.val h)⟩⟩
  have hi : ∀ v ∈ W, tilted L H K t hp s v ∈ W := fun _ hv => Below.tilted hv t hp s
  obtain ⟨a,u,hn,hw,hu,hb⟩ := lowest_invariant _ W (tilted_symm t hp s) hi
  exact ⟨a,u,hn,hw,hu,fun w he => (hb w he).trans_eq (tilted_diag t hp s w)⟩

variable {hp : Mild p}

theorem Least.value (h : Least θ hp n s a v) : balance θ p s v = a * ‖v‖^2 := by
  rw [← tilted_diag θ hp,h.eigen,ip_right,ip_self]

end FCI.Bose.Canonical
