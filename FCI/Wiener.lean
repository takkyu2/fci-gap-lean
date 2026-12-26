module

public import FCI.GaussianMoment

/-!
# Exponentially weighted Fourier series on the cell lattice

The norm estimate pays for all displacements, even those giving the same
hop after folding onto a finite torus.
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

def cost (r : ℝ) (a : Site → ℂ) (z : Site) := weight r z * ‖a z‖
def mass (r : ℝ) (a : Site → ℂ) := ∑' z, cost r a z

structure Expands (r : ℝ) (f : Twist → ℂ) (a : Site → ℂ) : Prop where
  finite : Summable (cost r a)
  value : ∀ t, HasSum (fun z => character z t * a z) (f t)

def Budget (r C : ℝ) (f : Twist → ℂ) : Prop := ∃ a, Expands r f a ∧ mass r a ≤ C
def Local (r : ℝ) (f : Twist → ℂ) : Prop := ∃ a, Expands r f a

variable {r C B : ℝ} {f g : Twist → ℂ} {a b : Site → ℂ}

theorem cost_nn (r : ℝ) (a : Site → ℂ) : 0 ≤ cost r a :=
  fun _ => mul_nonneg (weight_pos _ _).le (norm_nonneg _)

theorem mass_nn (r : ℝ) (a : Site → ℂ) : 0 ≤ mass r a :=
  tsum_nonneg (cost_nn r a)

theorem Budget.nn (h : Budget r C f) : 0 ≤ C := by
  obtain ⟨a,_,ha⟩ := h
  exact (mass_nn r a).trans ha

theorem Expands.absolute (h : Expands r f a) : Summable fun z => ‖a z‖ :=
  ((h.value 0).summable.norm).congr fun z => by rw [norm_mul,unit,one_mul]

theorem cost_mono {s : ℝ} (hs : s ≤ r) (a : Site → ℂ) (z : Site) :
    cost s a z ≤ cost r a z := by
  unfold cost weight
  gcongr

theorem Expands.lower (h : Expands r f a) {s : ℝ} (hs : s ≤ r) : Expands s f a :=
  ⟨h.finite.of_nonneg_of_le (cost_nn _ _) (cost_mono hs _),h.value⟩

theorem Expands.bound (h : Expands r f a) (hr : 0 ≤ r) (t : Twist) : ‖f t‖ ≤ mass r a := by
  rw [← (h.value t).tsum_eq]
  apply (norm_tsum_le_tsum_norm (h.value t).summable.norm).trans
  apply (h.value t).summable.norm.tsum_le_tsum _ h.finite
  intro z
  rw [norm_mul,unit,cost]
  exact mul_le_mul_of_nonneg_right (weight_one hr _) (norm_nonneg _)

theorem Expands.neg (h : Expands r f a) : Expands r (fun t => -f t) (fun z => -a z) := by
  constructor
  · exact h.finite.congr fun z => by simp [cost]
  · exact fun t => by simpa only [mul_neg] using (h.value t).neg

theorem Expands.add (h : Expands r f a) (k : Expands r g b) :
    Expands r (fun t => f t+g t) (fun z => a z+b z) := by
  constructor
  · apply (h.finite.add k.finite).of_nonneg_of_le (cost_nn _ _)
    intro z
    unfold cost
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le
  · exact fun t => by simpa only [mul_add] using (h.value t).add (k.value t)

theorem Expands.mass_add (h : Expands r f a) (k : Expands r g b) :
    mass r (fun z => a z+b z) ≤ mass r a + mass r b := by
  unfold mass
  rw [← h.finite.tsum_add k.finite]
  apply (h.add k).finite.tsum_le_tsum _ (h.finite.add k.finite)
  intro z
  unfold cost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le

theorem Budget.add (h : Budget r C f) (k : Budget r B g) :
    Budget r (C+B) (fun t => f t + g t) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  exact ⟨_,ha.add hb,(ha.mass_add hb).trans (add_le_add hu hv)⟩

theorem Budget.neg (h : Budget r C f) : Budget r C (fun t => -f t) := by
  obtain ⟨a,ha,hu⟩ := h
  exact ⟨_,ha.neg,by simpa only [mass,cost,norm_neg] using hu⟩

theorem spike (r : ℝ) (w : Site) (x : ℂ) :
    Budget r (weight r w * ‖x‖) (fun t => character w t * x) := by
  let a := fun z => if z = w then x else 0
  have he : HasSum (cost r a) (weight r w * ‖x‖) := by
    have h : cost r a = fun z => if z = w then weight r w * ‖x‖ else 0 := by
      funext z
      by_cases hz : z = w <;> simp [cost,a,hz]
    rw [h]
    exact hasSum_ite_eq _ _
  refine ⟨a,⟨he.summable,fun t => ?_⟩,he.tsum_eq.le⟩
  rw [show (fun z => character z t * a z) =
      (fun z => if z = w then character w t * x else 0) by
    funext z
    by_cases hz : z = w <;> simp [a,hz]]
  exact hasSum_ite_eq _ _

theorem const (r : ℝ) (x : ℂ) : Budget r ‖x‖ (fun _ => x) := by
  simpa [weight,radius_zero,character_zero] using spike r 0 x

theorem Budget.locality (h : Budget r C f) : Local r f := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨a,ha⟩

theorem Local.budget (h : Local r f) : ∃ C, Budget r C f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨mass r a,_,ha,le_rfl⟩

end FCI.Harmonic
