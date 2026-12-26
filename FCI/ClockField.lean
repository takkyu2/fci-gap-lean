module

public import FCI.LiftedSquare

/-!
# An affine field for each simultaneous step, including overlaps
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {P : Params} {C : ℝ}

def Palette (P : Params) (C : ℝ) := ∀ a : Point, InBox 2 a → P.Velocity (Z (coords a)) C

theorem palette (P : Params) : ∃ C ≥ (0:ℝ), Palette P C := by
  let d := (range 2) ×ˢ (range 2)
  obtain ⟨C,hC,hv⟩ := P.velocities (d.image coords)
  refine ⟨C,hC,fun a ha => hv _ (mem_image_of_mem coords ?_)⟩
  exact mem_product.mpr ⟨mem_range.mpr ha.1,mem_range.mpr ha.2⟩

def gaugeSize (C : ℝ) (b : ℕ) := 66*C*(b:ℝ)^1024

def germ (z t : Cell L H) (m a : Point) :=
  skew (Z (coords m + short (z-t))) (Z (coords a))

theorem germ_le {z t : Cell L H} {m a : Point} (hv : P.Velocity (Z (coords a)) C)
    (hb : 0 < b) (hm : InBox (span b) m) (hz : sep t z ≤ (b:ℝ)^2) :
    ‖germ z t m a‖ ≤ gaugeSize C b := by
  refine (skew_bound ..).trans ?_
  have h₀ : (b:ℝ)^2 ≤ (b:ℝ)^1024 := by exact_mod_cast
    (Nat.pow_le_pow_right hb (by decide : 2 ≤ 1024))
  have hg : ‖Z (coords m + short (z-t))‖ ≤ 33*(b:ℝ)^1024 := by
    rw [Z_add]
    have hu := size_Z hm
    simp only [Routing.span,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
    unfold sep at hz
    exact (norm_add_le ..).trans (by linarith)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)) hv.norm
    (norm_nonneg _) (by positivity)).trans_eq (by unfold gaugeSize; ring)

theorem Fits.germ_eq (h : Fits L H B) {p q m n a : Point} {z : Cell L H}
    (hp : InBox (side B) p) (hq : InBox (side B) q) (hb : b ≤ B)
    (hz : sep (place c p) z ≤ (b:ℝ)^2) (hz' : sep (place c q) z ≤ (b:ℝ)^2)
    (he : p+n = q+m) :
    germ z (place c p) m a = germ z (place c q) n a := by
  have he' := congrArg coords he
  rw [coords_add,coords_add] at he'
  have ha := h.lift hp hq hb hz hz'
  have h' : coords m + short (z-place c p) = coords n + short (z-place c q) := by
    apply add_left_cancel (a := coords q)
    rw [← add_assoc,← he',add_assoc,add_comm (coords n),← add_assoc,ha]
    abel
  rw [germ,germ,h']

def Quiet (f : Schedule L H) (c : Cell L H) (s : Finset ι) (y : ι → Point) (b : ℕ) :=
  ∀ z, (∀ i ∈ s, ¬sep (place c (y i)) z ≤ (b:ℝ)^2) → f.vel z = 0 ∧ f.q z = 0

theorem make_schedule (h : Fits L H B) (hv : Palette P C) (hb : b ≤ B) (hb' : 0 < b)
    (hy : ∀ i ∈ s, InBox (side B) (y i)) (hw : Tick b s x y) (c : Cell L H) :
    ∃ f : Schedule L H, f.Bounded P C (gaugeSize C b) ∧ Quiet f c s y b ∧
      ∀ i ∈ s, ∃ a : Site, P.Velocity (Z a) C ∧
        place c (y i) = place c (x i)+cellOf L H a ∧
        f.Matches (place c (x i)+cellOf L H a) (Z a) b := by
  classical
  obtain ⟨a,m,ha,hm⟩ := hw
  let t (i) := place c (y i)
  have one (z : Cell L H) : ∃ v q : ℂ, P.Velocity v C ∧ ‖q‖ ≤ gaugeSize C b ∧
      ((∀ i ∈ s, ¬sep (t i) z ≤ (b:ℝ)^2) → v = 0 ∧ q = 0) ∧
      ∀ i ∈ s, sep (t i) z ≤ (b:ℝ)^2 →
        v = Z (coords (a i)) ∧ q = germ z (t i) (m i) (a i) := by
    by_cases ht : ∃ i ∈ s, sep (t i) z ≤ (b:ℝ)^2
    · obtain ⟨i,hi,hz⟩ := ht
      have h₁ := hv (a i) (ha i hi).1
      refine ⟨_,_,h₁,germ_le h₁ hb' (ha i hi).2.2 hz,fun h => (h i hi hz).elim,?_⟩
      intro j hj hz'
      obtain ⟨he,he'⟩ := hm i hi j hj (h.close (hy i hi) (hy j hj) hb hz hz')
      rw [he]
      exact ⟨rfl,h.germ_eq (hy i hi) (hy j hj) hb hz hz' he'⟩
    · have h₀ := hv (0,0) (by constructor <;> decide)
      refine ⟨_,0,h₀,?_,fun _ => ⟨by rw [show coords (0,0) = 0 by rfl]; simp,rfl⟩,fun i hi hz => (ht ⟨i,hi,hz⟩).elim⟩
      rw [norm_zero,gaugeSize]
      have := h₀.nn
      positivity
  choose v q h₁ h₂ quiet h₃ using one
  refine ⟨⟨v,q⟩,⟨h₁,h₂⟩,quiet,?_⟩
  intro i hi
  have he : place c (y i) = place c (x i)+cellOf L H (coords (a i)) := by
    rw [(ha i hi).2.1,place_add]
  refine ⟨_,hv (a i) (ha i hi).1,he,?_⟩
  rw [← he]
  intro z hz
  obtain ⟨hv',hq⟩ := h₃ z i hi hz
  refine ⟨hv',?_⟩
  have ht := (h₃ (t i) i hi (by rw [sep_self]; positivity)).2
  have hs : Z (short (t i-t i)) = 0 := norm_eq_zero.mp (sep_self _)
  change q z - q (t i) = skew (Z (short (z-t i))) _
  rw [ht,hq,germ,germ,Z_add,Z_add,hs,add_zero]
  simp only [skew,map_add]
  ring

end Motion
end FCI.Box
