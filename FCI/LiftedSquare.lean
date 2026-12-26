module

public import FCI.PatchPhysical
public import FCI.Packing

/-!
# A lifted square embedded in an arbitrary twisted torus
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

def coords (p : Point) : Site := ((p.1:ℤ),(p.2:ℤ))

@[simp] theorem coords_add (p q : Point) : coords (p+q) = coords p + coords q := by
  ext <;> simp [coords]

theorem size_Z {p : Point} {m : ℕ} (h : InBox m p) : ‖Z (coords p)‖ ≤ 4*(m:ℝ) := by
  refine (lattice_upper (coords p)).trans ?_
  simp only [coords,Int.natAbs_natCast]
  linarith only [(Nat.cast_le (α := ℝ)).mpr h.1.le,(Nat.cast_le (α := ℝ)).mpr h.2.le]

def place (c : Cell L H) (p : Point) := c + cellOf L H (coords p)

@[simp] theorem place_add (c : Cell L H) (p q : Point) :
    place c (p+q) = place c p + cellOf L H (coords q) := by
  simp only [place,coords_add,map_add,add_assoc]

structure Fits (L H B : ℕ) : Prop where
  pos : 0 < B
  left : 128*B^1024 ≤ L
  right : 128*B^1024 ≤ H

def side (B : ℕ) := 10*B^1024

variable {p q : Point} {z : Cell L H}

theorem Fits.lift (h : Fits L H B) (hp : InBox (side B) p) (hq : InBox (side B) q)
    (hb : b ≤ B) (ha : sep (place c p) z ≤ (b:ℝ)^2)
    (ha' : sep (place c q) z ≤ (b:ℝ)^2) :
    coords p + short (z-place c p) = coords q + short (z-place c q) := by
  let r (p : Point) := coords p + short (z-place c p)
  have he (p) : cellOf L H (r p) = z-c := by
    unfold r
    rw [map_add,short_projects,place]
    abel
  have hk : cellOf L H (r p-r q) = 0 := by rw [map_sub,he,he,sub_self]
  have hg : 0 < (B:ℝ)^1024 := pow_pos (Nat.cast_pos.mpr h.pos) _
  have h₀ : (b:ℝ)^2 ≤ (B:ℝ)^1024 := by
    exact_mod_cast (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right h.pos (show 2 ≤ 1024 by decide))
  have upper (a : Point) (hs : InBox (side B) a) (ht : sep (place c a) z ≤ (b:ℝ)^2) :
      ‖Z (r a)‖ ≤ 41*(B:ℝ)^1024 := by
    unfold r
    rw [Z_add]
    refine (norm_add_le ..).trans ?_
    have h₁ := size_Z hs
    simp only [side,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
    unfold sep at ht
    linarith
  have hu : ‖Z (r p-r q)‖ < 128*(B:ℝ)^1024 := by
    rw [sub_eq_add_neg,Z_add,Z_neg,← sub_eq_add_neg]
    exact (norm_sub_le ..).trans_lt (by linarith only [upper p hp ha,upper q hq ha',hg])
  exact sub_eq_zero.mp (cellOf_small hk
    (hu.trans_le (by exact_mod_cast h.left)) (hu.trans_le (by exact_mod_cast h.right)))

theorem Fits.close (h : Fits L H B) (hp : InBox (side B) p) (hq : InBox (side B) q)
    (hb : b ≤ B) (ha : sep (place c p) z ≤ (b:ℝ)^2)
    (ha' : sep (place c q) z ≤ (b:ℝ)^2) : Near (2*b^2) p q := by
  have one (y : Cell L H) (hy : sep y z ≤ (b:ℝ)^2) :
      (short (z-y)).1.natAbs ≤ b^2 ∧ (short (z-y)).2.natAbs ≤ b^2 := by
    exact_mod_cast And.intro ((component_bound _).1.trans hy) ((component_bound _).2.trans hy)
  have h₁ := one _ ha
  have h₂ := one _ ha'
  have he := h.lift hp hq hb ha ha'
  simp only [coords,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Routing.Near,Routing.Close] at he ⊢
  omega

theorem Fits.inject (h : Fits L H B) (hp : InBox (side B) p) (hq : InBox (side B) q)
    (he : place c p = place c q) : p = q := by
  have hk := h.close (c := c) (z := place c q) hp hq (Nat.zero_le _)
    (by simp [he]) (by simp)
  exact Routing.Near.zero (by simpa using hk)

theorem near_norm {d : ℕ} (h : Near d p q) (c : Cell L H) :
    sep (place c p) (place c q) ≤ 4*(d:ℝ) := by
  refine (sep_le (u := coords q-coords p) (by rw [map_sub,place,place]; abel)).trans
    ((lattice_upper _).trans ?_)
  have e : (coords q-coords p).1.natAbs + (coords q-coords p).2.natAbs ≤ 2*d := by
    simp only [coords,Routing.Near,Routing.Close,Prod.fst_sub,Prod.snd_sub] at *
    omega
  rw [← Nat.cast_add]
  convert mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by norm_num : (0:ℝ) ≤ 2) using 1
  push_cast
  ring

end Motion
end FCI.Box
