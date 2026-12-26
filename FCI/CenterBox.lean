module

public import FCI.TranslateBody

/-!
# Moving any ball away from both seams by a multiple of three cells
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh
open _root_.FCI.Frame Fock Screen

variable {R : ℝ}

theorem center_axis {L : ℕ} (hr : 1 ≤ R) (hl : 10*R ≤ L) (a : ℤ) :
    ∃ b : ℤ, ∀ z : ℤ, (z.natAbs:ℝ) ≤ R → 0 ≤ a+3*b+z ∧ a+3*b+z < L := by
  let k := ⌈R⌉₊
  have hk : R ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < R+1 := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have he : 2*k+2 < L := by
    exact_mod_cast (by linarith : 2*(k:ℝ)+2 < L)
  refine ⟨((k:ℤ)-a+2)/3,fun z hz => ?_⟩
  have hn : z.natAbs ≤ k := Nat.cast_le.mp (hz.trans hk)
  omega

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem center_box (hr : 1 ≤ R) (hl : 10*R ≤ L) (hh : 10*R ≤ H) (x : Cell L H) :
    ∃ a : Site, Clear (x+cellOf L H (3 • a)) R := by
  obtain ⟨b,hb⟩ := center_axis hr hl (loc x).1
  obtain ⟨c,hc⟩ := center_axis hr hh (loc x).2
  let a : Site := (b,c)
  have h (z : Site) (hz : (z.1.natAbs:ℝ) ≤ R) (hz' : (z.2.natAbs:ℝ) ≤ R) :
      Fits L H (loc x+3 • a+z) := by
    simpa [Fits,a] using And.intro (hb z.1 hz) (hc z.2 hz')
  have h₀ : Fits L H (loc x+3 • a) := by
    have := zero_le_one.trans hr
    simpa using h 0 (by simpa) (by simpa)
  have he := h₀.resolve
  rw [map_add,cellOf_loc] at he
  exact ⟨a,by intro z hz hz'; rw [he]; exact h z hz hz'⟩

theorem shift_sites (x y : Cell L H) (m : ℝ) :
    ∀ i ∈ sites (inside x m), shiftCell y i ∈ sites (inside (x+y) m) := by
  intro i hi
  have hx : sep x i.1 ≤ m := (mem_filter.mp (mem_product.mp hi).1).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [shiftCell_at,sep_add]; exact hx⟩,mem_univ _⟩

end FCI.Box.Mesh
