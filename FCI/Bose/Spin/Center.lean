module

public import FCI.Bose.Spin.Translate

/-!
# Moving a disk to the interior by an even number of cells
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling _root_.FCI.Frame
open Box.Mesh (Clear)

variable {R : ℝ}

theorem center_axis {L : ℕ} (hr : 1 ≤ R) (hl : 10*R ≤ L) (a : ℤ) :
    ∃ b : ℤ, ∀ z : ℤ, (z.natAbs:ℝ) ≤ R → 0 ≤ a+2*b+z ∧ a+2*b+z < L := by
  let k := ⌈R⌉₊
  have hk : R ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < R+1 := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have he : 2*k+2 < L := by
    exact_mod_cast (by linarith : 2*(k:ℝ)+2 < L)
  refine ⟨((k:ℤ)-a+1)/2,fun z hz => ?_⟩
  have hn : z.natAbs ≤ k := Nat.cast_le.mp (hz.trans hk)
  omega

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem center_box (hr : 1 ≤ R) (hl : 10*R ≤ L) (hh : 10*R ≤ H) (x : Cell L H) :
    ∃ a : Site, Clear (x+cellOf L H (2 • a)) R := by
  obtain ⟨b,hb⟩ := center_axis hr hl (loc x).1
  obtain ⟨c,hc⟩ := center_axis hr hh (loc x).2
  let a : Site := (b,c)
  have h (z : Site) (hz : (z.1.natAbs:ℝ) ≤ R) (hz' : (z.2.natAbs:ℝ) ≤ R) :
      Mesh.Fits L H (loc x+2 • a+z) := by
    simpa [Mesh.Fits,a] using And.intro (hb z.1 hz) (hc z.2 hz')
  have h₀ : Mesh.Fits L H (loc x+2 • a) := by
    have := zero_le_one.trans hr
    simpa using h 0 (by simpa) (by simpa)
  have he := h₀.resolve
  rw [map_add,cellOf_loc] at he
  exact ⟨a,by intro z hz hz'; rw [he]; exact h z hz hz'⟩

variable {t : Twist} {x : Cell L H} {A : EndC L H} {m : ℝ}

theorem Test.translate (ht : Test x m A) (hm : L*H = 2*N) (t : Twist) (b : Site) :
    ∃ B : EndC L H, Test (x+cellOf L H (2 • b)) m B ∧
      ∀ v ∈ ground L H t N, Net.offsetMean (ground L H t N) v A = Net.offsetMean (ground L H t N) v B := by
  obtain ⟨T,u,hT,z,hz,h⟩ := Net.scalar_shift hm t b
  obtain ⟨B,hB,hn,hs,he⟩ := translate_test hT (Mesh.shift_sites _ _ _) ht.localOp ht.norm ht.self
  have hq (v : Space L H) (hv : v ∈ ground L H t N) : expectation v A = expectation v B := by
    change (⟪v,A v⟫_ℂ).re = (⟪v,B v⟫_ℂ).re
    rw [← inner_eq hT v (B v),← he,h _ hv,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_mul',hz]
    simp
  have hu : Net.pairMean (ground L H t N) A = Net.pairMean (ground L H t N) B := by
    rw [Net.pairMean,smul_apply,smul_apply,sum_apply,sum_apply]
    exact congrArg (_ • ·) (sum_congr rfl fun _ _ => hq _ (Subtype.property _))
  refine ⟨B,⟨ht.size,hB,hn,hs⟩,fun v hv => ?_⟩
  rw [Net.offsetMean,sub_apply,sub_apply,smul_apply,smul_apply,hu,hq _ hv]


end FCI.Bose.Spin
