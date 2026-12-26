module

public import FCI.VectorForm

/-!
# Restoring the diagonal allowance after removing the two integer scales
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

def tax (h : ℕ) := ((if h=0 then 198001 else 1 : ℕ):ℝ) / 200000

def rawScale (d : ℕ) := 1 / (2*4^d*(cDen:ℝ)*(d.factorial:ℝ)^2)

theorem rawScale_pos (d : ℕ) : 0 < rawScale d := by
  have := cDen_pos
  unfold rawScale
  positivity

theorem tax_eq (h : ℕ) : tax h = 1/200000 + if h=0 then 99/100 else 0 := by
  unfold tax
  split <;> norm_num

theorem scale_pair {d h g : ℕ} (hh : 2*h+1 ≤ d) (hg : 2*g+1 ≤ d) (x : ℝ) :
    rawScale d * ((scaledC rows d h g:ℝ) * scaledU d h * scaledU d g) * x =
      fourScale d * (scaledC rows d h g:ℝ) *
        (u d (2*h+1)/4^d * (u d (2*g+1)/4^d*x)) := by
  rw [scaledU_eq hh,scaledU_eq hg,rawScale,fourScale]
  have hf : (d.factorial:ℝ) ≠ 0 := by positivity
  have hc := cDen_pos
  field_simp

theorem scale_diag {d h : ℕ} (hh : 2*h+1 ≤ d) (x : ℝ) :
    rawScale d *
      (((if h=0 then 198001 else 1) * (cDen / 100000) * fact d * scaledU d h:ℕ):ℝ) * x =
    tax h * (4^d / u d (2*h+1) * (u d (2*h+1)/4^d * (u d (2*h+1)/4^d*x))) := by
  have hd : 100000 ∣ cDen := by decide
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero hd,
    fact_eq,scaledU_eq hh,rawScale,tax,Nat.cast_ofNat]
  have hu := u_pos d (2*h+1)
  have hc := cDen_pos
  have hf : (d.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end FCI.Cert

namespace FCI.Box
open Cert (dim u rawScale fourScale tax scaledC rows four)
open Hol

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def rawGram (d h g : ℕ) :=
  pairWeight * ip (slaterColumn t v d (2*h+1)) (slaterColumn t v d (2*g+1))

theorem relGram_eq (d h g : ℕ) :
    relGram t v d h g = u d (2*h+1)/4^d * (u d (2*g+1)/4^d * rawGram t v d h g) := by
  rw [relGram,relColumn,relColumn,ip_left,ip_right,rawGram]
  ring

theorem raw_entry {d h g : ℕ} (hh : h ∈ range (dim d)) (hg : g ∈ range (dim d)) :
    rawScale d * (four rows d h g:ℝ) * rawGram t v d h g =
      fourScale d * (scaledC rows d h g:ℝ) * relGram t v d h g +
        if h=g then tax h * fourMass t v d h else 0 := by
  simp only [mem_range,Cert.dim] at hh hg
  have ha : 2*h+1 ≤ d := by omega
  have hb : 2*g+1 ≤ d := by omega
  simp only [four,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,add_mul]
  rw [Cert.scale_pair ha hb,relGram_eq]
  split
  · subst g
    rw [Cert.scale_diag ha,fourMass,relGram_eq]
  · simp

end FCI.Box
