module

public import FCI.Bose.Cert.Scale
public import FCI.FourDiag

/-!
# Restoring both integer scales for the symmetric form
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

def tax (h : ℕ) := ((if h=0 then 32001 else 1 : ℕ):ℝ) / 40000

theorem tax_eq (h : ℕ) : tax h = 1/40000 + if h=0 then 4/5 else 0 := by
  unfold tax
  split <;> norm_num

theorem scale_pair {d h g : ℕ} (hh : 2*h ≤ d) (hg : 2*g ≤ d) (x : ℝ) :
    rawScale d * ((scaledC rows d h g:ℝ) * scaledU d h * scaledU d g) * x =
      fourScale d * (scaledC rows d h g:ℝ) *
        (u d (2*h)/4^d * (u d (2*g)/4^d*x)) := by
  rw [scaledU_eq hh,scaledU_eq hg,rawScale,fourScale]
  have hf : (d.factorial:ℝ) ≠ 0 := by positivity
  have hc := cDen_pos
  field_simp

theorem scale_diag {d h : ℕ} (hh : 2*h ≤ d) (x : ℝ) :
    rawScale d *
      (((if h=0 then 32001 else 1) * (cDen / 20000) * fact d * scaledU d h:ℕ):ℝ) * x =
    tax h * (4^d / u d (2*h) * (u d (2*h)/4^d * (u d (2*h)/4^d*x))) := by
  have hd : 20000 ∣ cDen := by decide
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero hd,
    fact_eq,scaledU_eq hh,rawScale,tax,Nat.cast_ofNat]
  have hu := u_pos d (2*h)
  have hc := cDen_pos
  have hf : (d.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring


def normGram (d h g : ℕ) (G : ℕ → ℕ → ℝ) :=
  u d (2*h)/4^d * (u d (2*g)/4^d * G h g)

def mass (d h : ℕ) (G : ℕ → ℕ → ℝ) :=
  4^d / u d (2*h) * normGram d h h G

theorem raw_entry {d h g : ℕ} (hh : h ∈ range (dim d)) (hg : g ∈ range (dim d))
    (G : ℕ → ℕ → ℝ) :
    rawScale d * (four rows d h g:ℝ) * G h g =
      (if h=g then tax h * mass d h G else 0) -
        fourScale d * (scaledC rows d h g:ℝ) * normGram d h g G := by
  simp only [mem_range,dim] at hh hg
  have ha : 2*h ≤ d := by omega
  have hb : 2*g ≤ d := by omega
  simp only [four,Int.cast_sub,Int.cast_mul,Int.cast_natCast,mul_sub,sub_mul]
  rw [scale_pair ha hb,normGram]
  split
  · subst g
    rw [scale_diag ha,mass,normGram]
  · simp

end FCI.EvenCert
