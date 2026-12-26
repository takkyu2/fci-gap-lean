module

public import FCI.Bose.Sample

/-!
# The 2LH distinct sampling points and all their windings
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

theorem point_injection (i j : Site) (α β : Fin 2)
    (h : subsite α + pos i = subsite β + pos j) : i = j ∧ α = β := by
  rw [subsite,subsite,pos,pos,← Z_add,← Z_add] at h
  have e := congrArg Prod.fst (Z_injective h)
  simp only [point,wide,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.fst_add] at e
  have hab : α = β := by omega
  subst β
  exact ⟨pos_inj (add_left_cancel (show subsite α+pos i = subsite α+pos j by
    rw [subsite,pos,pos,← Z_add,← Z_add,h])),rfl⟩

theorem tile_distinct : Box.Distinct (2*L) H (tile (L := L) (H := H)) := by
  rintro ⟨x,α⟩ ⟨y,β⟩ i j he
  simp only [tile,← pos_turn,add_assoc,← pos_add] at he
  obtain ⟨hi,rfl⟩ := point_injection _ _ _ _ he
  have hxy : x = y := Box.cells_distinct (i := i) (j := j) (by
    rw [← Z_add,← Z_add,hi])
  rw [hxy]

theorem tile_count (L H : ℕ) :
    Fintype.card (Orb (Cell L H)) = 2*L*H := by
  simp only [Orb,Cell,Fintype.card_prod,Fintype.card_fin]
  ring

def seam (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :=
  (parity (turn L H j):ℂ) * conj (cis (θ.1*j.1) * cis (θ.2*j.2)) *
  Complex.exp ((conj (pos (turn L H j))*w + ((‖pos (turn L H j)‖^2:ℝ):ℂ)/2)/2)

theorem seam_common (θ : Twist) (k : Cell L H) (j : Site) (w : ℂ) :
    multiplier (freq θ.1 k.1) (freq θ.2 k.2) (turn L H j) w =
    seam θ L H j w := by
  rw [multiplier,chi_phase,chi_neg,seam]
  simp only [chi,turn,wind_cis]

theorem seam_norm (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :
    ‖seam θ L H j w‖ = exp (‖w+Z (turn (2*L) H j)‖^2/4-‖w‖^2/4) := by
  have hp : ‖(parity (turn L H j):ℂ)‖ = 1 := by
    unfold parity
    split <;> simp
  rw [seam,norm_mul,norm_mul,hp,Complex.norm_conj,norm_mul,cis_norm,cis_norm,
    one_mul,one_mul,one_mul,Complex.norm_exp,Complex.div_ofNat_re,← pos_turn]
  congr 1
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply,Complex.add_im]
  ring

end FCI.Bose
