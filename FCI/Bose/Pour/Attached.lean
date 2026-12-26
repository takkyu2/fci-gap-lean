module

public import FCI.Bose.Pour.Aggregate

/-!
# Reading local number after pair removal with a translated second centre
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}
variable [NeZero L] [NeZero H]

def attached (t : Twist) (c : ℂ) (z : Site) (i : Fin 2) (x : Cell L H) :=
  pinRow (land x z) i :: sensor t c x

theorem attached_read (z : Site) (i : Fin 2) (x : Cell L H) (v : Space L H) :
    readout (attached t c z i x) v = ‖ann (land x z,i) (field t v x c)‖^2 := by
  rw [readout,attached,chain,LinearMap.comp_apply,← Pour.lower_sq,sensor_read]
  simp [Bose.row_apply,pinRow,Matrix.one_apply,ite_smul]

theorem Controls.attached (h : Controls P U) (hc : c ∈ U)
    (z : Site) (i : Fin 2) (x : Cell L H) :
    Active P x (land x z) (Pour.attached t c z i x) := by
  refine ⟨by simp [Pour.attached,sensor],fun f hf => ?_⟩
  rcases List.mem_cons.mp hf with rfl|ha
  · exact Or.inr (pin_root P (land x z) i)
  · exact Or.inl (or_self_iff.mp ((h.sensors t hc x).rows f ha))

theorem attached_le (hc : c ∈ U) (z : Site) (i : Fin 2) (v : Space L H) :
    pool (attached t c z i) v ≤ sense U t v := by
  apply le_trans _ (field_one hc t v)
  exact sum_le_sum fun x _ => by
    rw [attached_read,readout,sensor_read]
    exact pow_le_pow_left₀ (norm_nonneg _) (ann_contract ..) _

def bounty (j : ℕ) := ((disk 0 (Grid.D*j)).card:ℝ)/2 - 2

omit [NeZero L] [NeZero H] in
theorem Enough.bounty_bound (hn : Enough U n) (hj : j ∈ shells n) :
    |bounty j| ≤ 30 * (Grid.radius n)^2 := by
  have he := (Nat.cast_le.mpr (card_le_card (Grid.mono 0 (subradius hj)))).trans (hn.base.area (mem_singleton_self 0))
  have hs := one_le_pow₀ (n := 2) hn.base.big
  unfold bounty
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (disk 0 (Grid.D*j)).card]

theorem earning_fields (hf : Fits n L H) (hj : j ∈ shells n) (t : Twist) (c : ℂ) :
    earning (L := L) (H := H) c j t = bounty j • pool (sensor t c) -
      (fun v => ∑ z ∈ disk 0 (Grid.D*j), ∑ i : Fin 2, pool (attached t c z i) v) := by
  funext v
  have he (x : Cell L H) :
      gain (region x j) (field t v x c) =
      bounty j * readout (sensor t c x) v -
        ∑ z ∈ disk 0 (Grid.D*j), ∑ i : Fin 2, readout (attached t c z i x) v := by
    have hi : Set.InjOn (land x) ↑(disk 0 (Grid.D*j)) :=
      (disk_injective x 0 hf.horizontal hf.vertical).mono
        (coe_subset.mpr (Grid.mono _ (subradius hj)))
    rw [gain,countIn,sites,sum_product,region,Box.patch,card_image_of_injOn hi,sum_image hi,bounty,
      readout,sensor_read]
    simp only [attached_read]
  rw [earning]
  simp only [he,sum_sub_distrib,← mul_sum,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pool]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_comm

theorem credit_reg (hf : Fits n L H) (t : Twist) (c : ℂ) :
    Form (credit (L := L) (H := H) c n t) := by
  apply Form.sum (w := fun j => Grid.factor j • earning c j t)
  intro j hj
  rw [earning_fields hf hj]
  exact (((pool_reg _).smul _).sub
    (Form.sum _ fun _ _ => Form.sum _ fun _ _ => pool_reg _)).smul _

theorem reward_reg (hf : Fits n L H) (U : Finset ℂ) (t : Twist) :
    Form (reward (L := L) (H := H) U n t) :=
  Form.sum _ fun c _ => credit_reg hf t c

namespace RefillData

variable (a : RefillData P U t N L H)

theorem sensor_abs (hn : Enough U n) (hc : c ∈ U) (v : Space L H) :
    |a.drive n (pool (sensor t c)) v| ≤
        2 * rates P U * sense U t v := by
  have he := a.field_abs hn v (Equiv.refl _) (a.cal.sensors t hc)
  linarith only [he,mul_le_mul_of_nonneg_left (field_one hc t v) (rates_nn P U)]

theorem attached_abs (hn : Enough U n) (hc : c ∈ U) (z : Site) (i : Fin 2) (v : Space L H) :
    |a.drive n (pool (attached t c z i)) v| ≤
        2 * rates P U * sense U t v := by
  have he := a.field_abs hn v (Equiv.addRight (cellOf L H z))
    (a.cal.attached (t := t) hc z i)
  linarith only [he,mul_le_mul_of_nonneg_left (attached_le (t := t) hc z i v) (rates_nn P U)]

end RefillData

end FCI.Bose.Pour
