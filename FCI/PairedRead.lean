module

public import FCI.Meter

/-!
# Occupations after detection as sums of two-centred fields
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Grid
open _root_.FCI.Frame (Site)

variable {L H N n j : ℕ} [NeZero L] [NeZero H] {U : Finset ℂ}
    {P : Envelope} {b : Scan} {c : ℂ} {t : Twist}

def attached (b : Scan) (t : Twist) (c : ℂ) (z : Site) (i : Fin 2) (x : Cell L H) :=
  pinRow (land x z) i :: button b t c x

theorem attached_read (z : Site) (i : Fin 2) (x : Cell L H) (v : Space L H) :
    qword (attached b t c z i x) v = ‖ann (land x z,i) (probe b t v x c)‖^2 := by
  rw [qword,attached,word,LinearMap.comp_apply,pin_mode,button_read]

theorem Calibrated.attached (h : Calibrated P U) (hc : c ∈ U)
    (z : Site) (i : Fin 2) (x : Cell L H) :
    Active P x (land x z) (Box.attached b t c z i x) := by
  refine ⟨by rw [Box.attached,List.length_cons,button_length]; cases b <;> decide,fun f hf => ?_⟩
  rcases List.mem_cons.mp hf with rfl|ha
  · exact Or.inr (pin_root P (land x z) i)
  · exact Or.inl (or_self_iff.mp ((h.buttons b t (mem_insert_of_mem hc) x).rows f ha))

theorem attached_le (hc : c ∈ U) (z : Site) (i : Fin 2) (v : Space L H) :
    qfield (attached b t c z i) v ≤ sense U b t v := by
  apply le_trans _ (field_one b hc t v)
  exact sum_le_sum fun x _ => by
    rw [attached_read,qword,button_read]
    exact pow_le_pow_left₀ (norm_nonneg _) (ann_contract ..) _

def bonus (b : Scan) (c : ℂ) (j : ℕ) := ((disk c (D*j)).card:ℝ)/3 - b.p

omit [NeZero L] [NeZero H] in
theorem Large.bonus_bound (hn : Large U n) (hc : c ∈ U) (hj : j ∈ shells n) (b : Scan) :
    |bonus b c j| ≤ 20 * (radius n)^2 := by
  have he := (Nat.cast_le.mpr (card_le_card (Grid.mono c (subradius hj)))).trans (hn.area hc)
  have hs := one_le_pow₀ (n := 2) hn.big
  have hp : (b.p:ℝ) ≤ 3 := by cases b <;> norm_num [Scan.p]
  unfold bonus
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b.p,
    Nat.cast_nonneg (α := ℝ) (disk c (D*j)).card]

theorem yield_fields (hf : Fits n L H) (hj : j ∈ shells n) (b : Scan) (t : Twist) (c : ℂ) :
    yieldAt (L := L) (H := H) b c j t = bonus b c j • qfield (button b t c) -
      (fun v => ∑ z ∈ disk c (D*j), ∑ i : Fin 2, qfield (attached b t c z i) v) := by
  funext v
  have he (x : Cell L H) :
      gain b (patch c (land x) j) (probe b t v x c) =
      bonus b c j * qword (button b t c x) v -
        ∑ z ∈ disk c (D*j), ∑ i : Fin 2, qword (attached b t c z i x) v := by
    have hi : Set.InjOn (land x) ↑(disk c (D*j)) :=
      (disk_injective x c hf.horizontal hf.vertical).mono
        (coe_subset.mpr (Grid.mono _ (subradius hj)))
    rw [gain,countIn,sites,sum_product,patch,card_image_of_injOn hi,sum_image hi,bonus,
      qword,button_read]
    simp only [attached_read]
  rw [yieldAt]
  simp only [he,sum_sub_distrib,← mul_sum,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,qfield]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_comm

theorem payment_reg (hf : Fits n L H) (b : Scan) (t : Twist) (c : ℂ) :
    Regular (payment (L := L) (H := H) b c n t) := by
  apply Regular.sum (w := fun j => Grid.factor j • yieldAt b c j t)
  intro j hj
  rw [yield_fields hf hj]
  exact (((qfield_reg _).smul _).sub
    (Regular.sum _ fun _ _ => Regular.sum _ fun _ _ => qfield_reg _)).smul _

theorem reward_reg (hf : Fits n L H) (U : Finset ℂ) (b : Scan) (t : Twist) :
    Regular (reward (L := L) (H := H) U b n t) :=
  Regular.sum _ fun c _ => payment_reg hf b t c

namespace Firing

variable (a : Firing P U b t N L H)

theorem sensor_abs (hn : Large U n) (hc : c ∈ U) (v : Space L H) :
    |a.drive n (qfield (button b t c)) v| ≤
        2 * P.rateCost U * sense U b t v := by
  have he := a.field_abs hn v (Equiv.refl _) (a.cal.buttons b t (mem_insert_of_mem hc))
  linarith only [he,mul_le_mul_of_nonneg_left (field_one b hc t v) (P.rate_nn U)]

theorem attached_abs (hn : Large U n) (hc : c ∈ U) (z : Site) (i : Fin 2) (v : Space L H) :
    |a.drive n (qfield (attached b t c z i)) v| ≤
        2 * P.rateCost U * sense U b t v := by
  have he := a.field_abs hn v (Equiv.addRight (cellOf L H z))
    (a.cal.attached (b := b) (t := t) hc z i)
  linarith only [he,mul_le_mul_of_nonneg_left (attached_le (t := t) (b := b) hc z i v) (P.rate_nn U)]

end Firing

end FCI.Box
