module

public import FCI.Continuous
public import FCI.HallModel

/-!
# A full turn in either physical twist only relabels momenta
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ}

def SameGrid (L H : ℕ) (θ η : Twist) : Prop :=
  ∃ e : Equiv.Perm (Cell L H), ∀ k, chi θ k = chi η (e k)

theorem freq_turn [NeZero L] (x : ℝ) (i : Fin L) (r : ℤ) :
    cis (freq (x+2*π) i*r) = cis (freq x (i+1)*r) := by
  cases L with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold freq
    rw [Fin.val_add_one]
    split
    next h =>
      subst i
      have he : (2*π*(Fin.last n).val + (x+2*π))/(↑n.succ:ℝ)*r =
          (2*π*(↑(0:ℕ):ℝ)+x)/(↑n.succ:ℝ)*r+2*π*r := by
        simp only [Fin.val_last]
        have hn : (↑n.succ:ℝ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
      rw [he,cis_add,cis_one,mul_one]
    next =>
      push_cast
      congr 1
      ring

theorem gridX (L H : ℕ) [NeZero L] (θ : Twist) : SameGrid L H (turnX θ) θ := by
  refine ⟨(Equiv.addRight (1 : Fin L)).prodCongr (Equiv.refl (Fin H)),fun k => ?_⟩
  funext r
  exact congrArg (· * _) (freq_turn θ.1 k.1 r.1)

theorem gridY (L H : ℕ) [NeZero H] (θ : Twist) : SameGrid L H (turnY θ) θ := by
  refine ⟨(Equiv.refl (Fin L)).prodCongr (Equiv.addRight (1 : Fin H)),fun k => ?_⟩
  funext r
  exact congrArg (_ * ·) (freq_turn θ.2 k.2 r.2)

variable {θ η : Twist} {k l : Cell L H}

theorem chi_cos (θ : Twist) (k : Cell L H) (z : Site) :
    (chi θ k z).re = cos (z.1 * freq θ.1 k.1 + z.2 * freq θ.2 k.2) := by
  rw [chi,← cis_add,cis,Complex.exp_ofReal_mul_I_re,mul_comm _ (z.1:ℝ),mul_comm _ (z.2:ℝ)]

theorem matching_F (he : chi θ k = chi η l) :
    F (freq θ.1 k.1) (freq θ.2 k.2) = F (freq η.1 l.1) (freq η.2 l.2) := by
  unfold F
  apply tsum_congr
  intro z
  rw [term,term,← chi_cos,he,chi_cos]

theorem matching_wave (he : chi θ k = chi η l) (z : Site) (w : ℂ) :
    Frame.wave (freq θ.1 k.1) (freq θ.2 k.2) z w =
      Frame.wave (freq η.1 l.1) (freq η.2 l.2) z w := by
  rw [Frame.wave,Frame.wave,chi_phase,chi_phase,he]

theorem matching_theta (he : chi θ k = chi η l) (j : Fin 2) (w : ℂ) :
    theta j (freq θ.1 k.1) (freq θ.2 k.2) w =
      theta j (freq η.1 l.1) (freq η.2 l.2) w := by
  unfold theta
  apply tsum_congr
  intro z
  rw [part,part,matching_wave he]

theorem matching_P (he : chi θ k = chi η l) : fibre θ P k = fibre η P l := by
  unfold fibre P
  rw [matching_F he]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [scaled, G, Matrix.of_apply, matching_theta he]
  split
  · rfl
  · simp only [gradient, matching_wave he]

theorem matching_h (he : chi θ k = chi η l) : fibre θ h k = fibre η h l := by
  have hh (z : Site) := (chi_cos θ k z).symm.trans
    ((congrArg Complex.re (congrFun he z)).trans (chi_cos η l z))
  have hx : cos (freq θ.1 k.1) = cos (freq η.1 l.1) := by simpa using hh (1,0)
  have hy : cos (freq θ.2 k.2) = cos (freq η.2 l.2) := by simpa using hh (0,1)
  have hp := matching_P he
  unfold fibre at *
  rw [h,h,hp,dispersion,dispersion,hx,hy]

theorem SameGrid.fold_eq (hs : SameGrid L H θ η) {A : ℝ → ℝ → Two}
    (ha : ∀ k l : Cell L H, chi θ k = chi η l → fibre θ A k = fibre η A l) :
    fold L H θ A = fold L H η A := by
  obtain ⟨e,he⟩ := hs
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  rw [fold_entry,fold_entry,← Equiv.sum_comp e (fun k => chi η k (-loc x+loc y) * fibre η A k i j)]
  congr 1
  exact sum_congr rfl fun k _ => by rw [he k,ha k _ (he k)]

theorem SameGrid.hopping_eq (hs : SameGrid L H θ η) :
    hopping L H θ = hopping L H η := hs.fold_eq fun _ _ => matching_h

theorem SameGrid.lower_eq (hs : SameGrid L H θ η) :
    lower L H θ = lower L H η := hs.fold_eq fun _ _ => matching_P

theorem SameGrid.row_eq (hs : SameGrid L H θ η) :
    row (L := L) (H := H) θ = row η := by
  obtain ⟨e,he⟩ := hs
  funext p z
  unfold row unscaled
  congr 1
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun k _ => by rw [he k,matching_F (he k),matching_theta (he k)]

def twistSquare : Set Twist := Set.Icc 0 (2*π) ×ˢ Set.Icc 0 (2*π)

theorem square_compact : IsCompact twistSquare := isCompact_Icc.prod isCompact_Icc

theorem wrap {Y : Type*} {f : Twist → Y}
    (hx : ∀ θ, f (turnX θ) = f θ) (hy : ∀ θ, f (turnY θ) = f θ) (θ : Twist) :
    ∃ η ∈ twistSquare, f θ = f η := by
  have hp : 0 < 2*π := by positivity
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico hp θ.1 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hp θ.2 0
  rw [zero_add] at hj hk
  let x := θ.1-j • (2*π)
  have hx' : Function.Periodic (fun a => f (a,θ.2)) (2*π) := fun a => hx (a,θ.2)
  have hy' : Function.Periodic (fun b => f (x,b)) (2*π) := fun b => hy (x,b)
  refine ⟨(x,θ.2-k • (2*π)),⟨Set.Ico_subset_Icc_self hj,Set.Ico_subset_Icc_self hk⟩,?_⟩
  exact ((hy'.sub_zsmul_eq (x := θ.2) k).trans (hx'.sub_zsmul_eq (x := θ.1) j)).symm

theorem wrap_box (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    ∃ η ∈ twistSquare, hopping L H θ = hopping L H η ∧
      row (L := L) (H := H) θ = row η := by
  let f := fun t => (hopping L H t, row (L := L) (H := H) t)
  have he {s t} (h : SameGrid L H s t) : f s = f t :=
    Prod.ext h.hopping_eq h.row_eq
  obtain ⟨η,hη,h⟩ := wrap (fun t => he (gridX L H t)) (fun t => he (gridY L H t)) θ
  exact ⟨η,hη,congrArg Prod.fst h,congrArg Prod.snd h⟩

end FCI.Box
