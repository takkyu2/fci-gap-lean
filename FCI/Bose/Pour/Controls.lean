module

public import FCI.Bose.Pour.Action
public import FCI.ChangeRate

/-!
# A common exponential decay estimate for the physical and detection rows
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {U : Finset ℂ} {P : Envelope} {t : Twist} {N j : ℕ}

def sensor (t : Twist) (c : ℂ) (x : Cell L H) : Word L H :=
  [fun p => beam t x p c,fun p => beam t x p c]

def upperRow (t : Twist) (i : Fin 2) (x : Cell L H) : Word L H :=
  [Canonical.upper L H t (x,i)]

theorem sensor_read (t : Twist) (c : ℂ) (x : Cell L H) (v : Space L H) :
    chain (sensor t c x) v = field t v x c := rfl

theorem upper_zero {v : Space L H} (hv : v ∈ Bose.ground L H t N) (x : Cell L H) (i : Fin 2) :
    chain (upperRow t i x) v = 0 :=
  (show Dark t N v from hv).low _

theorem sensor_zero {v : Space L H} (hv : v ∈ Bose.ground L H t N)
    (c : ℂ) (x : Cell L H) : chain (sensor t c x) v = 0 := ground_field hv x c

theorem plane_beam (t : Twist) (x : Cell L H) (i : Fin 2) (p : Orb (Cell L H)) :
    ‖plane L H t (x,i) p‖ ≤ ‖beam t x p (subsite i)‖ := by
  have he := congrArg norm (assay_centre t x p (subsite i))
  rw [← show Bose.tile (x,i) = subsite i+pos (loc x) from rfl,assay_sample,
    norm_mul,Canonical.scalar_norm,norm_mul,norm_multiplier] at he
  rw [Bose.tile,exp_sub] at he
  apply le_of_mul_le_mul_left _ (exp_pos (‖subsite i + pos (loc x)‖^2/4))
  rw [beam]
  have hu := div_le_self (exp_pos (‖subsite i + pos (loc x)‖^2/4)).le
    (one_le_exp_iff.mpr (by positivity : 0 ≤ ‖subsite i‖^2/4))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  dsimp at he
  linarith only [he,mul_nonneg (exp_pos (‖subsite i + pos (loc x)‖^2/4)).le
    (norm_nonneg (plane L H t (x,i) p))]

structure Controls (P : Envelope) (U : Finset ℂ) : Prop where
  sensors : ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) {c : ℂ},
    c ∈ U → ∀ x : Cell L H, Active P x x (sensor t c x)
  upper : ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (i : Fin 2) (x : Cell L H),
    Active P x x (upperRow t i x)

theorem controls (U : Finset ℂ) : ∃ P, Controls P U := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hC,hb⟩ := beam_root h (2+∑ w ∈ U, ‖w‖)
  let P : Envelope := ⟨r/4,1+C,div_pos h.pos (by norm_num),by linarith⟩
  have he : 2*P.r = r/2 := by dsimp [P]; ring
  refine ⟨P,fun {L H} _ _ t c hc x => ⟨by simp [sensor],fun f hf => Or.inl ?_⟩,
    fun {L H} _ _ t i x => ⟨by simp [upperRow],fun f hf => Or.inl ?_⟩⟩
  · have hw := single_le_sum (f := fun w => ‖w‖) (fun _ _ => norm_nonneg _) hc
    simp only [sensor,List.mem_cons,List.not_mem_nil,or_false,or_self] at hf
    rw [hf,he]
    exact (hb t x c (by linarith)).mono (by dsimp [P]; linarith)
  · rw [List.mem_singleton.mp hf,he]
    have hw : ‖subsite i‖ ≤ 2+∑ w ∈ U, ‖w‖ :=
      (slot_bound i).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))
    intro p
    rw [Canonical.upper,Matrix.sub_apply,show P.C = 1+C from rfl,add_mul,one_mul]
    apply (norm_sub_le ..).trans
    refine add_le_add ?_ ((plane_beam ..).trans (hb t x _ hw p))
    by_cases eq : (x,i) = p
    · subst p; simp [Box.decay]
    · rw [Matrix.one_apply_ne eq,norm_zero]
      exact (decay_pos ..).le

end FCI.Bose.Pour
