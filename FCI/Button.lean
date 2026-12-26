module

public import FCI.Shot

/-!
# Physical measurement words and a common envelope
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock

variable {L H N : ℕ}

def jetRow (t : Twist) (x : Cell L H) (c : ℂ) (n : ℕ) :=
  fun i => iteratedDeriv n (localRow t x i) c

def button (b : Scan) (t : Twist) (c : ℂ) (x : Cell L H) : Word L H :=
  let f := jetRow t x c
  match b with
  | .two => [f 0, f 1]
  | .three => [f 0, f 1, f 2]

def leakWord (t : Twist) (i : Fin 2) (x : Cell L H) : Word L H :=
  [(1-lower L H t) (x,i)]

def pinRow (x : Cell L H) (i : Fin 2) := (1 : Hopping (Cell L H)) (x,i)

theorem pin_mode (x : Cell L H) (i : Fin 2) : mode (pinRow x i) = ann (x,i) := by
  simp [mode,pinRow,Matrix.one_apply]

theorem button_length (b : Scan) (t : Twist) (c : ℂ) (x : Cell L H) :
    (button b t c x).length = b.p := by cases b <;> rfl

theorem button_scaled (b : Scan) (t : Twist) (c : ℂ) (x : Cell L H) :
    Scaled (word (button b t c x)) := by
  cases b
  · exact scaled_two ..
  · exact scaled_three ..

theorem button_read (b : Scan) (t : Twist) (c : ℂ) (x : Cell L H) (v : Space L H) :
    word (button b t c x) v = probe b t v x c := by cases b <;> rfl

theorem third_read (t : Twist) (c : ℂ) (x : Cell L H) (v : Space L H) :
    ‖probe .three t v x c‖ = ‖mode (jetRow t x c 2) (probe .two t v x c)‖ :=
  (norm_mode_word (jetRow t x c 2) (button .two t c x) v).symm

theorem leak_zero {t : Twist} {v : Space L H} (hv : v ∈ ground L H t N) (x : Cell L H) (i : Fin 2) :
    word (leakWord t i x) v = 0 :=
  (show ZeroMode t N v from hv).low _

variable [NeZero L] [NeZero H]

theorem button_zero {t : Twist} {v : Space L H} (hv : v ∈ ground L H t N)
    (b : Scan) (c : ℂ) (x : Cell L H) : word (button b t c x) v = 0 := by
  have he := reading_contact t v x c
  rw [reading,density,(show ZeroMode t N v from hv).pair,norm_zero,zero_pow (by decide),mul_zero] at he
  have ht : probe .two t v x c = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (exp_pos _).ne'))
  rw [button_read]
  cases b with
  | two => exact ht
  | three => rw [← norm_eq_zero,third_read,ht,map_zero,norm_zero]

theorem button_sample (t : Twist) (v : Space L H) (x : Cell L H) :
    qword (button .two t 0 x) v = sample (lower L H t) v x := by
  rw [qword,button_read,← reading_sample]
  simp [reading]

structure Calibrated (P : Envelope) (U : Finset ℂ) : Prop where
  jets : ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (x : Cell L H)
    (c : ℂ), c ∈ insert 0 U → ∀ i ≤ 2, Rooted (2*P.r) P.C x (jetRow t x c i)
  leak : ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (x : Cell L H) (i : Fin 2),
      Rooted (2*P.r) P.C x ((1-lower L H t) (x,i))

theorem calibration (U : Finset ℂ) : ∃ P, Calibrated P U := by
  obtain ⟨r,h⟩ := some_rate
  obtain ⟨B,hB,hb⟩ := h.projections
  choose C hC hj using h.jets
  let F := fun c => ∑ i ∈ range 3, C c i
  let A := ∑ c ∈ insert 0 U, F c
  have hf (c) : 0 ≤ F c := sum_nonneg fun _ _ => hC ..
  have ha : 0 ≤ A := sum_nonneg fun _ _ => hf _
  let P : Envelope := ⟨r/4,1+A+B,by linarith [h.pos],by linarith⟩
  have he : 2*P.r = r/2 := by change 2*(r/4) = _; ring
  refine ⟨P,fun {L H} _ _ t x c hc i hi => ?_,fun {L H} _ _ t x i => ?_⟩
  · have hi' : C c i ≤ A :=
      (single_le_sum (f := C c) (fun _ _ => hC ..) (mem_range.mpr (by omega : i < 3))).trans
        (single_le_sum (f := F) (fun _ _ => hf _) hc)
    rw [he]
    exact Rooted.mono (hj c i t x) (by change C c i ≤ 1+A+B; linarith)
  · rw [he]
    exact (hb t x i).2.mono (by change B ≤ 1+A+B; linarith)

variable {P : Envelope} {U : Finset ℂ} {c : ℂ}

theorem Calibrated.buttons (h : Calibrated P U) (b : Scan) (t : Twist)
    (hc : c ∈ insert 0 U) (x : Cell L H) : Active P x x (button b t c x) := by
  refine ⟨by rw [button_length]; cases b <;> decide,fun f hf => Or.inl ?_⟩
  cases b <;> simp only [button,List.mem_cons,List.not_mem_nil,or_false] at hf
  · rcases hf with rfl|rfl <;> exact h.jets t x c hc _ (by decide)
  · rcases hf with rfl|rfl|rfl <;> exact h.jets t x c hc _ (by decide)

theorem Calibrated.leaks (h : Calibrated P U) (t : Twist) (i : Fin 2) (x : Cell L H) :
    Active P x x (leakWord t i x) := by
  refine ⟨by simp [leakWord],fun f hf => Or.inl ?_⟩
  rw [List.mem_singleton.mp hf]
  exact h.leak t x i

theorem pin_root (P : Envelope) (x : Cell L H) (i : Fin 2) :
    Rooted (2*P.r) P.C x (pinRow x i) := by
  intro p
  by_cases he : (x,i) = p
  · subst p
    simpa [pinRow,decay] using P.one
  · rw [pinRow,Matrix.one_apply_ne he,norm_zero]
    exact mul_nonneg P.Cpos.le (decay_pos ..).le

theorem Calibrated.three_le (h : Calibrated P U) (t : Twist) (v : Space L H) :
    sense U .three t v ≤ P.M^2 * sense U .two t v := by
  rw [sense,sense,mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [third_read,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (l1_mode (P.rooted_sum (h.jets t x c (mem_insert_of_mem hc) 2 le_rfl)) _) _

end FCI.Box
