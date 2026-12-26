module

public import FCI.FluxBackground

/-!
# Compression of a local commutator to a twist-independent scalar
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

theorem Phase.proj (p : Phase F Q δ R ε n) (t : Twist) : ‖Q t‖ ≤ 1 := by
  obtain ⟨V,_,_,he,_⟩ := p.band t
  exact he.symm ▸ proj_norm V

theorem Phase.idem (p : Phase F Q δ R ε n) (t : Twist) : Q t * Q t = Q t := by
  obtain ⟨V,_,_,he,_⟩ := p.band t
  rw [he,projection_sq]

theorem scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (ht : t ∈ Berry.cell) :
    ‖Q t*phased W x A t*Q t - tr3 (Q 0*A) • Q t‖ ≤ (1+16*π*M^2)*‖A‖*ε := by
  let B := phased W x A t
  have hb := (p.blind t x _ (w.keep x t ha)).trans
    (mul_le_mul_of_nonneg_left (w.norm x A t) p.positive.le)
  have he := phase_trace p w h ha ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tr3 (Q t*B) • Q t) _).trans ?_
  erw [← sub_smul (tr3 (Q t*B)) (tr3 (Q 0*A)) (Q t),norm_smul]
  refine (add_le_add hb ((mul_le_of_le_one_right (norm_nonneg _) (p.proj t)).trans he)).trans_eq ?_
  ring

theorem bracket_local (w : Flat F W R M) (ha : Disk x R A) (hb : Disk y R B) :
    Disk x (3*R) (bracket A B) ∧ ∀ t,
      bracket (phased W x A t) (phased W y B t) = phased W x (bracket A B) t := by
  by_cases he : sep x y ≤ 2*R
  · have hr : 0 ≤ R := by linarith [sep_nn x y]
    refine ⟨(ha.enlarge (by linarith : R ≤ 3*R)).bracket_mem (hb.shift (by linarith)),fun t => ?_⟩
    rw [w.agree he hb t,phased,phased,phased,pull_bracket (w.unit x t)]
  · have hh : R+R < sep y x := by rw [sep_symm]; linarith
    have hz : bracket A B = 0 := sub_eq_zero.mpr (ha.far hh _ hb).eq
    rw [hz]
    refine ⟨Supported.zero _ _,fun t => ?_⟩
    rw [show phased W x 0 t = 0 from map_zero (Flow.pull (W x t))]
    exact sub_eq_zero.mpr ((w.keep x t ha).far hh _ (w.keep y t hb)).eq

theorem bracket_scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x R A) (hb : Disk y R B) (ht : t ∈ Berry.cell) :
    ‖Q t*bracket (phased W x A t) (phased W y B t)*Q t - tr3 (Q 0*bracket A B) • Q t‖ ≤
      (1+16*π*M^2)*(2*‖A‖*‖B‖)*ε := by
  obtain ⟨hd,he⟩ := bracket_local w ha hb
  rw [he]
  exact (scalar p w h hd ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bracket_norm A B) (by positivity)) p.positive.le)

end Flux
end FCI.Box
