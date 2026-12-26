module

public import FCI.Integrated

/-!
# The kernel of the unprojected Hamiltonian before truncation
-/

@[expose] public section
noncomputable section
open Matrix Finset
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι ι ℂ} {ψ : State ι}

theorem mode_mul (A B : Matrix ι ι ℂ) (i : ι) (ψ : State ι) :
    mode ((A*B) i) ψ = ∑ j, A i j • mode (B j) ψ := by
  simp only [mode_apply, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

theorem dΓ_rows (A : Matrix ι ι ℂ) (ψ : State ι) :
    dΓ A ψ = ∑ i, create i (mode (A i) ψ) := by
  simp only [dΓ, mode_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]

theorem dΓ_mul_zero (hab : A*B = A) (hb : ∀ i, mode (B i) ψ = 0) :
    dΓ A ψ = 0 := by
  rw [← hab, dΓ_rows]
  simp [mode_mul,hb]

theorem charge_at (ψ : State ι) (s : Finset ι) :
    charge ι ψ s = (s.card:ℂ) * ψ s := by
  have h : charge ι ψ = ∑ i, occ i ψ := by
    simp [charge, dΓ, Matrix.one_apply, ite_smul, occ, LinearMap.sum_apply]
  rw [h]
  change observe s (∑ i, occ i ψ) = _
  simp only [map_sum, observe_at, occ_at]
  rw [← sum_filter, show univ.filter (· ∈ s) = s by ext; simp, sum_const, nsmul_eq_mul]

theorem Sector.charge_eq {N : ℕ} (hn : Sector N ψ) : charge ι ψ = (N:ℂ) • ψ := by
  apply PiLp.ext
  intro s
  rw [charge_at, PiLp.smul_apply, smul_eq_mul]
  by_cases hs : ψ s = 0
  · simp [hs]
  · rw [hn s hs]

variable {X : Type*} [Fintype X] [DecidableEq X] {φ : State (Orb X)}

theorem NoDouble.repulsion_zero (hd : NoDouble φ) : repulsion X φ = 0 := by
  rw [repulsion, LinearMap.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  change create (x,0) (ann (x,0) (occ (x,1) φ)) = 0
  rw [← occ_ann (by simp)]
  change create (x,0) (create (x,1) (ann (x,1) (ann (x,0) φ))) = 0
  rw [hd x, map_zero, map_zero]

theorem samples_nonneg (P : Hopping X) (φ : State (Orb X)) : 0 ≤ samples P φ :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) scale_pos.le

theorem Sector.fixed {N : ℕ} (hn : Sector N φ) (h : Hopping X) (μ : ℝ) :
    physical h μ N φ = bare h φ := by
  simp [physical,hn.charge_eq]

end FCI.Fock

namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
  {ψ : State (Orb (Cell L H))}

theorem hopping_project (θ : Twist) : hopping L H θ * lower L H θ = 0 := by
  have hz : (fun k : Cell L H => fibre θ h k * fibre θ P k) = fun _ => 0 := by
    funext k
    rw [fibre, fibre, h, Matrix.smul_mul, Matrix.sub_mul, one_mul,
      (P_proj _ _).idem, sub_self, smul_zero]
  have h0 : blocks (fun _ : Cell L H => (0:Two)) = 0 := by
    ext; simp [blocks]
  unfold hopping lower fold
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (U L H θ * _),
    ← Matrix.mul_assoc (U L H θ)ᴴ, unitary', one_mul,
    Matrix.mul_assoc (U L H θ) (blocks _) (blocks _), blocks_mul, hz, h0,
    Matrix.mul_zero, Matrix.zero_mul]

theorem Low.hopping_zero (h : Low θ ψ) : dΓ (hopping L H θ) ψ = 0 :=
  dΓ_mul_zero (by rw [Matrix.mul_sub, mul_one, hopping_project, sub_zero]) h

theorem bare_nonneg (θ : Twist) (ψ : State (Orb (Cell L H))) :
    0 ≤ energy (bare (hopping L H θ)) ψ := by
  linarith [parent_bound θ ψ, samples_nonneg (lower L H θ) ψ,
    (lower_proj θ).compl.nonneg ψ]

theorem energy_zero (θ : Twist) (ψ : State (Orb (Cell L H))) :
    energy (bare (hopping L H θ)) ψ = 0 ↔ Low θ ψ ∧ NoDouble ψ := by
  constructor
  · intro he
    have hq : energy (dΓ (1-lower L H θ)) ψ = 0 := by
      linarith [parent_bound θ ψ, samples_nonneg (lower L H θ) ψ,
        (lower_proj θ).compl.nonneg ψ]
    have hl := low_iff.mpr hq
    refine ⟨hl,(noDouble_iff ψ).mpr ?_⟩
    rw [bare_energy, energy, hl.hopping_zero] at he
    simpa using he
  · rintro ⟨hl,hd⟩
    simp [energy,bare,hl.hopping_zero,hd.repulsion_zero]

theorem bare_kernel (θ : Twist) (ψ : State (Orb (Cell L H))) :
    bare (hopping L H θ) ψ = 0 ↔ Low θ ψ ∧ NoDouble ψ := by
  constructor
  · intro he
    exact (energy_zero θ ψ).mp (by simp [energy,he])
  · rintro ⟨hl,hd⟩
    simp [bare,hl.hopping_zero,hd.repulsion_zero]

theorem physical_kernel {n : ℕ} (hsize : L*H+12 < 4*n) (hn : AtLeast n ψ) (θ : Twist) :
    bare (hopping L H θ) ψ = 0 ↔
    energy (dΓ (1-lower L H θ)) ψ = 0 ∧ contact θ ψ = 0 := by
  rw [bare_kernel, ← low_iff]
  apply and_congr_right
  intro hl
  rw [← dense_contact hsize hn hl, empty_upper (lower_proj θ) (low_iff.mp hl),
    div_eq_zero_iff, or_iff_left scale_pos.ne', noDouble_iff]

/-- Charge-neutral sector, any chemical potential, all twists. -/
theorem parent_kernel {N : ℕ} (hm : L*H = 3*N) (hs : 36 < L*H)
    (hn : Sector N ψ) (θ : Twist) (μ : ℝ) :
    parent L H θ μ N ψ = 0 ↔
    energy (dΓ (1-lower L H θ)) ψ = 0 ∧ contact θ ψ = 0 := by
  rw [parent,hn.fixed]
  exact physical_kernel (by omega) hn.atLeast θ

end FCI.Box
