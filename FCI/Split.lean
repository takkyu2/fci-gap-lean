module

public import FCI.SplitModel
public import FCI.ProjectFrame

/-!
# Chern number at finite hopping range in the presence of a split triplet
-/

@[expose] public section
noncomputable section
open Module Matrix
namespace FCI.Box
open Level Berry Fock Harmonic

variable {L H N R : ℕ} {μ δ : ℝ} {B K : Operators L H}

theorem cut_fibre (R : ℕ) (t : Twist) (k : Cell L H) (i j : Fin 2) :
    fibre t (cut R) k i j = ∑ z ∈ ball R, chi t k (-z) * hop z i j := by
  rw [fibre,cut_entry R i j (freq t.1 k.1,freq t.2 k.2)]
  simp only [character_cis,chi,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]

theorem SameGrid.truncated_eq {t u : Twist} (hh : SameGrid L H t u) :
    truncated L H R t μ N = truncated L H R u μ N := by
  unfold truncated
  congr 1
  apply hh.fold_eq
  intro k l he
  ext i j : 1
  rw [cut_fibre,cut_fibre,he]

theorem SameGrid.path_eq {t u : Twist} (hh : SameGrid L H t u) (hb : B t = B u) (s : ℝ) :
    cutPath L H R t μ N (B t) s = cutPath L H R u μ N (B u) s := by
  have hp : parent L H t μ N = parent L H u μ N := by rw [parent,parent,hh.hopping_eq]
  rw [cutPath,cutPath,hh.truncated_eq,hp,hb]

theorem path_smooth (R : ℕ) (μ : ℝ) (N : ℕ) (s : ℝ)
    (hb : Smooth (fun t => matrixOf (B t))) :
    Smooth (fun t => matrixOf (cutPath L H R t μ N (B t) s)) := by
  intro i j
  have hp := parent_smooth L H μ N i j
  have hc := truncated_smooth L H R N μ i j
  simp only [cutPath,matrixOf,map_add,map_sub,map_smul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact hp.add (contDiff_const.mul (((hc.sub hp).add (hb i j))))

variable [NeZero L] [NeZero H]

theorem Transportable.triple (hm : L*H = 3*N) (h : Transportable N K (δ/2))
    (hc : ∀ t, Conserves (K t) ∧ Cluster (K t) (δ/8) (3*δ/4) ∧
      Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) (δ/8) (3*δ/4)) :
    SplitTriple N K (circleBand K (δ/2)) δ := by
  refine ⟨h.smooth_proj,h.smooth,fun t => ⟨?_,?_,(h.window t).adj h.positive,
    (h.window t).idem h.positive,fun _ _ he hn => (h.window t).select h.positive he hn,
    h.charge hm (fun t => (hc t).1) t,h.rank hm t,hc t⟩⟩
  · rw [circleBand,circleBand,h.first]
  · rw [circleBand,circleBand,h.second]

theorem of_small_shift (hm : L*H = 3*N) (hs : 36 < L*H) (hd : 0 < δ)
    (ha : Smooth (fun t => matrixOf (K t)))
    (hx : ∀ t, K (turnX t) = K t) (hy : ∀ t, K (turnY t) = K t)
    (hc : ∀ t, Cluster (K t) (δ/8) (3*δ/4))
    (he : ∀ t, Small (K t - parent L H t μ N) (δ/8)) :
    Transportable N K (δ/2) := by
  choose hu hw using fun t => (hc t).window hd
  refine ⟨by positivity,ha,hx,hy,hu,hw,fun t v hv hn => ?_⟩
  have hp := (abs_le.mp (he t v)).2
  rw [form,LinearMap.sub_apply,parent_kills hm hs hv μ,sub_zero] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_right (by linarith) (pow_pos (norm_pos_iff.mpr hn) _))

/-- Uniform in both twists, the interpolation parameter and the perturbation,
at any one fixed box. The chemical potential and scale precede the radius. -/
theorem finite_chern (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀, ∀ B : Operators L H,
      Allowed B (δ/16) → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => cutPath L H R t μ N (B t) s
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧ avg (equalHall P) = 1/3 := by
  obtain ⟨μ,δ,hμ,hd,h⟩ := finite_spectrum hm hs
  obtain ⟨R₀,hR⟩ := radius_for L H (show 0 < δ/16 by positivity)
  refine ⟨μ,δ,R₀,hμ,hd,fun R h' B hb s hu => ?_⟩
  let K := fun t => cutPath L H R t μ N (B t) s
  have hw (t) := path_small hd (hb.2 t).2.2.1 (hb.2 t).2.2.2.2 (hR R h' t μ N) hu
  have hc (t) : Conserves (K t) ∧ Cluster (K t) (δ/8) (3*δ/4) ∧
      Cluster (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) (K t)) (δ/8) (3*δ/4) := by
    obtain ⟨h₁,h₂,_⟩ := h t _ _ (hw t).1 (hw t).2
    rw [show δ-2*(δ/8) = 3*δ/4 by ring] at h₁ h₂
    exact ⟨cutPath_charge R t μ N (hb.2 t).2.2.2.1 s,h₁,h₂⟩
  have ht : Transportable N K (δ/2) := by
    apply of_small_shift (μ := μ) hm hs hd (path_smooth _ _ _ _ hb.1)
      (fun t => (gridX L H t).path_eq (hb.2 t).1 s)
      (fun t => (gridY L H t).path_eq (hb.2 t).2.1 s) (fun t => (hc t).2.1)
    intro t
    unfold cutPath
    rw [add_sub_cancel_left]
    exact (hw t).2
  exact ⟨circleBand K (δ/2),ht.triple hm hc,ht.flux hm hs⟩

end FCI.Box
