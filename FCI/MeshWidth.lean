module

public import FCI.EdgeGrid

/-!
# Quantitative obstruction to local distinction on a projective mesh
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box.Mesh

variable {k : ℕ} [NeZero k] {ε : ℝ} {i : Fin 3}

theorem Grid.off (g : Grid k ε) (he : 0 < ε)
    (hg : ∀ j ≠ i, 10000*k*ε ≤ |g.val 0 i-g.val 0 j|)
    {A : M₃} {p q : Cell k k} (h : Edge (g.val p) (g.val q) A ε) :
    Off A i (1/(128*k)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  intro j hj
  have hb (a b : Fin 3) (ha : 128*k*ε ≤ |g.val q a-g.val p b|) :
      ‖A a b‖ ≤ 1/(128*k) := by
    apply le_of_mul_le_mul_left _ (show 0 < 128*k*ε by positivity)
    exact ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (h.error a b)).trans_eq
      (by field_simp)
  exact ⟨hb _ _ (g.compare he (hg j hj) q p),
    hb _ _ (by rw [abs_sub_comm]; exact g.compare he (hg j hj) p q)⟩

theorem Grid.no_line (g : Grid k ε) (he : 0 < ε)
    (hg : ∀ j ≠ i, 10000*k*ε ≤ |g.val 0 i-g.val 0 j|) : False := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hp := zero_lt_one.trans_le hk
  have hd : 1/(128*(k:ℝ)) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx (p) := g.off he hg (g.east p)
  have hy (p) := g.off he hg (g.north p)
  have hi := obstruction (Equiv.addRight ((1,0) : Cell k k)) (Equiv.addRight (0,1))
    g.norm (by simpa only [Cell,Fintype.card_prod,Fintype.card_fin] using g.flux)
    (a := fun p => g.X p i i) (b := fun p => g.Y p i i)
    (fun p => (g.east p).diagonal (hx p) hd) (fun p => (g.north p).diagonal (hy p) hd)
    (fun p => face (hx _) (hy _) (hy _) (hx _) g.norm (g.faces p))
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hi
  field_simp at hi
  nlinarith only [hi,hp]

theorem Grid.width (g : Grid k ε) (he : 0 < ε) :
    g.val 0 0 - g.val 0 2 ≤ 20000*k*ε := by
  by_contra! hn
  by_cases hx : 10000*k*ε ≤ g.val 0 0-g.val 0 1
  · apply g.no_line he (i := 0)
    intro j hj
    have h := g.order 0 (show 1 ≤ j by omega)
    exact le_trans (by linarith only [hx,h]) (le_abs_self _)
  apply g.no_line he (i := 2)
  intro j hj
  have h := g.order 0 (show j ≤ 1 by omega)
  exact le_trans (by linarith only [hx,h,hn]) (neg_le_abs _)

end FCI.Box.Mesh
