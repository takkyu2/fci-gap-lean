module

public import FCI.Bose.Arc.Address
public import FCI.Bose.Spin.Selection

/-!
# Packing the sparse labels and bounding their Spin.demand
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}
open Box.Motion (Chart candidates square grid_apart spacing spacing_sq expense from_count
  code_fee rateCost choose_spacing coverSize dyadic_box cover_pos per_site)
variable {R δ l r K A : ℝ} {N n m M j q : ℕ}
  {S : Finset (Cell L H)} {X : Cell L H → EndC L H} {w : Space L H}


section
theorem Ready.sparse {D : ℕ} [NeZero D] (h : Ready L H θ B m r)
    (hf : Chart L H M B) (hp : 0 < M) (hm : 32768 ≤ m) (hu : m ≤ b) (hb : b ≤ B)
    (hl : 512*l ≤ b) (he : 3/(b:ℝ) ≤ δ/8) (hd : D ≤ B^10)
    (hv : Spin.Spots (Bose.ground L H θ N) (Bose.ground L H θ n) r l (spacing b) δ S X w)
    (hs : S.card ≤ B^1664) :
    ∃ T ⊆ S, S.card ≤ 2*(M*M)*T.card ∧ ∃ e : T × Fin D ↪ Cell L H, ∃ Y : Cell L H → EndC L H,
      Spin.Detects (Bose.ground L H θ N) (Bose.ground L H θ n) r l 1 (univ.map e) Y ∧
      Spin.Labelled (Bose.ground L H θ n) e Y (δ/8) := by
  classical
  obtain ⟨t,ht,hk,c,y,hy⟩ := Motion.square hp (pow_pos hf.pos _) hf.cover S
  have ha : Apart (b^640) t y := grid_apart (c := c) (fun i hi => (hy i hi).2)
    (hv.apart.mono ht) (by unfold spacing; positivity) (spacing_sq b)
  obtain ⟨T,hT,hT',e,he'⟩ := h.send hf.toFits hm hu hb hl hd ((card_le_card ht).trans hs)
    (fun i hi => (hy i hi).1) ha c
  refine ⟨T,hT.trans ht,hk.trans ((Nat.mul_le_mul_left _ hT').trans_eq (by ring)),e,?_⟩
  exact he'.label (X := X) (fun i hi => by rw [(hy i (hT hi)).2]; exact hv.family i (ht (hT hi)))
    hv.mem hv.norm fun i hi => by linarith only [he,hv.hit i (ht (hT hi))]
end

section
theorem Ready.count (h : Ready L H θ B m r) (hf : Chart L H M B) (hj : B = 2^j)
    (hp : 0 < M) (hm : 32768 ≤ m) (hu : m ≤ b) (hb : b ≤ B) (hl' : 512*l ≤ b)
    (he : 3/(b:ℝ) ≤ δ/8) (hd : 0 < δ) (hl : 1 ≤ l)
    (hA : 1 ≤ A) (ha : (b:ℝ) ≤ A*l) (hg : 144*Motion.expense A M δ/δ ≤ B)
    (hq : 1280 ≤ q) (hlB : l^2048 ≤ B)
    (hv : Spin.Spots (Bose.ground L H θ N) (Bose.ground L H θ n) r l (spacing b) δ S X w)
    (hs : S.card ≤ B^1664) (hN : L*H = 2*N) (hn : n < N)
    (hc : δ*Spin.demand (Bose.ground L H θ N) (Bose.ground L H θ n) r q*l^q ≤ 196*(spacing b)^4*S.card) :
    Spin.demand (Bose.ground L H θ N) (Bose.ground L H θ n) r q ≤ rateCost A M δ*(N-(n:ℝ)) := by
  let v := Spin.demand (Bose.ground L H θ N) (Bose.ground L H θ n) r q
  have h₀ : 0 ≤ v := (Spin.demand_bounds ..).1
  have hb₁ : (1:ℝ) ≤ B := by exact_mod_cast hf.pos
  let : NeZero (B^10) := ⟨(pow_pos hf.pos 10).ne'⟩
  obtain ⟨T,_,ht,e,Y,hd',hY⟩ := h.sparse hf hp hm hu hb hl' he (le_refl _) hv hs
  have ht' : (S.card:ℝ) ≤ 2*((M:ℝ)*M)*Fintype.card T := by
    rw [Fintype.card_coe]
    exact_mod_cast ht
  have hz : l^q*v ≤ Motion.expense A M δ*l^1280*Fintype.card T :=
    from_count hd hl ha hc (Nat.cast_nonneg _) ht'
  have he' := code_fee hd hl hb₁ hlB (Nat.cast_nonneg _) hg hz
  obtain ⟨hj₁,hj₂⟩ := Chart.info (hj ▸ hf : Chart L H M (2^j))
  have hr := hY.rate hN hn hd' hl (by positivity) hj₂ hj₁ (q := q) (by
    rw [Fintype.card_fin,Nat.cast_pow]
    rw [show (2:ℝ)^j = B by exact_mod_cast hj.symm]
    exact he')
  have hk : v ≤ Motion.expense A M δ*Fintype.card T := by
    apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < l) 1280)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hq) h₀).trans
      (hz.trans_eq (by ring))
  rw [Nat.cast_sub hn.le] at hr
  change v ≤ _
  unfold rateCost
  have hp' : 0 ≤ Motion.expense A M δ := by unfold Motion.expense; positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hk hd.le,mul_le_mul_of_nonneg_right hr hp']
end

end FCI.Bose.Canonical.Arc
