module

public import FCI.Bose.Loss.Wash

/-!
# Summation measure of the channels with the correct orbital multiplicities
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}

def GridWeight (G : Grid L H k t) : G.ChannelId → ℝ :=
  Sum.elim (Sum.elim (fun z : G.Node => (G.rule z.1).price z.2) (fun _ => 1)) (fun _ => 1)

omit [NeZero L] [NeZero H] in
theorem weight_nn (G : Grid L H k t) (z : G.ChannelId) : 0 ≤ GridWeight G z := by
  rcases z with (z|i)|i
  · exact Rule.price_nn _ _
  · exact zero_le_one
  · exact zero_le_one

omit [NeZero L] [NeZero H] in
theorem over_sites (F : Cell L H → ℝ) :
    ∑ i : SiteId L H, F i.1 = 2* ∑ x, F x := by
  rw [Fintype.sum_prod_type]
  simp [←mul_sum]

omit [NeZero L] [NeZero H] in
theorem weight_sum (G : Grid L H k t) (F : Cell L H → ℝ) :
    ∑ z, GridWeight G z * F (G.center z) = 6*∑ x, F x := by
  simp only [GridWeight,Grid.center,Grid.anchor,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_sigma,one_mul,←sum_mul,Rule.unit,over_sites]
  ring

theorem Wash.node (p : Wash K f S y R) (hK : 1 ≤ K) (h : Fit P L H t)
    (G : Grid L H k t) (z : G.Node) (v : Full L H K) :
    ∑ u, ‖detect K (G.pairs z) (p.op u v)‖^2 ≤
      remote (farAt R z.1.1 y) (detect K (G.pairs z) v) +
      (G.rule z.1).price z.2*(expense K P*Screen.fee P.r f z.1.1*‖v‖^2) := by
  have he := p.row hK (h.two z.1 _ ((G.rule z.1).inside z.2)) true v
  simp only [Grid.pairs,Rule.word,detect_scale,LinearMap.smul_apply,remote_smul,norm_smul,
    mul_pow,Rule.amp_sq,←mul_sum,←mul_add]
  exact mul_le_mul_of_nonneg_left he (Rule.price_nn _ _)

end FCI.Bose.Loss
