module

public import FCI.FarHop

/-!
# Removing both endpoints of a one-body test from a prescribed patch
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box.Mesh
open Fock Cooling Screen

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {R ε : ℝ}
    {x : Cell L H} {E B : EndC L H}

theorem translated_hop (hm : L*H = 3*N) (t : Twist) (i j : Orb (Cell L H))
    (a : _root_.FCI.Frame.Site) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u v : ground L H t N,
      ⟪ann i u.val,ann j v.val⟫_ℂ =
        c * ⟪ann (shiftCell (cellOf L H (3 • a)) i) u.val,
          ann (shiftCell (cellOf L H (3 • a)) j) v.val⟫_ℂ := by
  obtain ⟨T,f,ht,z,hz,h⟩ := scalar_shift hm t a
  let U : Space L H →ₗᵢ[ℂ] Space L H := ⟨T,ht.norm⟩
  have hi (v w) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ := U.inner_map_map v w
  refine ⟨conj (f i)*f j,by simp [ht.phase],fun u v => ?_⟩
  have he : ⟪ann i (T u.val),ann j (T v.val)⟫_ℂ = ⟪ann i u.val,ann j v.val⟫_ℂ := by
    rw [h _ u.property,h _ v.property,map_smul,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_mul',hz]
    simp
  rw [← he,ht.step,ht.step,inner_smul_left,inner_smul_right,hi,mul_assoc]

theorem all_hops (hm : L*H = 3*N) (hl : 30*R ≤ L) (hh : 30*R ≤ H) (hr : 1 ≤ R)
    (hb : Supported (sites (inside x R)) 0 B) (he : ‖E-B‖ ≤ ε) (hs : star E = E)
    (hc : ∀ v : ground L H t N, E v.val ∈ ground L H t N)
    (i j : Orb (Cell L H)) (u v : ground L H t N) :
    ‖⟪ann i (E u.val),ann j v.val⟫_ℂ - ⟪ann i u.val,ann j (E v.val)⟫_ℂ‖ ≤
      4*ε*‖u.val‖*‖v.val‖ := by
  obtain ⟨a,hi,hj⟩ := avoid hl hh hr x i.1 j.1
  obtain ⟨c,hc',ha⟩ := translated_hop hm t i j a
  have hz {k : Orb (Cell L H)} (hk : R < sep x (k.1+cellOf L H (3 • a))) :
      shiftCell (cellOf L H (3 • a)) k ∉ sites (inside x R) :=
    fun h => (not_le_of_gt hk) (mem_filter.mp (mem_product.mp h).1).2
  have hx := ha ⟨E u.val,hc u⟩ v
  have hy := ha u ⟨E v.val,hc v⟩
  dsimp only at hx hy
  rw [hx,hy,← mul_sub,norm_mul,hc',one_mul]
  exact remote_hop hb he hs (hz hi) (hz hj) _ _

end FCI.Box.Mesh
