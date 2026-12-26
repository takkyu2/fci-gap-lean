module

public import FCI.PulseLimit

/-!
# The stationary functional and its order on the ground space
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {γ a : ℝ} {A B : Obs E}

namespace Gapped
variable (h : Gapped p γ a)
include h

theorem add (A B : Obs E) (v : E) : p.limit (A+B) v = p.limit A v + p.limit B v := by
  refine tendsto_nhds_unique (h.tends _ _) ?_
  simpa only [map_add,val_add] using (h.tends A v).add (h.tends B v)

theorem neg (A : Obs E) (v : E) : p.limit (-A) v = -p.limit A v := by
  refine tendsto_nhds_unique (h.tends _ _) ?_
  simpa only [map_neg,val_neg] using (h.tends A v).neg

theorem scale (r : ℝ) (A : Obs E) (v : E) : p.limit ((r:ℂ) • A) v = r*p.limit A v := by
  refine tendsto_nhds_unique (h.tends _ _) ?_
  simpa only [map_smul,val_smul] using (h.tends A v).const_mul r

theorem mass (v : E) : p.limit 1 v = ‖v‖^2 := by
  refine tendsto_nhds_unique (h.tends _ _) ?_
  simp only [p.unital,val_one]
  exact tendsto_const_nhds

theorem unchanged {v : E} (hv : p.rate v = 0) (A : Obs E) : p.limit A v = val A v := by
  refine tendsto_nhds_unique (h.tends _ _) ?_
  simp only [p.stationary hv]
  exact tendsto_const_nhds

theorem abs_compare (hz : ∀ v, p.rate v = 0 → |val A v| ≤ val B v) (v : E) :
    |p.limit A v| ≤ p.limit B v := by
  refine abs_le.mpr ⟨neg_le.mp ?_,h.compare (fun w hw => (abs_le.mp (hz w hw)).2) v⟩
  rw [← h.neg]
  exact h.compare (fun w hw => by rw [val_neg]; exact neg_le.mp (abs_le.mp (hz w hw)).1) v

def functional (v : E) : Obs E →ₗ[ℝ] ℝ where
  toFun A := p.limit A v
  map_add' A B := h.add A B v
  map_smul' r A := by
    rw [← Complex.coe_smul]
    exact h.scale r A v

end Gapped
end FCI.Cooling.Pulse
