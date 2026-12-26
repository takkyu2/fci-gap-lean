module

public import FCI.LaneClear

/-!
# Routing all labels with the selected one starting at the original point
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

namespace Lanes

variable {W : ℕ} {p q : Point} {i j a : Fin W}

variable {ι : Type} {s : Finset ι} {y : ι → Point}

def program (W : ℕ) :=
  List.replicate (2*W^5) (2*W) ++ List.replicate (reach W) (2*W) ++
    List.replicate (W^5) (2*W)

def initial (y : ι → Point) (f : ι → Fin W) (q : ι × Fin W) := start (y q.1) q.2 (f q.1)
def final (y : ι → Point) (q : ι × Fin W) := target (y q.1) q.2

theorem walk (h : 32768 ≤ W) (hy : ∀ i ∈ s, InBox (span W) (y i))
    (hd : Apart (W^40) s y) (f : ι → Fin W) :
    Walk (s ×ˢ univ) (program W) (initial y f) (final y) := by
  let H := fun q : ι × Fin W => waitAt (y q.1) q.2 (f q.1)
  let G := fun q : ι × Fin W => gate (y q.1) q.2 (f q.1)
  have h₁ : Walk (s ×ˢ univ) (List.replicate (2*W^5) (2*W)) (initial y f) H := by
    refine (Walk.slide (s := s ×ˢ (univ : Finset (Fin W))) (x := initial y f) (v := fun q => align (y q.1) q.2 (f q.1))
      (fun q _ => align_bounds h (y q.1) q.2 (f q.1)) ?_ ?_).target (fun q _ => aligned (y q.1) q.2 (f q.1))
    · intro q hq
      rw [initial,aligned]
      exact (fit h (hy _ (mem_product.mp hq).1) _ _).1
    · intro q hq r hr k he
      have hi := (mem_product.mp hq).1
      have hj := (mem_product.mp hr).1
      exact near_align h (hy _ hi) (hy _ hj) (fun hh => congrArg y (hd _ hi _ hj hh)) he
  have h₂ : Walk (s ×ˢ univ) (List.replicate (reach W) (2*W)) H G := by
    refine (Walk.slide (s := s ×ˢ univ) (x := H) (v := fun q => transit q.2 (f q.1)) ?_ ?_ ?_).target
      (fun q _ => arrived (y q.1) q.2 (f q.1))
    · intro q _
      simp only [transit]; split <;> simp
    · intro q hq
      simp only [H,arrived]
      exact (fit h (hy _ (mem_product.mp hq).1) _ _).2.1
    · exact fun _ _ _ _ _ he => near_transit h he
  have h₃ : Walk (s ×ˢ univ) (List.replicate (W^5) (2*W)) G (final y) := by
    refine (Walk.slide (s := s ×ˢ univ) (x := G) (v := fun q => rise (f q.1)) ?_ ?_ ?_).target (fun q _ => risen (y q.1) q.2 (f q.1))
    · intro q _
      exact ⟨Nat.zero_le _,(Nat.le_add_right ..).trans (lift_band _)⟩
    · intro q hq
      simp only [G,risen]
      exact (fit h (hy _ (mem_product.mp hq).1) _ (f q.1)).2.2
    · intro q hq r hr k he
      exact near_rise h (fun hh => congrArg f
        (hd _ (mem_product.mp hq).1 _ (mem_product.mp hr).1 hh)) he
  exact (h₁.append h₂).append h₃

theorem program_range {c : ℕ} (hc : c ∈ program W) : c = 2*W := by
  simp only [program,List.mem_append,List.mem_replicate] at hc
  tauto

theorem program_cost (h : 32768 ≤ W) :
    spend (program W) ≤ 15/(W:ℝ)^4 := by
  have hv : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have he : (1:ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  simp only [program,spend_append,spend_replicate,reach,fee,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat]
  rw [← add_mul,← add_mul]
  have hc : (W:ℝ)^5 ≤ (W:ℝ)^1024 := pow_le_pow_right₀ he (by decide)
  calc
    _ ≤ (15*(W:ℝ)^1024)*(1/(W:ℝ)^1028) := by gcongr <;> linarith
    _ = _ := by field_simp

end Lanes

end FCI.Routing
