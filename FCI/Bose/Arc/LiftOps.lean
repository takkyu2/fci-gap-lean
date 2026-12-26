module

public import FCI.Bose.Arc.Translate

/-!
# The split endpoint acts as an exact translation on every neutral local test
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Cooling Flow _root_.FCI.Frame
variable {L H n N : ℕ} [NeZero L] [NeZero H] {θ : Twist} {u x : Cell L H}
  {S : Finset (Index L H)} {A : EndC L H} {c : ℂ} {p q : Mask L H} {g : Gauge L H}
  {e : Branch (Index L H) (SiteId L H)} {f : Index L H ↪ SiteId L H}

def layer (L H : ℕ) (b : Bool) : Index L H ↪ SiteId L H :=
  ⟨fun i => (b,i),fun _ _ he => congrArg Prod.snd he⟩

omit [NeZero L] [NeZero H] in
theorem pure_lift (h : e.Pure) (hc : ‖c‖ = 1) (hX : ∀ i ∈ S, e.f (f i) = i ∧ e.c (f i) = c)
    (B : Spin.Fibres f) (ha : Spin.Supported S 0 A) (v : Space L H) :
    B.includeOp A (e.op v) = e.op (A v) := by
  have he : Inserted f S c e.op := by
    refine ⟨hc,h.norm,fun i hi w => ?_⟩
    rw [e.lower,(hX i hi).1,(hX i hi).2]
  exact he.observe B ha v

theorem moving_lift (h : e.Pure) (hc : ‖c‖ = 1)
    (hX : ∀ i ∈ S, e.f (f i) = shiftCell u i ∧ e.c (f i) = c * border θ u i)
    (B : Spin.Fibres f) (ha : Spin.Supported S 0 A) (v : Space L H) :
    B.includeOp A (e.op v) = e.op (translate θ u A v) := by
  let T := shiftOp θ u
  let J := e.op.comp (star T).toLinearMap
  have hu := shift_isometry θ u
  have he (v : Space L H) : J (T v) = e.op v := by
    change e.op (star T (T v)) = _
    rw [← mul_apply_eq_comp,show star T * T = 1 from hu.1,one_apply_eq_self]
  have hJ : Inserted f S c J := by
    refine ⟨hc,fun w => ?_,fun i hi w => ?_⟩
    · exact (h.norm _).trans (unit_vec (unit_star hu) w)
    · have ht : Function.Surjective T :=
        LinearMap.injective_iff_surjective.mp
          (⟨representative θ u,(represents θ u).norm⟩ : Space L H →ₗᵢ[ℂ] Space L H).injective
      obtain ⟨w,rfl⟩ := ht w
      have hw : Bose.lower i (T w) = border θ u i • T (Bose.lower (shiftCell u i) w) :=
        (represents θ u).step i w
      rw [he,e.lower,(hX i hi).1,(hX i hi).2,hw,map_smul,he,mul_smul]
  have ht := hJ.observe B ha (T v)
  rw [he] at ht
  simpa only [translate,Flow.pull_apply,mul_apply_eq_comp,J,LinearMap.comp_apply,T] using! ht

theorem fixed_lift (a : Cell L H) (h : (pairing p q a g).Pure)
    (hp : ∀ i ∈ S, p i.1 = 1) (B : Spin.Fibres (layer L H false))
    (ha : Spin.Supported S 0 A) (v : Space L H) :
    B.includeOp A ((pairing p q a g).op v) = (pairing p q a g).op (A v) :=
  pure_lift h norm_one (fun i hi => ⟨rfl,by change (p i.1:ℂ) = 1; rw [hp i hi]; simp⟩) B ha v

theorem initial_lift (h : (pairing p q 0 (fun _ => 1)).Pure)
    (hp : ∀ i ∈ S, q i.1 = 1) (B : Spin.Fibres (layer L H true))
    (ha : Spin.Supported S 0 A) (v : Space L H) :
    B.includeOp A ((pairing p q 0 (fun _ => 1)).op v) = (pairing p q 0 (fun _ => 1)).op (A v) := by
  refine pure_lift h (c:=1) norm_one ?_ B ha v
  intro i hi
  change shiftCell 0 i = i ∧ (1:ℂ)*q i.1 = 1
  simp [shiftCell_at,hp i hi]

theorem final_lift {a : Site} (h : (pairing p q (cellOf L H a) (wrap θ a g)).Pure)
    (hp : ∀ i ∈ S, q i.1 = 1) (hg : ∀ i ∈ S, g i = c) (hc : ‖c‖ = 1)
    (B : Spin.Fibres (layer L H true)) (ha : Spin.Supported S 0 A) (v : Space L H) :
    let e := pairing p q (cellOf L H a) (wrap θ a g)
    B.includeOp A (e.op v) = e.op (translate θ (cellOf L H a) A v) := by
  refine moving_lift h (c:=c*Motion.scalarPhase L H θ a) ?_ ?_ B ha v
  · rw [norm_mul,hc,Motion.scalar_norm,one_mul]
  intro i hi
  refine ⟨rfl,?_⟩
  change wrap θ a g i * (q i.1:ℂ) = _
  rw [wrap,hp i hi,hg i hi,Complex.ofReal_one,mul_one,mul_assoc]

end FCI.Bose.Canonical.Arc
