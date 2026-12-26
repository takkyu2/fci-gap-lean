module

public import FCI.Bose.Spin.Passage

/-!
# Preserving the two twist transitions when projecting a frame
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Level Berry Fock Matrix
open scoped ContDiff

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}

abbrev Columns (L H : ℕ) := Twist → Matrix (Config L H) (Fin 2) ℂ

variable {Y : Columns L H}

structure Twisted (Y : Columns L H) : Prop where
  basis : Berry.Frame Y
  x : ∃ S : Matrix (Fin 2) (Fin 2) ℂ, ∀ t, Y (turnX t) = cis (t.2/4) • (Y t * S)
  y : ∃ S : Matrix (Fin 2) (Fin 2) ℂ, ∀ t, Y (turnY t) = cis (-t.1/4) • (Y t * S)

structure Framed (N : ℕ) (η δ : ℝ) (K : Operators L H) (T : Family L H)
    (Y : Columns L H) : Prop extends BandFamily N η δ K T where
  frame : Twisted Y
  fits : ∀ t, T t * Y t = Y t

namespace Framed
variable (h : Framed N η δ K T Y)
include h

theorem span (t : Twist) :
    LinearMap.range (Y t).toEuclideanLin = LinearMap.range (T t).toEuclideanLin := by
  have hi : Function.Injective (Y t).toEuclideanLin := by
    intro u v he
    exact PiLp.ext (congrFun (h.frame.basis.inj t (a₁ := ⇑u) (a₂ := ⇑v)
      (congrArg WithLp.ofLp he)))
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    refine ⟨(Y t).toEuclideanLin x,?_⟩
    have he : (T t * Y t).toEuclideanLin =
        (T t).toEuclideanLin.comp (Y t).toEuclideanLin := Matrix.toLpLin_mul 2 2 2 _ _
    exact LinearMap.congr_fun (he.symm.trans (congrArg Matrix.toEuclideanLin (h.fits t))) x
  · rw [LinearMap.finrank_range_of_inj hi,(h.physical t).rank]
    simp

theorem projector : proj Y = T := by
  funext t
  have hl : T t * proj Y t = proj Y t := by rw [proj,← Matrix.mul_assoc,h.fits]
  have hr : proj Y t * T t = T t := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,h.frame.basis.fixed]
    obtain ⟨w,hw⟩ := (h.span t).ge (LinearMap.mem_range_self (T t).toEuclideanLin
      (WithLp.toLp 2 v))
    exact ⟨⇑w,congrArg WithLp.ofLp hw⟩
  have he := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,Berry.Frame.adj,(h.physical t).adj,hr] at he
  exact he.symm

theorem flux : chern T = 1 ∧ avg (Bose.equalHall T) = 1/2 := by
  obtain ⟨S,hx⟩ := h.frame.x
  obtain ⟨D,hy⟩ := h.frame.y
  rw [← h.projector]
  exact h.frame.basis.pairFlux
    (h.frame.basis.pairX S hx (fun t => by rw [h.projector,h.first]))
    (h.frame.basis.pairY D hy (fun t => by rw [h.projector,h.second]))

end Framed
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


variable {Y : Columns L H}

theorem Twisted.apply (h : Twisted Y) (g : BandFamily N η δ J U)
    (hi : ∀ t, Set.InjOn (U t).toEuclideanLin (LinearMap.range (Y t).toEuclideanLin)) :
    Framed N η δ J U (fun t => U t * Y t) := by
  obtain ⟨S,hx⟩ := h.x
  obtain ⟨D,hy⟩ := h.y
  refine ⟨g,⟨⟨g.smooth.mul h.basis.smooth,?_⟩,⟨S,?_⟩,⟨D,?_⟩⟩,?_⟩
  · intro t u v heq
    rw [← mulVec_mulVec,← mulVec_mulVec] at heq
    have he := hi t (LinearMap.mem_range_self (Y t).toEuclideanLin (WithLp.toLp 2 u))
      (LinearMap.mem_range_self (Y t).toEuclideanLin (WithLp.toLp 2 v)) (PiLp.ext (congrFun heq))
    exact h.basis.inj t (congrArg WithLp.ofLp he)
  · intro t
    rw [g.first,hx,Matrix.mul_smul,Matrix.mul_assoc]
  · intro t
    rw [g.second,hy,Matrix.mul_smul,Matrix.mul_assoc]
  · intro t
    rw [← Matrix.mul_assoc,(g.physical t).idem]

def CarriesFrame (N : ℕ) (η δ : ℝ) (K : Operators L H) :=
  ∃ T Y, Framed N η δ K T Y

theorem CarriesFrame.step (h : CarriesFrame N η δ K) (g : IsolatedPair N η δ J)
    (hw : ∀ t, Small (J t-K t) (δ/64)) : CarriesFrame N η δ J := by
  obtain ⟨T,Y,hf⟩ := h
  obtain ⟨U,hu,hi⟩ := hf.toBandFamily.step g hw
  exact ⟨U,_,hf.frame.apply hu (fun t => by rw [hf.span]; exact hi t)⟩

variable [NeZero L] [NeZero H]

theorem twisted_columns (hm : L*H = 2*N) (b : Basis₂ L H N) :
    Twisted (columns b) := by
  refine ⟨columns_frame b,⟨LinearMap.toMatrix b b (cycle L H 0 N (0,-1)),?_⟩,
    ⟨LinearMap.toMatrix b b (cycle L H 0 N (1,0)),?_⟩⟩
  · intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionX hm t (b i))
  · intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionY hm t (b i))

theorem column_range (hm : L*H = 2*N) (b : Basis₂ L H N) (t : Twist) :
    LinearMap.range (columns b t).toEuclideanLin = Bose.ground L H t N := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (columns_range b hm t).le (Set.mem_range_self ⇑x)
  · intro hv
    obtain ⟨w,hw⟩ : ⇑v ∈ Set.range (columns b t).mulVec := (columns_range b hm t).ge hv
    exact ⟨WithLp.toLp 2 w, PiLp.ext (congrFun hw)⟩
end

end FCI.Bose.Spin
