module

public import FCI.SpectralFrame

/-!
# Transport by consecutive projections preserves both boundary transitions
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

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

theorem CarriesFrame.step (h : CarriesFrame N η δ K) (g : Isolated N η δ J)
    (hw : ∀ t, Small (J t-K t) (δ/64)) : CarriesFrame N η δ J := by
  obtain ⟨T,Y,hf⟩ := h
  obtain ⟨U,hu,hi⟩ := hf.toBandFamily.step g hw
  exact ⟨U,_,hf.frame.apply hu (fun t => by rw [hf.span]; exact hi t)⟩

variable [NeZero L] [NeZero H]

theorem twisted_columns (hm : L*H = 3*N) (hs : 36 < L*H) (b : Basis₃ L H N) :
    Twisted (columns b) := by
  refine ⟨columns_frame b,⟨LinearMap.toMatrix b b (cycle L H 0 N (0,-1)),?_⟩,
    ⟨LinearMap.toMatrix b b (cycle L H 0 N (1,0)),?_⟩⟩
  · intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionX hm hs t (b i))
  · intro t
    ext s i : 1
    rw [Matrix.smul_apply,columns_cycle]
    exact congrArg (observe s) (transitionY hm hs t (b i))

theorem column_range (hm : L*H = 3*N) (b : Basis₃ L H N) (t : Twist) :
    LinearMap.range (columns b t).toEuclideanLin = ground L H t N := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (columns_range b hm t).le (Set.mem_range_self ⇑x)
  · intro hv
    obtain ⟨w,hw⟩ : ⇑v ∈ Set.range (columns b t).mulVec := (columns_range b hm t).ge hv
    exact ⟨WithLp.toLp 2 w, PiLp.ext (congrFun hw)⟩

end SpectralBand
end FCI.Box
