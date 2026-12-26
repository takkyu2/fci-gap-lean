module

public import FCI.Bose.SmoothWave
public import FCI.Recover

/-!
# Smooth physical states via point evaluation and particle removal
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

variable {L H n : ℕ} {v : Twist → Space L H}

def WaveSmooth (n : ℕ) (v : Twist → Space L H) :=
  ContDiff ℝ ∞ (fun p : Twist × Points n => wave L H p.1 n (v p.1) p.2)

theorem recover_smooth (hf : WaveSmooth n v)
    (hl : ∀ t, Low (plane L H t) (v t)) (hn : ∀ t, Sector n (v t)) : ContDiff ℝ ∞ v := by
  induction n generalizing v with
  | zero =>
    apply (contDiff_piLp 2).mpr
    intro s
    by_cases hs : s = ∅
    · subst s
      exact ContDiff.comp hf (contDiff_id.prodMk (contDiff_const (c := (0 : Points 0))))
    · have he (t) : v t s = 0 := by
        by_contra h
        exact hs (card_eq_zero.mp (hn t s h))
      simp_rw [he]
      exact contDiff_const
  | succ n ih =>
    have ha (i : Orb (Cell L H)) : ContDiff ℝ ∞ (fun t => Bose.lower i (v t)) := by
      apply ih _ (fun t => (hl t).removal i) (fun t => take_site (hn t) i)
      unfold WaveSmooth
      simp only [fun t (z : Points n) => wave_site (hl t) i z]
      apply ContDiff.div_const
      exact ContDiff.comp hf (contDiff_fst.prodMk (smooth_cons contDiff_const contDiff_snd))
    apply (contDiff_piLp 2).mpr
    intro s
    by_cases hs : s = ∅
    · have he (t) : v t s = 0 := by
        by_contra h
        have hh := hn t s h
        simp [hs] at hh
      simp_rw [he]
      exact contDiff_const
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    have hu := smooth_observe (ha i) (s.erase i)
    simpa only [lower_at,ite_eq_right (notMem_erase _ _),insert_erase hi] using hu

variable {L H N : ℕ} {θ : Twist}

theorem ground_injective (L H N : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    Function.Injective ((wave L H θ N).domRestrict (ground L H θ N)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ψ he
  have hv : Dark θ N ψ.val := ψ.property
  exact Subtype.ext (wave_injective hv.low hv.sector he)

variable (L H N) [NeZero L] [NeZero H]

def waveEquiv (θ : Twist) : (ground L H θ N) ≃ₗ[ℂ] (images L H θ N) := by
  let f := (wave L H θ N).domRestrict (ground L H θ N)
  exact LinearEquiv.ofBijective (f.codRestrict (images L H θ N)
    (fun ψ => ⟨ψ.val,ψ.property,rfl⟩))
    ⟨fun _ _ he => ground_injective L H N θ (congrArg Subtype.val he),
      by rintro ⟨g,ψ,hψ,rfl⟩; exact ⟨⟨ψ,hψ⟩,rfl⟩⟩

def carry (θ : Twist) : images L H 0 N →ₗ[ℂ] images L H θ N :=
  (transport N (pushTwist L H θ)).restrict fun _ hg => (sends_shift L H θ).images hg

def moving (θ : Twist) : images L H 0 N →ₗ[ℂ] Space L H :=
  (ground L H θ N).subtype.comp
    ((waveEquiv L H N θ).symm.toLinearMap.comp (carry L H N θ))

theorem moving_ground (θ : Twist) (f : images L H 0 N) :
    moving L H N θ f ∈ ground L H θ N :=
  ((waveEquiv L H N θ).symm (carry L H N θ f)).property

theorem moving_wave (θ : Twist) (f : images L H 0 N) :
    wave L H θ N (moving L H N θ f) = transport N (pushTwist L H θ) f.val := by
  exact congrArg Subtype.val ((waveEquiv L H N θ).apply_symm_apply (carry L H N θ f))

theorem moving_injective (θ : Twist) : Function.Injective (moving L H N θ) := by
  intro f g he
  have hu := congrArg (wave L H θ N) he
  rw [moving_wave,moving_wave] at hu
  exact Subtype.ext (transport_injective _ _ hu)

theorem moving_smooth (f : images L H 0 N) :
    ContDiff ℝ ∞ (fun θ => moving L H N θ f) := by
  have hv (θ) : Dark θ N (moving L H N θ f) := moving_ground L H N θ f
  apply recover_smooth (n := N) _ (fun t => (hv t).low) (fun t => (hv t).sector)
  obtain ⟨f,ψ,hψ,rfl⟩ := f
  unfold WaveSmooth
  simp only [moving_wave]
  exact smooth_transport ψ N

variable {L H N}

theorem moving_range (hm : L*H = 2*N) (θ : Twist) :
    LinearMap.range (moving L H N θ) = ground L H θ N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨f,rfl⟩
    exact moving_ground _ _ _ _ _
  · rw [LinearMap.finrank_range_of_inj (moving_injective _ _ _ _),
      images_finrank,ground_two hm,ground_two hm]


end FCI.Bose
