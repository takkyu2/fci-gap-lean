module

public import FCI.MapHolomorphic
public import FCI.Domains

/-!
# Square-integrable states on the actual fundamental rectangle
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame

abbrev tileSet (L H : ℕ) := ↥(tile L H 0)

instance tileSet_compact (L H : ℕ) : CompactSpace (tileSet L H) :=
  isCompact_iff_compactSpace.mp (compact_tile ..)

def onPatch (L H : ℕ) : Measure (tileSet L H) :=
  (volume : Measure ℂ).comap Subtype.val

instance onPatch_finite (L H : ℕ) : IsFiniteMeasure (onPatch L H) := by
  constructor
  rw [onPatch,(MeasurableEmbedding.subtype_coe (compact_tile L H 0).measurableSet).comap_apply,
    Set.image_univ,Subtype.range_coe]
  exact (compact_tile ..).measure_lt_top

abbrev IntegralSpace (L H : ℕ) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (onPatch L H)

variable (L H : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pack (f : ℂ → E) : IntegralSpace L H E := by
  classical
  exact if h : Continuous f then ContinuousMap.toLp 2 (onPatch L H) ℂ
    ⟨fun x => f x.val,h.comp continuous_subtype_val⟩ else 0

theorem pack_ae {f : ℂ → E} (h : Continuous f) :
    ∀ᵐ x ∂onPatch L H, pack L H f x = f x.val := by
  rw [pack,dite_eq_left h]
  exact ContinuousMap.coeFn_toLp _ _

theorem pack_inner {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    ⟪pack L H f,pack L H g⟫_ℂ = ∫ x in tile L H 0, ⟪f x,g x⟫_ℂ := by
  rw [L2.inner_def,← integral_subtype_comap (compact_tile L H 0).measurableSet]
  apply integral_congr_ae
  filter_upwards [pack_ae L H hf,pack_ae L H hg] with x hx hy
  rw [hx,hy]

theorem pack_norm {f : ℂ → E} (hc : Continuous f) :
    ‖pack L H f‖^2 = ∫ x in tile L H 0, ‖f x‖^2 := by
  have h (x : ℂ) : ⟪f x,f x⟫_ℂ = ((‖f x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  have he := pack_inner L H hc hc
  simp_rw [h] at he
  rw [integral_complex_ofReal,inner_self_eq_norm_sq_to_K] at he
  exact Complex.ofReal_injective ((Complex.ofReal_pow ..).trans he)

theorem pack_smul {f : ℂ → E} (hc : Continuous f) (a : ℂ) :
    pack L H (fun x => a • f x) = a • pack L H f := by
  rw [pack,dite_eq_left (show Continuous (fun x => a • f x) from continuous_const.smul hc),pack,dite_eq_left hc,← map_smul]
  rfl

theorem pack_add {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    pack L H (fun x => f x + g x) = pack L H f + pack L H g := by
  rw [pack,dite_eq_left (show Continuous (fun x => f x+g x) from hf.add hg),pack,dite_eq_left hf,pack,dite_eq_left hg,← map_add]
  rfl

variable {f : ℂ → ℂ → E} [CompleteSpace E]

theorem pack_diff (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) :
    Differentiable ℂ (fun s => pack L H (f s)) := by
  let F : C(ℂ × tileSet L H,E) := ⟨fun p => f p.1 p.2.val,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hh := Hol.uniform F.curry.continuous (fun a => hd a.val)
  have he (s : ℂ) : pack L H (f s) = ContinuousMap.toLp 2 (onPatch L H) ℂ (F.curry s) := by
    have h : Continuous (f s) := hc.comp (continuous_const.prodMk continuous_id)
    rw [pack,dite_eq_left h]; rfl
  simp_rw [he]
  exact (ContinuousMap.toLp 2 (onPatch L H) ℂ).differentiable.comp hh

theorem pack_iter (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) (n : ℕ) (s : ℂ)
    (hk : Continuous (fun x => iteratedDeriv n (fun z => f z x) s)) :
    iteratedDeriv n (fun z => pack L H (f z)) s =
      pack L H (fun x => iteratedDeriv n (fun z => f z x) s) := by
  let F : C(ℂ × tileSet L H,E) := ⟨fun p => f p.1 p.2.val,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hh := Hol.uniform F.curry.continuous (fun a => hd a.val)
  have he (s : ℂ) : pack L H (f s) = ContinuousMap.toLp 2 (onPatch L H) ℂ (F.curry s) := by
    have h : Continuous (f s) := hc.comp (continuous_const.prodMk continuous_id)
    rw [pack,dite_eq_left h]; rfl
  simp_rw [he]
  rw [Hol.iter _ hh,pack,dite_eq_left hk]
  congr 1
  apply ContinuousMap.ext
  intro x
  exact (Hol.iter (ContinuousMap.evalCLM ℂ x) hh n s).symm

end FCI.Box
