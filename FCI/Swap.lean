module

public import FCI.PatchSign

/-!
# Partial exchange with a finite Fock reservoir
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
def recombine (B s t : Finset ι) := (s \ B) ∪ (t ∩ B)

omit [Fintype ι] in
theorem exterior (B s t : Finset ι) : recombine B s t \ B = s \ B := by
  ext; simp [recombine]; tauto

omit [Fintype ι] in
theorem interior (B s t : Finset ι) : recombine B s t ∩ B = t ∩ B := by
  ext; simp [recombine]; tauto

omit [Fintype ι] in
theorem recombine_twice (B s t : Finset ι) : recombine B (recombine B s t) (recombine B t s) = s := by
  rw [recombine,exterior,interior,sdiff_union_inter]

omit [Fintype ι] in
def interchange (B : Finset ι) : Equiv.Perm (Finset ι × Finset ι) :=
  Function.Involutive.toPerm (fun x => (recombine B x.1 x.2,recombine B x.2 x.1))
    (by intro x; simp [recombine_twice])

def parityAt (B s t : Finset ι) : ℂ :=
  (-1)^(s \ B).card * (-1)^(t \ B).card

def crossing (B s t : Finset ι) :=
  weave B s * weave B t * weave B (recombine B s t) * weave B (recombine B t s)

def swap (B : Finset ι) (k : ℕ) (t : Finset ι) :
    State ι →ₗ[ℂ] State ι →ₗ[ℂ] State ι :=
  LinearMap.mk₂ ℂ (fun v g : State ι => (WithLp.toLp 2 fun s =>
    parityAt B s t ^ k * crossing B s t * v (recombine B s t) * g (recombine B t s) : State ι))
    (by intros; apply PiLp.ext; intro s; simp [mul_add,add_mul])
    (by intros; apply PiLp.ext; intro s; simp; ring)
    (by intros; apply PiLp.ext; intro s; simp [mul_add])
    (by intros; apply PiLp.ext; intro s; simp; ring)

theorem swap_at (B : Finset ι) (k : ℕ) (t : Finset ι) (v g : State ι) (s : Finset ι) :
    swap B k t v g s = parityAt B s t ^ k * crossing B s t *
      v (recombine B s t) * g (recombine B t s) := rfl

theorem swap_norm (B : Finset ι) (k : ℕ) (v g : State ι) :
    ∑ t, ‖swap B k t v g‖^2 = ‖v‖^2 * ‖g‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,swap_at,norm_mul,norm_pow,parityAt,crossing,weave_norm,
    norm_neg,norm_one,one_pow,one_mul,mul_pow]
  rw [sum_comm]
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun s t : Finset ι =>
    ‖v (recombine B s t)‖^2 * ‖g (recombine B t s)‖^2),
    ← Fintype.sum_prod_type' (f := fun s t => ‖v s‖^2 * ‖g t‖^2)]
  exact Fintype.sum_equiv (interchange B) _ _ fun _ => rfl

private theorem shuttle {p x w v : ℂ} (h : p*v = x*w)
    (hp : p*p = 1) (hx : x*x = 1) : x*v = w*p := by
  linear_combination p*x*h - x*v*hp + p*w*hx

theorem crossing_out {i : ι} {s B : Finset ι} (hs : i ∉ s) (hi : i ∉ B) (t : Finset ι) :
    phase i s * crossing B (insert i s) t = crossing B s t * phase i (recombine B s t) := by
  let r := recombine B s t
  have hn : i ∉ r := by simp [r,recombine,hi,hs]
  have h₁ : recombine B (insert i s) t = insert i r := by ext; simp [r,recombine]; grind
  have h₂ : recombine B t (insert i s) = recombine B t s := by ext; simp [recombine]; grind
  have he := weave_out hn hi
  rw [show r \ B = s \ B from exterior ..] at he
  have hq : phase i (s \ B) * weave B (insert i r) =
      weave B r * phase i r := by
    exact shuttle he (phase_mul _ _) (phase_mul _ _)
  rw [crossing,h₁,h₂,crossing]
  calc
    _ = (phase i s * weave B (insert i s)) * weave B t * weave B (insert i r) *
          weave B (recombine B t s) := by ring
    _ = _ := by
      rw [weave_out hs hi]
      change _ = weave B s * weave B t * weave B r * _ * phase i r
      linear_combination weave B s * weave B t * weave B (recombine B t s) * hq

theorem crossing_in {i : ι} {s B : Finset ι} (hs : i ∉ s) (hi : i ∈ B) (t : Finset ι) :
    phase i s * crossing B (insert i s) t =
      parityAt B s t * crossing B s t * phase i (recombine B t s) := by
  let r := recombine B t s
  have hn : i ∉ r := by simp [r,recombine,hi,hs]
  have h₁ : recombine B (insert i s) t = recombine B s t := by ext; simp [recombine]; grind
  have h₂ : recombine B t (insert i s) = insert i r := by ext; simp [r,recombine]; grind
  have he := weave_in hn hi
  rw [show r \ B = t \ B from exterior ..,show r ∩ B = s ∩ B from interior ..] at he
  let a := (-1:ℂ)^(t \ B).card
  have ha : a*a = 1 := by simp [a,← mul_pow]
  have hq : (a * phase i (s ∩ B)) * weave B (insert i r) = weave B r * phase i r :=
    shuttle he (phase_mul _ _) (by rw [mul_mul_mul_comm,ha,phase_mul,one_mul])
  have hv : phase i (s ∩ B) * weave B (insert i r) = a * (weave B r * phase i r) := by
    rw [← hq,← mul_assoc a,← mul_assoc,ha,one_mul]
  rw [crossing,h₁,h₂,crossing]
  calc
    _ = (phase i s * weave B (insert i s)) * weave B t * weave B (recombine B s t) *
          weave B (insert i r) := by ring
    _ = _ := by
      rw [weave_in hs hi]
      change _ = ((-1:ℂ)^(s \ B).card * a) *
        (weave B s * weave B t * weave B (recombine B s t) * weave B r) * phase i r
      linear_combination (-1:ℂ)^(s \ B).card * weave B s * weave B t *
        weave B (recombine B s t) * hv

end FCI.Fock
