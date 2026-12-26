module

public import FCI.Bose.Loss.Sum
public import FCI.LocalRemoval

/-!
# A fixed screen radius and charge budget for all volumes and twists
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
variable {p : Design}

structure Buffer (p : Design) (ε : ℝ) where
  n : ℕ
  pos : 0 < n
  limit : 6*expense p.depth p.P * (1176*moment p.P.r/n) ≤ ε

theorem buffer_exists (p : Design) (he : 0 < ε) : Nonempty (Buffer p ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6*expense p.depth p.P * (1176*moment p.P.r) / ε)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ε]
  exact ((div_lt_iff₀ he).mp hm).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) he.le)

namespace Buffer
variable (b : Buffer p ε)

def radius := 2*shell (1+p.R) b.n
def limitSites := ⌈98*b.radius^2⌉₊
def chargeCap := p.depth*b.limitSites
def branches := (p.depth+1)^b.limitSites

theorem radius_ge : 1+p.R ≤ b.radius := by
  unfold radius
  linarith [shell_ge (by linarith [p.nonneg] : 0 ≤ 1+p.R) b.n,p.nonneg]

theorem radius_one : 1 ≤ b.radius := le_trans (le_add_of_nonneg_right p.nonneg) b.radius_ge

def mask (y : Cell L H) := Screen.base y (1+p.R) b.n

def disk (y : Cell L H) := sites (inside y b.radius)

theorem count (y : Cell L H) : (b.disk y).card ≤ b.limitSites := by
  have hu : ((b.disk y).card:ℝ) ≤ 98*b.radius^2 := by
    simp only [disk,sites,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [inside_card y b.radius_one]
  exact Nat.cast_le.mp (hu.trans (Nat.le_ceil _))

theorem mask_bound (y : Cell L H) : ∀ x, b.mask y x ∈ Set.Icc (0:ℝ) 1 :=
  fun x => base_ok y x _ b.pos

theorem mask_cover (y : Cell L H) : Covers (b.disk y) (transmit (b.mask y)) := by
  intro i hi
  have he : i.1 ∉ inside y b.radius := fun hh => hi (mem_product.mpr ⟨hh,mem_univ _⟩)
  simp [transmit,mask,base_off (by linarith [p.nonneg] : 0 < 1+p.R) he]

theorem wash_exists (y : Cell L H) : Nonempty (Wash p.depth (b.mask y) (b.disk y) y p.R) := by
  obtain ⟨q⟩ := bank_exists p.depth (transmit_ok (b.mask_bound y)) (b.disk y)
  refine ⟨q,b.mask_bound y,b.mask_cover y,fun x h => ?_⟩
  rw [sep_symm] at h
  exact base_full (by linarith [p.nonneg]) b.pos (by linarith)

def wash (y : Cell L H) := Classical.choice (b.wash_exists y)

end Buffer

end FCI.Bose.Loss
