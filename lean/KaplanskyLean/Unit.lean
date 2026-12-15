module

public import KaplanskyLean.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Separation from zero forces the ambient unit

Instead of passing to a character of the unitization, take a norming
functional on the real Banach quotient and use a compact face.
-/

@[expose] public section

open Set

namespace Kaplansky

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {S : OrderData A} {B : Submodule ℝ A}

/-- Hahn–Banach on the quotient. The order bound turns a contractive
unital functional into a positive one. -/
theorem annihilating_state (hu : ‖S.unit‖ ≤ 1)
    (order : ∀ a ∈ S.pos, ‖‖a‖ • S.unit - a‖ ≤ ‖a‖)
    (gap : ∀ b ∈ B, 1 ≤ ‖S.unit - b‖) :
    ∃ f, S.State f ∧ ∀ b ∈ B, f b = 0 := by
  have hnorm : ‖B.mkQ S.unit‖ = 1 := by
    refine le_antisymm ((Submodule.Quotient.norm_mk_le B _).trans hu) ?_
    by_contra! hn
    obtain ⟨x,he,hx⟩ := Submodule.Quotient.norm_mk_lt (B.mkQ S.unit) (sub_pos.mpr hn)
    have hm : S.unit - x ∈ B := (Submodule.Quotient.eq B).mp he.symm
    have h := gap _ hm
    rw [sub_sub_cancel] at h
    linarith
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (B.mkQ S.unit)
  let f := g.toLinearMap.comp B.mkQ
  have hf : f S.unit = 1 := by
    change g (B.mkQ S.unit) = 1
    rw [he, hnorm]
    simp
  have contract (a : A) : f a ≤ ‖a‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm (B.mkQ a)).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hg).trans (Submodule.Quotient.norm_mk_le B a)
  refine ⟨f,⟨f.map_add, f.map_smul, ?_,hf⟩,?_⟩
  · intro a ha
    have h := (contract _).trans (order a ha)
    rw [map_sub, map_smul, hf, smul_eq_mul, mul_one] at h
    linarith
  · intro b hb
    change g (Submodule.Quotient.mk b) = 0
    rw [(Submodule.Quotient.mk_eq_zero B).mpr hb, map_zero]

/-- The face of states killing all positive members of B is compact.
Its extreme points are pure on the full algebra. -/
theorem unit_of_separation (hc : IsCompact S.states) (hu : ‖S.unit‖ ≤ 1)
    (order : ∀ a ∈ S.pos, ‖‖a‖ • S.unit - a‖ ≤ ‖a‖)
    (gap : S.unit ∉ B → ∀ b ∈ B, 1 ≤ ‖S.unit - b‖)
    (span : ∀ b ∈ B, ∃ x ∈ B, ∃ y ∈ B, x ∈ S.pos ∧ y ∈ S.pos ∧ b = x - y)
    (sep : ∀ f, S.Pure f → ∃ b ∈ B, f b ≠ 0) : S.unit ∈ B := by
  by_contra hn
  obtain ⟨f,hf,hz⟩ := annihilating_state hu order (gap hn)
  let P : Set A := (B : Set A) ∩ S.pos
  let F := S.states ∩ {g | restrictTo P g = 0}
  have face : IsExtreme ℝ S.states F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro g hg h hh l hl ⟨a,b,ha,hb,_,rfl⟩
    refine ⟨hg,?_⟩
    change S.State g at hg
    change S.State h at hh
    funext x
    have he : a * g x + b * h x = 0 := congrFun hl.2 x
    change g x = 0
    have hi := mul_nonneg hb.le (hh.pos _ x.property.2)
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith) ha)
      (hg.pos _ x.property.2)
  have hclosed : IsCompact F := hc.inter_right (isClosed_eq
    (show Continuous (restrictTo P) from continuous_pi fun x => continuous_apply x.val)
    continuous_const)
  obtain ⟨g,hg⟩ := hclosed.extremePoints_nonempty
    ⟨f,hf,funext fun x => hz _ x.property.1⟩
  have hp : S.Pure g := face.extremePoints_subset_extremePoints hg
  have hgs : S.State g := extremePoints_subset hp
  have hzero : restrictTo P g = 0 := (extremePoints_subset hg).2
  obtain ⟨b,hb,hnz⟩ := sep _ hp
  obtain ⟨x,hx,y,hy,hxp,hyp,rfl⟩ := span b hb
  have hx' : g x = 0 := congrFun hzero ⟨x,hx,hxp⟩
  have hy' : g y = 0 := congrFun hzero ⟨y,hy,hyp⟩
  apply hnz
  rw [hgs.sub, hx', hy', sub_zero]

end Kaplansky
