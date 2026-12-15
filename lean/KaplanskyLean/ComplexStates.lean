module

public import KaplanskyLean.Concrete

/-!
# From complex pure states to the selfadjoint model

The state space is represented by its underlying functions to allow convex
combinations pointwise. Normalized positive complex-linear maps correspond to
the normalized real order functionals. Both directions preserve extremality.
-/

@[expose] public section

open scoped ComplexOrder ComplexStarModule
open Set

namespace Kaplansky

variable {A : Type} [CStarAlgebra A]

/-- Extend a real functional by decomposing the argument into selfadjoints. -/
noncomputable def extendSA (f : selfAdjoint A → ℝ) (a : A) : ℂ :=
  ⟨f (ℜ a), f (ℑ a)⟩

/-- Real restriction of a complex functional. -/
noncomputable def restrictSA (g : A → ℂ) (b : selfAdjoint A) : ℝ :=
  (g b).re

theorem restrictSA_extendSA (f : selfAdjoint A → ℝ) : restrictSA (extendSA f) = f := by
  funext b
  change f (ℜ (b : A)) = f b
  rw [selfAdjoint.realPart_coe]

def complexStates (A : Type) [CStarAlgebra A] [PartialOrder A] : Set (A → ℂ) :=
  {g | IsLinearMap ℂ g ∧ (∀ a, 0 ≤ a → 0 ≤ g a) ∧ g 1 = 1}

variable [PartialOrder A] [StarOrderedRing A] {f : selfAdjoint A → ℝ} {g : A → ℂ}

theorem extendSA_state (hf : (cstarOrder A).State f) : extendSA f ∈ complexStates A := by
  have hzero : f 0 = 0 := by simpa using hf.scale 0 0
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    apply Complex.ext
    · change f (ℜ (a + b)) = f (ℜ a) + f (ℜ b)
      rw [map_add, hf.add]
    · change f (ℑ (a + b)) = f (ℑ a) + f (ℑ b)
      rw [map_add, hf.add]
  · intro z a
    rw [smul_eq_mul]
    apply Complex.ext
    · rw [Complex.mul_re]
      change f (ℜ (z • a)) = z.re * f (ℜ a) - z.im * f (ℑ a)
      rw [realPart_smul, hf.sub, hf.scale, hf.scale]
    · rw [Complex.mul_im]
      change f (ℑ (z • a)) = z.re * f (ℑ a) + z.im * f (ℜ a)
      rw [imaginaryPart_smul, hf.add, hf.scale, hf.scale]
  · intro a ha
    apply Complex.nonneg_iff.mpr
    change 0 ≤ f (ℜ a) ∧ 0 = f (ℑ a)
    refine ⟨hf.pos _ ?_, ?_⟩
    · change 0 ≤ (ℜ a : A)
      rwa [ha.isSelfAdjoint.coe_realPart]
    · rw [ha.isSelfAdjoint.imaginaryPart, hzero]
  · apply Complex.ext
    · change f (ℜ ((1 : selfAdjoint A) : A)) = 1
      rw [selfAdjoint.realPart_coe]
      exact hf.unit
    · change f (ℑ ((1 : selfAdjoint A) : A)) = 0
      rw [selfAdjoint.imaginaryPart_coe, hzero]

omit [StarOrderedRing A] in
theorem restrictSA_state (hg : g ∈ complexStates A) : (cstarOrder A).State (restrictSA g) := by
  obtain ⟨hl, hp, hu⟩ := hg
  constructor
  · intro x y
    change (g (x.val + y.val)).re = (g x).re + (g y).re
    rw [hl.map_add, Complex.add_re]
  · intro r x
    change (g (r • x.val)).re = r * (g x).re
    rw [← Complex.coe_smul, hl.map_smul, Complex.coe_smul, Complex.smul_re, smul_eq_mul]
  · intro x hx
    exact (Complex.nonneg_iff.mp (hp x hx)).1
  · change (g 1).re = 1
    rw [hu, Complex.one_re]

/-- Positivity forces selfadjoint evaluations to be real, by applying it
to the positive difference between a scalar upper bound and the argument. -/
theorem extendSA_restrictSA (hg : g ∈ complexStates A) : extendSA (restrictSA g) = g := by
  obtain ⟨hl, hp, hu⟩ := hg
  have hi (b : selfAdjoint A) : (g b).im = 0 := by
    have hb : 0 ≤ ‖b‖ • (1 : A) - b.val := cstar_order_upper A b
    have he := (Complex.nonneg_iff.mp (hp _ hb)).2
    let l := IsLinearMap.mk' g hl
    have hsub (x y : A) : g (x - y) = g x - g y := l.map_sub x y
    rw [hsub, ← Complex.coe_smul, hl.map_smul, hu, Complex.sub_im,
      smul_eq_mul, mul_one, Complex.ofReal_im, zero_sub] at he
    exact neg_eq_zero.mp he.symm
  funext a
  have he : g a = g (ℜ a) + Complex.I * g (ℑ a) := by
    rw [← smul_eq_mul, ← hl.map_smul, ← hl.map_add, realPart_add_I_smul_imaginaryPart]
  rw [he]
  apply Complex.ext
  · rw [Complex.add_re, Complex.I_mul_re, hi, neg_zero, add_zero]
    rfl
  · rw [Complex.add_im, Complex.I_mul_im, hi, zero_add]
    rfl

/-- The affine bijection transports pure states in both directions. -/
theorem extendSA_pure_iff : extendSA f ∈ extremePoints ℝ (complexStates A) ↔
    (cstarOrder A).Pure f := by
  constructor
  · intro h
    obtain ⟨hs, he⟩ := mem_extremePoints_iff_left.mp h
    refine mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩
    · rw [← restrictSA_extendSA f]
      exact restrictSA_state hs
    intro p hp q hq hv
    have hseg : extendSA f ∈ openSegment ℝ (extendSA p) (extendSA q) := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
      refine ⟨a, b, ha, hb, hab, ?_⟩
      funext x
      apply Complex.ext <;> simp [extendSA]
    have heq := congrArg restrictSA (he _ (extendSA_state hp) _ (extendSA_state hq) hseg)
    simpa only [restrictSA_extendSA] using heq
  · intro h
    obtain ⟨hs, he⟩ := mem_extremePoints_iff_left.mp h
    refine mem_extremePoints_iff_left.mpr ⟨extendSA_state hs, ?_⟩
    intro p hp q hq hv
    have hseg : f ∈ openSegment ℝ (restrictSA p) (restrictSA q) := by
      obtain ⟨a, b, ha, hb, hab, hsum⟩ := hv
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← restrictSA_extendSA f, ← hsum]
      funext x
      simp [restrictSA]
    have heq := congrArg extendSA (he _ (restrictSA_state hp) _ (restrictSA_state hq) hseg)
    rwa [extendSA_restrictSA hp] at heq

omit [PartialOrder A] [StarOrderedRing A] in
/-- C is star closed and complex linear, so its selfadjoints detect
agreement of complex extensions on all of C. -/
theorem extendSA_agree (C : NonUnitalStarSubalgebra ℂ A) {p q : selfAdjoint A → ℝ}
    (he : EqOn p q (saPart C : Set (selfAdjoint A))) : EqOn (extendSA p) (extendSA q) C := by
  intro a ha
  have hstar : star a ∈ C := star_mem ha
  apply Complex.ext
  · apply he (x := ℜ a)
    change (ℜ a : A) ∈ C
    rw [realPart_apply_coe]
    exact (C.toSubmodule.restrictScalars ℝ).smul_mem _ (C.add_mem ha hstar)
  · apply he (x := ℑ a)
    change (ℑ a : A) ∈ C
    rw [imaginaryPart_apply_coe]
    exact C.smul_mem _ ((C.toSubmodule.restrictScalars ℝ).smul_mem _
      (C.sub_mem ha hstar))

/-- Transfer separation of complex pure states and zero to the real model. -/
theorem complex_separation (C : NonUnitalStarSubalgebra ℂ A)
    (h : ∀ ⦃f g : A → ℂ⦄, (f ∈ extremePoints ℝ (complexStates A) ∨ f = 0) →
      (g ∈ extremePoints ℝ (complexStates A) ∨ g = 0) → EqOn f g (C : Set A) → f = g) :
    Separates (saPart C : Set (selfAdjoint A)) (fun f => (cstarOrder A).Pure f ∨ f = 0) := by
  have hl (p : selfAdjoint A → ℝ) (hp : (cstarOrder A).Pure p ∨ p = 0) :
      extendSA p ∈ extremePoints ℝ (complexStates A) ∨ extendSA p = 0 := by
    rcases hp with hp | rfl
    · exact Or.inl (extendSA_pure_iff.mpr hp)
    · exact Or.inr rfl
  intro p q hp hq he
  have heq := h (hl p hp) (hl q hq) (extendSA_agree C he)
  simpa only [restrictSA_extendSA] using congrArg restrictSA heq

end Kaplansky
