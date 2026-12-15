module

public import KaplanskyLean.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Abel

/-!
# Order and membership for concrete C⋆-algebras

All subalgebras here may lack the ambient unit. In particular, the norm gap
uses only non-unital polynomials, and the positive and negative parts use
non-unital continuous functional calculus.
-/

@[expose] public section

open scoped CStarAlgebra ComplexStarModule
open Filter Topology

namespace Kaplansky

variable {A : Type} [CStarAlgebra A]

/-- The usual C⋆-algebra order restricted to the real selfadjoint part. -/
def cstarOrder (A : Type) [CStarAlgebra A] [PartialOrder A] : OrderData (selfAdjoint A) where
  unit := 1
  pos := {a | 0 ≤ a.val}

variable (C : NonUnitalStarSubalgebra ℂ A)

/-- The real subspace of ambient selfadjoint elements belonging to C. -/
def saPart : Submodule ℝ (selfAdjoint A) where
  carrier := {a | a.val ∈ C}
  add_mem' := fun ha hb => C.add_mem ha hb
  zero_mem' := C.zero_mem
  smul_mem' := fun r _ ha => (C.toSubmodule.restrictScalars ℝ).smul_mem r ha

theorem saPart_isClosed (hC : IsClosed (C : Set A)) :
    IsClosed (saPart C : Set (selfAdjoint A)) :=
  hC.preimage continuous_subtypeVal

/-- Real and imaginary parts suffice to obtain the whole algebra. -/
theorem eq_top_of_saPart (h : (saPart C : Set (selfAdjoint A)) = Set.univ) : C = ⊤ := by
  have hall (x : selfAdjoint A) : x.val ∈ C := by
    change x ∈ (saPart C : Set (selfAdjoint A))
    rw [h]
    trivial
  apply top_unique
  intro a _
  rw [← realPart_add_I_smul_imaginaryPart a]
  exact C.add_mem (hall (ℜ a)) (C.smul_mem Complex.I (hall (ℑ a)))

/-- Although C might have no unit, each of these polynomials belongs to C
since its constant coefficient is zero. -/
theorem one_sub_pow_mem {b : A} (hb : b ∈ C) (n : ℕ) : 1 - (1 - b) ^ n ∈ C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 - (1 - b) ^ (n + 1) =
        (1 - (1 - b) ^ n) + b - (1 - (1 - b) ^ n) * b := by
      rw [pow_succ, mul_sub, mul_one, sub_mul, one_mul]
      abel
    rw [h]
    exact C.sub_mem (C.add_mem ih hb) (C.mul_mem ih hb)

/-- If the ambient unit is absent, its distance to every element is at least one. -/
theorem saPart_unit_gap (hC : IsClosed (C : Set A)) (h : (1 : selfAdjoint A) ∉ saPart C) :
    ∀ b ∈ saPart C, 1 ≤ ‖(1 : selfAdjoint A) - b‖ := by
  intro b hb
  by_contra! hlt
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1 : A) - b.val‖ < 1 from hlt)
  have ht : Tendsto (fun n : ℕ => (1 : A) - (1 - b.val) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : A))).sub hp
  exact h (hC.mem_of_tendsto ht (Eventually.of_forall (one_sub_pow_mem C hb)))

variable [PartialOrder A] [StarOrderedRing A]

/-- This upper bound includes the trivial algebra. -/
theorem cstar_unit_bound (A : Type) [CStarAlgebra A] [PartialOrder A] :
    ‖(cstarOrder A).unit‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary (one_mem (unitary A))

/-- The order unit dominates any selfadjoint at its own norm. -/
theorem cstar_order_upper (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ∀ a, ‖a‖ • (cstarOrder A).unit - a ∈ (cstarOrder A).pos := by
  intro a
  change 0 ≤ ‖a.val‖ • (1 : A) - a.val
  rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
  exact IsSelfAdjoint.le_algebraMap_norm_self _ a.property

/-- The positive cone lies in the appropriate norm balls around scalar units. -/
theorem cstar_order_bound (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ∀ a ∈ (cstarOrder A).pos, ‖‖a‖ • (cstarOrder A).unit - a‖ ≤ ‖a‖ := by
  intro a ha
  change 0 ≤ a.val at ha
  change ‖‖a.val‖ • (1 : A) - a.val‖ ≤ ‖a.val‖
  rw [← Algebra.algebraMap_eq_smul_one]
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg a.val) ha).mp le_rfl
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg a.val)
    (sub_nonneg.mpr h)).mpr (sub_le_self _ ha)

/-- Every selfadjoint in a closed non-unital subalgebra is a difference of
two positives in that same subalgebra. -/
theorem saPart_pos_sub (hC : IsClosed (C : Set A)) :
    ∀ b ∈ saPart C, ∃ x ∈ saPart C, ∃ y ∈ saPart C,
      x ∈ (cstarOrder A).pos ∧ y ∈ (cstarOrder A).pos ∧ b = x - y := by
  intro b hb
  change b.val ∈ C at hb
  have hp := CFC.posPart_nonneg b.val
  have hn := CFC.negPart_nonneg b.val
  have hx : b.val⁺ ∈ C := cfcₙ_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) hb
  have hy : b.val⁻ ∈ C := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hb
  exact ⟨⟨_, hp.isSelfAdjoint⟩, hx, ⟨_, hn.isSelfAdjoint⟩, hy, hp, hn,
    Subtype.ext (CFC.posPart_sub_negPart b.val b.property).symm⟩

end Kaplansky
