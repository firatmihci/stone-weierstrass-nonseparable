module

public import KaplanskyLean.Assembly
public import KaplanskyLean.Unit
public import KaplanskyLean.ComplexStates

/-!
# Conditional Stone–Weierstrass theorem

The algebra and closed star subalgebra are Mathlib objects. Nuclearity
is used through Input 2.1 (CPAP). The infinite tensor presentation and
elementary models enter through the local data in Cut.
-/

@[expose] public section

open Set

namespace Kaplansky

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The removal of the unit hypothesis uses only separation from zero. -/
theorem contains_unit (B : NonUnitalStarSubalgebra ℂ A) (closed : IsClosed (B : Set A))
    (h : ∀ f, (cstarOrder A).Pure f → ∃ b ∈ saPart B, f b ≠ 0) :
    (1 : selfAdjoint A) ∈ saPart B :=
  unit_of_separation
    ((cstarOrder A).compact_states ((cstarOrder A).state_bound (cstar_order_upper A)))
    (cstar_unit_bound A) (cstar_order_bound A) (saPart_unit_gap B closed)
    (saPart_pos_sub B closed) h

/-- The real selfadjoint formulation. CPAP and the other inputs are
needed only once membership of the unit has been established. -/
theorem selfadjoint_main (B : NonUnitalStarSubalgebra ℂ A) (closed : IsClosed (B : Set A))
    (sep : Separates (saPart B : Set (selfAdjoint A))
      (fun f => (cstarOrder A).Pure f ∨ f = 0))
    (H : AnalysisData (cstarOrder A) (saPart B))
    (M : MatrixMaps (cstarOrder A) (saPart B))
    (cp : M.CPAP) (ext : (1 : selfAdjoint A) ∈ saPart B → M.Arveson)
    (cuts : (1 : selfAdjoint A) ∈ saPart B →
      ∀ a : selfAdjoint A, ∃ d : Cut M, a ∈ range d.incl) : B = ⊤ := by
  have hu : (1 : selfAdjoint A) ∈ saPart B := by
    apply contains_unit B closed
    intro f hf
    by_contra! hn
    have he : f = 0 := sep (.inl hf) (.inr rfl) (fun b hb => hn b hb)
    have hs : (cstarOrder A).State f := extremePoints_subset hf
    have h1 := hs.unit
    rw [he, Pi.zero_apply] at h1
    exact zero_ne_one h1
  exact eq_top_of_saPart B (unital H cp (ext hu) hu
    (fun _ _ hf hg => sep (.inl hf) (.inl hg)) (cuts hu))

/-- Conditional main theorem, with the complex pure-state separation
hypothesis. The ambient algebra in the application is the uncountable
matrix tensor product. Lean does not construct that product or its cuts. -/
theorem theoremN (B : NonUnitalStarSubalgebra ℂ A) (closed : IsClosed (B : Set A))
    (sep : ∀ ⦃f g : A → ℂ⦄, (f ∈ extremePoints ℝ (complexStates A) ∨ f = 0) →
      (g ∈ extremePoints ℝ (complexStates A) ∨ g = 0) → EqOn f g (B : Set A) → f = g)
    (H : AnalysisData (cstarOrder A) (saPart B))
    (M : MatrixMaps (cstarOrder A) (saPart B))
    (cp : M.CPAP) (ext : (1 : selfAdjoint A) ∈ saPart B → M.Arveson)
    (cuts : (1 : selfAdjoint A) ∈ saPart B →
      ∀ a : selfAdjoint A, ∃ d : Cut M, a ∈ range d.incl) : B = ⊤ :=
  selfadjoint_main B closed (complex_separation B sep) H M cp ext cuts

end Kaplansky
