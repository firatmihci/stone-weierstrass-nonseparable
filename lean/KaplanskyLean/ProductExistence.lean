module

public import KaplanskyLean.Product
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# A Radon extension of the product measure (BOP Step 2)

Mathlib's infinite product lives on the product σ-algebra. On a compact
product, every continuous real function is measurable already for this
σ-algebra. Integrating these functions and applying Riesz–Markov gives a
measure on all Borel sets. Uniqueness on finite projections gives the laws.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal CompactlySupported

namespace Kaplansky

section Extension

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {m₀ : MeasurableSpace Y} [m : MeasurableSpace Y] [BorelSpace Y]

/-- Construct a Radon probability agreeing on continuous real test functions
with a probability given for another σ-algebra on the same space. -/
theorem exists_radon_lift (ν : @Measure Y m₀) [IsProbabilityMeasure ν]
    (h : ∀ g : Y → ℝ, Continuous g → Measurable[m₀] g) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ μ.InnerRegular ∧
      ∀ g : Y → ℝ, Continuous g → ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  have hint (g : C_c(Y, ℝ)) : Integrable g ν :=
    Integrable.of_bound (h g g.continuous).aestronglyMeasurable
      ‖g.toBoundedContinuousFunction‖
      (Eventually.of_forall g.toBoundedContinuousFunction.norm_coe_le_norm)
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun g := ∫ x, g x ∂ν
      map_add' f g := integral_add (hint f) (hint g)
      map_smul' c g := integral_smul c g
      monotone' f g hfg := integral_mono (hint f) (hint g) hfg }
  let μ : Measure Y := RealRMK.rieszMeasure Λ
  have heq (g : Y → ℝ) (hg : Continuous g) : ∫ x, g x ∂μ = ∫ x, g x ∂ν :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨g, hg⟩, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, by infer_instance, heq⟩
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [integral_const, measureReal_def] using heq (fun _ ↦ (1 : ℝ)) continuous_const

omit [CompactSpace Y] [T2Space Y] in
/-- The regular lift gives the same law for any continuous observation into a
compact metrizable space measurable for the smaller σ-algebra. -/
theorem map_eq_of_integral_eq {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Y} [IsProbabilityMeasure μ] {ν : @Measure Y m₀} [IsProbabilityMeasure ν]
    (h : ∀ g : Y → ℝ, Continuous g → ∫ x, g x ∂μ = ∫ x, g x ∂ν)
    {p : Y → Z} (hp : Continuous p) (hm : Measurable[m₀] p) :
    μ.map p = @Measure.map Y Z m₀ _ p ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  exact (integral_map (μ := μ) hp.measurable.aemeasurable
    g.continuous.aestronglyMeasurable).trans <| (h _ (g.continuous.comp hp)).trans
      (integral_map (μ := ν) hm.aemeasurable g.continuous.aestronglyMeasurable).symm

end Extension

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, CompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- The strict upper level set of a continuous real test function is a
countable union of finite-dimensional closed cylinders. -/
theorem product_measurable_of_continuous (f : (∀ i, X i) → ℝ) (hf : Continuous f) :
    Measurable f := by
  apply measurable_of_Ioi
  intro c
  let K := fun n : ℕ ↦ {x | c + 1 / (n + 1 : ℝ) ≤ f x}
  let L := {x | f x ≤ c}
  have hK : ∀ n, IsCompact (K n) := fun _ ↦ (isClosed_le continuous_const hf).isCompact
  have hL : IsCompact L := (isClosed_le hf continuous_const).isCompact
  have hdis : ∀ n, L ⊆ (K n)ᶜ := by
    intro n x hx hx'
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact (not_lt_of_ge (le_trans hx' hx)) (lt_add_of_pos_right c hpos)
  choose F hF using fun n ↦ finite_separation (hK n) hL (hdis n)
  have heq : f ⁻¹' Ioi c = ⋃ n, (F n).restrict ⁻¹' ((F n).restrict '' K n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show c < f x from hx))
      exact mem_iUnion.2 ⟨n, x, (lt_sub_iff_add_lt'.mp hn).le, rfl⟩
    · intro hx
      obtain ⟨n, y, hy, he⟩ := mem_iUnion.1 hx
      change c < f x
      apply lt_of_not_ge
      intro h
      obtain ⟨i, hi, hne⟩ := hF n y hy x h
      exact hne (congrFun he ⟨i, hi⟩)
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  have hc : Continuous ((F n).restrict (π := X)) := continuous_pi fun i ↦ continuous_apply i.val
  exact (F n).measurable_restrict ((hK n).image hc).measurableSet

variable [m : MeasurableSpace (∀ i, X i)] [BorelSpace (∀ i, X i)]

/-- Existence of a Radon product on the full Borel space of a possibly
uncountable product of compact second countable Hausdorff spaces. -/
theorem exists_radon_product (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ μ.InnerRegular ∧
      iIndepFun (fun i (x : ∀ i, X i) ↦ x i) μ ∧ ∀ i, μ.map (fun x ↦ x i) = ν i := by
  obtain ⟨μ, hμ, hreg, h⟩ := exists_radon_lift (m := m) (Measure.infinitePi ν)
    product_measurable_of_continuous
  have hmarg (i : ι) : μ.map (fun x ↦ x i) = ν i :=
    (map_eq_of_integral_eq h (continuous_apply i) (measurable_pi_apply i)).trans
      (Measure.infinitePi_map_eval ν i)
  refine ⟨μ, hμ, hreg, ?_, hmarg⟩
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro F sets hsets
  have hc : Continuous (F.restrict (π := X)) := continuous_pi fun i ↦ continuous_apply i.val
  have he := map_eq_of_integral_eq h hc F.measurable_restrict
  let W : Set (∀ i : F, X i) := univ.pi fun i ↦ sets i
  have hw : MeasurableSet W := MeasurableSet.univ_pi fun i ↦ hsets i i.property
  have eq : F.restrict ⁻¹' W = (F : Set ι).pi sets := by
    ext x
    constructor
    · exact fun hx i hi ↦ hx ⟨i, hi⟩ (mem_univ _)
    · exact fun hx i _ ↦ hx i i.property
  have hrect : μ ((F : Set ι).pi sets) = Measure.infinitePi ν ((F : Set ι).pi sets) := by
    rw [← eq, ← Measure.map_apply hc.measurable hw,
      ← Measure.map_apply F.measurable_restrict hw, he]
  change μ (⋂ i ∈ (F : Set ι), Function.eval i ⁻¹' sets i) = _
  rw [← pi_def, hrect, Measure.infinitePi_pi ν hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (continuous_apply i).measurable (hsets i hi), hmarg i]

end Kaplansky
