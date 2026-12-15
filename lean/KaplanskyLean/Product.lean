module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

/-!
# Countable saturation and the Radon product lemma (BOP Steps 5–7)

The measurable space on the whole product is a parameter. In particular it can
be the full Borel σ-algebra even when the index set is uncountable. We use
independence for measurable projections, never measurability of an uncountable
intersection of coordinate events.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Kaplansky

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]

/-- Disjoint compact sets in a product are distinguished by finitely many coordinates. -/
theorem finite_separation {K L : Set (∀ i, X i)} (hK : IsCompact K) (hL : IsCompact L)
    (hd : L ⊆ Kᶜ) :
    ∃ F : Finset ι, ∀ x ∈ K, ∀ y ∈ L, ∃ i ∈ F, x i ≠ y i := by
  let U := fun i : ι ↦ {p : (∀ i, X i) × (∀ i, X i) | p.1 i ≠ p.2 i}
  have hU : ∀ i, IsOpen (U i) := fun i ↦ isOpen_ne_fun
    ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  have hcov : K ×ˢ L ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hne : x ≠ y := fun h ↦ hd hy (h ▸ hx)
    exact mem_iUnion.2 (not_forall.mp fun h ↦ hne (funext h))
  obtain ⟨F, hF⟩ := (hK.prod hL).elim_finite_subcover U hU hcov
  refine ⟨F, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi, hne⟩ := mem_iUnion₂.1 (hF (show (x, y) ∈ K ×ˢ L from ⟨hx, hy⟩))
  exact ⟨i, hi, hne⟩

variable [m : MeasurableSpace (∀ i, X i)] [OpensMeasurableSpace (∀ i, X i)]

/-- The closed cylinder over the projection of a compact set onto some countable
set of coordinates differs from the compact set only by a null set. This
version of Step 5 approximates the complement from within by compact sets. -/
theorem countable_saturation (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] [μ.InnerRegular]
    {K : Set (∀ i, X i)} (hK : IsCompact K) :
    ∃ S : Set ι, S.Countable ∧ μ (S.domRestrict ⁻¹' (S.domRestrict '' K) \ K) = 0 := by
  have happrox : ∀ n : ℕ, ∃ L, L ⊆ Kᶜ ∧ IsCompact L ∧ μ (Kᶜ \ L) < (n : ℝ≥0∞)⁻¹ :=
    fun n ↦ hK.measurableSet.compl.exists_isCompact_sdiff_lt
      (measure_ne_top μ _) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  choose L hLK hL hμL using happrox
  choose F hF using fun n ↦ finite_separation hK (hL n) (hLK n)
  let S : Set ι := ⋃ n, (F n : Set ι)
  refine ⟨S, countable_iUnion fun n ↦ (F n).countable_toSet, ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
  apply (not_lt_of_ge (measure_mono (μ := μ) ?_)) (lt_trans (hμL n) hn)
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  refine ⟨hy, fun hyl ↦ ?_⟩
  obtain ⟨i, hi, hne'⟩ := hF n x hx y hyl
  exact hne' (congrFun hxy ⟨i, mem_iUnion.2 ⟨n, hi⟩⟩)

variable [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)]

/-- Step 6. On a saturated compact set, all changes off the countable set
are allowed at support points, provided each new coordinate is taken from
some support point of the unrestricted measure. -/
theorem support_lift (μ : Measure (∀ i, X i))
    (hind : iIndepFun (fun i (x : ∀ i, X i) ↦ x i) μ)
    {K : Set (∀ i, X i)} (hK : IsCompact K) {S : Set ι} (hS : S.Countable)
    (hsat : μ (S.domRestrict ⁻¹' (S.domRestrict '' K) \ K) = 0)
    {z y : ∀ i, X i} (hz : z ∈ (μ.restrict K).support) (heq : ∀ i ∈ S, y i = z i)
    (hsupp : ∀ i ∉ S, ∃ x ∈ μ.support, x i = y i) : y ∈ K := by
  classical
  let _ : Countable S := hS.to_subtype
  by_contra hy
  obtain ⟨F, u, hu, huK⟩ := isOpen_pi_iff.mp hK.isClosed.isOpen_compl y hy
  let T : Finset ι := F.filter fun i ↦ i ∉ S
  have hT : ∀ i ∈ T, i ∈ F ∧ i ∉ S := fun _ h ↦ Finset.mem_filter.mp h
  let R : Set S := Subtype.val ⁻¹' (F : Set ι)
  let V : Set (∀ i : S, X i) := R.pi fun i ↦ u i
  let W : Set (∀ i : T, X i) := univ.pi fun i ↦ u i
  have hV : IsOpen V :=
    isOpen_set_pi (F.finite_toSet.preimage injOn_subtypeVal) fun i hi ↦ (hu i hi).1
  have hW : IsOpen W :=
    isOpen_set_pi finite_univ fun i _ ↦ (hu i (hT i i.property).1).1
  have hpr : Continuous (S.domRestrict (π := X)) := continuous_pi fun i ↦ continuous_apply i.val
  have hposV : 0 < μ (S.domRestrict ⁻¹' (V ∩ S.domRestrict '' K)) := by
    have hvz : S.domRestrict z ∈ V := by
      intro i hi
      change z i ∈ u i
      rw [← heq i i.property]
      exact (hu i hi).2
    have hpos := (Measure.mem_support_iff_forall z).1 hz _
      ((hV.preimage hpr).mem_nhds hvz)
    rw [Measure.restrict_apply' hK.measurableSet] at hpos
    exact hpos.trans_le (measure_mono fun x hx ↦ ⟨hx.1, x, hx.2, rfl⟩)
  have hposW : 0 < μ ((T : Set ι).domRestrict ⁻¹' W) := by
    have hw : (T : Set ι).domRestrict ⁻¹' W = (T : Set ι).pi u := by
      ext x
      constructor
      · exact fun hx i hi ↦ hx ⟨i, hi⟩ (mem_univ _)
      · exact fun hx i _ ↦ hx i i.property
    rw [hw, pi_def]
    refine lt_of_lt_of_eq ?_ (hind.measure_inter_preimage_eq_mul T (sets := u)
      (fun i hi ↦ (hu i (hT i hi).1).1.measurableSet)).symm
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨x, hx, hxy⟩ := hsupp i (hT i hi).2
    obtain ⟨ho, hyi⟩ := hu i (hT i hi).1
    exact ne_of_gt <| (Measure.mem_support_iff_forall x).1 hx _
      ((ho.preimage (continuous_apply i)).mem_nhds (show x i ∈ u i by rwa [hxy]))
  have hdis : Disjoint S (T : Set ι) := disjoint_left.mpr fun _ hs ht ↦ (hT _ ht).2 hs
  have hi := hind.indepFun_set S T hdis fun i ↦ (continuous_apply i).measurable
  have hpos : 0 < μ (S.domRestrict ⁻¹' (V ∩ S.domRestrict '' K) ∩
      (T : Set ι).domRestrict ⁻¹' W) := by
    refine lt_of_lt_of_eq ?_ (hi.measure_inter_preimage_eq_mul _ _ (hV.measurableSet.inter
      (hK.image hpr).measurableSet) hW.measurableSet).symm
    exact pos_iff_ne_zero.mpr (mul_ne_zero hposV.ne' hposW.ne')
  apply hpos.ne'
  refine measure_mono_null ?_ hsat
  rintro x ⟨⟨hxv, hxk⟩, hxw⟩
  refine ⟨hxk, huK ?_⟩
  intro i hif
  by_cases his : i ∈ S
  · exact hxv ⟨i, his⟩ hif
  · exact hxw ⟨i, Finset.mem_filter.mpr ⟨hif, his⟩⟩ (mem_univ _)

/-- For a Radon probability on a product with independent coordinates, every
positive compact set meets the product of the coordinate-conull sets. Only
countably many conull conditions are imposed simultaneously on a random point.
The remaining coordinates are chosen separately, without a full-support
assumption on the individual marginals. -/
theorem bop_measure (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [μ.InnerRegular]
    (hind : iIndepFun (fun i (x : ∀ i, X i) ↦ x i) μ)
    (G : ∀ i, Set (X i)) (hG : ∀ i, ∀ᵐ x ∂μ, x i ∈ G i)
    (K : Set (∀ i, X i)) (hK : IsCompact K) (hp : 0 < μ K) :
    ∃ x ∈ K, ∀ i, x i ∈ G i := by
  classical
  obtain ⟨S, hS, hsat⟩ := countable_saturation μ hK
  have hne : (ae (μ.restrict K)).NeBot := ae_restrict_neBot.mpr hp.ne'
  have hg : ∀ᵐ x ∂μ.restrict K, ∀ i ∈ S, x i ∈ G i :=
    ae_restrict_of_ae <| (ae_ball_iff hS).mpr fun i _ ↦ hG i
  have hs : ∀ᵐ x ∂μ.restrict K, x ∈ (μ.restrict K).support :=
    Measure.support_mem_ae_of_innerRegular
  obtain ⟨z, hzs, hzg⟩ := (hs.and hg).exists
  have hall : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae_of_innerRegular
  choose w hw hwg using fun i ↦ (hall.and (hG i)).exists
  let y : ∀ i, X i := fun i ↦ if i ∈ S then z i else w i i
  refine ⟨y, support_lift μ hind hK hS hsat hzs (fun i hi ↦ ite_eq_left hi)
    (fun i hi ↦ ⟨w i, hw i, (ite_eq_right hi).symm⟩), ?_⟩
  intro i
  by_cases hi : i ∈ S
  · simpa only [y, ite_eq_left hi] using hzg i hi
  · simpa only [y, ite_eq_right hi] using hwg i

end Kaplansky
