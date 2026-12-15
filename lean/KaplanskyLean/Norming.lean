module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith

/-!
# Pure-extension norming

We work on selfadjoint parts, with real observations. A finite-cover argument
replaces the scalar Radon–Nikodym derivative in §4. The localized forms only
need finite additivity. No evaluation of a singular state at a varying operator
is passed through a limit.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace Kaplansky

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [μ.Regular]

omit [CompactSpace X] [IsProbabilityMeasure μ] [μ.Regular] in
/-- If a local estimate holds on all measurable subsets of some neighborhood
of each point of a compact set, finite additivity propagates it to that set. -/
private theorem local_bound_on_compact {k : X → ℝ} (hk : Integrable k μ)
    {v : Set X → ℝ} (hadd : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F →
      v (E ∪ F) = v E + v F)
    {r : ℝ} {K : Set X} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ E ⊆ U, MeasurableSet E →
      |v E| ≤ r * ∫ z in E, k z ∂μ) :
    |v K| ≤ r * ∫ z in K, k z ∂μ := by
  let P (S : Set X) := ∃ U : Set X, S ⊆ U ∧ IsOpen U ∧
    ∀ E ⊆ U, MeasurableSet E → |v E| ≤ r * ∫ z in E, k z ∂μ
  have hp : P K := by
    refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, isOpen_empty, ?_⟩
      intro E hE _
      have hz := hadd ∅ ∅ .empty .empty (by simp)
      rw [empty_union] at hz
      have hv : v ∅ = 0 := by linarith
      simp [subset_empty_iff.mp hE, hv]
    · rintro S T hST ⟨U, hU, ho, hb⟩
      exact ⟨U, hST.trans hU, ho, hb⟩
    · rintro S T ⟨U, hs, hu, bu⟩ ⟨V, ht, hv, bv⟩
      refine ⟨U ∪ V, union_subset_union hs ht, hu.union hv, ?_⟩
      intro E he hm
      have hd : E \ V ⊆ U := fun x hx => (he hx.1).resolve_right hx.2
      have md := hm.diff hv.measurableSet
      have mi := hm.inter hv.measurableSet
      rw [← sdiff_union_inter E V, hadd _ _ md mi disjoint_sdiff_inter,
        setIntegral_union disjoint_sdiff_inter mi hk.integrableOn hk.integrableOn, mul_add]
      exact (abs_add_le _ _).trans <| add_le_add (bu _ hd md) (bv _ inter_subset_right mi)
    · intro x hx
      obtain ⟨U, hU, hb⟩ := hlocal x hx
      obtain ⟨V, hvu, hv, hxv⟩ := mem_nhds_iff.mp hU
      exact ⟨V, nhdsWithin_le_nhds (hv.mem_nhds hxv), V, Subset.rfl, hv,
        fun E he hm => hb E (he.trans hvu) hm⟩
  obtain ⟨U, hu, _, hb⟩ := hp
  exact hb K hu hK.measurableSet

/-- A strict global violation of the bound occurs on arbitrarily small sets
around a point of the prescribed outer-full set, with strictly positive weight.
The prescribed set need not be measurable. -/
theorem pen_localize {P : X → Prop}
    (outer : ∀ K : Set X, IsCompact K → 0 < μ K → ∃ x ∈ K, P x)
    {k : X → ℝ} (hk : Continuous k) (hk0 : ∀ x, 0 ≤ k x)
    {v : Set X → ℝ} (hadd : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F →
      v (E ∪ F) = v E + v F)
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hb : ∀ E, MeasurableSet E → |v E| ≤ M * ∫ z in E, k z ∂μ)
    (hglobal : r * (∫ z, k z ∂μ) < |v univ|) :
    ∃ x, P x ∧ 0 < k x ∧ ∃ᶠ E in (𝓝 x).smallSets,
      MeasurableSet E ∧ r * (∫ z in E, k z ∂μ) < |v E| := by
  let G := {x | ∃ U ∈ 𝓝 x, ∀ E ⊆ U, MeasurableSet E →
    |v E| ≤ r * ∫ z in E, k z ∂μ}
  have hG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, hU, h⟩
    exact mem_of_superset (eventually_eventually_nhds.mpr hU)
      (fun _ hu => ⟨U, hu, h⟩)
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpos : 0 < ∫ z in Gᶜ, k z ∂μ := by
    by_contra! hn
    let δ := (|v univ| - r * (∫ z, k z ∂μ)) / M
    have hδ : 0 < δ := div_pos (sub_pos.mpr hglobal) hM
    obtain ⟨b, hbnd⟩ := isCompact_univ.bddAbove_image hk.continuousOn
    let B := max b 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbound (x : X) : k x ≤ B := (hbnd ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)
    obtain ⟨K, hKG, hK, hrem⟩ := hG.measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top μ G) (ENNReal.ofReal_pos.mpr (div_pos hδ hB)).ne'
    have hsmall : (∫ z in G \ K, k z ∂μ) < δ := by
      have h := setIntegral_mono_on hki.integrableOn
        (integrable_const (μ := μ) B).integrableOn
        (hG.measurableSet.diff hK.measurableSet) (fun z _ => hbound z)
      rw [setIntegral_const, smul_eq_mul] at h
      exact h.trans_lt ((lt_div_iff₀ hB).mp (ENNReal.toReal_lt_of_lt_ofReal hrem))
    have hcomp : (∫ z in Kᶜ, k z ∂μ) < δ := by
      have hs := integral_add_compl hG.measurableSet hki
      have ht := integral_add_compl hK.measurableSet hki
      have hu := setIntegral_sdiff hK.measurableSet hki.integrableOn hKG
      linarith
    have h1 := local_bound_on_compact hki hadd hK (r := r) (fun _ hx => hKG hx)
    have h2 := (hb _ hK.measurableSet.compl).trans_lt <|
      (mul_lt_mul_of_pos_left hcomp hM).trans_eq (mul_div_cancel₀ _ hM.ne')
    have h3 : |v univ| ≤ |v K| + |v Kᶜ| := by
      rw [← union_compl_self K, hadd K Kᶜ hK.measurableSet hK.measurableSet.compl
        disjoint_compl_right]
      exact abs_add_le _ _
    have h4 : (∫ z in K, k z ∂μ) ≤ ∫ z, k z ∂μ := by
      rw [← integral_add_compl hK.measurableSet hki]
      exact le_add_of_nonneg_right <| integral_nonneg hk0
    linarith [mul_le_mul_of_nonneg_left h4 hr.le]
  have hμpos := (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall hk0) hki.integrableOn).mp hpos
  have hm : MeasurableSet (Function.support k ∩ Gᶜ) :=
    (isOpen_ne_fun hk continuous_const).measurableSet.inter hG.measurableSet.compl
  obtain ⟨K, hsub, hc, hp⟩ := hm.exists_lt_isCompact hμpos
  obtain ⟨x, hx, hpure⟩ := outer K hc hp
  obtain ⟨hkx, hgx⟩ := hsub hx
  refine ⟨x, hpure, lt_of_le_of_ne (hk0 x) (Ne.symm hkx), ?_⟩
  rw [frequently_smallSets]
  intro U hU
  by_contra! h
  exact hgx ⟨U, hU, h⟩

omit [T2Space X] [μ.Regular] in
/-- Ratios of integrals over arbitrarily shrinking sets. Positivity of the
denominator on the chosen sets suffices without a differentiation theorem or
dominated convergence for nets. -/
theorem pen_ratio_limit {x : X} {k f : X → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hx : 0 < k x) {l : Filter (Set X)}
    (hl : l ≤ (𝓝 x).smallSets)
    (hE : ∀ᶠ E in l, MeasurableSet E ∧ 0 < ∫ z in E, k z ∂μ) :
    Tendsto (fun E => (∫ z in E, f z ∂μ) / ∫ z in E, k z ∂μ) l (𝓝 (f x / k x)) := by
  let a := f x / k x
  have ha : a * k x = f x := div_mul_cancel₀ _ hx.ne'
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := half_pos hε
  have hεk := mul_pos hp hx
  have lo : (a - ε/2) * k x < f x := by rw [sub_mul, ha]; exact sub_lt_self _ hεk
  have hi : f x < (a + ε/2) * k x := by rw [add_mul, ha]; exact lt_add_of_pos_right _ hεk
  have hnear : ∀ᶠ z in 𝓝 x, (a - ε/2) * k z < f z ∧ f z < (a + ε/2) * k z :=
    ((continuous_const.mul hk).continuousAt.eventually_lt hf.continuousAt lo).and
      (hf.continuousAt.eventually_lt (continuous_const.mul hk).continuousAt hi)
  have hsmall : ∀ᶠ E in (𝓝 x).smallSets, ∀ z ∈ E,
      (a - ε/2) * k z < f z ∧ f z < (a + ε/2) * k z :=
    eventually_smallSets.mpr ⟨_, hnear, fun _ he _ hz => he hz⟩
  filter_upwards [hsmall.filter_mono hl, hE] with E hb hme
  have hlow := setIntegral_mono_on (hki.const_mul (a - ε/2)).integrableOn
    hfi.integrableOn hme.1 (fun z hz => (hb z hz).1.le)
  have hhigh := setIntegral_mono_on hfi.integrableOn
    (hki.const_mul (a + ε/2)).integrableOn hme.1 (fun z hz => (hb z hz).2.le)
  rw [integral_const_mul] at hlow hhigh
  rw [Real.dist_eq, abs_sub_lt_iff]
  change _ - a < ε ∧ a - _ < ε
  constructor
  · linarith [(div_le_iff₀ hme.2).mpr hhigh]
  · linarith [(le_div_iff₀ hme.2).mpr hlow]

variable {A Q : Type} [NormedAddCommGroup Q] {ρ : X → A → ℝ} {π : A → Q}
  {Pure : (A → ℝ) → Prop} {IsQState : (Q → ℝ) → Prop}

/-- Operator-theoretic interface independent of outer-fullness. The indexing
type `C` represents all algebra elements c, while `A` and `Q` are selfadjoint
parts. `compress c a` denotes c*ac, `vec c` is π(c)ξ, and `quad y η` denotes
the real quadratic form of y at η. The dominance principle is a general GNS
fact applied to a positive summand of a vector functional. -/
structure PENData (μ : Measure X) (ρ : X → A → ℝ) (π : A → Q)
    (Pure : (A → ℝ) → Prop) (IsQState : (Q → ℝ) → Prop) where
  C : Type
  H : Type
  [instH : NormedAddCommGroup H]
  unit : A
  compress : C → A → A
  vec : C → H
  cyclic : DenseRange vec
  quad : Q → H → ℝ
  quad_unit : ∀ η, quad (π unit) η = ‖η‖ ^ 2
  quad_continuous : ∀ y, Continuous (quad y)
  quad_bound : ∀ y η, |quad y η| ≤ ‖y‖ * ‖η‖ ^ 2
  rayleigh : ∀ y, IsLUB {s | ∃ η, ‖η‖ = 1 ∧ |quad y η| = s} ‖y‖
  vector_state : ∀ η, 0 < ‖η‖ ^ 2 → IsQState (fun y => quad y η / ‖η‖ ^ 2)
  compact : IsCompact {χ | IsQState χ}
  ultraweak : TopologicalSpace Q
  dense : @DenseRange Q ultraweak A π
  normal : ∀ η, @Continuous Q ℝ ultraweak _ (fun y => quad y η)
  continuous : ∀ a, Continuous (fun x => ρ x a)
  nonneg : ∀ c x, 0 ≤ ρ x (compress c unit)
  pure_vector : ∀ c x, Pure (ρ x) → 0 < ρ x (compress c unit) →
    Pure (fun a => ρ x (compress c a) / ρ x (compress c unit))
  barycenter : ∀ c a, quad (π a) (vec c) = ∫ x, ρ x (compress c a) ∂μ
  positive : (A → ℝ) → Prop
  positive_integral : ∀ c E, MeasurableSet E →
    positive (fun a => ∫ x in E, ρ x (compress c a) ∂μ)
  dominated : ∀ η u v, positive u → positive v →
    (∀ a, quad (π a) η = u a + v a) → ∃ ζ, ∀ a, quad (π a) ζ = u a

attribute [local instance] PENData.instH

namespace PENData

variable (d : PENData μ ρ π Pure IsQState)

omit [CompactSpace X] [T2Space X] [BorelSpace X] [IsProbabilityMeasure μ] [μ.Regular] in
/-- Test the norm on the dense cyclic subspace. -/
theorem cyclic_test (y : Q) (r : ℝ) (hy : r < ‖y‖) :
    ∃ c, r * ‖d.vec c‖ ^ 2 < |d.quad y (d.vec c)| := by
  obtain ⟨_, ⟨η, hη, rfl⟩, hl, _⟩ := (d.rayleigh y).exists_between hy
  have hopen : IsOpen {ζ | r * ‖ζ‖ ^ 2 < |d.quad y ζ|} :=
    isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) (d.quad_continuous y).abs
  exact d.cyclic.exists_mem_open hopen ⟨η, by simpa [hη] using hl⟩

omit [T2Space X] [μ.Regular] in
/-- A localized compression is a positive summand of the cyclic vector
functional. One can therefore represent it directly by a vector of H. -/
theorem localized_vectors (c : d.C) :
    ∃ w : Set X → d.H, w univ = d.vec c ∧ ∀ E, MeasurableSet E →
      ∀ a, d.quad (π a) (w E) = ∫ x in E, ρ x (d.compress c a) ∂μ := by
  classical
  have hE (E : Set X) : ∃ ζ, MeasurableSet E →
      ∀ a, d.quad (π a) ζ = ∫ x in E, ρ x (d.compress c a) ∂μ := by
    by_cases hm : MeasurableSet E
    · have h := d.dominated (d.vec c) _ _ (d.positive_integral c E hm)
        (d.positive_integral c Eᶜ hm.compl) fun a => by
          rw [d.barycenter]
          exact (integral_add_compl hm ((d.continuous _).integrable_of_hasCompactSupport
            (.of_compactSpace _))).symm
      exact h.imp fun _ hζ _ => hζ
    · exact ⟨d.vec c, fun h => (hm h).elim⟩
  choose w hw using hE
  refine ⟨fun E => if E = univ then d.vec c else w E, by simp, ?_⟩
  intro E hm a
  by_cases h : E = univ
  · subst E
    simp [d.barycenter]
  · simpa [h] using hw E hm a

omit [T2Space X] [μ.Regular] in
/-- Normality and ultraweak density extend finite additivity to all of Q. -/
theorem localized_add (c : d.C) (w : Set X → d.H)
    (hw : ∀ E, MeasurableSet E → ∀ a, d.quad (π a) (w E) =
      ∫ x in E, ρ x (d.compress c a) ∂μ)
    (y : Q) (E F : Set X) (he : MeasurableSet E) (hf : MeasurableSet F)
    (hd : Disjoint E F) :
    d.quad y (w (E ∪ F)) = d.quad y (w E) + d.quad y (w F) := by
  let _ : TopologicalSpace Q := d.ultraweak
  apply congrFun (d.dense.equalizer (d.normal (w (E ∪ F)))
    ((d.normal (w E)).add (d.normal (w F))) _) y
  funext a
  simp only [Function.comp_apply, Pi.add_apply, hw _ (he.union hf), hw E he, hw F hf]
  have hi : Integrable (fun x => ρ x (d.compress c a)) μ :=
    (d.continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact setIntegral_union hd hf hi.integrableOn hi.integrableOn

end PENData

/-- Pure-extension norming, strict lower-test form. Only the compact-set
hypothesis involves outer-fullness. Compactness of the image under restriction
is the cluster-state argument, with pointwise convergence on fixed elements. -/
theorem pen (d : PENData μ ρ π Pure IsQState)
    (outer : ∀ K : Set X, IsCompact K → 0 < μ K → ∃ x ∈ K, Pure (ρ x))
    (y : Q) (r : ℝ) (hr : 0 < r) (hy : r < ‖y‖) :
    ∃ χ, IsQState χ ∧ Pure (χ ∘ π) ∧ r ≤ |χ y| := by
  obtain ⟨c, hc⟩ := d.cyclic_test y r hy
  obtain ⟨w, hwX, hw⟩ := d.localized_vectors c
  let k := fun x => ρ x (d.compress c d.unit)
  let v := fun E => d.quad y (w E)
  have mass (E) (hm : MeasurableSet E) : ‖w E‖ ^ 2 = ∫ x in E, k x ∂μ :=
    (d.quad_unit _).symm.trans (hw E hm d.unit)
  have hb (E) (hm : MeasurableSet E) : |v E| ≤ ‖y‖ * ∫ x in E, k x ∂μ := by
    rw [← mass E hm]
    exact d.quad_bound _ _
  have hglobal : r * (∫ z, k z ∂μ) < |v univ| := by
    rw [← setIntegral_univ, ← mass univ .univ]
    unfold v
    rwa [hwX]
  obtain ⟨x, hpx, hx, hf⟩ := pen_localize (P := fun x => Pure (ρ x)) outer
    (d.continuous _) (d.nonneg c) (d.localized_add c w hw y) hr (hr.trans hy) hb hglobal
  -- Restrict the shrinking-set filter to measurable sets with large normalized value.
  let l := (𝓝 x).smallSets ⊓ 𝓟 {E | MeasurableSet E ∧ r * (∫ z in E, k z ∂μ) < |v E|}
  have _ : l.NeBot := frequently_iff_neBot.mp hf
  have hlarge : ∀ᶠ E in l, MeasurableSet E ∧ r * (∫ z in E, k z ∂μ) < |v E| :=
    le_principal_iff.mp (show l ≤ 𝓟 _ from inf_le_right)
  have hden : ∀ᶠ E in l, MeasurableSet E ∧ 0 < ∫ z in E, k z ∂μ := by
    filter_upwards [hlarge] with E hE
    refine ⟨hE.1, ?_⟩
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonpos_right hy.le h)) (hE.2.trans_le (hb E hE.1))
  let restricted := fun E a => (∫ z in E, ρ z (d.compress c a) ∂μ) / ∫ z in E, k z ∂μ
  let target := fun a => ρ x (d.compress c a) / k x
  have ht : Tendsto restricted l (𝓝 target) := tendsto_pi_nhds.mpr fun _ =>
    pen_ratio_limit (d.continuous _) (d.continuous _) hx inf_le_left hden
  -- High-valued states form a compact set in the pointwise topology.
  let S := {χ | IsQState χ} ∩ {χ | r ≤ |χ y|}
  have hs : IsCompact S := d.compact.inter_right (isClosed_le continuous_const
    (continuous_apply y).abs)
  have hclosed : IsClosed ((fun χ => χ ∘ π) '' S) :=
    (hs.image (continuous_pi fun a => continuous_apply (π a))).isClosed
  have hmem : target ∈ (fun χ => χ ∘ π) '' S := by
    apply hclosed.mem_of_tendsto ht
    filter_upwards [hlarge, hden] with E hE he
    have hv := d.vector_state (w E) (by rw [mass E hE.1]; exact he.2)
    rw [mass E hE.1] at hv
    refine ⟨fun z => d.quad z (w E) / ∫ t in E, k t ∂μ, ⟨hv, ?_⟩, ?_⟩
    · change r ≤ |v E / ∫ t in E, k t ∂μ|
      rw [abs_div, abs_of_pos he.2]
      exact (le_div_iff₀ he.2).mpr hE.2.le
    · funext a
      exact congrArg (· / ∫ t in E, k t ∂μ) (hw E hE.1 a)
  obtain ⟨χ, ⟨hχ, hχy⟩, heq⟩ := hmem
  exact ⟨χ, hχ, (congrArg Pure heq).mpr (d.pure_vector c x hpx hx), hχy⟩

end Kaplansky
