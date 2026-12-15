module

public import KaplanskyLean.GNS

/-!
# Ensembles, the norm formula and the separable case

An ensemble has a barycenter, with no purity requirement. The GNS
hypotheses do not depend on the parameter space or the ensemble.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace Kaplansky

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {S : OrderData A} {B : Set A} {ω : A → ℝ}

structure Ensemble (S : OrderData A) (ω : A → ℝ) where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  [compact : CompactSpace X]
  [meas : MeasurableSpace X]
  [borelSpace : BorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  [reg : μ.Regular]
  ρ : X → A → ℝ
  state : ∀ x, S.State (ρ x)
  continuous : ∀ a, Continuous (fun x => ρ x a)
  barycenter : ∀ a, ω a = ∫ x, ρ x a ∂μ

attribute [instance] Ensemble.top Ensemble.haus Ensemble.compact Ensemble.meas
  Ensemble.borelSpace Ensemble.prob Ensemble.reg

def Ensemble.Hits (E : Ensemble S ω) : Prop :=
  ∀ K : Set E.X, IsCompact K → 0 < E.μ K → ∃ x ∈ K, S.Pure (E.ρ x)

def OuterFull (S : OrderData A) (ω : A → ℝ) : Prop :=
  S.State ω ∧ ∃ E : Ensemble S ω, E.Hits

/-- Theorem 4.2, including the supremum equality and y = 0. -/
theorem pen_norm (E : Ensemble S ω) (R : Rep S ω)
    (d : PENData E.μ E.ρ R.π S.Pure R.T.State)
    (bound : ∀ χ, R.T.State χ → ∀ y, |χ y| ≤ ‖y‖) (ho : E.Hits) : R.norming := by
  intro y
  let F := {r : ℝ | ∃ χ, R.T.State χ ∧ S.Pure (χ ∘ R.π) ∧ r = |χ y|}
  have hb : ∀ r ∈ F, r ≤ ‖y‖ := by
    rintro _ ⟨χ,hχ,_,rfl⟩
    exact bound _ hχ y
  refine le_antisymm ?_ (Real.sSup_le hb (norm_nonneg _))
  have hn : 0 ≤ sSup F := by
    apply Real.sSup_nonneg
    rintro _ ⟨_,_,_,rfl⟩
    exact abs_nonneg _
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨χ,hχ,hp,hy⟩ := pen d ho y r (hn.trans_lt hr) hr'
  exact hr.not_ge (hy.trans (le_csSup (s := F) ⟨_,hb⟩ ⟨χ,hχ,hp,rfl⟩))

/-- State theory and GNS input for this pair. In particular there is no
hypothesis about which states are outer-full or about recovery. -/
structure AnalysisData (S : OrderData A) (B : Set A) where
  order : ∀ a, ‖a‖ • S.unit - a ∈ S.pos
  vectors : S.unit ∈ B → ∀ f, S.Pure f → Nonempty (VectorFacts S B f)
  gns : ∀ f, S.State f → Rep S f
  qorder : ∀ f hf y, ‖y‖ • (gns f hf).T.unit - y ∈ (gns f hf).T.pos
  forms : ∀ f hf, CyclicData (gns f hf)

namespace AnalysisData

variable (H : AnalysisData S B)

include H in
theorem bound : ∀ f, S.State f → ∀ a, |f a| ≤ ‖a‖ := S.state_bound H.order

include H in
theorem compact : IsCompact S.states := S.compact_states H.bound

theorem norming (h : OuterFull S ω) : (H.gns ω h.1).norming := by
  obtain ⟨E,he⟩ := h.2
  obtain ⟨d⟩ := (H.forms ω h.1).toPENData (H.qorder ω h.1) E.μ E.ρ
    E.state E.continuous E.barycenter
  exact pen_norm E _ d ((H.gns ω h.1).T.state_bound (H.qorder ω h.1)) he

theorem recover (N : CommonNet S B) (hu : S.unit ∈ B) (sep : Separates B S.Pure)
    (h : OuterFull S ω) :
    Tendsto ((H.gns ω h.1).approx N) N.l (𝓝 (H.gns ω h.1).target) :=
  (H.gns ω h.1).ofr N (H.norming h) hu (unique_extension H.compact (H.vectors hu) sep)

/-- The bicommutant conclusion of Theorem 5.2 for an outer-full state. -/
theorem recover_algebra (N : CommonNet S B) (hu : S.unit ∈ B)
    (sep : Separates B S.Pure) (h : OuterFull S ω)
    (P : Set (H.gns ω h.1).Q)
    (closed : ∃ C : Set ((H.gns ω h.1).J → ℝ), IsClosed C ∧
      P = (H.gns ω h.1).coords ⁻¹' C)
    (hB : MapsTo (H.gns ω h.1).π B P) : P = univ :=
  (H.gns ω h.1).bicommutant_eq N (H.norming h) hu
    (unique_extension H.compact (H.vectors hu) sep) P closed hB (H.forms ω h.1).dense

include H in
theorem separates_outer (N : CommonNet S B) (hu : S.unit ∈ B)
    (sep : Separates B S.Pure) : Separates B (OuterFull S) := by
  intro f g hf hg hag
  exact common_net_separation N hu (unique_extension H.compact (H.vectors hu) sep)
    _ _ (H.norming hf) (H.norming hg) hag

end AnalysisData

/-- Input 2.3 in the only form needed on the separable head. Use the
Borel structure of the weak-star state space, explicitly. -/
def Choquet (S : OrderData A) : Prop :=
  let _ : MeasurableSpace S.states := borel _
  ∀ f, S.State f → ∃ μ : Measure S.states, IsProbabilityMeasure μ ∧ μ.Regular ∧
    (∀ᵐ x ∂μ, S.Pure x.val) ∧ ∀ a, f a = ∫ x, x.val a ∂μ

theorem choquet_outer (hc : IsCompact S.states) (ch : Choquet S)
    (h : S.State ω) : OuterFull S ω := by
  let _ : MeasurableSpace S.states := borel _
  have : BorelSpace S.states := ⟨rfl⟩
  have : CompactSpace S.states := isCompact_iff_compactSpace.mp hc
  obtain ⟨μ,hp,hr,ha,hb⟩ := ch ω h
  let E : Ensemble S ω := {
    X := S.states, μ := μ, ρ := Subtype.val
    state := fun x => x.property
    continuous := fun a => (continuous_apply a).comp continuous_subtypeVal
    barycenter := hb }
  refine ⟨h,E,?_⟩
  change ∀ K : Set S.states, IsCompact K → 0 < μ K → ∃ x ∈ K, S.Pure x.val
  intro K _ hK
  by_contra! hn
  exact hK.ne' (measure_mono_null (show K ⊆ {x : S.states | ¬ S.Pure x.val} from
    fun x hx => hn x hx) (ae_iff.mp ha))

/-- A real continuous functional on the selfadjoint part is a finite
real linear combination of states (Jordan decomposition suffices). -/
def StateSpan (S : OrderData A) : Prop :=
  ∀ f : A →L[ℝ] ℝ, ∃ (n : ℕ) (c : Fin n → ℝ) (σ : Fin n → A → ℝ),
    (∀ i, S.State (σ i)) ∧ ∀ a, f a = ∑ i, c i * σ i a

/-- Proposition 5.4. Strict separation of a point from the closed convex
subspace contradicts convergence on the finite span of states. -/
theorem separable_case (H : AnalysisData S B) (ch : Choquet S) (span : StateSpan S)
    (cv : Convex ℝ B) (cl : IsClosed B) (hu : S.unit ∈ B) (N : CommonNet S B)
    (sep : Separates B S.Pure) : B = univ := by
  have := N.proper
  apply eq_univ_of_forall
  intro a
  by_contra ha
  obtain ⟨f,u,hl,hu'⟩ := geometric_hahn_banach_closed_point cv cl ha
  obtain ⟨n,c,σ,hσ,hf⟩ := span f
  have limits (j : Fin n) : Tendsto (fun i => σ j (N.L i a)) N.l (𝓝 (σ j a)) :=
    (H.gns _ (hσ j)).vector_limit N (H.norming (choquet_outer H.compact ch (hσ j)))
      hu (unique_extension H.compact (H.vectors hu) sep) a
  have hlim : Tendsto (fun i => f (N.L i a)) N.l (𝓝 (f a)) := by
    simp only [hf]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (limits j)
  exact hu'.not_ge (le_of_tendsto hlim (Eventually.of_forall fun i => (hl _ (N.into i a)).le))

end Kaplansky
