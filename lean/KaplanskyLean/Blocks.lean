module

public import KaplanskyLean.Ensembles
public import KaplanskyLean.ProductExistence
public import KaplanskyLean.Barycenter
public import KaplanskyLean.Purity

/-!
# Block-product states are outer-full

The input has no joint measure. It specifies one-block Choquet measures
and the finite tensor formulas on a dense set. We construct the joint
Borel probability on the entire (possibly nonmetrizable) product.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace Kaplansky

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {S : OrderData A} {ω : A → ℝ}

lemma state_lipschitz (bound : ∀ f, S.State f → ∀ a, |f a| ≤ ‖a‖)
    (h : S.State ω) (a b : A) : |ω a - ω b| ≤ dist a b := by
  rw [← h.sub, dist_eq_norm]
  exact bound ω h _

/-- A block presentation of ω. X i is the compact block state space
and block i x evaluates x on local effects. The formula for a dense
element involves only finite products and one-factor expectations. -/
structure Blocks (S : OrderData A) (ω : A → ℝ) where
  ι : Type
  effects : TensorEffects S ι
  X : ι → Type
  [top : ∀ i, TopologicalSpace (X i)]
  [haus : ∀ i, T2Space (X i)]
  [compact : ∀ i, CompactSpace (X i)]
  [sc : ∀ i, SecondCountableTopology (X i)]
  [meas : ∀ i, MeasurableSpace (X i)]
  [borelSpace : ∀ i, BorelSpace (X i)]
  block : ∀ i, X i → effects.E i → ℝ
  state : S.State ω
  ρ : (∀ i, X i) → A → ℝ
  states : ∀ x, S.State (ρ x)
  marginal : ∀ x i, effects.marginal i (ρ x) = block i (x i)
  choquet : ∀ i, ∃ ν : Measure (X i), IsProbabilityMeasure ν ∧
    (∀ᵐ x ∂ν, block i x ∈ extremePoints ℝ (effects.marginal i '' S.states)) ∧
    ∀ e, effects.marginal i ω e = ∫ x, block i x e ∂ν
  elementary : Set A
  dense : Dense elementary
  formula : ∀ a ∈ elementary, ∃ d : TensorSum X, (∀ x, ρ x a = d.eval x) ∧
    ∀ ν : ∀ i, Measure (X i), (∀ i, IsProbabilityMeasure (ν i)) →
      (∀ i e, effects.marginal i ω e = ∫ x, block i x e ∂ν i) → ω a = d.mean ν

attribute [instance] Blocks.top Blocks.haus Blocks.compact Blocks.sc Blocks.meas Blocks.borelSpace

/-- Theorem 6.1. Conullness is transferred separately at each coordinate.
No measurable-space instance from the cylinder σ-algebra is used for μ. -/
theorem bop (d : Blocks S ω) (bound : ∀ f, S.State f → ∀ a, |f a| ≤ ‖a‖) :
    OuterFull S ω := by
  choose ν hν hp hmean using d.choquet
  let _ : MeasurableSpace (∀ i, d.X i) := borel _
  have : BorelSpace (∀ i, d.X i) := ⟨rfl⟩
  obtain ⟨μ,hμ,hreg,hind,hmarg⟩ := exists_radon_product (m := borel _) ν
  have ht : TensorTests ν d.ρ ω := by
    refine tensorTests_of_dense ν d.ρ ω d.elementary d.dense ?_
      (fun x => state_lipschitz bound (d.states x)) (state_lipschitz bound d.state)
    intro a ha
    obtain ⟨t,he,hw⟩ := d.formula a ha
    exact ⟨t,he,hw ν hν hmean⟩
  have hev := tensor_barycenter ν d.ρ ω ht μ hind hmarg
  let E : Ensemble S ω := {
    X := ∀ i, d.X i, μ := μ, ρ := d.ρ
    state := d.states
    continuous := fun a => (hev a).1
    barycenter := fun a => (hev a).2 }
  refine ⟨d.state,E,?_⟩
  change ∀ K : Set (∀ i, d.X i), IsCompact K → 0 < μ K → ∃ x ∈ K, S.Pure (d.ρ x)
  intro K hK hpos
  let G := fun i => {x | d.block i x ∈ extremePoints ℝ (d.effects.marginal i '' S.states)}
  have hg (i) : ∀ᵐ x ∂μ, x i ∈ G i := by
    have h : ∀ᵐ y ∂μ.map (fun x => x i), y ∈ G i := by rw [hmarg i]; exact hp i
    exact ae_of_ae_map (continuous_apply i).measurable.aemeasurable h
  obtain ⟨x,hx,hpure⟩ := bop_measure μ hind G hg K hK hpos
  refine ⟨x,hx,tensor_pure d.effects (d.states x) ?_⟩
  intro i
  rw [d.marginal]
  exact hpure i

end Kaplansky
