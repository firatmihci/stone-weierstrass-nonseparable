module

public import KaplanskyLean.Recovery
public import KaplanskyLean.StateCompact
public import KaplanskyLean.Norming

/-!
# From a cyclic representation to the PEN interface

The operator-theoretic data concern one state and its representation. No
measure or family of states occurs in them. The integral identities are
derived below for every continuous ensemble with that barycenter.
-/

@[expose] public section

open Set MeasureTheory Topology

namespace Kaplansky

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {S : OrderData A} {ω : A → ℝ} {R : Rep S ω}

/-- A positive real-linear functional need not have unit mass. -/
structure OrderData.PositiveFunctional (S : OrderData A) (u : A → ℝ) : Prop where
  add : ∀ a b, u (a + b) = u a + u b
  scale : ∀ (r : ℝ) a, u (r • a) = r * u a
  pos : ∀ a ∈ S.pos, 0 ≤ u a

/-- Positivity and linearity of a localized integral after any positive map. -/
theorem localized_positive {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ρ : X → A → ℝ) (st : ∀ x, S.State (ρ x))
    (cont : ∀ a, Continuous (fun x => ρ x a)) {P : A → A}
    (hp : PositiveMap S S P) (E : Set X) :
    S.PositiveFunctional (fun a => ∫ x in E, ρ x (P a) ∂μ) := by
  have hi (a : A) : Integrable (fun x => ρ x a) (μ.restrict E) :=
    (cont a).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · intro a b
    simp only [hp.add, fun x => (st x).add]
    exact integral_add (hi _) (hi _)
  · intro r a
    simp only [hp.scale, fun x => (st x).scale]
    exact integral_const_mul _ _
  · exact fun a ha => integral_nonneg fun x => (st x).pos _ (hp.pos _ ha)

/-- GNS and spectral facts for ω. In the intended interpretation C indexes
all complex algebra elements and `compress c a` means c*ac. The coordinate
family of R includes vector functionals. Dominance is the representation
of a positive summand of a vector functional in the same Hilbert space. -/
structure CyclicData (R : Rep S ω) where
  C : Type
  H : Type
  [instH : NormedAddCommGroup H]
  unit_pos : S.unit ∈ S.pos
  compress : C → A → A
  positive : ∀ c, PositiveMap S S (compress c)
  vec : C → H
  cyclic : DenseRange vec
  quad : R.Q → H → ℝ
  quad_unit : ∀ η, quad R.T.unit η = ‖η‖ ^ 2
  quad_positive : ∀ y ∈ R.T.pos, ∀ η, 0 ≤ quad y η
  quad_continuous : ∀ y, Continuous (quad y)
  rayleigh : ∀ y, IsLUB {s | ∃ η, ‖η‖ = 1 ∧ |quad y η| = s} ‖y‖
  dense : ∀ y, R.coords y ∈ closure (range R.target)
  normal : ∀ η, ∃ j, ∀ y, R.test j y = quad y η
  compressed : ∀ c a, quad (R.π a) (vec c) = ω (compress c a)
  pure_vector : ∀ c σ, S.Pure σ → 0 < σ (compress c S.unit) →
    S.Pure (fun a => σ (compress c a) / σ (compress c S.unit))
  dominated : ∀ η u v, S.PositiveFunctional u → S.PositiveFunctional v →
    (∀ a, quad (R.π a) η = u a + v a) → ∃ ζ, ∀ a, quad (R.π a) ζ = u a

attribute [local instance] CyclicData.instH

namespace CyclicData

variable (d : CyclicData R)

/-- The order estimate applied to both signs bounds quadratic evaluations
even at the zero vector. -/
theorem quad_bound (qo : ∀ y, ‖y‖ • R.T.unit - y ∈ R.T.pos)
    (y : R.Q) (η : d.H) : |d.quad y η| ≤ ‖y‖ * ‖η‖ ^ 2 := by
  obtain ⟨j, hj⟩ := d.normal η
  have upper (z : R.Q) : R.test j z ≤ ‖z‖ * ‖η‖ ^ 2 := by
    have hz := d.quad_positive _ (qo z) η
    rw [← hj, map_sub, map_smul, smul_eq_mul, hj R.T.unit, d.quad_unit] at hz
    exact sub_nonneg.mp hz
  have hn := upper (-y)
  rw [map_neg, norm_neg] at hn
  rw [← hj]
  exact abs_le.mpr ⟨neg_le.mp hn, upper y⟩

/-- A nonzero vector yields a state after normalization. -/
theorem vector_state (η : d.H) (hη : 0 < ‖η‖ ^ 2) :
    R.T.State (fun y => d.quad y η / ‖η‖ ^ 2) := by
  obtain ⟨j, hj⟩ := d.normal η
  constructor
  · intro a b
    rw [← hj, map_add, hj a, hj b, add_div]
  · intro r a
    rw [← hj, map_smul, smul_eq_mul, hj a, mul_div_assoc]
  · exact fun a ha => div_nonneg (d.quad_positive a ha η) hη.le
  · rw [d.quad_unit, div_self hη.ne']

include d in
/-- Build all ensemble-dependent PEN data from the representation and
the defining properties of the ensemble. The topology used for normality
is precisely the topology induced by the tests used in OFR. -/
theorem toPENData (qo : ∀ y, ‖y‖ • R.T.unit - y ∈ R.T.pos)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : X → A → ℝ) (st : ∀ x, S.State (ρ x))
    (cont : ∀ a, Continuous (fun x => ρ x a))
    (bary : ∀ a, ω a = ∫ x, ρ x a ∂μ) :
    Nonempty (PENData μ ρ R.π S.Pure R.T.State) := by
  refine ⟨{
    C := d.C
    H := d.H
    unit := S.unit
    compress := d.compress
    vec := d.vec
    cyclic := d.cyclic
    quad := d.quad
    quad_unit := fun η => by rw [R.unit, d.quad_unit]
    quad_continuous := d.quad_continuous
    quad_bound := d.quad_bound qo
    rayleigh := d.rayleigh
    vector_state := d.vector_state
    compact := R.T.compact_states (R.T.state_bound qo)
    ultraweak := TopologicalSpace.induced R.coords inferInstance
    dense := ?_
    normal := ?_
    continuous := cont
    nonneg := fun c x => (st x).pos _ ((d.positive c).pos _ d.unit_pos)
    pure_vector := fun c x => d.pure_vector c (ρ x)
    barycenter := fun c a => (d.compressed c a).trans (bary _)
    positive := S.PositiveFunctional
    positive_integral := fun c E _ => localized_positive μ ρ st cont (d.positive c) E
    dominated := d.dominated
  }⟩
  · let _ : TopologicalSpace R.Q := TopologicalSpace.induced R.coords inferInstance
    intro y
    change y ∈ closure (range R.π)
    rw [(IsInducing.induced R.coords).closure_eq_preimage_closure_image, ← range_comp]
    exact d.dense y
  · intro η
    obtain ⟨j, hj⟩ := d.normal η
    let _ : TopologicalSpace R.Q := TopologicalSpace.induced R.coords inferInstance
    have hc : Continuous R.coords := continuous_induced_dom
    have he : (fun y => d.quad y η) = (fun y => R.coords y j) := funext fun y => (hj y).symm
    rw [he]
    exact (continuous_apply j).comp hc

end CyclicData

end Kaplansky
