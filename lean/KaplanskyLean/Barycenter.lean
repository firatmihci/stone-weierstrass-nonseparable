module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith

/-!
# Continuity and barycenters of product states

Real selfadjoint finite tensor tests suffice. Use finite independence on each
monomial separately, then a uniform approximation on the full product. There is
no integration of a pointwise limit of a net.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace Kaplansky

variable {ι A : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- A finite real linear combination of products of coordinate functions. -/
structure TensorSum (X : ι → Type*) [∀ i, TopologicalSpace (X i)] where
  n : ℕ
  coeff : Fin n → ℝ
  supp : Fin n → Finset ι
  factor : ∀ j, ∀ i : supp j, C(X i, ℝ)

namespace TensorSum

variable (d : TensorSum X)

noncomputable def eval (x : ∀ i, X i) : ℝ :=
  ∑ j, d.coeff j * ∏ i : d.supp j, d.factor j i (x i)

theorem continuous : Continuous d.eval := by
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (d.factor j i).continuous.comp (continuous_apply i.val))

variable [∀ i, MeasurableSpace (X i)]

/-- Replace every coordinate factor by its individual mean. -/
noncomputable def mean (ν : ∀ i, Measure (X i)) : ℝ :=
  ∑ j, d.coeff j * ∏ i : d.supp j, ∫ y, d.factor j i y ∂ν i

variable [∀ i, BorelSpace (X i)] [∀ i, CompactSpace (X i)]
    [m : MeasurableSpace (∀ i, X i)] [BorelSpace (∀ i, X i)]

/-- Finite independence computes the integral of a cylinder polynomial. -/
theorem integral_eval (ν : ∀ i, Measure (X i))
    (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun i (x : ∀ i, X i) => x i) μ)
    (hmarg : ∀ i, μ.map (fun x => x i) = ν i) : (∫ x, d.eval x ∂μ) = d.mean ν := by
  have hc (j : Fin d.n) : Continuous (fun x : ∀ i, X i =>
      d.coeff j * ∏ i : d.supp j, d.factor j i (x i)) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (d.factor j i).continuous.comp (continuous_apply i.val))
  unfold eval mean
  rw [integral_finsetSum _ (fun j _ =>
    (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  have hfin : iIndepFun (fun (i : d.supp j) (x : ∀ i, X i) => x i.val) μ :=
    hind.restrict (d.supp j)
  refine (hfin.integral_fun_prod_comp (ι := ↥(d.supp j))
    (𝓧 := fun i => X i.val) (f := fun i => (d.factor j i : X i.val → ℝ))
    (fun i => (continuous_apply i.val).measurable.aemeasurable)
    (fun i => (d.factor j i).continuous.aestronglyMeasurable)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hmarg i.val, integral_map (continuous_apply i.val).measurable.aemeasurable
      (d.factor j i).continuous.aestronglyMeasurable]

end TensorSum

variable [∀ i, MeasurableSpace (X i)]

/-- Uniform test approximation of the family and simultaneous scalar approximation
of the product of the given block states. No joint measure occurs in this input. -/
def TensorTests (ν : ∀ i, Measure (X i)) (ρ : (∀ i, X i) → A → ℝ) (ω : A → ℝ) : Prop :=
  ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ d : TensorSum X,
    (∀ x, |ρ x a - d.eval x| < ε) ∧ |ω a - d.mean ν| < ε

/-- One way to obtain the input directly from dense elementary tensors,
the two product evaluation formulas and state contractivity. -/
theorem tensorTests_of_dense [PseudoMetricSpace A]
    (ν : ∀ i, Measure (X i)) (ρ : (∀ i, X i) → A → ℝ) (ω : A → ℝ)
    (D : Set A) (hd : Dense D)
    (eval : ∀ a ∈ D, ∃ d : TensorSum X, (∀ x, ρ x a = d.eval x) ∧ ω a = d.mean ν)
    (hρ : ∀ x a b, |ρ x a - ρ x b| ≤ dist a b)
    (hω : ∀ a b, |ω a - ω b| ≤ dist a b) : TensorTests ν ρ ω := by
  intro a ε hε
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp (hd a) ε hε
  obtain ⟨d, he, hw⟩ := eval b hb
  refine ⟨d, fun x => ?_, ?_⟩
  · rw [← he]
    exact (hρ x a b).trans_lt hdist
  · rw [← hw]
    exact (hω a b).trans_lt hdist

variable [∀ i, BorelSpace (X i)] [∀ i, CompactSpace (X i)]
    [m : MeasurableSpace (∀ i, X i)] [BorelSpace (∀ i, X i)]

/-- Steps 3 and 4 of BOP, including uncountable products. -/
theorem tensor_barycenter (ν : ∀ i, Measure (X i))
    (ρ : (∀ i, X i) → A → ℝ) (ω : A → ℝ) (ht : TensorTests ν ρ ω)
    (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun i (x : ∀ i, X i) => x i) μ)
    (hmarg : ∀ i, μ.map (fun x => x i) = ν i) :
    ∀ a, Continuous (fun x => ρ x a) ∧ ω a = ∫ x, ρ x a ∂μ := by
  intro a
  have hc : Continuous (fun x => ρ x a) := by
    apply continuous_of_uniform_approx_of_continuous
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨d, hd, _⟩ := ht a ε hε
    exact ⟨d.eval, d.continuous, fun x => hsub (by rw [Real.dist_eq]; exact hd x)⟩
  refine ⟨hc, ?_⟩
  by_contra hne
  have hp := abs_sub_pos.mpr hne
  let ε := |ω a - ∫ x, ρ x a ∂μ| / 3
  obtain ⟨d, hρ, hω⟩ := ht a ε (div_pos hp (by norm_num))
  have hi : |(∫ x, ρ x a ∂μ) - d.mean ν| ≤ ε := by
    rw [← d.integral_eval ν μ hind hmarg, ← integral_sub
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have he : ∀ᵐ x ∂μ, ‖ρ x a - d.eval x‖ ≤ ε :=
      Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hρ x).le
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const he
  rw [abs_sub_comm] at hi
  unfold ε at hi hω
  linarith only [hp, hi, hω, abs_sub_le (ω a) (d.mean ν) (∫ x, ρ x a ∂μ)]

end Kaplansky
