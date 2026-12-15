module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Factorial tail clustering

It suffices to test commutation against the local generators. This avoids
taking a norm limit of commutators before passing to an ultraweak limit.
-/

@[expose] public section

open Set Filter Topology

namespace Kaplansky

variable {D O : Type} [Mul D] {head : Set O} {tail : Finset O → D → Prop} {θ : D → ℂ}

/-- The set 'tail F' consists of contractions outside F. W is the GNS
bicommutant with its ultraweak topology. The closed sets commute g are
centralizers of the chosen generators. -/
structure FactorData (head : Set O) (tail : Finset O → D → Prop) (θ : D → ℂ) where
  W : Type
  [top : TopologicalSpace W]
  ball : Set W
  compact : IsCompact ball
  π : D → W
  contract : ∀ F b, tail F b → π b ∈ ball
  G : Type
  supp : G → Finset O
  inside : ∀ g, (supp g : Set O) ⊆ head
  commute : G → Set W
  closed : ∀ g, IsClosed (commute g)
  local_commute : ∀ g F, supp g ⊆ F → ∀ b, tail F b → π b ∈ commute g
  scalar : ℂ → W
  factor : ∀ w ∈ ball, (∀ g, w ∈ commute g) → ∃ s, w = scalar s
  vec : W → ℂ
  mixed : D → W → ℂ
  normal : Continuous vec
  normal_left : ∀ a, Continuous (mixed a)
  vector : ∀ b, vec (π b) = θ b
  product : ∀ a b, mixed a (π b) = θ (a * b)
  scalar_vec : ∀ s, vec (scalar s) = s
  scalar_mixed : ∀ a s, mixed a (scalar s) = θ a * s

attribute [instance] FactorData.top

/-- Lemma 7.1, uniform over tail contractions, for arbitrary index sets. -/
theorem ftc (D₀ : FactorData head tail θ) (a : D) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset O, (↑F : Set O) ⊆ head ∧
      ∀ b, tail F b → ‖θ (a * b) - θ a * θ b‖ ≤ ε := by
  classical
  by_contra! hn
  let cut := fun F : Finset O => F.filter (· ∈ head)
  have hcut : ∀ F, (cut F : Set O) ⊆ head :=
    fun _ _ hx => (Finset.mem_filter.mp hx).2
  choose b ht hbad using fun F => hn (cut F) (hcut F)
  obtain ⟨w, hw, hc⟩ := D₀.compact.exists_mapClusterPt (f := atTop)
    (u := D₀.π ∘ b) (le_principal_iff.mpr (mem_map.mpr
      (Eventually.of_forall fun F => D₀.contract _ _ (ht F))))
  have hall : ∀ g, w ∈ D₀.commute g := by
    intro g
    apply (D₀.closed g).mem_of_mapClusterPt hc
    filter_upwards [eventually_ge_atTop (D₀.supp g)] with F hF
    exact D₀.local_commute g (cut F)
      (fun _ hx => Finset.mem_filter.mpr ⟨hF hx, D₀.inside g hx⟩) _ (ht F)
  obtain ⟨s,rfl⟩ := D₀.factor w hw hall
  have closed : IsClosed {v | ε ≤ ‖D₀.mixed a v - θ a * D₀.vec v‖} :=
    isClosed_le continuous_const ((D₀.normal_left a).sub
      (continuous_const.mul D₀.normal)).norm
  have hle : ε ≤ ‖D₀.mixed a (D₀.scalar s) - θ a * D₀.vec (D₀.scalar s)‖ := by
    apply closed.mem_of_mapClusterPt hc
    exact Eventually.of_forall fun F => by
      change ε ≤ ‖D₀.mixed a (D₀.π (b F)) - θ a * D₀.vec (D₀.π (b F))‖
      rw [D₀.product, D₀.vector]
      exact (hbad F).le
  rw [D₀.scalar_mixed, D₀.scalar_vec, sub_self, norm_zero] at hle
  exact hε.not_ge hle

/-- The norm-scaled version on linear tail spaces. -/
theorem ftc_scaled {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    (τ : E →ₗ[ℂ] ℂ) (U : Finset O → Submodule ℂ E)
    (d : FactorData head (fun F b => b ∈ U F ∧ ‖b‖ ≤ 1) τ)
    (a : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset O, (↑F : Set O) ⊆ head ∧
      ∀ b ∈ U F, ‖τ (a * b) - τ a * τ b‖ ≤ ε * ‖b‖ := by
  obtain ⟨F,hF,h⟩ := ftc d a ε hε
  refine ⟨F,hF,?_⟩
  intro b hb
  by_cases hz : b = 0
  · simp [hz]
  have hb' := h ((‖b‖ : ℂ)⁻¹ • b)
    ⟨(U F).smul_mem _ hb, (norm_smul_inv_norm (𝕜 := ℂ) hz).le⟩
  rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ← smul_sub, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hb'
  exact (inv_mul_le_iff₀' (norm_pos_iff.mpr hz)).mp hb'

end Kaplansky
