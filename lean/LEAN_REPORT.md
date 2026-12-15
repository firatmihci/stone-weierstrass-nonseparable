# Conditional Lean verification of the nuclear case

**2026-12-15 · Lean 4.37.0 · build passed · 91 axiom checks passed**

Lean proves [`Kaplansky.theoremN`](KaplanskyLean/Main.lean) as a **conditional implication** for a Mathlib C*-algebra and a closed complex star subalgebra, with separation of complex pure states and zero and conclusion $B=\top$. The proof checks the chain from explicit representation, approximation and cut data to equality. Applying this implication to the specific tensor product of $\aleph_1$ copies of $M_2$ still requires a mathematical interpretation of those data. The concrete instance has not been constructed in Lean.

[Assumptions and why they apply](AXIOMS.md) · [Local Mathlib survey](MATHLIB_SURVEY.md) · [Preprint](../nuclear/main.tex) · [Lean entry point](KaplanskyLean.lean) · [Reproducible axiom checks](print_axioms.sh)

## What Lean proves

Names below are in namespace `Kaplansky`. The standard operator and tensor facts used to interpret each module are listed in [AXIOMS.md](AXIOMS.md).

| Paper | Lean result | Verified content |
|---|---|---|
| §3, Proposition 3.1 | `restriction_pure`, `unique_extension` | Two orthogonal vector states rule out reducibility using separation and supplied vector facts. The restriction fibre is a compact face. Krein–Milman gives uniqueness. |
| §4, PEN | `CyclicData.toPENData`, `pen_localize`, `pen_ratio_limit`, `pen`, `pen_norm`, `AnalysisData.norming` | Localized integrals are positive linear. A dominated summand is represented using the GNS input. Finite additivity extends from the represented algebra to the bicommutant. The proof finds a pure compression, obtains a state above each strict positive norm threshold, and proves the supremum identity on selfadjoints. |
| §5, Construction 5.1 | `MatrixMaps.common` | Chooses the finite matrix approximants and extensions, composes them, and proves pointwise norm convergence on the subalgebra. One net is fixed independently of the state. |
| Theorem 5.2, OFR | `Rep.cluster_map`, `Rep.rigid`, `Rep.ofr`, `AnalysisData.recover`, `AnalysisData.recover_algebra` | Tychonoff gives simultaneous compactness in normal coordinates. Any cluster map is real linear, positive and fixes the subalgebra including the unit. Unique extension and PEN identify it. Uniqueness of the cluster point gives convergence along the entire filter. A relatively ultraweakly closed set containing the represented subalgebra is the full selfadjoint bicommutant. |
| Corollary 5.3 and Proposition 5.4 | `common_net_separation`, `AnalysisData.separates_outer`, `choquet_outer`, `separable_case` | The cyclic vector evaluations use the same net in both representations. Choquet gives outer-fullness on the separable head. State span and geometric Hahn–Banach force equality there. |
| §6, BOP measure core | `exists_radon_product`, `countable_saturation`, `support_lift`, `bop_measure` | Constructs a Radon product on the full Borel space. Every positive compact set meets the product of coordinate-conull sets. The index type can be uncountable. No uncountable intersection of full-measure events is assigned measure one. |
| Theorem 6.1, BOP | `tensor_barycenter`, `tensor_pure`, `bop` | Finite product integration and uniform approximation give continuity and the barycenter. Pure marginals determine a unique state. These facts and the intersection theorem yield outer-fullness of states with a block presentation. |
| §7, FTC | `ftc`, `ftc_scaled` | A net of putative bad tail contractions has a scalar cluster point by eventual commutation with each generator and factoriality. Normal evaluations contradict the closed lower bound. The scaled inequality follows by normalization. |
| §8, cuts and NFA | `CutDensity.distance`, `CutDensity.dense`, `NFA.backward`, `NFA.select` | From named-element density and transfer, proves the distance and density conclusions. From two existential reflection rules, proves the nested avoidance formulas backwards and selects forwards with adaptive finite obstacles. |
| §9, BFL | `BFL.move`, `BFL.finiteTests`, `compactAgreement`, `bfl`, `lift_agreement` | Uses FTC simultaneously for all relevant words and both states. Checks telescoping, weighted sums and the error budget, then the finite intersection property for all tests and precisions in one fixed compact product. |
| §10, FSR and head approximation | `fsr`, `CutMaps.range_back`, `cut_cpap`, `cut_full` | Lift the agreeing pair, apply BOP and common-net separation, and restrict back to the head. Reflected values on a finite Hermitian basis suffice for range containment. Extend CPAP from a dense set of named points, then apply Proposition 5.4 with the head's own net. |
| Theorem 1.2 and Corollary 10.4 | `unital`, `contains_unit`, `selfadjoint_main`, `complex_separation`, `theoremN` | A head containing an arbitrary element recovers it. Separation from zero forces the ambient unit. The real and complex state descriptions preserve purity, and equality on selfadjoints gives equality of the complex algebras. |

## Proof choices worth reviewing

**PEN.** The formal proof uses a different localization argument from the manuscript. Write $k(x)=\rho_x(c^*c)$, and let $v(E)$ be the real quadratic evaluation of $y$ for the localized positive summand. For a given $0<r<\|y\|$, the Rayleigh principle and cyclicity give $|v(X)|>r\int k$. Let $G$ be the open union of neighborhoods on which every measurable subset satisfies $|v(E)|\le r\int_E k$. Finite subdivision proves the estimate on compact subsets of $G$. If $G^c$ had zero $k$-mass, regularity and the bound $|v(E)|\le\|y\|\int_E k$ would extend it to all of $X$, a contradiction. A positive compact subset of $G^c\cap\{k>0\}$ supplies a pure parameter. Arbitrarily small violating sets there give positive denominators and convergence of the restricted normalized states. The restrictions of the compact set of states satisfying $|\chi(y)|\ge r$ form a closed set. This produces the desired lift. The proof bypasses both Radon–Nikodym and the manuscript's countable-additivity proof on $Q$.

**OFR.** The normal coordinates induce the topology relevant to the proof. Only closed equations, positivity and convergence on the subalgebra are used in passing to cluster maps. A potentially singular state is applied to a *fixed* cluster map. The proof never passes such a state through an ultraweak limit. It verifies the selfadjoint calculation. Extension of the convergence to a complex element is by linearity of real and imaginary parts in the intended interpretation. Complete positivity of the cluster map at all matrix levels is unnecessary here and was not separately formalized.

**BOP.** Continuous real functions on the compact product are shown measurable for the smaller product σ-algebra using finite separation of disjoint compact level sets. Mathlib's infinite product integrates those tests. Riesz–Markov–Kakutani supplies the full Borel measure, and finite projection laws recover independence. Saturation uses compact approximations of the complement of $K$. At a support point of the restriction to $K$, the proof can change all coordinates outside a countable set using separately chosen support values. Full marginal support is unnecessary. The purity argument uses positive maps for complementary effects, instead of irreducibility of finite tensor representations.

**Lifting.** The model sees rational $\eta$ and the finite template. The states and the bounds selected by FTC stay outside the reflected formula. With $m$ active blocks the proof chooses $\kappa=\eta/(1+\sum_j m\sum_r|\lambda_{jr}|)$. The total error is below $6\eta$, including the case $m=0$. Compactness uses the closed tolerances $1/(n+1)$, intersected over every test and every natural $n$.

**Unit.** The proof takes a norming functional on the real quotient by the selfadjoint subspace. If the unit were missing, its distance to the subspace would be one by a geometric polynomial argument. The functional would give a state killing the subalgebra. A compact face gives a pure such state, contradicting separation from zero. This proves the nonunital reduction directly in Mathlib without constructing a character of the unitization.

## Remaining assumptions and risk

1. **Operator theory.** `AnalysisData` requires the vector facts, GNS representation, normal coordinates with compact bounded balls and closed bounded positive cones, cyclicity, Rayleigh principle, density, compressed purity and the dominated-vector-functional fact. In particular the bounded form and commutant square root behind `CyclicData.dominated` are justified on paper only. These inputs precede the choice of ensemble. They contain no PEN or OFR conclusion.
2. **Published results.** Input 2.1 (Choi–Effros 1978 and Kirchberg 1977) supplies CPAP. Input 2.2 (Arveson 1969, Theorem 1.2.3) supplies matrix extension. Input 2.3 (Bishop–de Leeuw 1959, Theorem 4.2, in the metrizable case) supplies the one-block and head representing measures. The predicates for the matrix arrows require their intended completely positive contractive interpretation. The finite span of states is a further standard input. No alternative ending through Longo–Popa or Bunce is assumed.
3. **Tensor and model constructions.** The existence of a `Cut` around each element is a substantial hypothesis. It packages a separable head with the analytic inputs, all the relevant reflection witnesses, and `Profiles` for every factorial pair. The proof requires tensor effects, finite evaluation formulas, fixed-head continuity, rational templates and exact coordinate transport. It does not construct the nonseparable inductive limit, the elementary models of $H(\Theta)$, their absoluteness proofs, or the continuous $\omega_1$-chain. The ordinal and cardinal assumptions enter through those constructions. The actual instance of these records for the manuscript is the largest unverified part of the assembly.

**Assessment.** The measure results are independently usable Mathlib theorems. There is also substantial assurance about where compactness, singular states, finite errors and the quantifier order enter the proof. The checks narrow the remaining review to the interfaces and the differences from the text. They do not certify every argument in the manuscript, supply a human referee report, or settle general problem 463. A reviewer should prioritize the domination input, the interpretation of `Cut` and the uniform availability of the finite templates. See [AXIOMS.md](AXIOMS.md) for each justification.

## Reproduction and exact output

Run from `lean/` with the supplied dependencies and toolchain.

```sh
LEAN_NUM_THREADS=1 lake build
sh print_axioms.sh
```

The final build exited with status 0. The one style warning concerns Mathlib's expected copyright header. I left the project without a new license declaration. I also checked the 20 local modules and the import root individually with a single Lean thread and `-DrelaxedAutoImplicit=false`. All returned success.

```text
⚠ [6737/6741] Replayed KaplanskyLean.Main
warning: KaplanskyLean/Main.lean:1:1: * `-/`:
Copyright too short!


Note: This linter can be disabled with `set_option linter.style.header false`
Build completed successfully (6741 jobs).
```

The following is the inferred type printed by `#check Kaplansky.theoremN`. The existential `d` in `cuts` has type `Cut M`.

```text
Kaplansky.theoremN {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A)
  (closed : IsClosed ↑B)
  (sep :
    ∀ ⦃f g : A → ℂ⦄,
      f ∈ Set.extremePoints ℝ (Kaplansky.complexStates A) ∨ f = 0 →
        g ∈ Set.extremePoints ℝ (Kaplansky.complexStates A) ∨ g = 0 → Set.EqOn f g ↑B → f = g)
  (H : Kaplansky.AnalysisData (Kaplansky.cstarOrder A) ↑(Kaplansky.saPart B))
  (M : Kaplansky.MatrixMaps (Kaplansky.cstarOrder A) ↑(Kaplansky.saPart B)) (cp : M.CPAP)
  (ext : 1 ∈ Kaplansky.saPart B → M.Arveson)
  (cuts : 1 ∈ Kaplansky.saPart B → ∀ (a : ↥(selfAdjoint A)), ∃ d, a ∈ Set.range d.incl) : B = ⊤
```

## Axiom audit

The audit imported the public root and ran `#print axioms` on all 91 public theorems and lemmas. Two runs agreed exactly. Only `propext`, `Classical.choice` and `Quot.sound` occur. No project source contains a proof placeholder or declares an axiom. Explicit arguments such as `cp` and `cuts` remain hypotheses even when the following output lists only standard axioms.

```text
'Kaplansky.OrderData.State.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.OrderData.State.pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.OrderData.convex_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.restriction_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.unique_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.OrderData.state_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.OrderData.closed_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.OrderData.compact_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.saPart_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.eq_top_of_saPart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.one_sub_pow_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.saPart_unit_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.cstar_unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.cstar_order_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.cstar_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.saPart_pos_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.restrictSA_extendSA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.extendSA_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.restrictSA_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.extendSA_restrictSA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.extendSA_pure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.extendSA_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.complex_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.annihilating_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.unit_of_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.target_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.cluster_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.ofr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.bicommutant_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.Rep.vector_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.common_net_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.localized_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CyclicData.quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CyclicData.vector_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CyclicData.toPENData' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.pen_localize' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.pen_ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.PENData.cyclic_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.PENData.localized_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.PENData.localized_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.pen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.pen_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.norming' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.recover_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.AnalysisData.separates_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.choquet_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.separable_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.finite_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.countable_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.support_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.bop_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.exists_radon_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.map_eq_of_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.product_measurable_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.exists_radon_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorSum.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorSum.integral_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.tensorTests_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.tensor_barycenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorEffects.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorEffects.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorEffects.word_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.TensorEffects.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.tensor_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.state_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.bop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CutDensity.distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CutDensity.dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.MatrixMaps.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.MatrixMaps.cpap_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.CutMaps.range_back' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.cut_cpap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.ftc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.ftc_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.NFA.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.NFA.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.BFL.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.BFL.finiteTests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.compactAgreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.bfl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.lift_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.fsr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.cut_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.unital' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.contains_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.selfadjoint_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kaplansky.theoremN' depends on axioms: [propext, Classical.choice, Quot.sound]
```
