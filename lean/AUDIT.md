# Independent audit of the conditional Lean formalization (problem 463, Theorem N)

**Auditor:** Claude (independent of the author, GPT-6.3 Astra). **Date:** 2026-12-15.
**Scope:** every hypothesis that `Kaplansky.theoremN` (KaplanskyLean/Main.lean) consumes, followed into every structure it contains and every proof that uses it. All 20 source files were read in full, together with ../nuclear/main.tex, LEAN_REPORT.md, AXIOMS.md and MATHLIB_SURVEY.md. The project was not modified.

## 0. Mechanical checks (re-run by the auditor)

* Grep of all sources for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `opaque`, `extern`, `native_decide`, `set_option`, custom `macro`/`elab`: **no hits**. lakefile only sets `relaxedAutoImplicit = false` and style options.
* `lake env lean` on a scratch file importing `KaplanskyLean`: `#print axioms` for `theoremN`, `fsr`, `bop`, `pen`, `Rep.ofr`, `ftc`, `bfl`, `separable_case`, `NFA.backward` all give exactly `[propext, Classical.choice, Quot.sound]`.
* `#print Kaplansky.Cut / Profiles / Tests` agrees with the source text (no hidden fields).

## 1. Statement of `theoremN` against Theorem N

| Item | Lean | Paper | Verdict |
|---|---|---|---|
| Ambient algebra | any `CStarAlgebra A` with its star order | A = C*-tensor product of aleph_1 copies of M_2 | Abstract. The tensor structure enters only through `cuts`. Honest: the report says the instance is not built. |
| Subalgebra | `B : NonUnitalStarSubalgebra ℂ A`, `IsClosed B` | C*-subalgebra, unit not assumed | Faithful. |
| Separation | injectivity of restriction to B on `extremePoints ℝ (complexStates A) ∪ {0}`; `complexStates` = positive, unital, complex-linear | B separates P(A) ∪ {0} | Faithful (`complex_separation`, `extendSA_pure_iff` prove the real/complex transfer). |
| Nuclearity | `cp : M.CPAP` for abstract arrow predicates | nuclear, used only via Choi–Effros/Kirchberg | Faithful encoding of the forward direction (Input 2.1). |
| Conclusion | `B = ⊤` | B = A | Faithful. |
| Unit | `contains_unit` proves 1 ∈ B from separation from zero (quotient Hahn–Banach + compact face) | Corollary 10.4 (different proof) | Proved in Lean, no hypothesis. |

## 2. Hypothesis fields: verdicts

Legend: **C** = faithful classical published input; **S** = standard structural fact, true for the concrete objects; **N** = disguised new conclusion; **U** = unclear.

### 2.1 Ambient data

| Field | Verdict | Justification |
|---|---|---|
| `AnalysisData.order`, `qorder` | S | a ≤ ‖a‖·1 for selfadjoints, in A and in each bicommutant. |
| `AnalysisData.vectors` → `VectorFacts` (`V, eval, orth, plus, minus, cross, vector_pure, distinguish, mixed_orth, polarization, reducing, restricted_vector`) | S | Exactly the operator facts of Prop 3.1(1) before separation is applied: unit vectors of an irreducible GNS space, (η1 ± η2)/√2, polarization, a reducing projection gives cross terms zero on B, irreducible restriction gives a pure restriction. None uses separation; Lean uses `sep` to rule out reducibility and proves unique extension (`unique_extension`, Krein–Milman). Note: `irred : Prop` is a free field; an instance that set `irred := True` would turn `restricted_vector` into the conclusion of Prop 3.1(1). The intended witness (irred = irreducibility of π restricted to B) makes the field true without separation, and Prop 3.1 is classical anyway. Not N. |
| `AnalysisData.gns` → `Rep` (`Q, T, π, positive, unit, bound, J, test, separate, vector, compact, closed_pos`) | S | GNS representation on the selfadjoint bicommutant; J = all normal real functionals; Banach–Alaoglu for balls; positive cone ultraweakly closed; cyclic vector state is normal. No norming or recovery property is assumed (`norming` is a `def`, proved). |
| `AnalysisData.forms` → `CyclicData` (`compress, positive, vec, cyclic, quad, quad_unit, quad_positive, quad_continuous, rayleigh, dense, normal, compressed`) | S | c*ac, π(c)ξ dense, ⟨yη,η⟩ normal and positive, numerical radius equals norm for selfadjoint y, Kaplansky density of π(A)_sa in Q_sa. |
| `CyclicData.pure_vector` | S | Normalized σ(c*·c) for pure σ is a vector state of an irreducible representation, hence pure (paper PEN Step 6; it is about A, not about extensions to Q). |
| `CyclicData.dominated` | S | A positive summand u of a vector functional ω_η∘π is ω_ζ∘π with ζ = T^{1/2}η, T in π(A)' (Dixmier/Pedersen dominated-functional lemma; paper PEN Step 1). Independent of ensembles, purity, y and norms. Largest operator input; justified on paper only, as the report says. Not N. |
| `MatrixMaps` (`first, back, full, compose_pos, compose_bound, nonexpanding`) | S | Predicates intended as restrictions of CP contractions; the three laws follow from positivity, linearity and contractivity. Lean only needs level-1 positivity, so the interface is weaker than the paper, never stronger. |
| `cp : M.CPAP` | C | Choi–Effros 1978 / Kirchberg 1977, forward direction, finite tests, no separability. |
| `ext : M.Arveson` | C | Arveson 1969, Thm 1.2.3, for M_k targets and the operator system B with 1 ∈ B. |

### 2.2 `Cut` (one per element, after 1 ∈ B)

| Field | Verdict | Justification |
|---|---|---|
| `D, T, C, incl, carrier, unit, convex, closed` | S | Head D = A_δ0 (selfadjoint part), C = B ∩ D, unital isometric inclusion. True for any closed B. |
| `maps : MatrixMaps T C`, `extendsMaps` | S / C | Same predicates on the head; Arveson for C ⊆ D when 1 ∈ C. |
| `transfer : CutMaps` (`incl, iso, named, inModel, transfer, cutSpace, carrier, basis, basis_named, span, first_restrict, back_restrict`) | S | Tarski–Vaught for an existing CPAP witness with named parameters (paper Prop 10.2), matrix-unit Hermitian basis definable from k, images of named elements are in B ∩ M0 ⊆ C (Lemma 8.3(2)), real linearity, restriction of CPC maps. It is conditional ("an existing witness reflects"), so it does not assert CPAP of C; `cut_cpap` proves it. Interface caveat: `CutMaps.incl`, `named`, `inModel` and the inner `CutDensity.ambient/B/incl` are free and not tied to `Cut.incl` or the ambient B; an instance with named = C would make this field equivalent to "C has CPAP". The intended elementary-model instance is true, so this is an interpretation obligation, not smuggling. |
| `CutDensity.reflect`, `head_dense`, `iso`, `into` | S | Lemma 8.3(2),(3): named points dense in D; a rational-radius witness in B reflects into B ∩ M0. Lemma 8.3(4),(5) (`distance`, `dense`) are proved in Lean. |
| `analysis : AnalysisData T C` | S | As 2.1, for the separable head. |
| `choquet : Choquet T` | C | Bishop–de Leeuw 1959 Thm 4.2 / Choquet, metrizable case, for separable D; regularity automatic on a compact metric space. |
| `span : StateSpan T` | S | Jordan decomposition: continuous real functional on D_sa = finite real combination of states. |
| `fact`, `pure_factor` | S | fact = factorial; pure implies factorial. |
| `profiles` quantifier | S | Required for **every** pair of factorial head states, with no agreement hypothesis. Agreement on C enters only as the argument `h` of `lift_agreement` / `fsr`. Checked: no Profiles field is true only for agreeing pairs. Not smuggled. |

### 2.3 `Profiles` (for a fixed factorial pair φ, ψ)

| Field | Verdict | Justification |
|---|---|---|
| `ι, X, ρ, σ, left, right` | S | K = product over blocks of S(A_J) × S(A_J); ρ_k = φ ⊗ ⊗α, σ_k = ψ ⊗ ⊗β; restriction to the head is φ, ψ by the product formula. |
| `contL, contR` | S | Paper BOP Step 3 with the head fixed: uniform limits of continuous finite-coordinate functions. |
| `blocksL, blocksR` → `Blocks` (`effects, X, block, state, ρ, states, marginal, elementary, dense, formula`) | S | Product-state presentation of ρ_k over the blocks D, A_J: block state spaces are compact metrizable; marginal identity; real span of products of local effects dense in A_sa; on such elements ρ_x(a) is a TensorSum of coordinate evaluations and ω(a) is its mean for any one-block laws with the prescribed effect barycenters (true because the factors are affine evaluations). |
| `Blocks.choquet` | C | One Bishop–de Leeuw measure per separable block (including the head), a.e. extreme. **No joint measure, no outer-fullness, no product purity is assumed.** |
| `TensorEffects` (`E, loc, word, empty, unit_pos, effect, slices, dense, continuous`) | S | Local effects and products at distinct blocks; `slices` = a ↦ √w a √w and √(1-w) a √(1-w), which act by multiplication on an unused commuting block. States are norm continuous. No purity conclusion is supplied. |
| `O, head, Algebra, tail, θ` | S | Coordinates ω1, head δ0, complex head algebra, tail contractions in A_{δ0 \ F}, complexified head states. Note θ is tied to φ, ψ only on C (via `Tests.compat`); the intended θ is the full complexification. Harmless for soundness. |
| `factor` → `FactorData` (`W, ball, compact, π, contract, G, supp, inside, commute, closed, local_commute, scalar, factor, vec, mixed, normal, normal_left, vector, product, scalar_vec, scalar_mixed`) | S | GNS bicommutant with ultraweak topology, compact unit ball, centralizers of finitely supported generators closed, disjoint supports commute, an element commuting with all generators is central hence scalar (factoriality), normal vector and mixed evaluations. **No clustering bound is assumed**; FTC is derived. |
| `tests` → `Tests.chain` → `NFA.Chain` (`m, n, cut, k, earlier, outside, P, initial`) | S | Active blocks J_γ1 < ... < J_γm of the continuous elementary chain, original tuples in those blocks, cuts δ_γi, P = Disj ∧ (all dist(d_j[x], B) < η), true at the original tuples. |
| `Chain.reflectBlocker` | S | Tarski–Vaught in M_γi: an existing finite blocker for the nested formula (parameters: P's parameters in M0 and earlier tuples below δ_γi) has one inside δ_γi. Existential reflection only; it does not assert that a blocker or witness exists. Requires the true fact that P reads only the first m tuples. |
| `Chain.reflectTuple` | S | Tarski–Vaught in M0: an existing avoiding witness has one inside δ0. |
| `Tests.terms, coeff, a, u, inTail, blockNorm` | S | Rational approximants d_j, symmetrized and padded, grouped by block; moved monomials are norm-one and lie in the tail A_{ran x}. |
| `Tests.lin, contract, incl, compat` | S | States are linear, contractive, and θ restricts to φ, ψ on C. |
| `Tests.readFormula` | S | If P holds at moved tuples inside δ0, then d_j[t] is a rational expression with coordinates in δ0 (so in M0, Lemma 8.3(1)) and its distance to B is < η (by definition of P). Definitional. |
| `Tests.reflectNear` | S | Lemma 8.3(3): a named point within rational η of B is within η of C. Since `named`/`distB` are free, the composite of readFormula and reflectNear is "P t implies d_j[t] is η-close to C", which is exactly Lemma 8.3(3) applied to P. Not a BFL conclusion. |
| `Tests.actual, approx` | S | actual = evaluation of the approximant at ρ_k, σ_k; error < η for every k by contractivity. Compares each state with its own approximant only, never the two states. |
| `Tests.realize` | S | Paper Lemma 9.2 Step 6: for any admissible moved tuples, α = (φ∘ι)⊗τ, β = (ψ∘ι)⊗τ give exact product expansions. No statement about the difference of the two expansions, no uniform choice over batches. |

**Nothing in the table is a disguised new conclusion. No field is rated U.** The one structural observation is that many interface fields are free (predicates and sets such as `irred`, `inModel`, `named`, `distB`, `Chain.P`, `fact`, the arrow predicates, `CutDensity.ambient`) and are not forced by Lean to be the intended objects. This affects only how much of the application is checked, not soundness: the conclusion follows from any instance, and for the concrete objects the intended instance makes every field true without using PEN, OFR, BOP, FTC, NFA, BFL, Prop 5.4, FSR or Theorem N.

## 3. Which new steps are genuinely machine-checked

| Paper step | Lean | Status |
|---|---|---|
| PEN (Thm 4.2) | `pen_localize`, `pen_ratio_limit`, `localized_vectors`, `localized_add`, `pen`, `pen_norm`, `CyclicData.toPENData` | **Proved** from the operator interface. Uses a finite-cover localization instead of Radon–Nikodym, and extends finite additivity to Q by normality plus density; outer-fullness enters only through compact sets of positive measure; the cluster state is obtained by compactness of high-value states, never by passing a singular state through a limit. |
| OFR (Thm 5.2), Cor 5.3 | `Rep.cluster_map`, `Rep.rigid`, `Rep.ofr`, `common_net_separation`, `MatrixMaps.common` | **Proved**: Tychonoff, cluster map positive/unital/fixes B, rigidity from PEN + unique extension, unique cluster point gives convergence of the whole net, same net in both representations. |
| Prop 3.1 | `restriction_pure`, `unique_extension` | Proved from VectorFacts (classical). |
| Prop 5.4 | `choquet_outer`, `separable_case` | **Proved** from Choquet, StateSpan, PEN/OFR and Mathlib Hahn–Banach. |
| BOP measure core (Steps 2, 5–7) | `exists_radon_product`, `product_measurable_of_continuous`, `countable_saturation`, `support_lift`, `bop_measure` | **Proved**, on the full Borel σ-algebra of an arbitrary (uncountable) product, via Riesz–Markov–Kakutani; only countably many conull conditions are intersected. |
| BOP Steps 3, 4, 8 and Thm 6.1 | `tensor_barycenter`, `tensor_pure`, `bop` | **Proved** from per-block Choquet and the tensor interface (purity by complementary-effect slicing instead of finite irreducibility). |
| FTC (Lemma 7.1) | `ftc`, `ftc_scaled` | **Proved** from FactorData. |
| Lemma 8.3(4),(5) | `CutDensity.distance`, `CutDensity.dense` | Proved from reflection. |
| NFA (Thm 8.5) | `NFA.backward`, `NFA.select` | **Proved** (backward induction and forward selection with adaptive obstacles) from the two Tarski–Vaught instances. The elementary chain, its existence and absoluteness are not formalized. |
| BFL (Lemma 9.2, Thm 9.1) | `BFL.move`, `BFL.finiteTests`, `compactAgreement`, `bfl`, `lift_agreement` | **Proved**: simultaneous FTC selection, telescoping, weighted error budget (total < 6η, includes m = 0), finite intersection property in the fixed compact product. |
| Prop 10.2 (CPAP part) | `CutMaps.range_back`, `MatrixMaps.cpap_of_dense`, `cut_cpap` | Proved from the transfer interface. |
| FSR (Thm 10.1) | `fsr` | **Proved**. |
| Theorem N assembly, unit removal | `cut_full`, `unital`, `contains_unit`, `selfadjoint_main`, `theoremN` | **Proved**. |

Not machine-checked (and correctly listed as obligations in LEAN_REPORT.md "Remaining assumptions and risk"): the construction of all records for A = ⊗_{ω1} M_2 (GNS and normal-coordinate interfaces, CyclicData.dominated, the infinite tensor product and its regrouping, product states and their formulas, Bishop–de Leeuw measures, the elementary models of H(Θ), the continuous ω1-chain, absoluteness of the reflected formulas, coding of rational expressions). The report's obligation list matches what is unformalized. Its one-line summary ("Lean checks PEN, OFR, BOP, FTC, NFA/BFL ...") should always be read as "relative to these interface records".

## 4. Overall verdict

**HONEST.** The formalization is a faithful conditional proof. Every hypothesis is either a published classical theorem (Choi–Effros/Kirchberg, Arveson, Bishop–de Leeuw) or a standard operator-algebraic, tensor-product or elementary-submodel fact that is true for the paper's concrete objects. None encodes PEN, OFR, the BOP measure step, FTC, NFA, BFL's approximation or compactness, Prop 5.4, FSR or Theorem N. Each of these is derived in Lean from strictly weaker data, with only the three standard axioms.

Residual risks (not dishonesty):
1. The whole application to ⊗_{ω1} M_2 rests on exhibiting `Cut` around each element and the ambient `AnalysisData`; that instance is unformalized and is the largest unchecked part.
2. Interface fields are untethered (free predicates and sets), so Lean does not force the intended interpretation. A reviewer should confirm the intended instance for `CutMaps`/`CutDensity` (elementarity), `Tests` (Lemma 9.2 data) and `VectorFacts.irred`.
3. The most substantive analytic input is `CyclicData.dominated`, checked on paper only.
4. PEN and BOP purity are proved by arguments that differ from the manuscript (finite cover instead of Radon–Nikodym; effect slicing instead of tensor irreducibility). These alternatives are machine-checked, so they strengthen rather than weaken confidence, but the manuscript's own versions of those steps are not what Lean verified.
