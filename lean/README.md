# Conditional Lean verification of the nuclear case

[`Kaplansky.theoremN`](KaplanskyLean/Main.lean) proves that a closed complex star subalgebra $B$ of a unital C\*-algebra $A$ equals $A$ if it separates pure states and zero **and** the analytic, approximation and cut hypotheses below hold. The subalgebra need not contain the unit at the outset.

The [nuclear paper](../nuclear/main.pdf) applies this argument to the tensor product of $\aleph_1$ copies of $M_2$. **Lean does not construct that tensor product, its elementary cuts or its GNS data.** Checking that the concrete objects satisfy all the hypotheses remains a mathematical obligation. This conditional verification does not replace a human referee or settle the general Stone–Weierstrass problem.

## What Lean checks

| Paper step | What follows from the stated hypotheses |
| --- | --- |
| [PEN](KaplanskyLean/Norming.lean) | States restricting to pure states norm the selfadjoint part of the GNS bicommutant for an outer-full ensemble. |
| [OFR](KaplanskyLean/Recovery.lean) | Rigidity of cluster maps gives convergence of the whole approximation net. Using the same net in two representations separates outer-full states. |
| [Proposition 5.4](KaplanskyLean/Ensembles.lean) | Choquet representation and Hahn–Banach give equality in the separable nuclear case. |
| BOP measure core | Lean [constructs a Radon product](KaplanskyLean/ProductExistence.lean) on the full Borel space and [proves that every positive-measure compact set meets the product of coordinate-conull sets](KaplanskyLean/Product.lean), even for uncountably many factors. The [block argument](KaplanskyLean/Blocks.lean) gives outer-fullness from the tensor and one-block data. |
| [FTC](KaplanskyLean/Clustering.lean) | Factoriality and compactness give uniform tail clustering. |
| [NFA](KaplanskyLean/Lifting.lean) | Two reflection rules give nested finite avoidance and successive choices that avoid adaptive finite obstacles. |
| [BFL](KaplanskyLean/Lifting.lean) | Finite error estimates and compactness lift agreement of factorial head states to agreement of block-product states on $B$. |
| [FSR](KaplanskyLean/Assembly.lean) | Common-net separation identifies the lifted states, hence their restrictions to the separable head. |
| [Assembly](KaplanskyLean/Main.lean) | Lean [transfers CPAP to the head](KaplanskyLean/Approximation.lean), applies Proposition 5.4 on each cut, derives unit membership and passes from selfadjoints to the complex algebra to prove `B = ⊤`. |

## What the proof assumes

* **Classical inputs.** Nuclearity supplies the completely positive approximation property (CPAP) by Choi–Effros and Kirchberg. Arveson's theorem supplies matrix-valued extensions. Bishop–de Leeuw supplies Choquet representation on the compact metrizable state spaces of the head and individual blocks.
* **Structural facts.** The proof takes representation and operator data, including normal coordinates, compactness of bounded balls, density and the dominated vector functional lemma. It also uses state span, tensor-product evaluation formulas and coordinate transport.
* **Cuts.** For each selfadjoint element, the proof requires a `Cut` whose head contains it. This includes reflection witnesses and block data for every pair of factorial head states. Constructing the elementary chain and justifying these witnesses for the paper's algebra remain outside Lean.

[AXIOMS.md](AXIOMS.md) explains the hypotheses. The [verification report](LEAN_REPORT.md) records the theorem type, proof choices and full output. The [independent Claude audit](AUDIT.md) judged the conditional proof honest and identified the concrete instance as the largest unchecked step. Lean uses different arguments from the paper for PEN localization and BOP purity. The [Mathlib survey](MATHLIB_SURVEY.md) describes the library support at the pinned revision.

## Build and reproduce the axiom checks

Install [elan](https://github.com/leanprover/elan) and put its Lean and Lake commands on your PATH. Run the following from the repository root. [lean-toolchain](lean-toolchain) selects Lean v4.37.0. [lake-manifest.json](lake-manifest.json) pins Mathlib `master` to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

```sh
cd lean
lake exe cache get
lake build
sh print_axioms.sh
```

[print_axioms.sh](print_axioms.sh) imports [KaplanskyLean](KaplanskyLean.lean) and runs `#print axioms` on 91 public theorems and lemmas. All 91 report only `propext`, `Classical.choice` and `Quot.sound`. The project sources contain no `sorry` placeholders or `axiom` declarations. These checks report dependencies on axioms. Explicit hypotheses such as `cp`, `ext` and `cuts` remain arguments of the theorem.
