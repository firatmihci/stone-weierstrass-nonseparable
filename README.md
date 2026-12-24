# Kaplansky's noncommutative Stone–Weierstrass problem for nonseparable C*-algebras

> **Update, 25 December 2026.** The general problem now has a claimed negative answer: M. Kennedy's preprint [hexagon:2612.06411](https://hexagonmath.org/abs/2612.06411) (23 December 2026, unrefereed) gives a counterexample of density continuum. Sentences below that call the general problem open were written before it. Newer results, with a Lean 4 proof of one theorem, are in [stone-weierstrass-density](https://github.com/firatmihci/stone-weierstrass-density). The special cases in this repository are not affected.

**New, 15 December 2026:** a proof that every nuclear C\*-subalgebra of the tensor product of ℵ1 copies of M2 that separates pure states and zero is the whole algebra. [Read the new paper (PDF)](nuclear/main.pdf) · [LaTeX](nuclear/main.tex). This is a special case, checked so far only by AI systems; the general problem remains open. Details in the next section.

Earlier in this repository: *Partial results on Kaplansky's noncommutative Stone–Weierstrass problem for nonseparable C\*-algebras* (13 December 2026).

**Fırat Mıhcı** · Mihci AI Studios LLC  
**AI contributors** · OpenAI ChatGPT, GPT-6.2 (proof of the nuclear case) · OpenAI Codex (first conditional criterion) · Anthropic Claude (audits, remaining arguments, source checks, manuscripts, audit of the Lean project) · OpenAI GPT-6.3 Astra (referee of the nuclear paper, Lean 4 formalization)

[Read the partial-results paper (PDF)](Mihci-Stone-Weierstrass-Nonseparable.pdf) · [LaTeX source](main.tex) · [Working notes](notes/)

Kaplansky asked in 1951 whether a C*-subalgebra B of a C*-algebra A that separates the pure states of A and zero must equal A. This is problem 463 of the [ProofAtlas list](https://www.proofatlas.ai/open-problems/) (5 December 2026 edition). T. Zhang's unrefereed preprint [hexagon:2611.01252v1](https://hexagonmath.org/2611.01252v1) answers it when B or the quotient A/B is separable. **The general problem remains open.** The new paper in [nuclear/](nuclear/) gives a proof of one special case, checked so far only by AI systems (see the next section); the rest of this repository contains partial results only. Most results are conditional on Zhang's separable theorem (his Proposition 4.2), and each is marked as such in the paper. This is a research preprint for review. Neither paper has been refereed, and no human expert has checked the proofs. No claim of priority or peer acceptance is made.

## New (15 December 2026): nuclear subalgebras of the tensor product of ℵ1 copies of the 2 × 2 matrices

[Read the paper (PDF)](nuclear/main.pdf) · [LaTeX source](nuclear/main.tex)

**Result.** Let A be the C\*-tensor product of ℵ1 copies of M2. If B ⊆ A is a nuclear C\*-subalgebra that separates the pure states of A and zero, then B = A. We give a proof, checked so far only by AI systems. It answers, for nuclear B only, the test case that the paper above left open (its Proposition 8.1 shows that the Lindelöf hypothesis of its Corollary 4.2 fails for this A).

**What it is not.** This is a special case. It says nothing about non-nuclear B, about tensor products of more than ℵ1 copies, or about other nonseparable algebras. **Problem 463 (Kaplansky's question, rank 463 in the 5 December 2026 edition of the ProofAtlas list) remains open.**

**How the proof goes.** (i) A net version of Bunce's argument: if a state is an integral of continuous states such that every compact set of positive measure contains a pure one, then one fixed completely positive approximation net of B converges ultraweakly to the identity in its GNS representation. Products of states over countable tensor blocks have this property, and for a separable algebra every state has it, which reproves the separable nuclear case. (ii) A reflection argument along a continuous chain of countable elementary submodels cuts out a separable head D of A. The part C of B inside D is separable and nuclear, so if C ≠ D the separable case gives two distinct pure states of D that agree on C. The reflection argument lifts them to two block-product states that agree on B, and (i) shows these are equal, a contradiction. Besides standard facts, the main proof uses only the theorems of Choi–Effros and Kirchberg, Arveson, and Bishop–de Leeuw (Choquet's theorem in the metrizable case). The separable theorem of Longo and Popa (1984) and Bunce's Corollary 4 (1980) give alternative endings and are not needed. Zhang's preprint is not used.

**Status.** OpenAI ChatGPT (GPT-6.2, thinking mode) developed the proof. Anthropic Claude audited each round and wrote the manuscript. Two independent AI referees, an Anthropic Claude referee agent and OpenAI GPT-6.3 Astra in Codex, then read the manuscript; neither found a fatal error or a serious gap, and their findings have been applied. **The full proof has been checked only by AI systems; Lean 4 checks a conditional version of it (next section). No human expert has checked it, and it has not been refereed by a human.** The most load-bearing new step is the norming lemma (PEN) together with Theorem OFR. Please report errors. No claim of priority is made.

## Lean verification (15 December 2026)

The [Lean 4 project](lean/README.md) verifies a **conditional** proof of B = A for the nuclear paper. Lean checks PEN, OFR, Proposition 5.4, the BOP measure argument, FTC, NFA, BFL, FSR and the final assembly. The proof assumes CPAP (Choi–Effros and Kirchberg), Arveson's extension theorem, metrizable Choquet representation (Bishop–de Leeuw) and standard structural facts. The concrete tensor product of ℵ1 copies of M2, its elementary cuts and its GNS data remain to be constructed in Lean. All 91 `#print axioms` checks report only `propext`, `Classical.choice` and `Quot.sound`, and the project contains no `sorry` or `axiom` declarations. This verification does not replace human refereeing.

## Main results in plain words

Write [Z] for "conditional on Zhang, Proposition 4.2" and [Z40] for "conditional on Zhang, (39) and (40)".

* **Theorem 3.1** [Z, Z40]. Zhang's argument produces a corner eA\*\* of the bidual where B and A could differ. If that corner is generated, as a von Neumann algebra, by a separable piece of A, then B = A.
* **Corollary 3.3 and Example 3.5** [Z, Z40]. An intrinsic class of algebras where every separating subalgebra is the whole algebra. It contains A0 + K(H) with A0 separable and not type I and H a nonseparable Hilbert space, where A, B and A/B may all be nonseparable.
* **Proposition 3.6** [Z]. The first criterion of the project, written by OpenAI Codex: separation through a family of separable subalgebras at which pure states extend to atomic states.
* **Theorem 4.1** [Z]. B = A exactly when, for each a and δ > 0, countably many elements of B separate every pair of pure states that differ by at least δ at a. This is a reformulation, not progress on the general case by itself.
* **Corollary 4.4** [Z]. If A is generated by a central subalgebra and a separable subalgebra, every separating subalgebra equals A. Example: C(X) ⊗ A0 for any compact Hausdorff space X, with nothing assumed about B.
* **Theorem 5.1** [Z]. An atomic bicommutant test for membership in a separable subalgebra. Consequence: the problem asks whether each element of A is reached by a countable part of B inside the atomic part of the bidual.
* **Proposition 6.1** (no conditional input). Every unital C*-algebra has a separating subalgebra of density at most the number of irreducible classes and the densities of their Hilbert spaces. So a positive answer forces a cardinal inequality, and an algebra violating it would be a counterexample. No such algebra is known.
* **Theorem 7.2 and Corollaries 7.3, 7.4** (no conditional input). Inside an algebra with a single irreducible representation, a counterexample is exactly a proper inclusion of two such algebras on the same Hilbert space. Such inclusions are rigid: no automorphism fixes the smaller algebra, every intermediate algebra has the same property, and compact perturbations generate all compact operators.
* **Theorem 7.7** [Z]. Tanaka-type algebras (base algebra plus shell and defect unitaries) have no extension of this kind by operators coupling only countably many blocks.
* **Lemma 7.9** (no conditional input). An obstruction for transfinite constructions that use conditional expectations.
* **Proposition 8.1** (no conditional input). For the uncountable tensor product of 2 × 2 matrix algebras, the Lindelöf route of Section 4 is not available.

Section 8 of the paper lists what a counterexample must satisfy and states the open questions, among them: does some algebra with a single irreducible representation contain a proper subalgebra of the same kind on the same Hilbert space?

## Dependencies

* T. Zhang, *On the Stone–Weierstrass problem*, hexagon:2611.01252v1, 28 November 2026, unrefereed. Proposition 4.2 (the separable case with a common unit) is the main input. If it failed, the results marked [Z] would lose their proofs.
* Zhang's identities (39) and (40) use no separability. The first is Bunce and Chu, *J. Operator Theory* 39 (1998), Remark 4.8(a), implication (iii) ⇒ (ii). We read that paper: separability is assumed only in its Section 3, not in Remark 4.8(a).
* Applying Theorem 7.7 to Tanaka's actual algebra also uses R. Tanaka, arXiv:2609.26930, Theorem 4.1.
* Standard facts from operator algebra and topology textbooks, cited in the paper.
* The paper uses only standard LaTeX packages (amsmath, amssymb, amsthm, geometry, microtype, hyperref). Build with `tectonic main.tex`. The compiled PDF is [Mihci-Stone-Weierstrass-Nonseparable.pdf](Mihci-Stone-Weierstrass-Nonseparable.pdf).

## Status and priority

As of 13 December 2026 nobody, as far as our searches found, claims a proof or a counterexample for the full problem. We searched the web, arXiv, the Hexagon record of Zhang's preprint, the contents of the OpenAI mathematics repository and W. Li's ProofAtlas notes. Zhang's separable result is the main input of this work. Two older claims were withdrawn by their authors: S. I. Ansari, arXiv:1212.6192 (withdrawn 23 August 2013), and S. Teleman, arXiv:1111.2980 (factorial version, withdrawn 21 March 2013). [W. Li's notes on problem 463](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/main/problems/463) give prime quotient reductions and the single representation test used in Section 7, and describe the question as open. Several of our statements are elementary consequences of Zhang's theorem or of standard facts and may be folklore. We did not find them stated in Zhang's preprint or in Li's notes.

## Map from the paper to the working notes

| Paper | Working note |
| --- | --- |
| Lemma 2.5, Lemma 2.6 | nonseparable.md, Theorem A, Steps 1 and 3(a) to 3(c) |
| Theorem 3.1, Corollary 3.3, Lemma 3.4, Example 3.5 | nonseparable.md, Theorem A, Corollary A1, Lemma A2, Example |
| Proposition 3.6 | reflection.md, Criterion |
| Theorem 4.1, Corollaries 4.2 and 4.4 | nonseparable2.md, Theorem L, Corollaries L1 and L3 |
| Theorem 5.1, Corollary 5.2 | nonseparable2.md, Theorem T, Corollary T1 |
| Proposition 6.1, Corollary 6.2 | nonseparable2.md, Proposition X, Corollary X1 |
| Theorem 7.2, Corollaries 7.3 and 7.4 | counterexample.md, Theorem N, Corollaries N1 and N2 |
| Lemmas 7.5 and 7.6, Theorem 7.7, Corollary 7.8 | counterexample.md, Lemmas 3.1 and 3.2, Theorem M, Corollary M1 |
| Lemma 7.9 | counterexample.md, Lemma E |
| Proposition 8.1 | nonseparable2.md, Section 6.1 |

The notes contain further material that is not in the paper: sketches, heuristics and some complete but secondary results (for example Theorem B, Proposition C, Proposition R, Lemma S, Theorem Q). The paper claims only what it proves.

## Contributions

Fırat Mıhcı selected the problem, set the direction of the work and its mathematical architecture, and directed the verification, which was carried out by AI audits and, for a conditional form of the nuclear theorem, by Lean 4. The author also requested the priority review. Nuclear paper: OpenAI ChatGPT (GPT-6.2) developed the proof; Anthropic Claude audited it and wrote the manuscript; an Anthropic Claude referee agent and OpenAI GPT-6.3 Astra read it as referees. Lean project: written by GPT-6.3 Astra and audited by Claude. Partial-results paper: OpenAI Codex wrote the first conditional criterion (notes/reflection.md). Anthropic Claude developed the remaining arguments, checked the cited sources (Zhang's preprint, Bunce and Chu, Tanaka's preprint) and drafted the paper. The AI credit here records the development process. The manuscript credits the tools in a disclosure and identifies the human author separately.

## Files

| File | Content |
| --- | --- |
| [main.tex](main.tex) | The paper |
| [nuclear/main.tex](nuclear/main.tex), [nuclear/main.pdf](nuclear/main.pdf) | New paper (15 December 2026): nuclear subalgebras of the tensor product of ℵ1 copies of M2 |
| [lean/](lean/) | Conditional Lean 4 verification of the nuclear case, assumptions, audit and reproduction instructions |
| [notes/reflection.md](notes/reflection.md) | First note (OpenAI Codex): the conditional reflection criterion |
| [notes/nonseparable.md](notes/nonseparable.md) | Round one: Theorem A, Corollary A1, Lemma A2, Lemma Q, Proposition C, Theorem B, check of Bunce and Chu |
| [notes/nonseparable2.md](notes/nonseparable2.md) | Round two: Theorem L, Corollaries L1 and L3, Theorem T, Proposition X, Propositions R and G, Lemma S |
| [notes/counterexample.md](notes/counterexample.md) | Round three: Theorem N, Corollary N2, Theorem M, Lemma E, Theorem Q, Lemma D |

The notes are unchanged working copies. Local file paths mentioned inside them (such as `sources/dl/zhang.txt`) refer to the original working folder and are not part of this repository.
