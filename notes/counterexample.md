# 463. Round three: the counterexample route through Naimark-type algebras

Date: 2026-12-13. Status: **partial result. No counterexample (neither in ZFC nor under extra axioms) and no proof. This note does not resolve problem 463.**

Earlier rounds: `463/nonseparable.md` (round one), `463/nonseparable2.md` (round two), `463/reflection.md`. None of them is modified. Notation as there: $P(A)$ pure states; "B separates" means $B$ separates $P(A)\cup\{0\}$; by the unitization paragraph of [Z, proof of Thm 1.2] we work with unital $A$ and $1\in B$. $[Z]$ is T. Zhang, hexagon:2611.01252v1. $[T]$ is R. Tanaka, arXiv:2609.26930v1 (local `sources/tan.txt`). $[OA]$ is OpenAI, "A counterexample to Naimark's problem in ZFC", 24 Sep 2026 (local `sources/na.txt`).

A unital C\*-algebra $A\subseteq B(H)$ is called **Naimark-type on $H$** if it acts irreducibly on $H$ and every irreducible representation of $A$ is unitarily equivalent to the inclusion. We always assume $\dim H=\infty$ (otherwise $A=B(H)$).

---

## 0. Priority search (repeated 2026-12-13, before any claim)

Searched: general web (two engines' worth of queries on "noncommutative Stone-Weierstrass", "Kaplansky", "separating pure states", "Naimark", 2026), the hexagonmath.org record of [Z], the full text of `github.com/openai/math/CONTENTS.md` (downloaded and searched for stone, weierstrass, kaplansky, pure state, separating, naimark, glimm), W. Li's notes `proofatlas-research-notes/problems/463`.

* hexagon:2611.01252 still has only v1 (2026-11-28), no comments, no citing work; it claims only the case "B or A/B separable".
* `openai/math` CONTENTS: entries 196, 197, 207, 285, 294 concern other Kaplansky conjectures (zero divisors, direct finiteness, idempotents, Kadison–Kaplansky projections, quasitraces); entry 297 is the Naimark counterexample [OA]. **No entry on the Stone–Weierstrass problem.**
* W. Li's notes: status "Partial progress", "The pure-state separation question remains open here."
* No arXiv, Zenodo or GitHub item found claiming a proof or a counterexample for the full problem. Ansari (arXiv:1212.6192) and Teleman (arXiv:1111.2980) remain withdrawn.

Conclusion: nobody claims the full target. Work may proceed.

---

## 1. Summary

The route of round two, 4.2: a counterexample is the same thing as a proper inclusion $B\subsetneq A$ of Naimark-type algebras on one Hilbert space. This round proves:

1. **Theorem N (exact form of the route; unconditional).** For $B$ Naimark-type on $H$ and $B\subseteq A\subseteq B(H)$: $A$ is Naimark-type iff $B$ separates $P(A)$ iff (RP) every irreducible representation of $A$ is irreducible on $B$ and (ER) the only representation $\rho:A\to B(H)$ with $\rho|_B=\mathrm{id}$ is the identity. Consequences (**rigidity**, Corollary N2): no nontrivial automorphism of $A$ fixes $B$; every intermediate algebra is Naimark-type; and for every $X\in A$ and every compact $K\neq0$ the algebra $C^*(B,X+K)$ contains all compact operators.
2. **Theorem M (Tanaka-type algebras are maximal among block-countable extensions; conditional on [Z, Prop. 4.2]).** Let $A_T=C^*(\Pi(C),\{L_i\})$ be Tanaka's algebra on $H=\bigoplus_iH_i$ (or any algebra of the same shape over a separable base). If $A_T\subseteq A_1\subseteq B(H)$ and $A_1$ is Naimark-type (equivalently $A_T$ separates $P(A_1)$), and every element of $A_1$ has only countably many nonzero off-diagonal blocks, then $A_1=A_T$. So idea 2 of the brief ("adjoin $x\in B(H)\setminus A$") fails for every $x$ with countable block support: enlarged base algebras, further shell and defect unitaries, finite-rank perturbations, and every element built from the flag data. A Naimark-type proper extension of $A_T$ must contain an operator coupling uncountably many blocks.
3. **Lemma E and Theorem Q (expectation obstructions).** Lemma E (unconditional): if a step $(A,B)\subseteq(A',B')$ admits a unital completely positive idempotent $E:A'\to A$ with $E(B')\subseteq B$, then a uniquely extending pure state whose extension is $B'$-irreducible was already $B$-irreducible. Hence round two's successor statement N, which is required for all pure $\psi$, cannot be realized for $B$-reducible $\psi$ by crossed products, reduced HNN extensions with amalgam data in $B$, or any expectation-compatible step (Corollary E1); and acting only on $B$-irreducible guesses leaves a bookkeeping gap (4.1). Theorem Q (conditional on [Z, (40)], which rests on [BC98]): if $B$ separates and $E:A\to C$ is a unital positive idempotent onto a subalgebra with $E(B)\subseteq B$, then for every pair of distinct pure states of $C$ agreeing on $C\cap B$ the induced states $\varphi^\pm\circ E$ are **purely non-atomic**.
4. **Lemma D (density).** A Naimark-type algebra with a faithful representation on a separable Hilbert space satisfies $\operatorname{dens}A\le\mathfrak c\le\operatorname{dens}H$. So Proposition X can never be applied to Tanaka's algebra or to any separably representable Naimark-type algebra.

What is **not** achieved: a counterexample in ZFC, a consistent counterexample, a proof. Section 7 states the remaining gap.

---

## 2. The Naimark-type setting: exact form and rigidity

Standard facts used (all elementary):

* (F1) If $B\subseteq B(H)$ acts irreducibly and $\xi,\eta$ are unit vectors with $\omega_\xi|_B=\omega_\eta|_B$, then $\eta\in\mathbb T\xi$. (Vector states are weak\*-continuous, $B''=B(H)$, so $\omega_\xi=\omega_\eta$ on $B(H)$; test on $\theta_{\xi,\xi}$.)
* (F2) If $1\in B\subseteq A$ and $\chi\in P(B)$, the set of state extensions of $\chi$ to $A$ is a nonempty weak\*-compact face of $S(A)$; its extreme points are pure states of $A$. Hence a pure state with exactly one pure extension has exactly one state extension (Krein–Milman).
* (F3) If $B$ separates $P(A)$, every irreducible representation of $A$ is irreducible on $B$, and inequivalent ones stay inequivalent ([Z, (2)]; proof in `reflection.md`, "Proof", first paragraph).
* (F4) If $B$ is Naimark-type on $H$ (inclusion $\iota$), every pure state of $B$ is a vector state $\omega_\xi|_B$, $\xi\in H$ (its GNS representation is equivalent to $\iota$, and the cyclic vector is carried to some $\xi$).

**Theorem N.** Let $B\subseteq B(H)$ be Naimark-type on $H$ and let $A$ be a C\*-algebra with $B\subseteq A\subseteq B(H)$. The following are equivalent.

1. $A$ is Naimark-type on $H$.
2. $B$ separates $P(A)$.
3. (RP) every irreducible representation of $A$ is irreducible on $B$, and (ER) if $\rho:A\to B(H)$ is a \*-representation with $\rho(b)=b$ for $b\in B$, then $\rho(a)=a$ for all $a\in A$.
4. (UE) every pure state of $B$ has a unique state extension to $A$, and (PR) every pure state of $A$ restricts to a pure state of $B$.

*Proof.* $A$ acts irreducibly on $H$ because $A\supseteq B$. So vector states $\omega_\xi|_A$ are pure states of $A$ and the inclusion of $A$ is irreducible.

(1)$\Rightarrow$(2). Pure states of $A$ are vector states. Two vector states agreeing on $B$ are equal by (F1). A pure state of $A$ cannot vanish on $B\ni1$.

(2)$\Rightarrow$(1). Let $\psi\in P(A)$. By (F3) $\psi|_B$ is pure, so by (F4) $\psi|_B=\omega_\xi|_B$ for a unit vector $\xi$. Both $\psi$ and $\omega_\xi|_A$ are pure states of $A$ agreeing on $B$, so $\psi=\omega_\xi|_A$, whose GNS representation is the inclusion (cyclic subspace $\overline{A\xi}=H$). Every irreducible representation is the GNS representation of one of its vector states, so it is equivalent to the inclusion.

(1)$\Rightarrow$(3). (RP): every irreducible representation of $A$ is equivalent to the inclusion, which is irreducible on $B$. (ER): $\rho$ is unital ($\rho(1)=1$) and $\rho(A)\supseteq B$ acts irreducibly, so $\rho$ is irreducible, hence $\rho=\operatorname{Ad}U$ for a unitary $U$ on $H$. Then $UbU^*=b$ for $b\in B$, so $U\in B'=\mathbb C1$ and $\rho=\mathrm{id}$.

(3)$\Rightarrow$(1). Let $\rho:A\to B(K)$ be irreducible. By (RP) $\rho|_B$ is irreducible, hence equivalent to the inclusion of $B$: there is a unitary $V:H\to K$ with $\rho(b)=VbV^*$. Then $\rho'=V^*\rho(\cdot)V$ is a representation of $A$ on $H$ fixing $B$, so $\rho'=\mathrm{id}$ by (ER), i.e. $\rho\simeq\mathrm{id}$.

(1)$\Rightarrow$(4). (PR): pure states of $A$ are vector states, and a vector state of the irreducible algebra $B$ is pure. (UE): let $\chi\in P(B)$, $\chi=\omega_\xi|_B$ by (F4). Any pure extension of $\chi$ is a pure state of $A$, hence a vector state $\omega_\eta|_A$, and $\omega_\eta|_B=\omega_\xi|_B$ forces $\eta\in\mathbb T\xi$ (F1). So $\chi$ has one pure extension, hence one extension (F2).

(4)$\Rightarrow$(1). Let $\psi\in P(A)$. By (PR) and (F4), $\psi|_B=\omega_\xi|_B$. Both $\psi$ and $\omega_\xi|_A$ extend this pure state, so by (UE) $\psi=\omega_\xi|_A$, and as above $\pi_\psi\simeq\mathrm{id}$. $\square$

**Corollary N1 (the route, exactly).** Problem 463 has a negative answer as soon as there are $B\subsetneq A\subseteq B(H)$ with $B$ Naimark-type on $H$ and (RP), (ER) (equivalently (UE), (PR)) for the inclusion $B\subseteq A$. Conversely every counterexample inside a Naimark-type algebra is of this form (round two, 4.2). In such a counterexample, $\operatorname{id}_B$ has exactly one unital completely positive extension to $A$ (namely the inclusion): any u.c.p. extension $\Phi:A\to B(H)$ composed with a vector state $\omega_\xi$ extends $\omega_\xi|_B$, so equals $\omega_\xi|_A$ by (UE), for all $\xi$; polarization gives $\Phi(a)=a$.

**Corollary N2 (rigidity).** Let $B\subseteq A\subseteq B(H)$ with both Naimark-type on $H$.

1. Every C\*-algebra $D$ with $B\subseteq D\subseteq A$ is Naimark-type on $H$.
2. The only automorphism of $A$ fixing $B$ pointwise is the identity. More generally the only \*-homomorphism $A\to B(H)$ that is the identity on $B$ is the inclusion.
3. For every $X\in A$ and every compact $K\ne0$, $C^*(B,X+K)\supseteq K(H)$.

*Proof.* (1) $B$ separates $P(A)$ by Theorem N. A pure state of $D$ extends to a pure state of $A$ (F2); two pure states of $D$ agreeing on $B$ have pure extensions agreeing on $B$, hence equal; so $B$ separates $P(D)$, and Theorem N gives (1).

(2) is (ER) (an automorphism of $A$ composed with the inclusion is a representation on $H$).

(3) Put $D=C^*(B,X)$ and $D'=C^*(B,X+K)$. $D$ is Naimark-type by (1). Suppose $D'\cap K(H)=0$. Also $D\cap K(H)=0$: otherwise the irreducible algebra $D$ would contain $K(H)$ as a proper ideal ($D$ unital, $\dim H=\infty$), and an irreducible representation of $D/K(H)\ne0$ composed with the quotient map would be an irreducible representation of $D$ vanishing on $K(H)$, not equivalent to the inclusion. Let $q:B(H)\to B(H)/K(H)$. Then $q|_D$ and $q|_{D'}$ are injective \*-homomorphisms, hence isometric, with the same image $C^*(q(B),q(X))$. So $\rho=(q|_{D'})^{-1}\circ q|_D:D\to D'\subseteq B(H)$ is a \*-isomorphism with $\rho|_B=\mathrm{id}$ and $\rho(X)=X+K$. By (2) for the pair $B\subseteq D$, $\rho=\mathrm{id}$, so $K=0$, a contradiction. Hence $D'\cap K(H)\ne0$, and since $D'\supseteq B$ is irreducible, $D'\supseteq K(H)$. $\square$

**Remarks.**

* N2(2) contains the round-two constraint "B is not a fixed-point algebra of a group of automorphisms". N2(3) says that elements of $A\setminus B$ cannot be "perturbed by compacts" without producing compacts. In shell and defect constructions (Tanaka) the defect of an added unitary is rank one, and the phase of the defect is a free parameter unless something in $B$ pins it. In $A_T$ itself the phases are absorbed by the commutant $\Pi(C)'$ (block scalars); for an extension of an *irreducible* $B$ there is no commutant to absorb them, and N2(3) is the resulting constraint.
* None of this uses [Z]. The equivalence (1)$\Leftrightarrow$(2) is W. Li's single-representation test; (3) and (4) and Corollary N2 are, as far as I found, not written down elsewhere, but they are elementary and may be folklore.

---

## 3. Idea 2 (non-maximality) for Tanaka-type algebras: maximality in the block-countable class

### 3.1 Setting

Let $C$ be a **separable** unital C\*-algebra, $(\pi_i,H_i,\xi_i)_{i\in I}$ pairwise inequivalent irreducible representations of $C$ with unit vectors $\xi_i$, $r\in I$, $H=\bigoplus_iH_i$, $\Pi=\bigoplus_i\pi_i$, $\iota_i:H_i\to H$ the inclusions, $\zeta_i=\iota_i\xi_i$. For each $i\in I$ let $L_i\in U(H)$ be of the form
$$L_i=S_i+\theta_{\zeta_r,\zeta_i},\qquad S_i\in\overline{\Pi(C)}^{\,\mathrm{strong}},\qquad L_r=1,$$
and put $A_T=C^*(\Pi(C)\cup\{L_i:i\in I\})$. Call $A_T$ a **Tanaka-type algebra** if it is Naimark-type on $H$.

Tanaka's algebra is of this form: $C$ is the CAR algebra, $I$ indexes all irreducible classes, $S_i=\operatorname{s-lim}_N\Pi(s_{i,N})$ and $R_i^{\rm def}=\theta_{\zeta_r,\zeta_i}$ by [T, (3.7), (3.9)], and $A_T$ is Naimark-type on $H$ by [T, Prop. 3.2 and Thm 4.1]. (I re-read [T, Sections 2 to 4] in full for this round; the proof of Thm 4.1 nowhere uses separability of $C$ except through the existence of the flags and links in Section 2.)

Every $S\in\overline{\Pi(C)}^{\,\mathrm{strong}}$ is block diagonal: $\iota_l^*S\iota_k=0$ for $k\ne l$.

**Definition.** $\mathcal D\subseteq B(H)$ is the set of operators $X$ whose **off-diagonal block support** $\operatorname{supp}(X)=\{(k,l)\in I^2:k\ne l,\ \iota_l^*X\iota_k\ne0\}$ is countable.

**Lemma 3.1.** $\mathcal D$ is a C\*-subalgebra of $B(H)$ containing $A_T$.

*Proof.* $\operatorname{supp}(X^*)$ is the transpose of $\operatorname{supp}(X)$; $\operatorname{supp}(X+Y)\subseteq\operatorname{supp}X\cup\operatorname{supp}Y$. For $k\ne l$, $\iota_l^*XY\iota_k=\sum_m(\iota_l^*X\iota_m)(\iota_m^*Y\iota_k)$ (strongly convergent), and a nonzero term needs $m=k$ and $(k,l)\in\operatorname{supp}X$, or $m=l$ and $(k,l)\in\operatorname{supp}Y$, or $(m,l)\in\operatorname{supp}X$ and $(k,m)\in\operatorname{supp}Y$; the last case gives countably many pairs $(k,l)$. If $X_n\to X$ in norm, $\iota_l^*X\iota_k\ne0$ forces $\iota_l^*X_n\iota_k\ne0$ for some $n$, so $\operatorname{supp}X\subseteq\bigcup_n\operatorname{supp}X_n$. Finally $\Pi(C)$ is block diagonal and $\operatorname{supp}(L_i)\subseteq\{(i,r)\}$. $\square$

**Lemma 3.2 (block structure of $C_J$).** For $J\subseteq I$ with $r\in J$ let $C_J=C^*(\Pi(C)\cup\{L_i:i\in J\})$ and $K_J=\bigoplus_{i\in J}H_i$. Then
$$C_J'=\Big\{\lambda1_{K_J}+\sum_{k\notin J}\lambda_k1_{H_k}:\ \lambda,\lambda_k\in\mathbb C,\ \sup_k|\lambda_k|<\infty\Big\}.$$
Hence $K_J$ and the $H_k$ ($k\notin J$) are irreducible, pairwise inequivalent $C_J$-subspaces, and $C_J''$ is the algebra of operators that are block diagonal for the decomposition $H=K_J\oplus\bigoplus_{k\notin J}H_k$.

*Proof.* If $T\in\Pi(C)'$ then $\iota_l^*T\iota_k$ intertwines $\pi_k$ and $\pi_l$, so it is $0$ for $k\ne l$ and scalar for $k=l$ (Schur); thus $T=\sum\lambda_k1_{H_k}$ ([T, proof of Prop. 3.2]). Such $T$ commutes with $S_i\in\Pi(C)''$, and $T\theta_{\zeta_r,\zeta_i}=\lambda_r\theta_{\zeta_r,\zeta_i}$, $\theta_{\zeta_r,\zeta_i}T=\lambda_i\theta_{\zeta_r,\zeta_i}$. So $T$ commutes with $L_i$ iff $\lambda_i=\lambda_r$. This gives $C_J'$. It is abelian and generated by the pairwise orthogonal projections $1_{K_J},1_{H_k}$, which are minimal in $C_J'$; so each block is irreducible, two blocks are inequivalent (an intertwiner, extended by $0$, would be a nonzero element of $C_J'$ mapping one block into another), and $C_J''=(C_J')'$ is the block diagonal algebra. $\square$

### 3.2 The maximality theorem

**Theorem M.** Let $A_T$ be a Tanaka-type algebra on $H$ (3.1) and let $A_1$ be a C\*-algebra with $A_T\subseteq A_1\subseteq\mathcal D$. If $A_T$ separates $P(A_1)$ (equivalently, by Theorem N, $A_1$ is Naimark-type on $H$), then $A_1=A_T$.

This is conditional on [Z, Proposition 4.2] (separable case with a common unit).

*Proof.* Let $\theta$ be large and $M\prec H(\theta)$ countable with $H$, $C$, $\Pi$, $(\iota_i)_{i\in I}$, $(L_i)_{i\in I}$, $A_T$, $A_1\in M$. Put $J=I\cap M$ (countable, $r\in J$), $D=\overline{A_1\cap M}$, a separable C\*-subalgebra of $A_1$.

*Step 1: $C_J\subseteq D$.* $C$ is separable and $C\in M$, so a countable dense subset $Q\in M$ of $C$ exists, and $Q\subseteq M$; thus $\Pi(Q)\subseteq A_1\cap M$. For $i\in J$, $L_i\in M$. Hence the generators of $C_J$ lie in $D$.

*Step 2: $D\subseteq C_J''$.* Let $d\in A_1\cap M$. Then $\operatorname{supp}(d)$ is countable (as $A_1\subseteq\mathcal D$) and definable from $d$ and $(\iota_i)$, so $\operatorname{supp}(d)\in M$, and a countable set in $M$ is a subset of $M$. So $\operatorname{supp}(d)\subseteq J\times J$: every nonzero off-diagonal block of $d$ lies inside $K_J$. Hence $d$ is block diagonal for $H=K_J\oplus\bigoplus_{k\notin J}H_k$, i.e. $d\in C_J''$ by Lemma 3.2. Norm limits stay in $C_J''$.

*Step 3: $C_J$ separates $P(D)$.* $A_1$ is Naimark-type (Theorem N, (2)$\Rightarrow$(1)). Let $\mu\in P(D)$. By (F2) $\mu$ has a pure extension to $A_1$, which is a vector state $\omega_\zeta$, $\zeta\in H$. Write $\zeta=\sum_\beta\zeta_\beta$ along the blocks $\beta\in\{K_J\}\cup\{H_k:k\notin J\}$. By Step 2, $D$ is block diagonal, so $\mu=\sum_\beta\omega_{\zeta_\beta}|_D$. By Steps 1 and 2 and Lemma 3.2, $D$ acts irreducibly on each block and the block representations of $D$ are pairwise inequivalent (their restrictions to $C_J$ are). If two blocks carried nonzero components, $\mu=t\mu_1+(1-t)\mu_2$ with $0<t<1$, $\mu_1$ a vector state of one block and $\mu_2$ a vector state of the (disjoint) sum of the others, so $\mu_1\ne\mu_2$ and $\mu$ is not pure. Hence $\zeta$ lies in a single block $\beta$, and $\mu|_{C_J}=\omega_\zeta|_{C_J}$ is pure because $C_J$ is irreducible on $\beta$. If $\mu,\nu\in P(D)$ agree on $C_J$, represent them by single-block vectors $\zeta,\eta$; agreement on $C_J$ forces the same block (disjointness) and then $\eta\in\mathbb T\zeta$ by (F1) applied to the irreducible action of $C_J$ on that block; so $\mu=\nu$. A pure state of $D$ does not vanish on $C_J\ni1$.

*Step 4.* $D$ is separable and $1\in C_J\subseteq D$. By [Z, Proposition 4.2], $D=C_J\subseteq A_T$. So $A_1\cap M\subseteq A_T$. The statement "$A_1\subseteq A_T$" has parameters in $M$; if it failed, a witness $x\in A_1\setminus A_T$ would exist in $M$. Hence $A_1=A_T$. $\square$

**Corollary M1 (idea 2 fails for every block-countable adjunction).** Let $A_T$ be Tanaka-type and $F\subseteq\mathcal D$ any set of operators. If $C^*(A_T\cup F)$ is Naimark-type on $H$, then $F\subseteq A_T$. In particular each of the following cannot be adjoined to Tanaka's algebra without destroying the single irreducible class (unless it already lies in $A_T$):

* block diagonal operators, e.g. any element of $\Pi(C)''=\prod_kB(H_k)$, strong limits of $\Pi(C)$, or $\Pi_1(c)$ for a larger base algebra $C_1\supseteq C$ whose action extends block diagonally;
* finite-rank or compact perturbations, and more generally $S+F_0$ with $S$ block diagonal and $F_0$ with countably many nonzero off-diagonal blocks;
* every unitary of shell and defect form between flags of $A_T$, $V=\operatorname{s-lim}\Pi(t_N)+c\,\theta_{\zeta_b,\zeta_a}$ (for instance $V_u=\operatorname{s-lim}\sum_{n<N}\Pi(u_n)+\theta_{\zeta_r,\zeta_r}$ with unitaries $u_n$ in the corners $f_nCf_n$, which I first tried as the natural new element);
* any countable set of such operators.

*Proof.* $C^*(A_T\cup F)\subseteq\mathcal D$ by Lemma 3.1; apply Theorem M. $\square$

**Corollary M2 (idea 1 inside Tanaka's framework).** Let $A$ be Naimark-type on $H$ and suppose $A$ contains a Tanaka-type algebra $A_T$ on the same $H$ with $A\subseteq\mathcal D$ (block support taken for the decomposition of $A_T$). Then $A=A_T$, and $A$ has no proper separating C\*-subalgebra containing $A_T$. *Proof.* Theorem N(1)$\Leftrightarrow$(2) for $A_T\subseteq A$ and Theorem M. $\square$

So, inside the framework "base algebra plus shell and defect unitaries", the transitivity mechanism cannot be placed in a proper subalgebra $B$ while $A$ gets extra elements, unless the extra elements couple uncountably many blocks. Combined with `reflection.md` (no proper separating subalgebra of $A_T$ at all), both directions of the Tanaka framework are closed except for the block-uncountable direction.

**What the block-uncountable direction would need.** By Theorem M applied to a single model $M$: if $A_1\supsetneq A_T$ is Naimark-type, then for **every** countable $M$ as above some $d\in A_1\cap M$ is not block diagonal for $K_J\oplus\bigoplus_{k\notin J}H_k$; that is, it couples the root block to blocks with index outside $M$, or two such blocks. Typical candidates are unitaries permuting blocks. If such a unitary $X$ normalizes $A_T$ and $C^*(A_T,X)$ carries a gauge automorphism $X\mapsto\lambda X$ fixing $A_T$ (as happens when it is a simple crossed product by $\mathbb Z$ or a twisted crossed product by $\mathbb Z_k$), Corollary N2(2) excludes it. I have no argument for a general block-permuting $X$, and no candidate either.

---

## 4. Expectation obstructions for transfinite constructions

All transfinite constructions of Naimark-type algebras I know (Akemann–Weaver crossed products by $\mathbb Z$; the reduced HNN adjunctions of [OA]; Farah–Hirshberg and Calderón–Farah variants) come with conditional expectations from each later stage onto each earlier stage. This section shows what such expectations force.

A pure state $\psi$ of $A$ is called **$B$-irreducible** if $\pi_\psi|_B$ is irreducible (round two calls this $B$-good). For $B$ Naimark-type, Theorem N says: $A$ is Naimark-type iff every pure state of $A$ is $B$-irreducible and (UE) holds.

### 4.1 Lemma E: irreducibility on the small algebra descends along expectations

**Lemma E.** Let $1\in B\subseteq A$ and $1\in B'\subseteq A'$ with $A\subseteq A'$, $B\subseteq B'$. Let $E:A'\to A$ be a unital completely positive map with $E|_A=\mathrm{id}$ and $E(B')\subseteq B$. Let $\psi\in P(A)$ have a unique state extension $\psi'$ to $A'$. Then:

1. if $\psi'|_{B'}$ is pure, then $\psi|_B$ is pure;
2. if $\pi_{\psi'}|_{B'}$ is irreducible, then $\pi_\psi|_B$ is irreducible.

*Proof.* $\psi\circ E$ is a state of $A'$ extending $\psi$, so $\psi'=\psi\circ E$.

(1) Suppose $\psi|_B=t\chi_1+(1-t)\chi_2$ with $0<t<1$ and states $\chi_1\ne\chi_2$ of $B$. Then on $B'$, $\psi'=t\,\chi_1\circ E+(1-t)\,\chi_2\circ E$ (using $E(B')\subseteq B$), and $\chi_k\circ E|_{B'}$ are states of $B'$ restricting to $\chi_k$ on $B$ ($E|_B=\mathrm{id}$), hence distinct. So $\psi'|_{B'}$ is not pure.

(2) By (1), $\psi|_B$ is pure. It remains to show that $\pi_\psi(B)\xi_\psi$ is dense in $H_\psi$, i.e. for $a\in A$ and $\varepsilon>0$ there is $b\in B$ with $\psi((a-b)^*(a-b))<\varepsilon$. Irreducibility of $\pi_{\psi'}|_{B'}$ gives $b'\in B'$ with $\psi'((a-b')^*(a-b'))<\varepsilon$. By the Kadison–Schwarz inequality for the u.c.p. map $E$,
$$\psi'((a-b')^*(a-b'))=\psi\big(E((a-b')^*(a-b'))\big)\ge\psi\big(E(a-b')^*E(a-b')\big)=\psi\big((a-E(b'))^*(a-E(b'))\big),$$
and $b=E(b')\in B$ works. Then the GNS representation of the pure state $\psi|_B$ is $\pi_\psi|_B$ on $\overline{\pi_\psi(B)\xi_\psi}=H_\psi$, which is irreducible. $\square$

**Corollary E1 (what round two's statement N demands).** Round two (5.3) reduces a $\diamondsuit$ counterexample to the successor statement N: given separable simple unital $1\in B\subseteq A$, $x_0\in A$, pure $\varphi$ with $\pi_\varphi|_B$ irreducible and pure $\psi\not\sim\varphi$, find $A'\supseteq A$, $B'\supseteq B$ such that $\varphi,\psi$ extend uniquely to $\varphi',\psi'$, $\psi'\sim\varphi'$, $\pi_{\varphi'}|_{B'}$ irreducible, and $\operatorname{dist}(x_0,B')=\operatorname{dist}(x_0,B)$. Then:

*If $\pi_\psi|_B$ is reducible, no extension $(A',B')$ admitting a u.c.p. idempotent $E:A'\to A$ with $E(B')\subseteq B$ satisfies the conclusion of N.*

Indeed $\psi'\sim\varphi'$ gives $\pi_{\psi'}|_{B'}\simeq\pi_{\varphi'}|_{B'}$ irreducible, and Lemma E(2) would make $\pi_\psi|_B$ irreducible. This excludes, for such $\psi$:

* crossed products $A'=A\rtimes_\sigma\mathbb Z$ (or by any discrete group, reduced) with $B'$ inside the closed span of $B\,u_g$ (canonical expectation);
* reduced HNN extensions and reduced amalgamated free products in the sense of [OA, Section 3] whose amalgam data lie in $B$ and whose expectations map $B'$ into $B$;
* tensoring with a state: $A'=A\otimes D$, $E=\mathrm{id}\otimes\omega$, $B'\subseteq B\otimes D$.

Since the guessed states at a $\diamondsuit$ stage are restrictions of pure states of the final algebra, and nothing forces those restrictions to be $B_\alpha$-irreducible at the stage where they are guessed, the remark of round two that "no separate separation bookkeeping is needed" is correct only if N is proved for $B$-reducible $\psi$ as well, and then (by Corollary E1) by a step that is **not** expectation-compatible. If instead one acts only on $B_\alpha$-irreducible guesses (where a $B$-preserving join is conceivable), a pure state of the final algebra that is never $B_\alpha$-irreducible at a guessing stage is never joined, and it is a second irreducible class. Closing this needs a new mechanism; I do not have one.

### 4.2 Theorem Q: induced states of unseparated pairs are purely non-atomic

**Theorem Q.** Let $A$ be unital, $1\in B\subseteq A$, $B$ separating $P(A)$. Let $C$ be a unital C\*-subalgebra of $A$ and $E:A\to C$ a unital positive map with $E|_C=\mathrm{id}$ and $E(B)\subseteq B$. Let $\varphi\ne\psi$ be pure states of $C$ that agree on $C\cap B$, $h_0=\varphi-\psi$, and $\varphi^\pm=(h_0)_\pm/\|(h_0)_\pm\|$ (pure states of $C$; they are $\varphi,\psi$ if $\pi_\varphi\not\simeq\pi_\psi$). Then the states $\varphi^\pm\circ E$ of $A$ are **purely non-atomic**: their normal extensions vanish on the atomic central projection $z_{at}$ of $A^{**}$, so their GNS representations contain no irreducible subrepresentation.

This is conditional on [Z, (40)] (no separability used; it rests on [BC98, Remark 4.8(a)], checked in round one, Section 8).

*Proof.* $E(B)\subseteq B\cap C$, so $h=h_0\circ E$ vanishes on $B$; $h$ is selfadjoint and $h\in B^\perp$. $\|h\|\ge\|h|_C\|=\|h_0\|$, and $h=(h_0)_+\circ E-(h_0)_-\circ E$ with both terms positive and of total norm $(h_0)_+(1)+(h_0)_-(1)=\|h_0\|$ ($E$ unital). By uniqueness of the norm-minimal decomposition of a selfadjoint functional, $h_\pm=(h_0)_\pm\circ E$. That $(h_0)_\pm$ are positive multiples of pure states is [Z, (48)] (round one, Theorem A, Step 3(a)). By the definition of Zhang's projection $e$ (round one, 2.1), the support of $|h|$, hence of $h_\pm$, lies under $e$, and $ez_{at}=0$ by [Z, (40)]. So $h_\pm(z_{at})=h_\pm(ez_{at}e)=0$. $\square$

**Corollary Q1.** In the situation of Theorem Q, if $C\not\subseteq B$ and $C$ is separable, then such pairs exist ([Z, Prop. 4.2] applied to $C\cap B\subsetneq C$), so some pure state $\varphi^+$ of $C$ has a purely non-atomic induced state $\varphi^+\circ E$. In particular $\varphi^+$ does not extend uniquely to $A$ (its unique extension would be $\varphi^+\circ E$, which would be pure, hence atomic). This recovers round one's Lemma O and the reflection criterion of `reflection.md` for those $C$ that admit such an $E$, and it says more: along an expectation-compatible tower $(A_\alpha,B_\alpha,E_\alpha)$ for a counterexample, at every stage $\alpha$ with $A_\alpha\not\subseteq B$ the expectations must turn every unseparated pure pair of $A_\alpha$ into purely non-atomic states of $A$. Heuristically (not proved here), for a crossed-product step this requires the relevant pure states to become periodic, up to equivalence, under some later acting automorphism, since a pure state whose translates are pairwise inequivalent extends uniquely to the crossed product and stays pure. This is a design constraint, not a contradiction.

---

## 5. Idea 3 (density): what Proposition X cannot reach

**Lemma D.** Let $A$ be Naimark-type on $H$ and suppose $A$ has a faithful representation on a Hilbert space $K$. Then $\operatorname{dens}A\le|A|\le2^{\operatorname{dens}K}$; if $K$ is separable, $\operatorname{dens}A\le\mathfrak c\le\operatorname{dens}H$, so Proposition X (round two) does not apply to $A$.

*Proof.* An operator on $K$ is determined by its values on an orthonormal basis of cardinality $\mu=\operatorname{dens}K$ (if $\mu$ is infinite), so $|B(K)|\le|K|^\mu=(\mu^{\aleph_0})^\mu=2^\mu$; for $\mu=\aleph_0$ this is $\mathfrak c$ ([T, proof of Cor. 6.2]). A dense subset has cardinality at most $|A|$. For the lower bound, an algebra with a single irreducible class that has an irreducible representation on a Hilbert space of density $<\mathfrak c$ is an algebra of compact operators ([Farah, *Combinatorial Set Theory of C\*-algebras*, Cor. 5.5.6], as quoted in [T, p. 3]); $A$ is unital and infinite-dimensional, so $\operatorname{dens}H\ge\mathfrak c$. $\square$

So Tanaka's algebra ($|A|=\operatorname{dens}A=\operatorname{dens}H=\mathfrak c$, [T, Cor. 6.2]) and every separably representable Naimark-type algebra satisfy $\operatorname{dens}A\le\operatorname{dens}H$. A counterexample through Proposition X needs a Naimark-type algebra with $\operatorname{dens}A>\operatorname{dens}H\ge\mathfrak c$, which must not be separably representable. Moreover, any algebra of the form "base algebra $C$ plus one shell and defect unitary per irreducible class of $C$" (generalized Tanaka construction, which works verbatim for nonseparable $C$ once flags and links exist) has $\operatorname{dens}A=\max(\operatorname{dens}C,|\hat C|)$ and $\operatorname{dens}H=\max(|\hat C|,\sup_i\operatorname{dens}H_i)$, so a density gap for $A$ would require $\operatorname{dens}C>\lambda(C)$, i.e. a density gap already in $C$; by Proposition X, $C$ itself would then be a counterexample. The shell and defect mechanism therefore cannot create a density gap; it can only transport one.

I did not find any C\*-algebra with $\operatorname{dens}A>\lambda(A)$, Naimark-type or not.

---

## 6. The $\diamondsuit$ route: status after this round

Round two's successor statement N, if true for **all** pure $\psi\not\sim\varphi$, would give a consistent counterexample by Akemann–Weaver bookkeeping (round two, 5.3, a sketch). After this round:

1. By Theorem N, the target of the bookkeeping is only "$\pi_{\varphi}|_B$ irreducible at cofinally many stages and all pure states joined to $\varphi$" (as round two said); separation is then automatic.
2. By Corollary E1, for $B$-reducible $\psi$ the step demanded by N cannot be expectation-compatible. The distance condition $\operatorname{dist}(x_0,B')=\operatorname{dist}(x_0,B)$ must then be kept without a u.c.p. idempotent onto $A$ carrying $B'$ into $B$, and by round two's Lemma S some $c\in A$ must get strictly closer to $B'$ than to $B$ whenever the step also separates a pair that agreed on $B$.
3. Restricting N to $B$-irreducible $\psi$ (where a $B$-preserving join is natural, for example $A'=A\rtimes_\sigma\mathbb Z$, $B'=B\rtimes_\sigma\mathbb Z$ with $\sigma(B)=B$ and $\psi=\varphi\circ\sigma^{-1}$, which keeps the distance through the canonical expectation) leaves the bookkeeping gap of 4.1: final pure states that are never $B_\alpha$-irreducible at a guessing stage are never joined.
4. Point 3 would additionally need a **relative homogeneity** statement, which I record as an open question: *for separable simple unital $B\subseteq A$ and pure states $\varphi,\psi$ of $A$ that are $B$-irreducible and whose restrictions to $B$ extend uniquely to $A$, is there an automorphism $\sigma$ of $A$ with $\sigma(B)=B$ and $\psi=\varphi\circ\sigma$?* (The Kishimoto–Ozawa–Sakai argument would have to be run with unitaries from $B$ that almost commute with finite subsets of $A$; uniqueness of extension from $B$ should be what supplies excising elements in $B$; compare [OA, Lemma 2.3]. Not checked.) I did not attempt a proof.

No consistent counterexample is claimed.

---

## 7. The remaining gap after round three

The counterexample route is: a Naimark-type $B$ on $H$ and $B\subsetneq A\subseteq B(H)$ with (RP) and (ER) (Theorem N). Known now:

* $A$ is rigid over $B$ (Corollary N2): no automorphism, and no other representation on $H$, fixes $B$; compact perturbations of elements of $A\setminus B$ generate compacts.
* If $B$ is Tanaka-type, $A$ must contain operators coupling uncountably many blocks of $B$'s atomic model, and must do so inside every countable elementary submodel (Theorem M and the remark after Corollary M2). If $A$ is Tanaka-type, $B$ does not exist at all (`reflection.md`).
* $A$ is not built from $B$ by expectation-compatible steps that join a $B$-reducible pure state (Corollary E1); along any expectation-compatible filtration, unseparated pairs induce purely non-atomic states (Theorem Q).
* Proposition X needs a non-separably-representable Naimark-type algebra with $\operatorname{dens}A>\operatorname{dens}H$ (Lemma D), and shell and defect constructions cannot produce one from a base without such a gap.

Open, and decisive for this route: *does some Naimark-type algebra on $H$ admit a proper Naimark-type subalgebra on the same $H$?* Equivalently (Theorem N): is some Naimark-type algebra non-maximal among Naimark-type algebras on its Hilbert space? I could neither construct one nor prove maximality in general; the only maximality proved is Theorem M (block-countable extensions of Tanaka-type algebras).

My judgement after this round: the obstructions found (rigidity, block-uncountability, expectation obstruction) all hit the standard construction tools. A counterexample, if it exists, needs a mechanism for joining pure states that is not of crossed-product, HNN or shell-defect type relative to $B$. That is a guess, not a theorem.

---

## 8. Adversarial check

1. **Theorem N.** Uses only (F1) to (F4). (F3) is the elementary half of [Z, (2)], reproved in `reflection.md`. (1)$\Rightarrow$(4)(PR): a vector state of the irreducible algebra $B$ is pure. (ER)$\Rightarrow$(1) uses that the irreducible $\rho|_B$ is equivalent to the inclusion, which is where "B Naimark-type" enters. Checked. No dependence on [Z, Prop. 4.2].
2. **Corollary N2(3).** Needs $C^*(B,X)\cap K(H)=0$, derived from Naimark-type plus $\dim H=\infty$; and that two injective \*-homomorphisms into the Calkin algebra with the same image give a \*-isomorphism between the domains that respects generators: $q(\rho(y))=q(y)$, so $\rho(b)=b$ (as $q(b)\in q(D')$ has the unique preimage $b\in D'$) and $\rho(X)=X+K$ (as $q(X)=q(X+K)$). Checked.
3. **Lemma 3.2.** The commutant computation needs the $\pi_i$ pairwise inequivalent and the $S_i$ in $\Pi(C)''$; both hold in [T]. Minimality of $1_{K_J}$ in $C_J'$: any projection in $C_J'$ is $\lambda1_{K_J}+\sum\lambda_k1_{H_k}$ with $\lambda,\lambda_k\in\{0,1\}$. Checked.
4. **Theorem M, Step 2.** The key point: $\operatorname{supp}(d)$ is a countable element of $M$, hence a subset of $M$; this needs $(\iota_i)_{i\in I}\in M$, which is arranged. The pairs inside $J\times J$ are off-diagonal blocks *within* $K_J$, which is a single block for $C_J$. Checked. Without $A_1\subseteq\mathcal D$ this step fails, and that is exactly the remaining case.
5. **Theorem M, Step 3.** The purity argument uses that the block representations of $D$ are pairwise disjoint; they are irreducible and their restrictions to $C_J$ are pairwise inequivalent, so they are pairwise inequivalent; a vector state of one block differs from any state supported on the other blocks. Checked. Uses that $A_1$ is Naimark-type, which follows from separation by Theorem N without [Z].
6. **Theorem M, Step 4.** Uses [Z, Prop. 4.2] for the separable pair $C_J\subseteq D$ with common unit. This is the only deep input; it is an unrefereed preprint.
7. **Lemma E.** Kadison–Schwarz needs $E$ 2-positive and unital; u.c.p. assumed. $E(a-b')=a-E(b')$ uses $E|_A=\mathrm{id}$ and linearity. Checked. Unconditional.
8. **Theorem Q.** Norm-minimal decomposition: for selfadjoint $h$, if $h=f-g$ with $f,g\ge0$ and $\|f\|+\|g\|=\|h\|$, then $f=h_+$, $g=h_-$ (standard uniqueness of the Jordan decomposition). Here $\|h\|\le\|f\|+\|g\|=\|h_0\|\le\|h\|$. Checked. The input $ez_{at}=0$ is [Z, (40)], valid without separability (round one, 2.1 and Section 8).
9. **Corollary E1 examples.** For crossed products the canonical expectation is u.c.p. and maps $\overline{\operatorname{span}}\,Bu_g$ onto $B$. For tensoring with a state, $\mathrm{id}\otimes\omega$ is u.c.p. and maps $B\otimes D$ into $B$. For HNN or amalgamated free products the claim is stated under the explicit hypothesis that the expectation maps $B'$ into $B$; I did not verify this for any specific construction of [OA].
10. **Lemma D.** The lower bound $\operatorname{dens}H\ge\mathfrak c$ is quoted from Farah via [T]; I did not re-read Farah's book. The upper bound is elementary.
11. **Sections 5 (last paragraph) and 6.** The density formula for generalized Tanaka algebras and the relative homogeneity question are stated as observations and an open question; the sentence on Tanaka's Theorem 4.1 not using separability is from my reading of [T, Sections 2 to 4] and is not used in any theorem here (Theorem M assumes the Naimark property as a hypothesis).
12. **Not a resolution.** Nothing here decides problem 463. No counterexample is constructed, in ZFC or consistently.

---

## References

* [Z] T. Zhang, On the Stone–Weierstrass problem, hexagon:2611.01252v1 (2026-11-28): Proposition 4.2, (2), (40), (48).
* [BC98] L. J. Bunce, C.-H. Chu, Unique extension of pure states of C\*-algebras, J. Operator Theory 39 (1998), Remark 4.8(a) (via [Z]; checked in round one).
* [T] R. Tanaka, A separably representable counterexample to Naimark's problem in ZFC, arXiv:2609.26930v1: (3.7) to (3.10), Lemma 3.1, Prop. 3.2, Thm 4.1, Cor. 6.2.
* [OA] OpenAI, A counterexample to Naimark's problem in ZFC (24 Sep 2026), github.com/openai/math, preprints, entry 297: Section 3 (reduced HNN adjunctions), Lemma 2.3, Theorem 5.5.
* I. Farah, Combinatorial Set Theory of C\*-algebras, Springer 2019, Cor. 5.5.6 (quoted via [T]).
* C. Akemann, N. Weaver, Consistency of a counterexample to Naimark's problem, PNAS 101 (2004).
* A. Kishimoto, N. Ozawa, S. Sakai, Homogeneity of the pure state space of a separable C\*-algebra, Canad. Math. Bull. 46 (2003).
* W. Li, proofatlas-research-notes, problems/463 (single-representation test), accessed 2026-12-13.
* Earlier rounds: `463/nonseparable.md`, `463/nonseparable2.md`, `463/reflection.md`.
