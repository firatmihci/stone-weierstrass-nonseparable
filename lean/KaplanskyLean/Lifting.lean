module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Nested finite avoidance and lifting

The finite part of the chain is encoded by cuts, original tuples and two kinds of
elementarity witnesses. The NFA recursion quantifies over *all* finite obstacles.
Only its forward phase sees the analytic invariant, through finite obstacles that
may be chosen afresh after every move. The terminal formula does not contain it.
-/

@[expose] public section

namespace Kaplansky
open Set Function

namespace NFA

variable {O : Type*}

/-- Only entries strictly below the current stage are fixed. -/
abbrev Tuples (O : Type*) (n : ℕ → ℕ) := ∀ i, Fin (n i) ↪ O

variable {n : ℕ → ℕ}

def Inside (S : Set O) (i : ℕ) (t : Tuples O n) : Prop :=
  ∀ j < i, range (t j) ⊆ S

/-- `nested m P i` is the paper's formula Pᵢ, with blocks indexed from zero. -/
def nested (m : ℕ) (P : Tuples O n → Prop) (i : ℕ) (t : Tuples O n) : Prop :=
  if _h : i < m then
    ∀ F : Finset O, ∃ x : Fin (n i) ↪ O, Disjoint (range x) (F : Set O) ∧
      nested m P (i + 1) (update t i x)
  else P t
termination_by m - i

/-- The first `m` tuples are used. Later positions can be padded by empty tuples.
`reflectBlocker` and `reflectTuple` are the two instances of existential reflection
in the model at a cut and in the initial model respectively. In particular neither
asserts that a blocker or a suitable tuple exists. -/
structure Chain (head : Set O) where
  m : ℕ
  n : ℕ → ℕ
  cut : ℕ → Set O
  k : Tuples O n
  earlier : ∀ i < m, Inside (cut i) i k
  outside : ∀ i < m, Disjoint (range (k i)) (cut i)
  P : Tuples O n → Prop
  initial : P k
  reflectBlocker : ∀ i < m, ∀ t : Tuples O n, Inside (cut i) i t →
    let blocks := fun F : Finset O => ∀ x : Fin (n i) ↪ O,
      Disjoint (range x) (F : Set O) → ¬nested m P (i + 1) (update t i x)
    (∃ F, blocks F) → ∃ F : Finset O, (F : Set O) ⊆ cut i ∧ blocks F
  reflectTuple : ∀ i < m, ∀ t : Tuples O n, Inside head i t →
    ∀ F : Finset O, (F : Set O) ⊆ head →
    let works := fun x : Fin (n i) ↪ O => Disjoint (range x) (F : Set O) ∧
      nested m P (i + 1) (update t i x)
    (∃ x, works x) → ∃ x : Fin (n i) ↪ O, range x ⊆ head ∧ works x

variable {head : Set O} (c : Chain head)

/-- NFA, backward phase. A reflected obstruction cannot meet the current block. -/
theorem backward (i : ℕ) (_hi : i ≤ c.m) : nested c.m c.P i c.k := by
  rw [nested]
  split
  next h =>
    have ih := backward (i + 1) h
    intro F
    by_contra hf
    have bad : ∀ x : Fin (c.n i) ↪ O, Disjoint (range x) (F : Set O) →
        ¬nested c.m c.P (i + 1) (update c.k i x) :=
      fun x hx hn => hf ⟨x, hx, hn⟩
    obtain ⟨G, hG, hb⟩ := c.reflectBlocker i h c.k (c.earlier i h) ⟨F, bad⟩
    apply hb (c.k i) ((c.outside i h).mono_right hG)
    rwa [update_eq_self]
  next => exact c.initial
termination_by c.m - i

/-- NFA, forward phase with an arbitrary invariant maintained by avoidance.
The obstacle at a given stage need not be definable from the chain parameters. -/
theorem select (Inv : ℕ → Tuples O c.n → Prop) (hzero : Inv 0 c.k)
    (hnext : ∀ i < c.m, ∀ t : Tuples O c.n, Inside head i t → Inv i t →
      ∃ F : Finset O, (F : Set O) ⊆ head ∧ ∀ x : Fin (c.n i) ↪ O,
        range x ⊆ head → Disjoint (range x) (F : Set O) → Inv (i + 1) (update t i x)) :
    ∃ t, Inside head c.m t ∧ c.P t ∧ Inv c.m t := by
  have step (i : ℕ) (hi : i ≤ c.m) : ∃ t, Inside head i t ∧
      nested c.m c.P i t ∧ Inv i t := by
    induction i with
    | zero => exact ⟨c.k, fun j hj => by omega, backward c 0 hi, hzero⟩
    | succ i ih =>
      obtain ⟨t, ht, hn, hinv⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨F, hF, hstep⟩ := hnext i hi t ht hinv
      rw [nested, dite_eq_left (show i < c.m from hi)] at hn
      obtain ⟨x, hx, hav, hn'⟩ := c.reflectTuple i hi t ht F hF (hn F)
      refine ⟨update t i x, ?_, hn', hstep x hx hav⟩
      intro j hj
      by_cases he : j = i
      · subst j
        rwa [update_self]
      · rw [update_of_ne he]
        exact ht j (by omega)
  obtain ⟨t, ht, hn, hi⟩ := step c.m le_rfl
  rw [nested, dite_eq_right (lt_irrefl _)] at hn
  exact ⟨t, ht, hn, hi⟩

end NFA

variable {A O K β γ : Type*}

/-- FTC for contractions in the indicated tails of the head. -/
def TailControl [Mul A] (head : Set O) (tail : Finset O → A → Prop) (θ : A → ℂ) : Prop :=
  ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ F : Finset O, (F : Set O) ⊆ head ∧
    ∀ b : A, tail F b → ‖θ (a * b) - θ a * θ b‖ ≤ ε

namespace BFL
open NFA

variable {n : ℕ → ℕ}

/-- Evaluate the factors individually by `f`, then multiply in block order.
For `f = id` this is the actual word. -/
def word {M : Type*} [Mul M] (f : A → M) (a : A)
    (u : ∀ i, (Fin (n i) ↪ O) → A) (t : Tuples O n) : ℕ → M
  | 0 => f a
  | i + 1 => word f a u t i * f (u i (t i))

private theorem word_update {M : Type*} [Mul M] (f : A → M) (a : A)
    (u : ∀ i, (Fin (n i) ↪ O) → A) (t : Tuples O n) (i : ℕ)
    (x : Fin (n i) ↪ O) (j : ℕ) (h : j ≤ i) :
    word f a u (update t i x) j = word f a u t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [word, word, ih (Nat.le_of_succ_le h), update_of_ne (show j ≠ i by omega)]

private theorem telescope {a b c d : ℂ} {κ : ℝ} {i : ℕ}
    (h : ‖a - b * d‖ ≤ κ) (hp : ‖b - c‖ ≤ i * κ) (hd : ‖d‖ ≤ 1) :
    ‖a - c * d‖ ≤ ↑(i + 1) * κ := by
  calc
    _ ≤ ‖a - b * d‖ + ‖b * d - c * d‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ κ + i * κ := by
      rw [← sub_mul, norm_mul]
      exact add_le_add h ((mul_le_of_le_one_right (norm_nonneg _) hd).trans hp)
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Simultaneous selection for all words and both factorial states, with the
accumulated error controlled after each step, including an empty tail. -/
theorem move [Mul A] {head : Set O} {tail : Finset O → A → Prop}
    {θ : Bool → A → ℂ} (c : Chain head)
    (hFTC : ∀ z, TailControl head tail (θ z))
    {R : Type*} [Finite R] (a : R → A) (u : R → ∀ i, (Fin (c.n i) ↪ O) → A)
    (htail : ∀ r i, i < c.m → ∀ x : Fin (c.n i) ↪ O, range x ⊆ head →
      ∀ F : Finset O, Disjoint (range x) (F : Set O) → tail F (u r i x))
    (hbound : ∀ z r i, i < c.m → ∀ x : Fin (c.n i) ↪ O, range x ⊆ head → ‖θ z (u r i x)‖ ≤ 1)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ t, Inside head c.m t ∧ c.P t ∧ ∀ z r,
      ‖θ z (word id (a r) (u r) t c.m) - word (θ z) (a r) (u r) t c.m‖ ≤ c.m * κ := by
  classical
  let _ := Fintype.ofFinite R
  refine select c (fun i t => ∀ z r,
    ‖θ z (word id (a r) (u r) t i) - word (θ z) (a r) (u r) t i‖ ≤ i * κ) ?_ ?_
  · simp [word]
  intro i hi t _ht hinv
  choose F hF hest using fun p : Bool × R =>
    hFTC p.1 (word id (a p.2) (u p.2) t i) κ hκ
  let G := Finset.univ.biUnion F
  refine ⟨G, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, _, hmem⟩ := Finset.mem_biUnion.mp hj
    exact hF p hmem
  intro x hx hav z r
  have hsub : (F (z, r) : Set O) ⊆ (G : Set O) := fun _ hj =>
    Finset.mem_biUnion.mpr ⟨(z, r), Finset.mem_univ _, hj⟩
  rw [word, word, word_update _ _ _ _ _ _ i le_rfl,
    word_update _ _ _ _ _ _ i le_rfl, update_self, id_eq]
  exact telescope (hest (z, r) _ (htail r i hi x hx _ (hav.mono_right hsub)))
    (hinv z r) (hbound z r i hi x hx)

end BFL

open NFA BFL

/-- Use the same two profile labels throughout a test. -/
def pairValue (z : Bool) (v w : ℝ) : ℂ := if z then w else v

/-- Input for one batch of rational approximants to selfadjoint observations.
`A` denotes the complex head algebra. `γ` indexes selfadjoints in the cut C and
`β` indexes selfadjoints in B. Symmetrize the approximants and pad all expressions
to the same number of terms. `actual` evaluates the original approximants, before
the coordinates have moved. `realize` is an exact product formula, with no condition
on how the two profiles compare. `readFormula` interprets the terminal formula
when all replacement coordinates are in the head. -/
structure Tests [NormedRing A] [NormedSpace ℂ A]
    (ρ σ : K → β → ℝ) (p q : γ → ℝ) (head : Set O)
    (tail : Finset O → A → Prop) (θ : Bool → A → ℂ) (s : Finset β) (η : ℚ) where
  chain : Chain head
  terms : ℕ
  coeff : s → Fin terms → ℂ
  a : (↥s × Fin terms) → A
  u : (↥s × Fin terms) → ∀ i, (Fin (chain.n i) ↪ O) → A
  inTail : ∀ r i, i < chain.m → ∀ x : Fin (chain.n i) ↪ O, range x ⊆ head →
    ∀ F : Finset O, Disjoint (range x) (F : Set O) → tail F (u r i x)
  blockNorm : ∀ r i, i < chain.m → ∀ x : Fin (chain.n i) ↪ O,
    range x ⊆ head → ‖u r i x‖ ≤ 1
  lin : ∀ z, IsLinearMap ℂ (θ z)
  contract : ∀ z v, ‖θ z v‖ ≤ ‖v‖
  incl : γ → A
  compat : ∀ z c, θ z (incl c) = pairValue z (p c) (q c)
  named : Set A
  distB : A → β → ℝ
  readFormula : ∀ t, Inside head chain.m t → chain.P t → ∀ j : s,
    let d := ∑ r, coeff j r • word id (a (j, r)) (u (j, r)) t chain.m
    d ∈ named ∧ ∃ b, distB d b < η
  reflectNear : ∀ d ∈ named, (∃ b, distB d b < η) → ∃ c, ‖d - incl c‖ < η
  actual : K → Bool → s → ℂ
  approx : ∀ k z (j : s), ‖pairValue z (ρ k j) (σ k j) - actual k z j‖ < η
  realize : ∀ t, Inside head chain.m t → chain.P t → ∃ k, ∀ z (j : s),
    actual k z j = ∑ r, coeff j r * word (θ z) (a (j, r)) (u (j, r)) t chain.m

namespace BFL

variable [NormedRing A] [NormedSpace ℂ A]

private theorem weighted {l : ℕ} (f : A →ₗ[ℂ] ℂ) (w : Fin l → ℂ)
    (a : Fin l → A) (v : Fin l → ℂ) (δ : ℝ)
    (h : ∀ r, ‖f (a r) - v r‖ ≤ δ) :
    ‖f (∑ r, w r • a r) - ∑ r, w r * v r‖ ≤ (∑ r, ‖w r‖) * δ := by
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  rw [map_smul, smul_eq_mul, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)

private theorem compare {a b c d : ℂ} {η : ℝ} (hab : ‖a - b‖ < η)
    (hcb : ‖c - b‖ ≤ η) (hcd : ‖c - d‖ < η) : ‖a - d‖ < 3 * η := by
  have hbc : ‖b - c‖ ≤ η := by rwa [norm_sub_rev]
  linarith only [hab, hbc, hcd, norm_sub_le_norm_sub_add_norm_sub a b d,
    norm_sub_le_norm_sub_add_norm_sub b c d]

/-- Finite tests. A single error budget works also for zero words, no active
blocks or an empty test set. No estimate is assumed on the difference of states. -/
theorem finiteTests {ρ σ : K → β → ℝ} {p q : γ → ℝ} {head : Set O}
    {tail : Finset O → A → Prop} {θ : Bool → A → ℂ}
    (hFTC : ∀ z, TailControl head tail (θ z)) (hag : ∀ c, p c = q c)
    {s : Finset β} {η : ℚ} (hη : 0 < η) (T : Tests ρ σ p q head tail θ s η) :
    ∃ k, ∀ b ∈ s, |ρ k b - σ k b| < 6 * (η : ℝ) := by
  let cost (j : s) := (∑ r, ‖T.coeff j r‖) * T.chain.m
  let D := (∑ j, cost j) + 1
  have hc (j : s) : 0 ≤ cost j := by unfold cost; positivity
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun j _ => hc j)) zero_lt_one
  let κ : ℝ := η / D
  have hk : 0 < κ := div_pos (Rat.cast_pos.mpr hη) hD
  obtain ⟨t, ht, hp, hword⟩ := move T.chain hFTC T.a T.u T.inTail
    (fun z r i hi x hx => (T.contract z _).trans (T.blockNorm r i hi x hx)) κ hk
  obtain ⟨k, hkprod⟩ := T.realize t ht hp
  refine ⟨k, ?_⟩
  intro b hb
  let j : s := ⟨b, hb⟩
  let a (r : Fin T.terms) := word id (T.a (j, r)) (T.u (j, r)) t T.chain.m
  let d := ∑ r, T.coeff j r • a r
  obtain ⟨hn, hnear⟩ := T.readFormula t ht hp j
  obtain ⟨c, hcut⟩ := T.reflectNear d hn hnear
  have bound (z : Bool) :
      ‖pairValue z (ρ k b) (σ k b) - (p c : ℂ)‖ < 3 * (η : ℝ) := by
    let f := IsLinearMap.mk' (θ z) (T.lin z)
    apply compare (c := θ z d) (T.approx k z j)
    · rw [hkprod]
      refine (weighted f (T.coeff j) a (fun r =>
        word (θ z) (T.a (j, r)) (T.u (j, r)) t T.chain.m) (T.chain.m * κ)
        (fun r => hword z (j, r))).trans ?_
      have hle : cost j ≤ D := (Finset.single_le_sum (fun i _ => hc i)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hle hk.le).trans_eq (mul_div_cancel₀ _ hD.ne')
    · have heq : (p c : ℂ) = θ z (T.incl c) := by
        rw [T.compat, hag c]
        simp [pairValue]
      rw [heq]
      change ‖f d - f (T.incl c)‖ < (η : ℝ)
      rw [← map_sub]
      exact (T.contract z _).trans_lt hcut
  have hl : ‖(ρ k b : ℂ) - (p c : ℂ)‖ < 3 * (η : ℝ) := bound false
  have hr : ‖(p c : ℂ) - (σ k b : ℂ)‖ < 3 * (η : ℝ) := by
    rw [norm_sub_rev]
    exact bound true
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (p c : ℂ) _).trans_lt (by linarith only [hl, hr])

end BFL

/-- Closed finite tests in a fixed compact parameter space give exact agreement
on an arbitrary (possibly uncountable) collection of observables. -/
theorem compactAgreement [TopologicalSpace K] [CompactSpace K]
    (ρ σ : K → β → ℝ) (hρ : ∀ b, Continuous (fun k => ρ k b))
    (hσ : ∀ b, Continuous (fun k => σ k b))
    (h : ∀ s : Finset β, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ b ∈ s, |ρ k b - σ k b| < ε) :
    ∃ k, ∀ b, ρ k b = σ k b := by
  classical
  let U (p : β × ℕ) := {k | |ρ k p.1 - σ k p.1| ≤ 1 / ((p.2 : ℝ) + 1)}
  have hclosed (p : β × ℕ) : IsClosed (U p) :=
    isClosed_le ((hρ p.1).sub (hσ p.1)).abs continuous_const
  have hfip (s : Finset (β × ℕ)) : ((univ : Set K) ∩ ⋂ i ∈ s, U i).Nonempty := by
    obtain ⟨N, hN⟩ := (s.image Prod.snd).exists_le
    obtain ⟨k, hk⟩ := h (s.image Prod.fst) (1 / ((N : ℝ) + 1)) (by positivity)
    refine ⟨k, mem_univ _, mem_iInter.mpr fun p => mem_iInter.mpr fun hp => ?_⟩
    have hn : (p.2 : ℝ) ≤ N := Nat.cast_le.mpr (hN _ (Finset.mem_image_of_mem _ hp))
    exact (hk _ (Finset.mem_image_of_mem Prod.fst hp)).le.trans
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left hn 1))
  obtain ⟨k, _, hk⟩ := isCompact_univ.inter_iInter_nonempty U hclosed hfip
  refine ⟨k, fun b => ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact hn.not_ge (mem_iInter.mp hk (b, n))

/-- Block-product factorial lifting from local templates, tail clustering and
agreement on C. In the paper K is a Tychonoff product of pairs of state spaces. -/
theorem bfl [NormedRing A] [NormedSpace ℂ A] [TopologicalSpace K] [CompactSpace K]
    (ρ σ : K → β → ℝ) (p q : γ → ℝ) (head : Set O)
    (tail : Finset O → A → Prop) (θ : Bool → A → ℂ)
    (hρ : ∀ b, Continuous (fun k => ρ k b)) (hσ : ∀ b, Continuous (fun k => σ k b))
    (hFTC : ∀ z, TailControl head tail (θ z)) (hag : ∀ c, p c = q c)
    (happrox : ∀ s : Finset β, ∀ η : ℚ, 0 < η →
      Nonempty (Tests ρ σ p q head tail θ s η)) : ∃ k, ∀ b, ρ k b = σ k b := by
  apply compactAgreement ρ σ hρ hσ
  intro s ε hε
  obtain ⟨η, hη, hlt⟩ := exists_rat_btwn (show 0 < ε / 6 by positivity)
  have hq : 0 < η := Rat.cast_pos.mp hη
  obtain ⟨T⟩ := happrox s η hq
  obtain ⟨k, hk⟩ := finiteTests hFTC hag hq T
  exact ⟨k, fun b hb => (hk b hb).trans (by linarith only [hlt])⟩

end Kaplansky
