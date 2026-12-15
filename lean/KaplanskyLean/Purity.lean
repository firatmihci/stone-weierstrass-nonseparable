module

public import KaplanskyLean.Basic

/-!
# Pure marginals determine a unique state

For each finite product w of effects from different factors, the maps
a ↦ √w a √w and a ↦ √(1-w) a √(1-w) are positive. On an unused factor,
their sum is the identity. Splitting the marginal with these maps shows
factorization on finite products, then density gives uniqueness and purity.
This supplies an alternative argument for §6, Step 8.
-/

@[expose] public section

open Set

namespace Kaplansky

variable {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {S : OrderData A} {f g : A → ℝ}

/-- Finite products are used only at lists with pairwise distinct indices.
The two maps in `slices` come from positive square roots of complementary
effects. The laws are identities on elements, independent of any state. -/
structure TensorEffects (S : OrderData A) (ι : Type) where
  E : ι → Type
  loc : ∀ i, E i → A
  word : List (Σ i, E i) → A
  empty : word [] = S.unit
  unit_pos : S.unit ∈ S.pos
  effect : ∀ i e, loc i e ∈ S.pos ∧ S.unit - loc i e ∈ S.pos
  slices : ∀ w, (w.map Sigma.fst).Nodup →
    ∃ P Q : A → A, PositiveMap S S P ∧ PositiveMap S S Q ∧
      P S.unit = word w ∧ P S.unit + Q S.unit = S.unit ∧
      ∀ i, i ∉ w.map Sigma.fst → ∀ e,
        P (loc i e) = word (⟨i, e⟩ :: w) ∧ P (loc i e) + Q (loc i e) = loc i e
  dense : Dense (Submodule.span ℝ {a | ∃ w, (w.map Sigma.fst).Nodup ∧ word w = a} : Set A)
  continuous : ∀ f, S.State f → Continuous f

namespace TensorEffects

variable (d : TensorEffects S ι)

def marginal (i : ι) (f : A → ℝ) : d.E i → ℝ := fun e => f (d.loc i e)

/-- Normalize a positive functional on effects, using f itself when its
weight vanishes. In the latter case the two order bounds give zero. -/
theorem normalize (hf : S.State f) {P : A → A} (hp : PositiveMap S S P) :
    ∃ u, S.State u ∧ ∀ i e, f (P (d.loc i e)) = f (P S.unit) * u (d.loc i e) := by
  rcases (hf.pos _ (hp.pos _ d.unit_pos)).eq_or_lt with hz | ht
  · refine ⟨f, hf, fun i e => ?_⟩
    obtain ⟨ha, hb⟩ := d.effect i e
    have hlo := hf.pos _ (hp.pos _ ha)
    have hhi := hf.pos _ (hp.pos _ hb)
    have he : f (P (S.unit - d.loc i e)) + f (P (d.loc i e)) = f (P S.unit) := by
      rw [← hf.add, ← hp.add, sub_add_cancel]
    rw [← hz, zero_mul]
    linarith
  · refine ⟨fun a => f (P a) / f (P S.unit), ?_, fun i e => (mul_div_cancel₀ _ ht.ne').symm⟩
    constructor
    · intro a b
      rw [hp.add, hf.add, add_div]
    · intro r a
      rw [hp.scale, hf.scale, mul_div_assoc]
    · exact fun a ha => div_nonneg (hf.pos _ (hp.pos _ ha)) ht.le
    · exact div_self ht.ne'

/-- One factor with an extreme marginal splits off from any disjoint tail. -/
theorem factor (hf : S.State f) (i : ι)
    (hi : d.marginal i f ∈ extremePoints ℝ (d.marginal i '' S.states))
    (e : d.E i) (w : List (Σ j, d.E j)) (hw : (w.map Sigma.fst).Nodup)
    (hij : i ∉ w.map Sigma.fst) :
    f (d.word (⟨i, e⟩ :: w)) = d.marginal i f e * f (d.word w) := by
  obtain ⟨P, Q, hP, hQ, hwP, hsum, hslice⟩ := d.slices w hw
  obtain ⟨u, hu, hfu⟩ := d.normalize hf hP
  obtain ⟨v, hv, hfv⟩ := d.normalize hf hQ
  have ht : f (P S.unit) + f (Q S.unit) = 1 := by rw [← hf.add, hsum, hf.unit]
  have hsplit : f (P S.unit) • d.marginal i u + f (Q S.unit) • d.marginal i v =
      d.marginal i f := by
    funext b
    simp only [marginal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hfu, ← hfv, ← hf.add, (hslice i hij b).2]
  rw [← (hslice i hij e).1, hfu, ← hwP, mul_comm]
  rcases (hf.pos _ (hP.pos _ d.unit_pos)).eq_or_lt with h0 | hp
  · simp [← h0]
  rcases (hf.pos _ (hQ.pos _ d.unit_pos)).eq_or_lt with h0 | hq
  · rw [← h0, zero_smul, add_zero] at hsplit
    rw [← h0, add_zero] at ht
    rw [ht, one_smul] at hsplit
    rw [← hsplit]
    rfl
  have he := (mem_extremePoints_iff_left.mp hi).2 _
    ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨_, _, hp, hq, ht, hsplit⟩
  rw [← he]
  rfl

/-- The finite-product formula for a state with extreme marginals. -/
theorem word_eval (hf : S.State f)
    (h : ∀ i, d.marginal i f ∈ extremePoints ℝ (d.marginal i '' S.states))
    (w : List (Σ i, d.E i)) (hw : (w.map Sigma.fst).Nodup) :
    f (d.word w) = (w.map fun p => d.marginal p.1 f p.2).prod := by
  induction w with
  | nil => simp [d.empty, hf.unit]
  | cons p w ih =>
    obtain ⟨hij, htail⟩ := List.nodup_cons.mp hw
    rw [List.map_cons, List.prod_cons, d.factor hf p.1 (h p.1) p.2 w htail hij, ih htail]

/-- Density of finite products gives equality of any two states with the
same extreme marginals. -/
theorem unique (hf : S.State f) (hg : S.State g)
    (h : ∀ i, d.marginal i f ∈ extremePoints ℝ (d.marginal i '' S.states))
    (he : ∀ i, d.marginal i g = d.marginal i f) : g = f := by
  let F : A →L[ℝ] ℝ :=
    { toFun := f, map_add' := hf.add, map_smul' := hf.scale, cont := d.continuous f hf }
  let G : A →L[ℝ] ℝ :=
    { toFun := g, map_add' := hg.add, map_smul' := hg.scale, cont := d.continuous g hg }
  have hG : ∀ i, d.marginal i g ∈ extremePoints ℝ (d.marginal i '' S.states) :=
    fun i => (he i).symm ▸ h i
  have hGF : G = F := by
    apply ContinuousLinearMap.ext_on d.dense
    rintro _ ⟨w, hw, rfl⟩
    change g (d.word w) = f (d.word w)
    rw [d.word_eval hg hG w hw, d.word_eval hf h w hw]
    simp only [he]
  exact congrArg (fun F : A →L[ℝ] ℝ => ⇑F) hGF

end TensorEffects

/-- Purity of a tensor state follows from purity of every marginal. -/
theorem tensor_pure (d : TensorEffects S ι) {f : A → ℝ} (hf : S.State f)
    (h : ∀ i, d.marginal i f ∈ extremePoints ℝ (d.marginal i '' S.states)) :
    S.Pure f := by
  refine mem_extremePoints_iff_left.mpr ⟨hf, ?_⟩
  rintro g hg l hl ⟨a, b, ha, hb, hab, he⟩
  apply d.unique hf hg h
  intro i
  apply (mem_extremePoints_iff_left.mp (h i)).2 _
    ⟨g, hg, rfl⟩ _ ⟨l, hl, rfl⟩
  exact ⟨a, b, ha, hb, hab, congrArg (d.marginal i) he⟩

end Kaplansky
