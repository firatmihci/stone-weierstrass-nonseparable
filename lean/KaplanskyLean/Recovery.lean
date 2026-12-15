module

public import KaplanskyLean.Basic

/-!
# Point-ultraweak recovery

The ultraweak topology on Q is pulled back from the coordinates in J.
Q itself keeps its normed-space instance. This avoids identifying the norm
and ultraweak topologies. Only the cyclic vector state has to be a normal
coordinate. General Q states are applied only after the cluster map is fixed.
-/

@[expose] public section

open Set Filter Topology

namespace Kaplansky

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {S : OrderData A} {B : Set A}

/-- The consequences of Construction 5.1 used for recovery. -/
structure CommonNet (S : OrderData A) (B : Set A) where
  I : Type
  l : Filter I
  proper : l.NeBot
  L : I → A → A
  into : ∀ i a, L i a ∈ B
  positive : ∀ i, PositiveMap S S (L i)
  bound : ∀ i a, ‖L i a‖ ≤ ‖a‖
  fixes : ∀ b ∈ B, Tendsto (fun i => L i b) l (𝓝 b)

/-- GNS representation with separating normal real coordinates. The last
two fields encode Banach–Alaoglu and closedness of the bounded positive cone. -/
structure Rep (S : OrderData A) (ω : A → ℝ) where
  Q : Type
  [group : NormedAddCommGroup Q]
  [space : NormedSpace ℝ Q]
  T : OrderData Q
  π : A →L[ℝ] Q
  positive : ∀ a ∈ S.pos, π a ∈ T.pos
  unit : π S.unit = T.unit
  bound : ∀ a, ‖π a‖ ≤ ‖a‖
  J : Type
  test : J → Q →L[ℝ] ℝ
  separate : Function.Injective (fun y j => test j y)
  vector : ∃ j, ∀ a, test j (π a) = ω a
  compact : ∀ r : ℝ, IsCompact ((fun y j => test j y) '' {y | ‖y‖ ≤ r})
  closed_pos : ∀ r : ℝ, IsClosed ((fun y j => test j y) '' {y | ‖y‖ ≤ r ∧ y ∈ T.pos})

attribute [instance] Rep.group Rep.space

namespace Rep

variable {ω : A → ℝ} (R : Rep S ω)

def coords (y : R.Q) : R.J → ℝ := fun j => R.test j y

def norming : Prop :=
  ∀ y : R.Q, ‖y‖ = sSup {r : ℝ | ∃ χ, R.T.State χ ∧ S.Pure (χ ∘ R.π) ∧ r = |χ y|}

def approx (N : CommonNet S B) (i : N.I) (a : A) : R.J → ℝ :=
  R.coords (R.π (N.L i a))

def target (a : A) : R.J → ℝ := R.coords (R.π a)

lemma target_continuous : Continuous R.target :=
  continuous_pi fun j => (R.test j).continuous.comp R.π.continuous

/-- PEN is needed only on the selfadjoint difference. -/
theorem rigid (hpen : R.norming) (hu : S.unit ∈ B) (ue : UniqueExtension S B)
    (Φ : A → R.Q) (hp : PositiveMap S R.T Φ) (hB : EqOn Φ R.π B) :
    Φ = R.π := by
  funext a
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  rw [hpen]
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨χ,hχ,hr,rfl⟩
  have σ := hχ.pull hp ((hB hu).trans R.unit)
  have he := ue hr σ (fun _ hb => congrArg χ (hB hb).symm)
  rw [hχ.sub, show χ (Φ a) = χ (R.π a) from (congrFun he a).symm, sub_self, abs_zero]

private lemma cluster_unique {X I : Type} [TopologicalSpace X] [T2Space X]
    {l : Filter I} {f : I → X} {x y : X}
    (h : MapClusterPt x l f) (hy : Tendsto f l (𝓝 y)) : x = y := by
  have := h.neBot
  exact tendsto_nhds_unique (f := id) (l := 𝓝 x ⊓ map f l)
    (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left (le_trans inf_le_right hy))

/-- Closed equations, positivity and agreement pass to every simultaneous
cluster map. In particular the cluster map is unital even for nonunital Lᵢ. -/
theorem cluster_map (N : CommonNet S B) (Φ : A → R.Q)
    (hc : MapClusterPt (R.coords ∘ Φ) N.l (R.approx N)) :
    PositiveMap S R.T Φ ∧ EqOn Φ R.π B := by
  have hb (i : N.I) (a : A) : ‖R.π (N.L i a)‖ ≤ ‖a‖ :=
    (R.bound _).trans (N.bound i a)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    apply R.separate
    funext j
    change R.test j (Φ (a + b)) = R.test j (Φ a + Φ b)
    rw [map_add]
    have cl : IsClosed {f : A → R.J → ℝ | f (a + b) j = f a j + f b j} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    apply cl.mem_of_mapClusterPt hc
    exact Eventually.of_forall fun i => by
      change R.test j (R.π (N.L i (a + b))) = _ + _
      simp only [(N.positive i).add, map_add, approx, coords]
  · intro r a
    apply R.separate
    funext j
    change R.test j (Φ (r • a)) = R.test j (r • Φ a)
    rw [map_smul]
    have cl : IsClosed {f : A → R.J → ℝ | f (r • a) j = r • f a j} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    apply cl.mem_of_mapClusterPt hc
    exact Eventually.of_forall fun i => by
      change R.test j (R.π (N.L i (r • a))) = r • _
      simp only [(N.positive i).scale, map_smul, approx, coords]
  · intro a ha
    have hc' := hc.continuousAt_comp (continuous_apply a).continuousAt
    obtain ⟨y,⟨_,hy⟩,he⟩ := (R.closed_pos ‖a‖).mem_of_mapClusterPt hc'
      (Eventually.of_forall fun i =>
        ⟨_, ⟨hb i a, R.positive _ ((N.positive i).pos _ ha)⟩, rfl⟩)
    exact (show y = Φ a from R.separate he) ▸ hy
  · intro b hb'
    have hlim := (R.target_continuous.tendsto b).comp (N.fixes b hb')
    exact R.separate (cluster_unique
      (hc.continuousAt_comp (continuous_apply b).continuousAt) hlim)

/-- Theorem 5.2, first assertion. Tychonoff is used before taking a
cluster point. Taking unrelated cluster points for different a would
give no reason for the limit to be linear. -/
theorem ofr (N : CommonNet S B) (hpen : R.norming) (hu : S.unit ∈ B)
    (ue : UniqueExtension S B) : Tendsto (R.approx N) N.l (𝓝 R.target) := by
  have hc := isCompact_univ_pi fun a : A => R.compact ‖a‖
  apply hc.tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun i a _ =>
      ⟨_, (R.bound _).trans (N.bound i a), rfl⟩
  · intro f hf hcf
    choose Φ _ hΦ using fun a => hf a (mem_univ _)
    have he : R.coords ∘ Φ = f := funext hΦ
    rw [← he] at hcf ⊢
    obtain ⟨hp,hB⟩ := R.cluster_map N Φ hcf
    rw [R.rigid hpen hu ue Φ hp hB]
    rfl

/-- With P the relatively ultraweakly closed π(B)'' and π(A) ultraweakly
dense in Q, OFR implies P = Q. Only relative closedness is required. -/
theorem bicommutant_eq (N : CommonNet S B) (hpen : R.norming)
    (hu : S.unit ∈ B) (ue : UniqueExtension S B) (P : Set R.Q)
    (closed : ∃ C : Set (R.J → ℝ), IsClosed C ∧ P = R.coords ⁻¹' C)
    (hB : MapsTo R.π B P) (dense : ∀ y, R.coords y ∈ closure (range R.target)) :
    P = univ := by
  have := N.proper
  obtain ⟨C,hC,rfl⟩ := closed
  have sub : range R.target ⊆ C := by
    rintro _ ⟨a,rfl⟩
    apply hC.mem_of_tendsto (tendsto_pi_nhds.mp (R.ofr N hpen hu ue) a)
    exact Eventually.of_forall fun i => hB (N.into i a)
  exact eq_univ_of_forall fun y => closure_minimal sub hC (dense y)

theorem vector_limit (N : CommonNet S B) (hpen : R.norming) (hu : S.unit ∈ B)
    (ue : UniqueExtension S B) (a : A) : Tendsto (fun i => ω (N.L i a)) N.l (𝓝 (ω a)) := by
  obtain ⟨j,hj⟩ := R.vector
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (R.ofr N hpen hu ue) a) j
  simpa only [approx, target, coords, hj] using h

end Rep

/-- Corollary 5.3. The index filter and the maps themselves are shared. -/
theorem common_net_separation (N : CommonNet S B) (hu : S.unit ∈ B)
    (ue : UniqueExtension S B) {ω τ : A → ℝ} (R : Rep S ω) (U : Rep S τ)
    (hr : R.norming) (hs : U.norming) (hag : EqOn ω τ B) : ω = τ := by
  have := N.proper
  funext a
  exact tendsto_nhds_unique (R.vector_limit N hr hu ue a)
    ((U.vector_limit N hs hu ue a).congr' (Eventually.of_forall fun i => (hag (N.into i a)).symm))

end Kaplansky
