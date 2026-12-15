module

public import KaplanskyLean.Recovery
public import KaplanskyLean.CutDensity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Positivity

/-!
# Construction 5.1 and reflection of finite approximations

All maps below are recorded on selfadjoints. The predicates on maps
designate restrictions of completely positive contractions. The matrix
size may vary with the finite test, even in the reflected construction.
-/

@[expose] public section

open Set Filter Topology

namespace Kaplansky

abbrev Mat (k : ℕ) := {m : Matrix (Fin k) (Fin k) ℂ // m.IsHermitian}

variable {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S : OrderData A} {B : Set A} {T : OrderData D} {C : Set D}

/-- Predicates for the two matrix arrows and the extended first arrow.
The composition laws are consequences of positivity and contractivity. -/
structure MatrixMaps (S : OrderData A) (B : Set A) where
  first : ∀ k, (B → Mat k) → Prop
  back : ∀ k, (Mat k → B) → Prop
  full : ∀ k, (A → Mat k) → Prop
  compose_pos : ∀ {k f g}, full k f → back k g →
    PositiveMap S S (fun a => (g (f a)).val)
  compose_bound : ∀ {k f g}, full k f → back k g → ∀ a, ‖(g (f a)).val‖ ≤ ‖a‖
  nonexpanding : ∀ {k f g}, first k f → back k g →
    ∀ b b', dist (g (f b)) (g (f b')) ≤ dist b b'

namespace MatrixMaps

variable (M : MatrixMaps S B)

def Fits (F : Finset B) (δ : ℝ) (k : ℕ) (f : B → Mat k) (g : Mat k → B) : Prop :=
  M.first k f ∧ M.back k g ∧ ∀ b ∈ F, dist (g (f b)) b < δ

/-- Input 2.1, the finite approximation property on this algebra. -/
def CPAP : Prop := ∀ F : Finset B, ∀ δ : ℝ, 0 < δ → ∃ k f g, M.Fits F δ k f g

/-- Input 2.2 restricted to matrix targets and CPC maps on this unital pair. -/
def Arveson : Prop :=
  ∀ k f, M.first k f → ∃ e, M.full k e ∧ ∀ b : B, e b = f b

/-- The common net uses only B, the approximation property and extension.
Its index simultaneously increases the finite test and the precision. -/
theorem common (cp : M.CPAP) (ext : M.Arveson) : Nonempty (CommonNet S B) := by
  classical
  let I := Finset B × ℕ
  let δ := fun i : I => 1 / ((i.2 : ℝ) + 1)
  have step : ∀ i : I, ∃ L : A → A, (∀ a, L a ∈ B) ∧
      PositiveMap S S L ∧ (∀ a, ‖L a‖ ≤ ‖a‖) ∧ ∀ b ∈ i.1, dist (L b) b.val < δ i := by
    intro i
    obtain ⟨k,f,g,hf,hg,h⟩ := cp i.1 (δ i) (by unfold δ; positivity)
    obtain ⟨e,he,hres⟩ := ext k f hf
    refine ⟨fun a => (g (e a)).val, fun a => (g (e a)).property,
      M.compose_pos he hg, M.compose_bound he hg, ?_⟩
    intro b hb
    change dist (g (e b)).val b.val < δ i
    rw [hres b]
    exact h b hb
  choose L hm hp hn hfix using step
  refine ⟨⟨I, atTop, inferInstance, L, hm, hp, hn, ?_⟩⟩
  intro a ha
  let b : B := ⟨a,ha⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({b}, n) : I)] with i hi
  have hle : (n : ℝ) ≤ i.2 := Nat.cast_le.mpr hi.2
  exact (hfix i b (hi.1 (Finset.mem_singleton_self b))).trans_le
    ((one_div_le_one_div_of_le (by positivity) (add_le_add_left hle 1)).trans hn'.le)

/-- Three-error argument on a dense subset. Only rational tolerances
are required for finite tests on named elements. -/
theorem cpap_of_dense (E : Set B) (dense : ∀ b : B, ∀ r : ℝ, 0 < r →
    ∃ e ∈ E, dist b e < r)
    (h : ∀ F : Finset B, (↑F : Set B) ⊆ E → ∀ q : ℚ, 0 < q →
      ∃ k f g, M.Fits F q k f g) : M.CPAP := by
  classical
  intro G ε hε
  obtain ⟨q,hq,hle⟩ := exists_rat_btwn (show 0 < ε/3 by positivity)
  choose e he hd using fun b => dense b q hq
  obtain ⟨k,f,g,hf,hg,hfit⟩ := h (G.image e)
    (by rintro _ hx; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx; exact he b)
    q (Rat.cast_pos.mp hq)
  refine ⟨k,f,g,hf,hg,?_⟩
  intro b hb
  have h1 := (M.nonexpanding hf hg b (e b)).trans_lt (hd b)
  have h2 := hfit _ (Finset.mem_image_of_mem e hb)
  have h3 : dist (e b) b < (q : ℝ) := (dist_comm _ _).trans_lt (hd b)
  linarith only [h1, h2, h3, hle, dist_triangle (g (f b)) (g (f (e b))) b,
    dist_triangle (g (f (e b))) (e b) b]

end MatrixMaps

/-- Witness transfer for matrix maps. Only the values on a finite
Hermitian basis are required to be named. Real coefficients in their
linear combinations need not be in the model. -/
structure CutMaps (M : MatrixMaps S B) (H : MatrixMaps T C) where
  incl : C → B
  iso : Isometry incl
  named : Set C
  metricCut : CutDensity C named
  inModel : ∀ k, (B → Mat k) → (Mat k → B) → Prop
  transfer : ∀ F : Finset C, (↑F : Set C) ⊆ named → ∀ q : ℚ, 0 < q →
    ∀ G : Finset B, (↑G : Set B) = incl '' (F : Set C) →
    (∃ k f g, M.Fits G q k f g) → ∃ k f g, M.Fits G q k f g ∧ inModel k f g
  cutSpace : Submodule ℝ A
  carrier : ∀ b : B, b.val ∈ cutSpace ↔ b ∈ range incl
  basis : ∀ k, Finset (Mat k)
  basis_named : ∀ k f g, inModel k f g → ∀ x ∈ basis k, g x ∈ incl '' named
  span : ∀ k g, M.back k g → ∀ x, (g x).val ∈
    Submodule.span ℝ ((fun y => (g y).val) '' (basis k : Set (Mat k)))
  first_restrict : ∀ k f, M.first k f → H.first k (f ∘ incl)
  back_restrict : ∀ k g (g' : Mat k → C), M.back k g →
    (∀ x, incl (g' x) = g x) → H.back k g'

/-- The second arrow lands in the cut by linearity on a named basis. -/
theorem CutMaps.range_back {M : MatrixMaps S B} {H : MatrixMaps T C}
    (cut : CutMaps M H) {k f g} (hg : M.back k g) (hm : cut.inModel k f g) :
    ∃ g' : Mat k → C, H.back k g' ∧ ∀ x, cut.incl (g' x) = g x := by
  have hall (x) : g x ∈ range cut.incl := by
    rw [← cut.carrier]
    refine Submodule.span_le.mpr ?_ (cut.span k g hg x)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, _, hc⟩ := cut.basis_named k f g hm y hy
    exact (cut.carrier _).mpr ⟨c,hc⟩
  choose g' he using hall
  exact ⟨g',cut.back_restrict k g g' hg he,he⟩

/-- Proposition 10.2, CPAP part. No permanence under arbitrary subalgebras. -/
theorem cut_cpap {M : MatrixMaps S B} {H : MatrixMaps T C}
    (cut : CutMaps M H) (cp : M.CPAP) : H.CPAP := by
  classical
  apply H.cpap_of_dense cut.named cut.metricCut.dense
  intro F hF q hq
  let G := F.image cut.incl
  obtain ⟨k,f,g,⟨hf,hg,hnear⟩,hm⟩ := cut.transfer F hF q hq G
    (Finset.coe_image) (cp G q (Rat.cast_pos.mpr hq))
  obtain ⟨g',hg',hres⟩ := cut.range_back hg hm
  have hf' := cut.first_restrict k f hf
  refine ⟨k,f ∘ cut.incl,g',hf',hg',?_⟩
  intro b hb
  rw [← cut.iso.dist_eq, hres]
  exact hnear _ (Finset.mem_image_of_mem _ hb)

end Kaplansky
