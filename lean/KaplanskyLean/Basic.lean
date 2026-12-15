module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith

/-!
# States and unique extension on the selfadjoint part

Selfadjoint parts are real spaces. A normalized positive functional on this
space has a unique complex-linear extension. In particular equality here
tests the whole complex state. The ambient topology on functionals is
pointwise convergence. No topology is imposed on a test set B.
-/
@[expose] public section

open Set Filter Topology

namespace Kaplansky

/-- Distinguished order unit and positive cone. -/
structure OrderData (A : Type) where
  unit : A
  pos : Set A

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

structure PositiveMap (S : OrderData A) (T : OrderData Q) (f : A → Q) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  scale : ∀ (r : ℝ) a, f (r • a) = r • f a
  pos : ∀ a ∈ S.pos, f a ∈ T.pos

structure OrderData.State (S : OrderData A) (f : A → ℝ) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  scale : ∀ (r : ℝ) a, f (r • a) = r * f a
  pos : ∀ a ∈ S.pos, 0 ≤ f a
  unit : f S.unit = 1

def OrderData.states (S : OrderData A) : Set (A → ℝ) := {f | S.State f}

def OrderData.Pure (S : OrderData A) (f : A → ℝ) : Prop :=
  f ∈ extremePoints ℝ S.states

def Separates (B : Set A) (P : (A → ℝ) → Prop) : Prop :=
  ∀ ⦃f g⦄, P f → P g → EqOn f g B → f = g

def UniqueExtension (S : OrderData A) (B : Set A) : Prop :=
  ∀ ⦃f g⦄, S.Pure f → S.State g → EqOn f g B → f = g

variable {S : OrderData A} {T : OrderData Q} {B : Set A}

lemma OrderData.State.sub {f : A → ℝ} (h : S.State f) (a b : A) :
    f (a - b) = f a - f b := by
  have hn := h.scale (-1) b
  simp only [neg_one_smul, neg_one_mul] at hn
  rw [sub_eq_add_neg, h.add, hn, sub_eq_add_neg]

lemma OrderData.State.pull {χ : Q → ℝ} {f : A → Q}
    (h : T.State χ) (hf : PositiveMap S T f) (hu : f S.unit = T.unit) :
    S.State (χ ∘ f) where
  add a b := by simp only [Function.comp_apply, hf.add, h.add]
  scale r a := by simp only [Function.comp_apply, hf.scale, h.scale]
  pos a ha := h.pos _ (hf.pos a ha)
  unit := by simp only [Function.comp_apply, hu, h.unit]

lemma OrderData.convex_states (S : OrderData A) : Convex ℝ S.states := by
  intro f hf g hg a b ha hb hab
  change S.State f at hf
  change S.State g at hg
  constructor
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.add, hg.add]
    ring
  · intro r x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.scale, hg.scale]
    ring
  · intro x hx
    exact add_nonneg (mul_nonneg ha (hf.pos x hx)) (mul_nonneg hb (hg.pos x hx))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.unit, hg.unit, mul_one, hab]

def restrictTo (B : Set A) (f : A → ℝ) : B → ℝ := fun x => f x

/-- The operator-theoretic data used in §3 for a fixed pure GNS state.
V indexes unit vectors. The last field supplies two orthogonal vectors
from a reducing projection, with the mixed matrix coefficient zero on B.
The two mixed unit vectors have already been normalized. -/
structure VectorFacts (S : OrderData A) (B : Set A) (f : A → ℝ) where
  V : Type
  eval : V → A → ℝ
  orth : V → V → Prop
  plus : V → V → V
  minus : V → V → V
  cross : V → V → A → ℝ
  irred : Prop
  vector_pure : ∀ v, S.Pure (eval v)
  distinguish : ∀ v w, orth v w → eval v ≠ eval w
  mixed_orth : ∀ v w, orth v w → orth (plus v w) (minus v w)
  polarization : ∀ v w, orth v w → ∀ a,
    eval (plus v w) a - eval (minus v w) a = 2 * cross v w a
  reducing : ¬ irred → ∃ v w, orth v w ∧ ∀ a ∈ B, cross v w a = 0
  restricted_vector : irred → restrictTo B f ∈ extremePoints ℝ (restrictTo B '' S.states)

/-- §3(1). The two vector states of the orthogonal sums cannot coincide. -/
theorem restriction_pure {f : A → ℝ} (h : VectorFacts S B f)
    (sep : Separates B S.Pure) :
    restrictTo B f ∈ extremePoints ℝ (restrictTo B '' S.states) := by
  apply h.restricted_vector
  by_contra hr
  obtain ⟨v,w,ho,hz⟩ := h.reducing hr
  apply h.distinguish _ _ (h.mixed_orth _ _ ho)
  apply sep (h.vector_pure _) (h.vector_pure _)
  intro a ha
  exact sub_eq_zero.mp (by rw [h.polarization _ _ ho, hz a ha, mul_zero])

/-- §3(2). The restriction fibre is a compact face. Krein–Milman and
separation make its convex generating set a subset of a singleton. -/
theorem unique_extension (hcompact : IsCompact S.states)
    (hv : ∀ f, S.Pure f → Nonempty (VectorFacts S B f))
    (sep : Separates B S.Pure) : UniqueExtension S B := by
  intro f g hf hg he
  obtain ⟨v⟩ := hv f hf
  have hp := restriction_pure v sep
  let F := S.states ∩ {z | restrictTo B z = restrictTo B f}
  have face : IsExtreme ℝ S.states F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx, (mem_extremePoints_iff_left.mp hp).2 _ ⟨_, hx, rfl⟩ _ ⟨_, hy, rfl⟩ ?_⟩
    exact ⟨a,b,ha,hb,hab,hz.2⟩
  have hc : IsCompact F := by
    have hr : Continuous (restrictTo B) :=
      continuous_pi fun b => continuous_apply b.val
    exact hcompact.inter_right (isClosed_eq hr continuous_const)
  have hcv : Convex ℝ F := by
    apply S.convex_states.inter
    intro x hx y hy a b _ _ hab
    change restrictTo B x = restrictTo B f at hx
    change restrictTo B y = restrictTo B f at hy
    change a • restrictTo B x + b • restrictTo B y = restrictTo B f
    rw [hx, hy, ← add_smul, hab, one_smul]
  have sub : extremePoints ℝ F ⊆ {f} := by
    intro z hz
    have hr : restrictTo B z = restrictTo B f := (extremePoints_subset hz).2
    exact sep (face.extremePoints_subset_extremePoints hz) hf (fun a ha => congrFun hr ⟨a,ha⟩)
  have hsub : F ⊆ {f} := by
    rw [← closure_convexHull_extremePoints hc hcv]
    exact closure_minimal (convexHull_min sub (convex_singleton f)) isClosed_singleton
  exact (show g = f from hsub ⟨hg, funext fun a => (he a.property).symm⟩).symm

end Kaplansky
