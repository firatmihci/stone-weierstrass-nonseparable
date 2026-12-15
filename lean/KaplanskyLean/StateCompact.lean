module

public import KaplanskyLean.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Compactness of the state space

Only the order-unit bound and the pointwise state equations are required.
The space of all real-valued functions carries the product topology.
-/
@[expose] public section

open Set

namespace Kaplansky.OrderData

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Applying positivity to both signs proves the norm bound for states. -/
theorem state_bound (S : OrderData A) (h : ∀ a, ‖a‖ • S.unit - a ∈ S.pos) :
    ∀ f, S.State f → ∀ a, |f a| ≤ ‖a‖ := by
  intro f hf a
  have upper (b : A) : f b ≤ ‖b‖ := by
    have hp := hf.pos _ (h b)
    rw [hf.sub, hf.scale, hf.unit, mul_one] at hp
    exact sub_nonneg.mp hp
  have hn := upper (-a)
  have he := hf.scale (-1) a
  rw [neg_one_smul, neg_one_mul] at he
  rw [he, norm_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, upper a⟩

/-- The equations and inequalities defining a state are closed constraints
on finitely many evaluations at a time. -/
theorem closed_states (S : OrderData A) : IsClosed S.states := by
  apply isClosed_of_closure_subset
  intro f hf
  have ev (a : A) : Continuous (fun g : A → ℝ ↦ g a) := continuous_apply a
  constructor
  · intro a b
    exact closure_minimal (fun g hg ↦ (show S.State g from hg).add a b)
      (isClosed_eq (ev (a + b)) ((ev a).add (ev b))) hf
  · intro r a
    exact closure_minimal (fun g hg ↦ (show S.State g from hg).scale r a)
      (isClosed_eq (ev (r • a)) (continuous_const.mul (ev a))) hf
  · intro a ha
    exact closure_minimal (fun g hg ↦ (show S.State g from hg).pos a ha)
      (isClosed_le continuous_const (ev a)) hf
  · exact closure_minimal (fun g hg ↦ (show S.State g from hg).unit)
      (isClosed_eq (ev S.unit) continuous_const) hf

/-- The closed state space lies in a compact product of real intervals.
This argument imposes no separability or countability assumption on A. -/
theorem compact_states (S : OrderData A)
    (bound : ∀ f, S.State f → ∀ a, |f a| ≤ ‖a‖) : IsCompact S.states := by
  have hc : IsCompact (univ.pi fun a : A ↦ Icc (-‖a‖) ‖a‖) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hc.of_isClosed_subset S.closed_states fun f hf a _ ↦ abs_le.mp (bound f hf a)

end Kaplansky.OrderData
