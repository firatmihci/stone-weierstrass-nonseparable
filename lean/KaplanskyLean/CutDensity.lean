module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The metric part of an elementary cut

Here D is the head, C is the cut and `named` consists of the cut points in
the model. Reflection is only for one named point and one rational radius.
-/

@[expose] public section

open Set Metric

namespace Kaplansky

variable {D : Type*} [MetricSpace D]

/-- Data from §8, Lemma 8.3(2) and the existential witness in (3). -/
structure CutDensity (C : Set D) (named : Set C) where
  ambient : Type
  [metric : MetricSpace ambient]
  B : Set ambient
  incl : D → ambient
  iso : Isometry incl
  into : MapsTo incl C B
  namedHead : Set D
  head_dense : Dense namedHead
  reflect : ∀ d ∈ namedHead, ∀ q : ℚ, 0 < q →
    (∃ b ∈ B, dist (incl d) b < q) → ∃ e ∈ named, dist d e.val < q

attribute [instance] CutDensity.metric

namespace CutDensity

variable {C : Set D} {named : Set C}

/-- Lemma 8.3(4). Equality extends from the dense set by continuity. -/
theorem distance (data : CutDensity C named) (hC : C.Nonempty) (d : D) :
    infDist d C = infDist (data.incl d) data.B := by
  have hclosed : IsClosed {x | infDist x C = infDist (data.incl x) data.B} :=
    isClosed_eq (continuous_infDist_pt C) ((continuous_infDist_pt data.B).comp data.iso.continuous)
  refine closure_minimal ?_ hclosed (data.head_dense d)
  intro x hx
  have hB : data.B.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨data.incl c, data.into hc⟩
  apply le_antisymm
  · apply (le_infDist hB).mpr
    intro b hb
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    obtain ⟨e, _, he⟩ := data.reflect x hx q
      (Rat.cast_pos.mp (dist_nonneg.trans_lt hq)) ⟨b, hb, hq⟩
    exact hq'.not_ge ((infDist_le_dist_of_mem e.property).trans he.le)
  · apply (le_infDist hC).mpr
    intro c hc
    exact (infDist_le_dist_of_mem (data.into hc)).trans_eq (data.iso.dist_eq x c)

/-- Lemma 8.3(5). First approximate in the head, then reflect an ambient
witness, using the same rational radius in both estimates. -/
theorem dense (data : CutDensity C named) :
    ∀ c : C, ∀ r : ℝ, 0 < r → ∃ e ∈ named, dist c e < r := by
  intro c r hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (show 0 < r / 2 by positivity)
  obtain ⟨d, hd, hcd⟩ := Metric.mem_closure_iff.mp (data.head_dense c.val) q hq
  have hdc : dist (data.incl d) (data.incl c.val) < (q : ℝ) := by
    rwa [data.iso.dist_eq, dist_comm]
  obtain ⟨e, he, hde⟩ := data.reflect d hd q (Rat.cast_pos.mp hq)
    ⟨data.incl c.val, data.into c.property, hdc⟩
  refine ⟨e, he, ?_⟩
  change dist c.val e.val < r
  exact (dist_triangle _ d _).trans_lt (by linarith only [hcd, hde, hqr])

end CutDensity
end Kaplansky
