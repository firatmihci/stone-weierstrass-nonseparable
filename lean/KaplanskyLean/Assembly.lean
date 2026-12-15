module

public import KaplanskyLean.Blocks
public import KaplanskyLean.Clustering
public import KaplanskyLean.Approximation
public import KaplanskyLean.Lifting

/-!
# Conditional assembly of the unital theorem

A cut supplies the ambient and head maps, the state-space and tensor
presentations, and the reflection witnesses. No step asks for an agreeing
pair on the ambient algebra, or for a norming family in either algebra.
-/

@[expose] public section

open Set

namespace Kaplansky

variable {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S : OrderData A} {B : Set A} {C : Set D}

/-- Profiles for two fixed factorial head states. The profile space is
a single product for all tests. No agreement is required of those states
in order to have the data of this structure. -/
structure Profiles (S : OrderData A) (B : Set A) (C : Set D)
    (incl : D → A) (φ ψ : D → ℝ) where
  ι : Type
  X : ι → Type
  [top : ∀ i, TopologicalSpace (X i)]
  [compact : ∀ i, CompactSpace (X i)]
  ρ : (∀ i, X i × X i) → A → ℝ
  σ : (∀ i, X i × X i) → A → ℝ
  left : ∀ k, ρ k ∘ incl = φ
  right : ∀ k, σ k ∘ incl = ψ
  blocksL : ∀ k, Blocks S (ρ k)
  blocksR : ∀ k, Blocks S (σ k)
  contL : ∀ b : B, Continuous (fun k => ρ k b)
  contR : ∀ b : B, Continuous (fun k => σ k b)
  O : Type
  head : Set O
  Algebra : Type
  [ring : NormedRing Algebra]
  [scalar : NormedSpace ℂ Algebra]
  tail : Finset O → Algebra → Prop
  θ : Bool → Algebra → ℂ
  factor : ∀ z, FactorData head tail (θ z)
  tests : ∀ s : Finset B, ∀ η : ℚ, 0 < η →
    Nonempty (Tests (fun k => restrictTo B (ρ k)) (fun k => restrictTo B (σ k))
      (restrictTo C φ) (restrictTo C ψ) head tail θ s η)

attribute [instance] Profiles.top Profiles.compact Profiles.ring Profiles.scalar

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- BFL in the fixed product, now with FTC discharged. -/
theorem lift_agreement {incl : D → A} {φ ψ : D → ℝ}
    (p : Profiles S B C incl φ ψ) (h : EqOn φ ψ C) :
    ∃ k, EqOn (p.ρ k) (p.σ k) B := by
  obtain ⟨k,hk⟩ := bfl (fun k => restrictTo B (p.ρ k)) (fun k => restrictTo B (p.σ k))
    (restrictTo C φ) (restrictTo C ψ) p.head p.tail p.θ p.contL p.contR
    (fun z => ftc (p.factor z)) (fun c => h c.property) p.tests
  exact ⟨k, fun a ha => hk ⟨a,ha⟩⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Theorem 10.1. BOP is used after compactness, so no closedness of
the class of outer-full states is assumed. -/
theorem fsr (H : AnalysisData S B) (N : CommonNet S B) (hu : S.unit ∈ B)
    (sep : Separates B S.Pure) (incl : D → A) (fact : (D → ℝ) → Prop)
    (profiles : ∀ φ ψ, fact φ → fact ψ → Nonempty (Profiles S B C incl φ ψ)) :
    Separates C fact := by
  intro φ ψ hφ hψ hag
  obtain ⟨p⟩ := profiles _ _ hφ hψ
  obtain ⟨k,hk⟩ := lift_agreement p hag
  have he := H.separates_outer N hu sep
    (bop (p.blocksL k) H.bound) (bop (p.blocksR k) H.bound) hk
  exact (p.left k).symm.trans ((congrArg (· ∘ incl) he).trans (p.right k))

/-- Data at a separable head. The embedding is that of the selfadjoint
part. The matrix witness transfer and all finite templates are required
before any state separation or CPAP conclusion at the head. -/
structure Cut (M : MatrixMaps S B) where
  D : Type
  [group : NormedAddCommGroup D]
  [space : NormedSpace ℝ D]
  T : OrderData D
  C : Set D
  incl : D → A
  carrier : C = incl ⁻¹' B
  unit : incl T.unit = S.unit
  convex : Convex ℝ C
  closed : IsClosed C
  maps : MatrixMaps T C
  transfer : CutMaps M maps
  extendsMaps : T.unit ∈ C → maps.Arveson
  analysis : AnalysisData T C
  choquet : Choquet T
  span : StateSpan T
  fact : (D → ℝ) → Prop
  pure_factor : ∀ f, T.Pure f → fact f
  profiles : ∀ φ ψ, fact φ → fact ψ → Nonempty (Profiles S B C incl φ ψ)

attribute [instance] Cut.group Cut.space

/-- The head is recovered using its own CPAP net. -/
theorem cut_full {M : MatrixMaps S B} (H : AnalysisData S B) (cp : M.CPAP)
    (N : CommonNet S B) (hu : S.unit ∈ B) (sep : Separates B S.Pure) (d : Cut M) :
    d.C = univ := by
  have hsep := fsr H N hu sep d.incl d.fact d.profiles
  have hs : Separates d.C d.T.Pure :=
    fun _ _ hp hq => hsep (d.pure_factor _ hp) (d.pure_factor _ hq)
  have hunit : d.T.unit ∈ d.C := by
    rw [d.carrier, mem_preimage, d.unit]
    exact hu
  obtain ⟨L⟩ := d.maps.common (cut_cpap d.transfer cp) (d.extendsMaps hunit)
  exact separable_case d.analysis d.choquet d.span d.convex d.closed hunit L hs

/-- Theorem 1.2, unital assembly. The cut may depend on a single chosen
element. This is the only use here of downward Löwenheim–Skolem. -/
theorem unital {M : MatrixMaps S B} (H : AnalysisData S B)
    (cp : M.CPAP) (ext : M.Arveson) (hu : S.unit ∈ B) (sep : Separates B S.Pure)
    (cuts : ∀ a : A, ∃ d : Cut M, a ∈ range d.incl) : B = univ := by
  obtain ⟨N⟩ := M.common cp ext
  apply eq_univ_of_forall
  intro a
  obtain ⟨d,x,rfl⟩ := cuts a
  have hx : x ∈ d.C := (cut_full H cp N hu sep d).symm ▸ mem_univ x
  rw [d.carrier] at hx
  exact hx

end Kaplansky
