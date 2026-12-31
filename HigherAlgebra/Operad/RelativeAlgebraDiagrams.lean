module

public import HigherAlgebra.Operad.RelativeAlgebras
import HigherToposTheory.Chapter5.LocalObjectLimits
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Families of relative algebras

A diagram of algebras over an ∞-operad corresponds to a family over the base whose
restrictions at vertices are maps of ∞-operads. The parameter is the second factor,
so the result can be used directly in either relative slice (HA 2.2.2.3, p. 201).
The equivalences use the concrete full subcomplex and require no fibration hypothesis.
Only the sections at individual vertices have to preserve inert edges.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {O X K L : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : X ⟶ O)

private theorem curry_section_iff (f : O ⊗ K ⟶ X) :
    curry f ≫ (ihom O).map q = stdSimplex.isTerminalObj₀.from K ≫
      functionSpaceDiagramPoint (𝟙 O) ↔ f ≫ q = fst O K := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_right, uncurry_curry]
  rw [show stdSimplex.isTerminalObj₀.from K = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
    stdSimplex.isTerminalObj₀.hom_ext _ _, uncurry_functionSpaceDiagramPoint, Category.comp_id]

public section

/-- Vertices of the relative algebra simplicial set are precisely the operadic sections. -/
def algebraSectionEquiv :
    (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u}) _⦋0⦌ ≃
      { s : O ⟶ X // s ≫ q = 𝟙 O ∧ IsOperadMap r (q ≫ r) s } := by
  let Q := IsOperadMap ((𝟙 O) ≫ r) (q ≫ r)
  let e := HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q)
  refine Equiv.ofBijective (fun t ↦ ⟨(e t.val).left, Over.w _, ?_⟩) ⟨?_, ?_⟩
  · have h := prop_of_mapsOverSubcomplex (a := 𝟙 O) (p := q) (Q := Q) t
    have hQ := (congrArg Q (functionSpaceVertexEquiv_symm_mapsOverInclusion
      (a := 𝟙 O) (p := q) (Q := Q) t)).mp h
    simpa only [Q, Category.id_comp] using hQ
  · intro t t' h
    apply Subtype.ext
    apply e.injective
    exact Over.OverMorphism.ext (congrArg Subtype.val h)
  · intro s
    have hs : Q s.val := by simpa only [Q, Category.id_comp] using s.property.2
    obtain ⟨t, _, ht⟩ := exists_mapsOverInclusion_app_eq (Q := Q) s.val s.property.1 hs
    exact ⟨t, Subtype.ext ht⟩

/-- Diagrams of relative algebras classify maps over the base with operadic sections. -/
def algebraDiagramEquiv (K : SSet.{u}) :
    (K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u})) ≃
      { f : Over.mk (fst O K) ⟶ Over.mk q // ∀ k : K _⦋0⦌,
        IsOperadMap r (q ≫ r) (lift (𝟙 O) (SSet.const k) ≫ f.left) } := by
  unfold relativeAlgebraSubcomplex
  let ι : (mapsOverSubcomplex (𝟙 O) q (IsOperadMap ((𝟙 O) ≫ r) (q ≫ r)) : SSet.{u}) ⟶
      (ihom O).obj X := mapsOverInclusion (𝟙 O) q (IsOperadMap ((𝟙 O) ≫ r) (q ≫ r))
  refine Equiv.ofBijective (fun p ↦ ⟨Over.homMk (uncurry (p ≫ ι)) ?_, ?_⟩) ⟨?_, ?_⟩
  · apply (curry_section_iff q _).1
    change curry (uncurry (p ≫ ι)) ≫ (ihom O).map q = _
    dsimp only [ι]
    rw [curry_uncurry, Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (p ≫ _) (stdSimplex.isTerminalObj₀.from K)]
  · intro k
    conv => arg 1; rw [← Category.id_comp r]
    change IsOperadMap _ _ (_ ≫ uncurry (p ≫ ι))
    rw [← functionSpaceVertexEquiv_symm_app]
    exact prop_of_mapsOverSubcomplex (p.app _ k)
  · intro p p' h
    apply (cancel_mono ι).1
    apply uncurry_injective
    exact congrArg (fun x ↦ x.val.left) h
  · intro f
    obtain ⟨p, hp⟩ := exists_comp_mapsOverInclusion (Q := IsOperadMap ((𝟙 O) ≫ r) (q ≫ r))
      (curry f.val.left) ((curry_section_iff q _).2 (Over.w f.val)) (fun k ↦ by
        rw [functionSpaceVertexEquiv_symm_app, uncurry_curry]
        simpa only [Category.id_comp] using f.property k)
    refine ⟨p, Subtype.ext (Over.OverMorphism.ext ?_)⟩
    change uncurry (p ≫ ι) = f.val.left
    rw [show p ≫ ι = _ from hp, uncurry_curry]

/-- Restricting the family to a vertex recovers the actual underlying algebra section. -/
theorem algebraDiagramEquiv_vertex (p : K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u}))
    (k : K _⦋0⦌) :
    lift (𝟙 O) (SSet.const k) ≫ (algebraDiagramEquiv r q K p).val.left =
      (algebraSectionEquiv r q (p.app (op ⦋0⦌) k)).val := by
  let Q := IsOperadMap ((𝟙 O) ≫ r) (q ≫ r)
  change lift (𝟙 O) (SSet.const k) ≫ uncurry (p ≫ mapsOverInclusion (𝟙 O) q Q) = _
  rw [← functionSpaceVertexEquiv_symm_app]
  exact functionSpaceVertexEquiv_symm_mapsOverInclusion (a := 𝟙 O) (p := q) (Q := Q) (p.app _ k)

/-- Pulling a diagram back along a parameter map precomposes its family in the second factor. -/
theorem algebraDiagramEquiv_precomp (p : K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u}))
    (g : L ⟶ K) :
    (algebraDiagramEquiv r q L (g ≫ p)).val.left =
      O ◁ g ≫ (algebraDiagramEquiv r q K p).val.left := by
  let Q := IsOperadMap ((𝟙 O) ≫ r) (q ≫ r)
  unfold relativeAlgebraSubcomplex at p
  change uncurry ((g ≫ p) ≫ mapsOverInclusion (𝟙 O) q Q) =
    O ◁ g ≫ uncurry (p ≫ mapsOverInclusion (𝟙 O) q Q)
  rw [Category.assoc, uncurry_natural_left]

/-- For a single algebra the family is its section after projection to the base. -/
theorem algebraDiagramEquiv_point (p : Δ[0] ⟶ (relativeAlgebraSubcomplex r (𝟙 O) q : SSet.{u})) :
    (algebraDiagramEquiv r q Δ[0] p).val.left =
      fst O Δ[0] ≫ (algebraSectionEquiv r q (SSet.yonedaEquiv p)).val := by
  have h := algebraDiagramEquiv_vertex r q p (stdSimplex.obj₀Equiv.symm 0)
  have e : fst O Δ[0] ≫ lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h' := congrArg (fun f : O ⟶ X ↦ fst O Δ[0] ≫ f) h
  dsimp only at h'
  rw [← Category.assoc, e, Category.id_comp] at h'
  rw [show stdSimplex.obj₀Equiv.symm 0 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) from
    stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega)] at h'
  exact h'

end

end

end HigherAlgebra.Operad
