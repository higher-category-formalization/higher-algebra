module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

/-!
# Higher Algebra, Definition 4.8.1.1

The collection of allowed shapes is a predicate on simplicial sets. The
subcategory of `Cat∞` is cut out by the vertex condition of admitting colimits
of those shapes and the edge condition of preserving them. Its comparison is
over the ambient `Cat∞`, using the literal inclusion of the coherent nerve
whose objects are `ColimitQuasicategory` and whose mapping complexes are
`colimitPreservingHom`.
-/

open CategoryTheory HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint

universe u

/-- The vertex-and-edge subcomplex is a quasicategory and is the coherent
nerve of the simplicial category of categories admitting the prescribed
colimits and functors preserving them, compatibly with the ambient inclusion. -/
@[expose] public def HASpec.colimitPreservingSubcategory : Prop :=
  ∀ 𝒦 : ObjectProperty SSet.{u},
    let C := catInfinitySubcategory
      (fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
      (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
    ∃ e : simplicialNerveFunctor.obj (catInfinityColimitSimplicial 𝒦) ≅ (C : SSet.{u + 1}),
      e.hom ≫ C.ι = catInfinityColimitToCatInfinity 𝒦 ∧
        (C : SSet.{u + 1}).Quasicategory
