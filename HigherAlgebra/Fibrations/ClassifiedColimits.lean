module

public import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherAlgebra.Fibrations.ClassifiedFibers
import HigherAlgebra.Fibrations.FiberMaps
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors

/-!
# Classifiers of fibrations with colimits

Let `q` be a coCartesian fibration that is classified by a functor `χ` to `Cat_∞`. We show that `χ`
takes its values in the categories with colimits of given shapes, and the functors that preserve
them, if and only if the fibers of `q` have these colimits and the transport functors preserve them.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- The preservation of colimits is invariant under equivalence of functors. -/
theorem preservesColimitsIndexedBy_iff_of_areEquivalentFunctors {𝒦 : ObjectProperty SSet.{u}}
    {A B A' B' : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory]
    [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    PreservesColimitsIndexedBy 𝒦 f ↔ PreservesColimitsIndexedBy 𝒦 f' := by
  have key {A B A' B' : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory]
      [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f')
      (hf' : PreservesColimitsIndexedBy 𝒦 f') : PreservesColimitsIndexedBy 𝒦 f := by
    obtain ⟨a, b, ha, hb, hab⟩ := h
    intro K hK c hc
    have h := ((PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 ha).comp
      hf').of_areHomotopic hab.symm hK c hc
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hb _).1
      ((congrArg (IsColimitDiagram (K := K)) (Category.assoc c f b)).mpr h)
  exact ⟨key h.symm, key h⟩

/-- Let `χ` classify the coCartesian fibration `q`. Then the transport functor of `q` along an edge
is equivalent to the functor that `χ` assigns to the edge. The theorem
`ClassifiesCocartesianFibration.areEquivalentFunctors` is the corresponding statement for a functor
that is associated to the base change of `q` to the interval; here the functor is given by a
cylinder in `X`. -/
theorem areEquivalentFunctors_of_classifiesCocartesianFibration {X S : SSet.{u}} [S.Quasicategory]
    {q : X ⟶ S} {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) {s t : S _⦋0⦌} {g : Edge s t}
    {F : strictFiber q s ⟶ strictFiber q t} {H : strictFiber q s ⊗ Δ[1] ⟶ X}
    (hF : IsEdgeTransport q g F H) {C D : SmallQuasicategory.{u}} {f : C.1 ⟶ D.1}
    (hf : classifierEdge χ (SSet.yonedaEquiv.symm g.edge) = catInfinityEdgeOf f) :
    AreEquivalentFunctors F f := by
  obtain ⟨Ψ, hΨ, hT⟩ := exists_canonicalFiberEquivalences hχ
  have hf' : χ.app (op ⦋1⦌) (ULift.up g.edge) = SSet.yonedaEquiv (catInfinityEdgeOf f) :=
    (congrArg (fun x ↦ χ.app (op ⦋1⦌) (ULift.up x))
      (Equiv.apply_symm_apply SSet.yonedaEquiv g.edge)).symm.trans (congrArg SSet.yonedaEquiv hf)
  have := quasicategory_fiber hχ.1
  have (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2
  obtain ⟨h₀, h₁⟩ := vertexEquiv_of_edge g hf'
  exact .symm ⟨_, _, hΨ s C h₀, hΨ t D h₁, (hT g hF f hf' h₀ h₁).symm⟩

/-- Let `χ` classify the coCartesian fibration `q`. Then `χ` takes its values in the subcategory of
categories with colimits indexed by `𝒦` if and only if the fibers of `q` have these colimits and
the transport functors of `q` preserve them. -/
theorem range_le_colimitPreservingSubcategory_iff {X S : SSet.{u}} [S.Quasicategory] {q : X ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) (𝒦 : ObjectProperty SSet.{u}) :
    Subcomplex.range χ ≤ colimitPreservingSubcategory 𝒦 ↔
      (∀ s, AdmitsColimitsIndexedBy 𝒦 (strictFiber q s)) ∧
        ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
          ⦃H : strictFiber q s ⊗ Δ[1] ⟶ X⦄, IsEdgeTransport q g F H →
            PreservesColimitsIndexedBy 𝒦 F := by
  rw [range_le_catInfinitySubcategory_iff]
  have := quasicategory_fiber hχ.1
  have (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2
  have hA (s : S _⦋0⦌) : AdmitsColimitsIndexedBy 𝒦 (strictFiber q s) ↔
      AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).1 := by
    obtain ⟨e, he⟩ := hχ.exists_fiber_equivalence s
    obtain ⟨_, h₁, h₂⟩ :=
      (categoricalEquivalences_iff_exists_inverse _).1 he.categoricalEquivalences
    exact ⟨.of_categoricalEquivalences ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨_, h₂, h₁⟩), .of_categoricalEquivalences he.categoricalEquivalences⟩
  have hE {s t : S _⦋0⦌} (g : Edge s t) {F : strictFiber q s ⟶ strictFiber q t}
      {H : strictFiber q s ⊗ Δ[1] ⟶ X} (hF : IsEdgeTransport q g F H) :
      catInfinity.EdgeSatisfies (fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
        (classifierEdge χ (SSet.yonedaEquiv.symm g.edge)) ↔ PreservesColimitsIndexedBy 𝒦 F := by
    obtain ⟨f, hf⟩ := exists_eq_catInfinityEdgeOf
      (classifierEdge χ (SSet.yonedaEquiv.symm g.edge)) rfl rfl
    rw [hf, catInfinity.edgeSatisfies_iff, Equiv.apply_symm_apply]
    exact (preservesColimitsIndexedBy_iff_of_areEquivalentFunctors
      (areEquivalentFunctors_of_classifiesCocartesianFibration hχ hF hf)).symm
  refine and_congr ⟨fun h s ↦ (hA s).2 (h _), fun h s ↦ (hA s.down).1 (h _)⟩
    ⟨fun h s t g F H hF ↦ (hE g hF).1 (h _), fun h e ↦ ?_⟩
  let g := Edge.mk' (SSet.yonedaEquiv e).down
  obtain ⟨F, H, hF⟩ := exists_isEdgeTransport hχ.1 g
  have he : e = (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.yonedaEquiv.symm g.edge) :=
    SSet.yonedaEquiv.injective
      (congrArg ULift.up (Equiv.apply_symm_apply SSet.yonedaEquiv g.edge)).symm
  rw [he]
  exact (hE g hF).2 (h g hF)

end HigherAlgebra.Fibrations
