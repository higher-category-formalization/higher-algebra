module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherAlgebra.Operad.TrivialOperad
public import HigherAlgebra.Operad.UnderlyingCategoryFunctor
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.Operad.UnderlyingCategoryAdjoint
import HigherAlgebra.Operad.UnderlyingMarked
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresentableSubcategories

/-!
# The unit of the free ∞-operad on an ∞-category

Let `L` be a left adjoint of the functor that sends an ∞-operad to its underlying ∞-category, and
let `η` be a unit. For an ∞-category `C` the unit is a functor from `C` to the underlying ∞-category
of the ∞-operad `L C`. Equivalently, it is a map from the constant marked simplicial set of `C` over
`⟨1⟩` to the marked simplicial set of `L C`. This file shows that this map is a weak equivalence
(`exists_weakEquivalence_of_isUnit`). So `L C` is a fibrant replacement of the constant object.

The left adjoint is fully faithful, so the unit is an equivalence of ∞-categories, and `L C` is an
∞-operad over the trivial ∞-operad. For such an ∞-operad the inclusion of the fiber over `⟨1⟩` is a
weak equivalence (`simplicialGeometricWeakEquivalences_precomp_constHomEquiv_symm`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation CoherentNerveEdge IsQuasicategoryLeftAdjoint
  MarkedSSet SmallQuasicategory catInfinity catInfinitySimplicial coherentNerveVertexEquiv
  simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmallInfinityOperad

/-- Let `P` be an ∞-operad over the trivial ∞-operad, and let `v` be a categorical equivalence from
an ∞-category `C` to the underlying ∞-category of `P`. The map from the constant object of `C`, with
its equivalences marked, to `P` induces weak homotopy equivalences on the mapping spaces into all
∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_constHomEquiv_symm (P : SmallInfinityOperad.{u})
    (hP : ∃ s, s ≫ trivialOperad.{u} = P.1.2) {C : SSet.{u}} [C.Quasicategory]
    (v : equivalenceMarking C ⟶ fiberObj vertexOne P.preoperad)
    (hv : SSet.categoricalEquivalences v.hom) {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) : simplicialGeometricWeakEquivalences (precomp
      ((constHomEquiv (const_mem_inertEdges vertexOne) _ P.preoperad).symm v) Z) := by
  let F := const (const_mem_inertEdges vertexOne.{u})
  let f : MarkedSSet.flat.obj P.underlying.1 ⟶ fiberObj vertexOne P.preoperad :=
    (flatHomEquiv _ _).symm (𝟙 _)
  let i := (constHomEquiv (const_mem_inertEdges vertexOne) _ P.preoperad).symm f
  have hi := simplicialGeometricWeakEquivalences_precomp_fiberι P hP i (Category.id_comp _) hZ
  have h₁ := (forall_isMarkedOperad_precomp_const_iff (flatToEquivalenceMarking C)).2
    (absoluteCartesianEquivalences_flatToEquivalenceMarking C) Z hZ
  have h₂ := (forall_isMarkedOperad_precomp_const_iff (MarkedSSet.flat.map v.hom)).2
    (absoluteCartesianEquivalences_flat_map v.hom hv) Z hZ
  have h : F.map (flatToEquivalenceMarking C) ≫
      (constHomEquiv (const_mem_inertEdges vertexOne) _ P.preoperad).symm v =
        F.map (MarkedSSet.flat.map v.hom) ≫ i :=
    MarkedOver.hom_ext ((Category.id_comp _).trans
      (congrArg (v.hom ≫ ·) (Category.id_comp (fiberι vertexOne P.preoperad)).symm))
  have h₃ := congrArg (precomp · Z) h
  simp only [precomp_comp] at h₃
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [HigherToposTheory.simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  refine simplicialGeometricWeakEquivalences.of_postcomp _ _ h₁ ?_
  rw [h₃]
  exact MorphismProperty.comp_mem _ _ _ hi h₂

/-- Let `L` be a left adjoint of the functor of underlying ∞-categories with unit `η`. For every
∞-category `C` the unit `C ⟶ (L C).underlying` corresponds to a map from the constant object of `C`,
with its equivalences marked, to the ∞-operad `L C`. This map induces weak homotopy equivalences on
the mapping spaces into all ∞-operads. -/
theorem exists_weakEquivalence_of_isUnit
    {L : catInfinity.{u} ⟶ simplicialNerveFunctor.obj simplicialCategory.{u}}
    (η : AdjunctionUnitTransformation L (simplicialNerveFunctor.map underlyingFunctor.{u}))
    (hη : η.IsUnit) (x : catInfinity.{u} _⦋0⦌) :
    let C : SmallQuasicategory.{u} := catInfinity.vertexEquiv x
    let P : SmallInfinityOperad.{u} :=
      coherentNerveVertexEquiv simplicialCategory.{u} (L.app (op ⦋0⦌) x)
    ∃ w : (const (const_mem_inertEdges vertexOne)).obj (equivalenceMarking C.1) ⟶ P.preoperad,
      (∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp w Z)) ∧
        SSet.yonedaEquiv.symm (η.component x).edge =
          ((catInfinity.edgeEquiv C P.underlying).symm
            ((constFiberAdjunction (const_mem_inertEdges vertexOne)).homEquiv _ _ w).hom).val := by
  intro C P
  have (C D : catInfinitySimplicial.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
    catInfinity.kanComplex_hom C D
  have : (simplicialNerveFunctor.obj simplicialCategory.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} simplicialCategory.{u}) _ _
      kanComplex_hom
  have hL : IsQuasicategoryLeftAdjoint L (simplicialNerveFunctor.map underlyingFunctor.{u}) :=
    (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  obtain ⟨hL₁, hL₂⟩ := isFullyFaithful_and_essImage_iff_exists_comp_trivialOperad hL
  -- the unit as a functor from `C` to the underlying ∞-category of `P`
  let c := (η.component x).toCoherentNerveEdge
  let c' : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) P.underlying :=
    ⟨c.val, c.property.1, c.property.2.trans
      (HigherToposTheory.coherentNerveVertexEquiv_naturality underlyingFunctor _)⟩
  let v : C.1 ⟶ P.underlying.1 := catInfinity.edgeEquiv C P.underlying c'
  have hc : ((catInfinity.edgeEquiv C P.underlying).symm v).val =
      SSet.yonedaEquiv.symm (η.component x).edge :=
    congrArg Subtype.val ((catInfinity.edgeEquiv C P.underlying).symm_apply_apply c')
  -- it is an equivalence, because the left adjoint is fully faithful
  have hv : SSet.categoricalEquivalences v := by
    obtain ⟨adj, hadj⟩ := hη.hasPointwiseCounit.exists_adjunction
    have h := (hL.isFullyFaithful_iff_isIso_unit adj).1 hL₁ (HomotopyCategory.mk x)
    have h := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (η.component x)).1 (hadj x ▸ h)
    refine (HigherToposTheory.isIso_homMk_catInfinity_iff_categoricalEquivalences
      (D := P.underlying) v).1 ?_
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 (h.map fun J ↦ J.ofEq
      ((congrArg SSet.yonedaEquiv hc).trans (Equiv.apply_symm_apply _ _)).symm)
  have hP : ∃ s, s ≫ trivialOperad.{u} = P.1.2 :=
    (hL₂ P).1 ⟨HomotopyCategory.mk x, ⟨eqToIso (congrArg HomotopyCategory.mk
      (Equiv.symm_apply_apply (coherentNerveVertexEquiv simplicialCategory.{u}) _).symm)⟩⟩
  let j : equivalenceMarking C.1 ⟶ fiberObj vertexOne P.preoperad :=
    ⟨v, fun {e} he ↦ (P.mem_marked_fiberObj_iff _).2
      (((isEquivalenceEdge_iff_nonempty_invStruct e).1 he).map fun J ↦
        (J.map v).ofEq (SSet.yonedaEquiv_comp e v).symm)⟩
  refine ⟨(constHomEquiv _ _ _).symm j, fun Z hZ ↦
    simplicialGeometricWeakEquivalences_precomp_constHomEquiv_symm P hP j hv hZ, ?_⟩
  rw [constFiberAdjunction_homEquiv, Equiv.apply_symm_apply]
  exact hc.symm

end HigherAlgebra.Operad.SmallInfinityOperad
