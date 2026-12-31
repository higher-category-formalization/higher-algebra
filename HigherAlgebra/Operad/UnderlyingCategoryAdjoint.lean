module

public import HigherAlgebra.Operad.TrivialOperad
public import HigherAlgebra.Operad.UnderlyingCategoryFunctor
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherAlgebra.Operad.UnderlyingMarked
import HigherAlgebra.SimplicialCategory.FullyFaithfulLeftAdjoint
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

/-!
# Free ∞-operads on ∞-categories

The functor that sends an ∞-operad to its underlying ∞-category has a left adjoint
(`exists_isQuasicategoryLeftAdjoint_underlyingFunctor`). Every left adjoint is fully faithful, and
its essential image consists of the ∞-operads whose structure map factors through the trivial
∞-operad (`isFullyFaithful_and_essImage_iff_exists_comp_trivialOperad`).

Let `P` be an ∞-operad over the trivial ∞-operad. The maps from `P` to an ∞-operad `Q` are given by
their restriction to the fibers over `⟨1⟩`, because the inclusion of the fiber of `P` is a weak
equivalence (`simplicialGeometricWeakEquivalences_underlyingMap`). Every ∞-category is the fiber of
such an ∞-operad. So the criterion of `HigherAlgebra.SimplicialCategory.FullyFaithfulLeftAdjoint`
applies.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver
open HigherAlgebra.SimplicialCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsQuasicategoryLeftAdjoint MarkedSSet SmallQuasicategory catInfinity
  catInfinitySimplicial coherentNerveEdgeEquiv coherentNerveVertexEquiv
  simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmallInfinityOperad

/-- Let `P` be an ∞-operad over the trivial ∞-operad. The inclusion of its fiber over `⟨1⟩`, with
only the degenerate edges marked, induces weak homotopy equivalences on the mapping spaces into all
∞-operads. -/
theorem simplicialGeometricWeakEquivalences_precomp_fiberι (P : SmallInfinityOperad.{u})
    (hP : ∃ s, s ≫ trivialOperad.{u} = P.1.2)
    (i : (const (const_mem_inertEdges vertexOne)).obj (MarkedSSet.flat.obj P.underlying.1) ⟶
      P.preoperad)
    (hi : i.hom.left.hom = fiberι vertexOne P.preoperad) {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) : simplicialGeometricWeakEquivalences (precomp i Z) := by
  obtain ⟨s, hs⟩ := hP
  refine simplicialGeometricWeakEquivalences_precomp_of_isPullback P.isInfinityOperad hs i ?_ hZ
  rw [hi]
  exact (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm (stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Let `P` be an ∞-operad over the trivial ∞-operad. Restriction to the fibers over `⟨1⟩` is a weak
homotopy equivalence from the mapping space of `P` and `Q` to the mapping space of their underlying
∞-categories. -/
theorem simplicialGeometricWeakEquivalences_underlyingMap (P Q : SmallInfinityOperad.{u})
    (hP : ∃ s, s ≫ trivialOperad.{u} = P.1.2) :
    simplicialGeometricWeakEquivalences (underlyingMap P Q) := by
  have h₁ := const_mem_inertEdges vertexOne.{u}
  obtain ⟨κ, hκ, h⟩ := exists_underlyingMap_eq P Q
  let g : MarkedSSet.flat.obj P.underlying.1 ⟶ fiberObj vertexOne P.preoperad :=
    ⟨𝟙 _, by
      rintro _ ⟨x, rfl⟩
      exact (fiberObj vertexOne P.preoperad).const_mem x⟩
  let i := (constHomEquiv h₁ _ P.preoperad).symm g
  have hi : i.hom.left.hom = fiberι vertexOne P.preoperad := Category.id_comp _
  let A := (const h₁).obj (MarkedSSet.flat.obj P.underlying.1)
  have := kanComplex_hom_preoperad A Q
  obtain ⟨κ₀, hκ₀⟩ := exists_fiberRestriction (s := vertexOne) (A := A) (𝟙 P.underlying.1)
    (Category.id_comp _) Q.preoperad
  have hκ₁ : κ₀ ≫ coreInclusion vertexOne P.underlying.1 Q.preoperad =
      homInclusion A Q.preoperad := by
    have h : (pre (𝟙 P.underlying.1)).app Q.preoperad.obj.left.obj = 𝟙 _ := by
      rw [MonoidalClosed.pre_id]
      rfl
    exact hκ₀.trans ((congrArg (homInclusion A Q.preoperad ≫ ·) h).trans (Category.comp_id _))
  have := isIso_fiberRestriction h₁ (fun t ↦ (Q.mem_marked_fiberObj_iff t).2) hκ₁
  have hi' : precomp i Q.preoperad ≫ κ₀ = κ := by
    rw [← cancel_mono (coreInclusion vertexOne P.underlying.1 Q.preoperad), Category.assoc, hκ₁, hκ,
      precomp_comp_homInclusion, hi]
  rw [h, ← hi', Functor.map_comp, Category.assoc]
  refine MorphismProperty.comp_mem _ _ _
    ((HigherToposTheory.simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 ?_)
    (MorphismProperty.of_isIso _ _)
  exact simplicialGeometricWeakEquivalences_precomp_fiberι P hP i hi
    (isMarkedOperad_naturalPreoperad Q.isInfinityOperad)

/-- If there is a map from `P` to an ∞-operad over the trivial ∞-operad, then `P` is also over the
trivial ∞-operad. -/
private theorem exists_comp_trivialOperad_of_hom {P Q : SmallInfinityOperad.{u}}
    (g : (Δ[0] : SSet.{u}) ⟶ (P.preoperad ⟶[SSet.{u}] Q.preoperad))
    (hQ : ∃ s, s ≫ trivialOperad.{u} = Q.1.2) : ∃ s, s ≫ trivialOperad.{u} = P.1.2 := by
  obtain ⟨s, hs⟩ := hQ
  have h : uncurry (g ≫ homInclusion P.preoperad Q.preoperad) ≫ Q.1.2 = fst _ _ ≫ P.1.2 :=
    uncurry_comp_homInclusion_comp g
  let l : P.1.1 ⟶ P.1.1 ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  refine ⟨l ≫ uncurry (g ≫ homInclusion P.preoperad Q.preoperad) ≫ s, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hs).trans h))).trans ?_)
  exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)

private abbrev OverTrivialOperad (P : simplicialCategory.{u}) : Prop :=
  ∃ s, s ≫ trivialOperad.{u} = P.1.2

private theorem exists_comp_trivialOperad_of_edge
    {x y : (simplicialNerveFunctor.obj simplicialCategory.{u}) _⦋0⦌} (e : Edge x y)
    (h : OverTrivialOperad (coherentNerveVertexEquiv simplicialCategory.{u} y)) :
    OverTrivialOperad (coherentNerveVertexEquiv simplicialCategory.{u} x) :=
  exists_comp_trivialOperad_of_hom (SSet.yonedaEquiv.symm
    (ULift.down (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge))) h

/-- Every ∞-category is isomorphic in the simplicial category of ∞-categories to the underlying
∞-category of an ∞-operad over the trivial ∞-operad. -/
private theorem exists_underlying_forgetEnrichment_iso (C : catInfinitySimplicial.{u}) :
    ∃ P : simplicialCategory.{u}, (∃ s, s ≫ trivialOperad.{u} = P.1.2) ∧
      Nonempty (ForgetEnrichment.of SSet.{u + 1} C ≅
        ForgetEnrichment.of SSet.{u + 1} (underlyingFunctor.obj P)) := by
  have := C.2
  obtain ⟨P, hP, ⟨v⟩⟩ := exists_underlying_iso C.1
  have key (D E : SmallQuasicategory.{u}) (v : D.1 ≅ E.1) :
      ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv D E v.hom) ≫
        ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv E D v.inv) =
          𝟙 (ForgetEnrichment.of SSet.{u + 1} (D : catInfinitySimplicial.{u})) := by
    refine (ForgetEnrichment.homOf_comp SSet.{u + 1} _ _).symm.trans
      (Eq.trans (congrArg (ForgetEnrichment.homOf SSet.{u + 1}) ?_)
        (ForgetEnrichment.homOf_eId SSet.{u + 1} _))
    refine (catInfinity.homPointEquiv_comp v.hom v.inv).symm.trans ?_
    rw [v.hom_inv_id, catInfinity.homPointEquiv_id]
  exact ⟨P, hP, ⟨⟨_, _, key C P.underlying v, key P.underlying C v.symm⟩⟩⟩

/-- The functor of underlying ∞-categories has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_underlyingFunctor :
    ∃ L : catInfinity.{u} ⟶ simplicialNerveFunctor.obj simplicialCategory.{u},
      IsQuasicategoryLeftAdjoint L (simplicialNerveFunctor.map underlyingFunctor.{u}) :=
  have (C D : catInfinitySimplicial.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
    catInfinity.kanComplex_hom C D
  exists_isQuasicategoryLeftAdjoint
    (fun P hP Q ↦ simplicialGeometricWeakEquivalences_underlyingMap P Q hP)
    exists_underlying_forgetEnrichment_iso

/-- Every left adjoint of the functor of underlying ∞-categories is fully faithful. Its essential
image consists of the ∞-operads whose structure map factors through the trivial ∞-operad. -/
theorem isFullyFaithful_and_essImage_iff_exists_comp_trivialOperad
    {L : catInfinity.{u} ⟶ simplicialNerveFunctor.obj simplicialCategory.{u}}
    (hL : IsQuasicategoryLeftAdjoint L (simplicialNerveFunctor.map underlyingFunctor.{u})) :
    HigherToposTheory.SimplicialMap.IsFullyFaithful L ∧ ∀ P : SmallInfinityOperad.{u},
      (mapHomotopyCategory L).essImage (HomotopyCategory.mk
        ((coherentNerveVertexEquiv simplicialCategory.{u}).symm P)) ↔
          ∃ s, s ≫ trivialOperad.{u} = P.1.2 := by
  have (C D : catInfinitySimplicial.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
    catInfinity.kanComplex_hom C D
  have : (simplicialNerveFunctor.obj simplicialCategory.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} simplicialCategory.{u}) _ _
      kanComplex_hom
  obtain ⟨h₁, h₂⟩ := isFullyFaithful_and_essImage_iff
    (fun P hP Q ↦ simplicialGeometricWeakEquivalences_underlyingMap P Q hP)
    exists_underlying_forgetEnrichment_iso hL
  refine ⟨h₁, fun P ↦ (h₂ P).trans ⟨?_, fun h ↦ ⟨P, h, ⟨Iso.refl _⟩⟩⟩⟩
  rintro ⟨Q, hQ, ⟨i⟩⟩
  obtain ⟨e, -⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.inv
  have h := exists_comp_trivialOperad_of_edge e
    ((congrArg OverTrivialOperad (Equiv.apply_symm_apply _ Q)).mpr hQ)
  exact (congrArg OverTrivialOperad (Equiv.apply_symm_apply _ P)).mp h

end HigherAlgebra.Operad.SmallInfinityOperad
