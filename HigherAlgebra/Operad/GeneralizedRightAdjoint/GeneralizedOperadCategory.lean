module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherAlgebra.Monoidal.InternalHomFormula
public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Operad.GeneralizedRightAdjoint.ZeroFiber
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.CatInfinity
import HigherAlgebra.MarkedSimplicialSet.FiberRestriction
import HigherAlgebra.Operad.Generalized.ReducedOperads
import HigherAlgebra.Operad.GeneralizedRightAdjoint.ProductMappingSpace
import HigherAlgebra.Quasicategory.ProductProjection
import HigherAlgebra.Quasicategory.SpannedCores
import HigherAlgebra.SimplicialSet.InternalHomLift
import HigherAlgebra.SimplicialSet.InternalHomUniverseLift

/-!
# The simplicial category of generalized ∞-operads

The type `SmallGeneralizedOperad` consists of the small generalized ∞-operads. The mapping space
from `P` to `Q` is the mapping space of the corresponding marked simplicial sets over `N(Fin∗)`, in
which the inert edges are marked. The mapping spaces are Kan complexes. After a change of universe
we get a small simplicial category `SmallGeneralizedOperad.simplicialCategory`.

There are two simplicial functors.

* `SmallGeneralizedOperad.zeroFiberFunctor` sends `P` to its fiber over `⟨0⟩`, which is an
  ∞-category. On mapping spaces it restricts maps to the fibers
  (`SmallGeneralizedOperad.zeroFiberMap_comp_homInclusion`).
* `SmallGeneralizedOperad.prodFunctor` sends an ∞-category `C` to the generalized ∞-operad
  `C × N(Fin∗)`. On mapping spaces it sends `f` to `f × N(Fin∗)`
  (`SmallGeneralizedOperad.prodMap_comp_homInclusion`).

Both formulas determine the functors.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.InternalHom HigherAlgebra.MarkedOver
open HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison)
open scoped Simplicial

universe u

-- The simplicial sets of maps are the internal homs, and not another enrichment.
attribute [local instance high] MonoidalClosed.enrichedCategorySelf

namespace HigherAlgebra.Operad

/-- The type of small generalized ∞-operads. -/
abbrev SmallGeneralizedOperad : Type (u + 1) :=
  {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
    ∃ _ : P.1.Quasicategory, IsGeneralizedOperad P.2}

namespace SmallGeneralizedOperad

noncomputable section

instance (P : SmallGeneralizedOperad.{u}) : P.1.1.Quasicategory := P.2.choose

/-- The structure map of a small generalized ∞-operad is a generalized ∞-operad. -/
theorem isGeneralizedOperad (P : SmallGeneralizedOperad.{u}) : IsGeneralizedOperad P.1.2 :=
  P.2.choose_spec

/-- The marked simplicial set over `N(Fin∗)` of a generalized ∞-operad. -/
abbrev preoperad (P : SmallGeneralizedOperad.{u}) : MarkedOver inertEdges.{u} :=
  naturalPreoperad P.1.2

/-- The enrichment of small generalized ∞-operads in simplicial sets. -/
instance enrichedCategory : EnrichedCategory SSet.{u} SmallGeneralizedOperad.{u} where
  Hom P Q := P.preoperad ⟶[SSet.{u}] Q.preoperad
  id P := eId SSet.{u} P.preoperad
  comp P Q R := eComp SSet.{u} P.preoperad Q.preoperad R.preoperad
  id_comp P Q := e_id_comp SSet.{u} P.preoperad Q.preoperad
  comp_id P Q := e_comp_id SSet.{u} P.preoperad Q.preoperad
  assoc P Q R S := e_assoc SSet.{u} P.preoperad Q.preoperad R.preoperad S.preoperad

/-- The simplicial category of small generalized ∞-operads. Its mapping spaces are lifted to the
universe of its objects. -/
abbrev simplicialCategory : HigherToposTheory.SmallSimplicialCategory.{u + 1} :=
  HigherToposTheory.simplicialEnrichmentULift.{u, u + 1} SmallGeneralizedOperad.{u}

/-- The mapping spaces into a generalized ∞-operad are Kan complexes. -/
theorem kanComplex_hom_preoperad (X : MarkedOver inertEdges.{u}) (Q : SmallGeneralizedOperad.{u}) :
    (X ⟶[SSet.{u}] Q.preoperad).KanComplex :=
  HasInertLifts.kanComplex_hom Q.isGeneralizedOperad.1 X

/-- The mapping spaces of the simplicial category of generalized ∞-operads are Kan complexes. -/
instance kanComplex_hom (P Q : simplicialCategory.{u}) : (P ⟶[SSet.{u + 1}] Q).KanComplex :=
  (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 (kanComplex_hom_preoperad _ Q)

/-! ### Realizations by simplicial sets of maps -/

/-- The mapping space of two generalized ∞-operads is contained in the simplicial set of all maps
between them. -/
abbrev homInclusion (P Q : simplicialCategory.{u}) : (P ⟶[SSet.{u + 1}] Q) ⟶
    (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.1.1)).obj (SSet.uliftFunctor.{u + 1, u}.obj Q.1.1) :=
  SSet.uliftFunctor.{u + 1, u}.map (MarkedOver.homInclusion (preoperad P) (preoperad Q)) ≫
    simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1

/-- The identity in the mapping space is the identity map. -/
theorem eId_comp_homInclusion (P : simplicialCategory.{u}) :
    eId SSet.{u + 1} P ≫ homInclusion P P = MonoidalClosed.id _ :=
  map_id_simplicialULiftExpComparison.{u, u + 1} _ _
    (MarkedOver.eId_comp_homInclusion (preoperad P))

/-- Composition in the mapping spaces is composition of maps. -/
theorem eComp_comp_homInclusion (P Q R : simplicialCategory.{u}) :
    eComp SSet.{u + 1} P Q R ≫ homInclusion P R =
      (homInclusion P Q ⊗ₘ homInclusion Q R) ≫ MonoidalClosed.comp _ _ _ :=
  map_comp_simplicialULiftExpComparison.{u, u + 1} _ _ _ _
    (MarkedOver.eComp_comp_homInclusion (preoperad P) (preoperad Q) (preoperad R))

variable (u) in
/-- The simplicial category of generalized ∞-operads, realized by simplicial sets of maps. -/
@[expose]
def realization : Realization SSet.{u + 1} simplicialCategory.{u} where
  obj P := SSet.uliftFunctor.{u + 1, u}.obj P.1.1
  map := homInclusion
  map_id := eId_comp_homInclusion
  map_comp := eComp_comp_homInclusion

variable (u) in
/-- The simplicial category of ∞-categories, realized by simplicial sets of maps. -/
@[expose]
def _root_.HigherAlgebra.catInfinityRealization :
    Realization SSet.{u + 1} catInfinitySimplicial.{u} where
  obj C := SSet.uliftFunctor.{u + 1, u}.obj C.1
  map := catInfinity.homInclusion
  map_id := catInfinity.eId_homInclusion
  map_comp := catInfinity.eComp_homInclusion

/-! ### The fiber over `⟨0⟩` -/

/-- The fiber over `⟨0⟩` of a generalized ∞-operad, which is an ∞-category. -/
abbrev zeroFiber (P : SmallGeneralizedOperad.{u}) : SmallQuasicategory.{u} :=
  ⟨(fiberObj vertexZero P.preoperad).obj,
    inferInstanceAs (nerveFiber P.1.2 (FinitePointed.obj 0)).Quasicategory⟩

private theorem exists_zeroFiberMap (P Q : SmallGeneralizedOperad.{u}) :
    ∃ κ : (P.preoperad ⟶[SSet.{u}] Q.preoperad) ⟶
        (equivalenceCore ((ihom P.zeroFiber.1).obj Q.zeroFiber.1) : SSet.{u}),
      κ ≫ coreInclusion vertexZero P.zeroFiber.1 Q.preoperad =
        MarkedOver.homInclusion P.preoperad Q.preoperad ≫
          (pre (fiberι vertexZero P.preoperad)).app _ :=
  have := kanComplex_hom_preoperad P.preoperad Q
  exists_fiberRestriction (fiberι vertexZero P.preoperad) (fiberι_comp vertexZero P.preoperad)
    Q.preoperad

/-- The map from the mapping space of the generalized ∞-operads `P` and `Q` to the mapping space of
their fibers over `⟨0⟩`. -/
def zeroFiberMap (P Q : simplicialCategory.{u}) : (P ⟶[SSet.{u + 1}] Q) ⟶
    ((zeroFiber P : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] zeroFiber Q) :=
  SSet.uliftFunctor.{u + 1, u}.map (exists_zeroFiberMap P Q).choose ≫
    (catInfinity.homIsoULiftEquivalenceCore (zeroFiber P) (zeroFiber Q)).inv

/-- The map `zeroFiberMap P Q` is the restriction of maps to the fibers over `⟨0⟩`. -/
theorem zeroFiberMap_comp_homInclusion (P Q : SmallGeneralizedOperad.{u}) :
    zeroFiberMap P Q ≫ catInfinity.homInclusion P.zeroFiber Q.zeroFiber ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.zeroFiber.1)).map
          (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexZero Q.preoperad)) =
      homInclusion P Q ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexZero P.preoperad))).app
          (SSet.uliftFunctor.{u + 1, u}.obj Q.1.1) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (catInfinity_lift_comp_homInclusion P.zeroFiber Q.zeroFiber _)).trans ?_)
  refine (uliftFunctor_map_comp_ihom_map _ (fiberι vertexZero Q.preoperad)).symm.trans
    (Eq.trans ?_ (uliftFunctor_map_comp_pre _ (fiberι vertexZero P.preoperad)))
  exact congrArg (SSet.uliftFunctor.{u + 1, u}.map · ≫
      simplicialULiftExpComparison.{u, u + 1} P.zeroFiber.1 Q.1.1)
    ((Category.assoc _ _ _).trans (exists_zeroFiberMap P Q).choose_spec)

private theorem mono_homInclusion_comp_map (C : SmallQuasicategory.{u})
    (P : SmallGeneralizedOperad.{u}) :
    Mono (catInfinity.homInclusion C P.zeroFiber ≫ (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.1)).map
      (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexZero P.preoperad))) :=
  have := mono_uliftFunctor_map.{u, u + 1} (fiberι vertexZero P.preoperad)
  mono_comp _ _

/-- The inclusion of the fiber over `⟨0⟩`, as a map of the realizations. -/
abbrev zeroFiberInclusion (P : simplicialCategory.{u}) :
    (catInfinityRealization.{u}).obj (zeroFiber P) ⟶ (realization.{u}).obj P :=
  SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexZero (preoperad P))

/-- The formula for `zeroFiberMap` in terms of the realizations. -/
theorem zeroFiberMap_formula (P Q : simplicialCategory.{u}) :
    zeroFiberMap P Q ≫ (catInfinityRealization.{u}).map (zeroFiber P) (zeroFiber Q) ≫
        (ihom ((catInfinityRealization.{u}).obj (zeroFiber P))).map (zeroFiberInclusion Q) =
      (realization.{u}).map P Q ≫
        (pre (zeroFiberInclusion P)).app ((realization.{u}).obj Q) :=
  zeroFiberMap_comp_homInclusion P Q

/-- A map to the fiber over `⟨0⟩` of `P` is determined by its composite with the inclusion into
`P`. -/
theorem mono_zeroFiber_formula (C : catInfinitySimplicial.{u}) (P : simplicialCategory.{u}) :
    Mono ((catInfinityRealization.{u}).map C (zeroFiber P) ≫
      (ihom ((catInfinityRealization.{u}).obj C)).map (zeroFiberInclusion P)) :=
  mono_homInclusion_comp_map C P

/-- The maps `zeroFiberMap` preserve identities. -/
theorem eId_comp_zeroFiberMap (P : simplicialCategory.{u}) :
    eId SSet.{u + 1} P ≫ zeroFiberMap P P =
      eId SSet.{u + 1} (zeroFiber P : catInfinitySimplicial.{u}) :=
  have := mono_zeroFiber_formula (zeroFiber P) P
  eId_comp_of_formula (realization.{u}) (catInfinityRealization.{u})
    zeroFiberInclusion zeroFiberMap zeroFiberMap_formula P

/-- The maps `zeroFiberMap` are compatible with composition. -/
theorem eComp_comp_zeroFiberMap (P Q R : simplicialCategory.{u}) :
    eComp SSet.{u + 1} P Q R ≫ zeroFiberMap P R = (zeroFiberMap P Q ⊗ₘ zeroFiberMap Q R) ≫
      eComp SSet.{u + 1} (zeroFiber P : catInfinitySimplicial.{u}) (zeroFiber Q) (zeroFiber R) :=
  have := mono_zeroFiber_formula (zeroFiber P) R
  eComp_comp_of_formula (realization.{u}) (catInfinityRealization.{u})
    zeroFiberInclusion zeroFiberMap zeroFiberMap_formula P Q R

/-- The simplicial functor that sends a generalized ∞-operad to its fiber over `⟨0⟩`. -/
@[expose]
def zeroFiberFunctor : simplicialCategory.{u} ⟶ catInfinitySimplicial.{u} :=
  ⟨fun P ↦ zeroFiber P, zeroFiberMap, eId_comp_zeroFiberMap, eComp_comp_zeroFiberMap⟩

/-! ### Products with `N(Fin∗)` -/

/-- The product of a small ∞-category with `N(Fin∗)` is a small generalized ∞-operad. -/
theorem exists_isGeneralizedOperad_snd (C : SmallQuasicategory.{u}) :
    ∃ _ : (C.1 ⊗ FinitePointed.nerve.{u}).Quasicategory,
      IsGeneralizedOperad (snd C.1 FinitePointed.nerve.{u}) :=
  ⟨quasicategory_of_innerFibration (snd C.1 FinitePointed.nerve.{u}), isGeneralizedOperad_snd C.1⟩

/-- The generalized ∞-operad `C × N(Fin∗)` of an ∞-category `C`. -/
abbrev prodNerve (C : SmallQuasicategory.{u}) : simplicialCategory.{u} :=
  ⟨⟨C.1 ⊗ FinitePointed.nerve.{u}, snd C.1 FinitePointed.nerve.{u}⟩,
    exists_isGeneralizedOperad_snd C⟩

/-- The map from the mapping space of the ∞-categories `C` and `D` to the mapping space of the
generalized ∞-operads `C × N(Fin∗)` and `D × N(Fin∗)`. -/
def prodMap (C D : SmallQuasicategory.{u}) :
    ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) ⟶
      (prodNerve C ⟶[SSet.{u + 1}] prodNerve D) :=
  (catInfinity.homIsoULiftEquivalenceCore C D).hom ≫
    SSet.uliftFunctor.{u + 1, u}.map (exists_core_to_hom_prod C.1 D.1).choose

/-- The map `prodMap C D` sends `f` to a map whose component in `D` is the composite of the
projection to `C` and `f`. -/
theorem prodMap_comp_homInclusion (C D : SmallQuasicategory.{u}) :
    prodMap C D ≫ homInclusion (prodNerve C) (prodNerve D) ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj (C.1 ⊗ FinitePointed.nerve.{u}))).map
          (SSet.uliftFunctor.{u + 1, u}.map (fst D.1 FinitePointed.nerve.{u})) =
      catInfinity.homInclusion C D ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map (fst C.1 FinitePointed.nerve.{u}))).app
          (SSet.uliftFunctor.{u + 1, u}.obj D.1) := by
  have h := (exists_core_to_hom_prod C.1 D.1).choose_spec
  have h₁ := uliftFunctor_map_comp_ihom_map ((exists_core_to_hom_prod C.1 D.1).choose ≫
    MarkedOver.homInclusion _ _) (fst D.1 FinitePointed.nerve.{u})
  have h₂ := uliftFunctor_map_comp_pre (equivalenceCore ((ihom C.1).obj D.1)).ι
    (fst C.1 FinitePointed.nerve.{u})
  have h₃ := (h₁.symm.trans (congrArg (SSet.uliftFunctor.{u + 1, u}.map · ≫
    simplicialULiftExpComparison.{u, u + 1} _ _) ((Category.assoc _ _ _).trans h))).trans h₂
  have h₄ := congrArg ((catInfinity.homIsoULiftEquivalenceCore C D).hom ≫ ·) h₃
  rw [Functor.map_comp] at h₄
  simp only [Category.assoc] at h₄
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h₄.trans ?_))
  · exact congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _)
  · rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp, Category.assoc, Category.assoc]
    rfl

private theorem mono_homInclusion_comp_fst (P : SmallGeneralizedOperad.{u})
    (C : SmallQuasicategory.{u}) :
    Mono (homInclusion P (prodNerve C) ≫ (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.1.1)).map
      (SSet.uliftFunctor.{u + 1, u}.map (fst C.1 FinitePointed.nerve.{u}))) := by
  obtain ⟨i, hi⟩ := exists_hom_prod_iso P.preoperad C.1
  have h : Mono (i.hom ≫ HigherToposTheory.MarkedSSet.sharpMapIncl _ _) := mono_comp _ _
  rw [hi] at h
  exact @mono_uliftFunctor_map_comp_ihom_map _ _ _ _
    (MarkedOver.homInclusion P.preoperad (preoperad (prodNerve C)))
    (fst C.1 FinitePointed.nerve.{u}) h

/-- The projection `C × N(Fin∗) ⟶ C`, as a map of the realizations. -/
abbrev prodProjection (C : catInfinitySimplicial.{u}) :
    (realization.{u}).obj (prodNerve C) ⟶ (catInfinityRealization.{u}).obj C :=
  SSet.uliftFunctor.{u + 1, u}.map (fst C.1 FinitePointed.nerve.{u})

/-- The formula for `prodMap` in terms of the realizations. -/
theorem prodMap_formula (C D : catInfinitySimplicial.{u}) :
    prodMap C D ≫ (realization.{u}).map (prodNerve C) (prodNerve D) ≫
        (ihom ((realization.{u}).obj (prodNerve C))).map (prodProjection D) =
      (catInfinityRealization.{u}).map C D ≫
        (pre (prodProjection C)).app ((catInfinityRealization.{u}).obj D) :=
  prodMap_comp_homInclusion C D

/-- A map to `C × N(Fin∗)` over `N(Fin∗)` is determined by its composite with the projection to
`C`. -/
theorem mono_prod_formula (P : simplicialCategory.{u}) (C : catInfinitySimplicial.{u}) :
    Mono ((realization.{u}).map P (prodNerve C) ≫
      (ihom ((realization.{u}).obj P)).map (prodProjection C)) :=
  mono_homInclusion_comp_fst P C

/-- The maps `prodMap` preserve identities. -/
theorem eId_comp_prodMap (C : catInfinitySimplicial.{u}) :
    eId SSet.{u + 1} C ≫ prodMap C C =
      eId SSet.{u + 1} (prodNerve C) :=
  have := mono_prod_formula (prodNerve C) C
  eId_comp_of_formula (catInfinityRealization.{u}) (realization.{u})
    prodProjection prodMap prodMap_formula C

/-- The maps `prodMap` are compatible with composition. -/
theorem eComp_comp_prodMap (C D E : catInfinitySimplicial.{u}) :
    eComp SSet.{u + 1} C D E ≫ prodMap C E = (prodMap C D ⊗ₘ prodMap D E) ≫
      eComp SSet.{u + 1} (prodNerve C) (prodNerve D) (prodNerve E) :=
  have := mono_prod_formula (prodNerve C) E
  eComp_comp_of_formula (catInfinityRealization.{u}) (realization.{u})
    prodProjection prodMap prodMap_formula C D E

/-- The simplicial functor that sends an ∞-category `C` to the generalized ∞-operad
`C × N(Fin∗)`. -/
@[expose]
def prodFunctor : catInfinitySimplicial.{u} ⟶ simplicialCategory.{u} :=
  ⟨fun C ↦ prodNerve C, prodMap, eId_comp_prodMap, eComp_comp_prodMap⟩

end

end SmallGeneralizedOperad

end HigherAlgebra.Operad
