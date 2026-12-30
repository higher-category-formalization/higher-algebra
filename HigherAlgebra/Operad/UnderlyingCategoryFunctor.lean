module

public import HigherAlgebra.MarkedSimplicialSet.FiberRestriction
public import HigherAlgebra.Operad.UnderlyingCategory
import HigherAlgebra.Monoidal.InternalHomComposition
import HigherAlgebra.SimplicialSet.InternalHomLift

/-!
# The functor from ∞-operads to ∞-categories

This file defines the simplicial functor `SmallInfinityOperad.underlyingFunctor` from the simplicial
category of ∞-operads to the simplicial category of ∞-categories. It sends an ∞-operad `P` to its
underlying ∞-category `P.underlying`. On mapping spaces it is the restriction of maps to the fibers
over `⟨1⟩`. This is `SmallInfinityOperad.underlyingMap_comp_homInclusion`, and this formula
determines the functor, because the mapping spaces are contained in the simplicial sets of all maps.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.InternalHom MonoidalCategory
open MonoidalClosed SSet
open Functor.LaxMonoidal (ε μ)
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison simplicialULiftExpComparison_pre)

universe u

namespace HigherAlgebra.Operad.SmallInfinityOperad

noncomputable section

/-- The change of universe for simplicial sets. -/
private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- The mapping spaces of the simplicial category of ∞-categories and the largest Kan complexes in
the ∞-categories of functors have the same inclusion into the simplicial set of all maps. -/
private theorem homIso_inv_comp_homInclusion (C D : SmallQuasicategory.{u}) :
    (catInfinity.homIsoULiftEquivalenceCore C D).inv ≫ catInfinity.homInclusion C D =
      L.map (equivalenceCore ((ihom C.1).obj D.1)).ι ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 D.1 := by
  rw [Iso.inv_comp_eq]
  exact (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D).symm

/-- A map to the largest Kan complex in the ∞-category of functors from `C` to the underlying
∞-category of `P`, as a map to the mapping space of the simplicial category of ∞-categories. -/
private theorem map_comp_homIso_inv_comp_homInclusion (C : SmallQuasicategory.{u})
    (P : SmallInfinityOperad.{u}) {M : SSet.{u}}
    (κ : M ⟶ (equivalenceCore ((ihom C.1).obj P.underlying.1) : SSet.{u})) :
    (SSet.uliftFunctor.{u + 1, u}.map κ ≫
        (catInfinity.homIsoULiftEquivalenceCore C P.underlying).inv) ≫
        catInfinity.homInclusion C P.underlying ≫
          (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.1)).map
            (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne P.preoperad)) =
      SSet.uliftFunctor.{u + 1, u}.map (κ ≫ coreInclusion vertexOne C.1 P.preoperad) ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 P.preoperad.obj.left.obj := by
  have h₁ := simplicialULiftExpComparison_ihom_map.{u, u + 1} C.1 (fiberι vertexOne P.preoperad)
  have h₂ := homIso_inv_comp_homInclusion C P.underlying
  refine (Category.assoc _ _ _).trans ((congrArg (L.map κ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
      (congrArg (L.map _ ≫ ·) h₁.symm))))).trans ?_)
  refine Eq.trans ?_ (congrArg
    (· ≫ simplicialULiftExpComparison.{u, u + 1} C.1 P.preoperad.obj.left.obj)
    ((congrArg (L.map κ ≫ ·) (L.map_comp _ _).symm).trans (L.map_comp _ _).symm))
  simp only [Category.assoc]

/-- The map from the mapping spaces of `P` and `Q` to the mapping space of the underlying
∞-categories, before the change of universe. -/
private theorem exists_underlyingMap (P Q : SmallInfinityOperad.{u}) :
    ∃ κ : (P.preoperad ⟶[SSet.{u}] Q.preoperad) ⟶
        (equivalenceCore ((ihom P.underlying.1).obj Q.underlying.1) : SSet.{u}),
      κ ≫ coreInclusion vertexOne P.underlying.1 Q.preoperad =
        homInclusion P.preoperad Q.preoperad ≫ (pre (fiberι vertexOne P.preoperad)).app _ :=
  have := kanComplex_hom_preoperad P.preoperad Q
  exists_fiberRestriction (fiberι vertexOne P.preoperad) (fiberι_comp vertexOne P.preoperad)
    Q.preoperad

/-- The map from the mapping space of the ∞-operads `P` and `Q` to the mapping space of their
underlying ∞-categories. -/
def underlyingMap (P Q : simplicialCategory.{u}) : (P ⟶[SSet.{u + 1}] Q) ⟶
    ((underlying P : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] underlying Q) :=
  SSet.uliftFunctor.{u + 1, u}.map (exists_underlyingMap P Q).choose ≫
    (catInfinity.homIsoULiftEquivalenceCore (underlying P) (underlying Q)).inv

/-- Before the change of universe, `underlyingMap P Q` is the map to the largest Kan complex in the
∞-category of functors that is given by restriction to the fibers over `⟨1⟩`. -/
theorem exists_underlyingMap_eq (P Q : SmallInfinityOperad.{u}) :
    ∃ κ : (P.preoperad ⟶[SSet.{u}] Q.preoperad) ⟶
        (equivalenceCore ((ihom P.underlying.1).obj Q.underlying.1) : SSet.{u}),
      κ ≫ coreInclusion vertexOne P.underlying.1 Q.preoperad =
          homInclusion P.preoperad Q.preoperad ≫ (pre (fiberι vertexOne P.preoperad)).app _ ∧
        underlyingMap P Q = SSet.uliftFunctor.{u + 1, u}.map κ ≫
          (catInfinity.homIsoULiftEquivalenceCore P.underlying Q.underlying).inv :=
  ⟨_, (exists_underlyingMap P Q).choose_spec, rfl⟩

/-- The map `underlyingMap P Q` is the restriction of maps to the fibers over `⟨1⟩`. -/
theorem underlyingMap_comp_homInclusion (P Q : SmallInfinityOperad.{u}) :
    underlyingMap P Q ≫ catInfinity.homInclusion P.underlying Q.underlying ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.underlying.1)).map
          (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne Q.preoperad)) =
      SSet.uliftFunctor.{u + 1, u}.map (homInclusion P.preoperad Q.preoperad) ≫
        simplicialULiftExpComparison.{u, u + 1} P.preoperad.obj.left.obj
            Q.preoperad.obj.left.obj ≫
          (pre (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne P.preoperad))).app
            (SSet.uliftFunctor.{u + 1, u}.obj Q.preoperad.obj.left.obj) := by
  refine (map_comp_homIso_inv_comp_homInclusion P.underlying Q _).trans ?_
  rw [(exists_underlyingMap P Q).choose_spec, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (simplicialULiftExpComparison_pre _ _)

instance mono_homInclusion_comp_map (C : SmallQuasicategory.{u}) (P : SmallInfinityOperad.{u}) :
    Mono (catInfinity.homInclusion C P.underlying ≫
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.1)).map
        (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne P.preoperad))) := by
  have : Mono (L.map (fiberι vertexOne P.preoperad)) := by
    have : ∀ d, Mono ((L.map (fiberι vertexOne P.preoperad)).app d) := fun d ↦ by
      rw [CategoryTheory.mono_iff_injective]
      have h := (CategoryTheory.mono_iff_injective _).1
        (inferInstance : Mono ((fiberι vertexOne P.preoperad).app d))
      exact fun x y hxy ↦ ULift.down_injective (h (congrArg ULift.down hxy))
    exact NatTrans.mono_of_mono_app _
  exact mono_comp _ _

/-- The maps `underlyingMap` preserve identities. -/
theorem eId_comp_underlyingMap (P : simplicialCategory.{u}) :
    eId SSet.{u + 1} P ≫ underlyingMap P P =
      eId SSet.{u + 1} (underlying P : catInfinitySimplicial.{u}) := by
  have := mono_homInclusion_comp_map (underlying P) P
  refine (cancel_mono (catInfinity.homInclusion (underlying P) (underlying P) ≫
    (ihom (L.obj (underlying P).1)).map (L.map (fiberι vertexOne (preoperad P))))).1 ?_
  have h₁ := underlyingMap_comp_homInclusion P P
  have h₂ := catInfinity.eId_homInclusion (underlying P)
  have h₃ := map_id_simplicialULiftExpComparison.{u, u + 1} _ _
    (eId_comp_homInclusion (preoperad P))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ (ihom _).map (L.map (fiberι vertexOne (preoperad P))))
    h₂).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (id_comp_pre_app _)
  refine Eq.trans ?_ (congrArg (· ≫ (pre (L.map (fiberι vertexOne (preoperad P)))).app _) h₃)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- The maps `underlyingMap` are compatible with composition. -/
theorem eComp_comp_underlyingMap (P Q R : simplicialCategory.{u}) :
    eComp SSet.{u + 1} P Q R ≫ underlyingMap P R = (underlyingMap P Q ⊗ₘ underlyingMap Q R) ≫
      eComp SSet.{u + 1} (underlying P : catInfinitySimplicial.{u}) (underlying Q)
        (underlying R) := by
  have := mono_homInclusion_comp_map (underlying P) R
  refine (cancel_mono (catInfinity.homInclusion (underlying P) (underlying R) ≫
    (ihom (L.obj (underlying P).1)).map (L.map (fiberι vertexOne (preoperad R))))).1 ?_
  -- the maps between the ∞-operads and between the underlying ∞-categories, as families of maps
  let a := L.map (homInclusion (preoperad P) (preoperad Q)) ≫ simplicialULiftExpComparison _ _
  let b := L.map (homInclusion (preoperad Q) (preoperad R)) ≫ simplicialULiftExpComparison _ _
  let a' := underlyingMap P Q ≫ catInfinity.homInclusion (underlying P) (underlying Q)
  let b' := underlyingMap Q R ≫ catInfinity.homInclusion (underlying Q) (underlying R)
  have ha : a' ≫ (ihom _).map (L.map (fiberι vertexOne (preoperad Q))) =
      a ≫ (pre (L.map (fiberι vertexOne (preoperad P)))).app _ :=
    (Category.assoc _ _ _).trans
      ((underlyingMap_comp_homInclusion P Q).trans (Category.assoc _ _ _).symm)
  have hb : b' ≫ (ihom _).map (L.map (fiberι vertexOne (preoperad R))) =
      b ≫ (pre (L.map (fiberι vertexOne (preoperad Q)))).app _ :=
    (Category.assoc _ _ _).trans
      ((underlyingMap_comp_homInclusion Q R).trans (Category.assoc _ _ _).symm)
  have hl : (eComp SSet.{u + 1} P Q R ≫ underlyingMap P R) ≫
      catInfinity.homInclusion (underlying P) (underlying R) ≫
        (ihom _).map (L.map (fiberι vertexOne (preoperad R))) =
      ((a ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _) ≫
        (pre (L.map (fiberι vertexOne (preoperad P)))).app _ := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (underlyingMap_comp_homInclusion P R)).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ (pre (L.map (fiberι vertexOne (preoperad P)))).app _)
      (map_comp_simplicialULiftExpComparison.{u, u + 1} _ _ _ _
        (eComp_comp_homInclusion (preoperad P) (preoperad Q) (preoperad R))))
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have hr : ((underlyingMap P Q ⊗ₘ underlyingMap Q R) ≫
      eComp SSet.{u + 1} (underlying P : catInfinitySimplicial.{u}) (underlying Q)
        (underlying R)) ≫ catInfinity.homInclusion (underlying P) (underlying R) ≫
          (ihom _).map (L.map (fiberι vertexOne (preoperad R))) =
      ((a' ⊗ₘ b') ≫ MonoidalClosed.comp _ _ _) ≫
        (ihom _).map (L.map (fiberι vertexOne (preoperad R))) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom _).map _) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (catInfinity.eComp_homInclusion (underlying P) (underlying Q) (underlying R))).trans ?_)
    exact tensorHom_comp_tensorHom_assoc _ _ _ _ _
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine (tensorHom_comp_pre_app a b _).trans ?_
  refine (congrArg (fun t ↦ (t ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _) ha.symm).trans ?_
  refine (ihom_map_tensorHom_comp a' b _).trans ?_
  refine (congrArg (fun t ↦ (a' ⊗ₘ t) ≫ MonoidalClosed.comp _ _ _) hb.symm).trans ?_
  exact (tensorHom_comp_ihom_map a' b' _).symm

/-- The simplicial functor that sends an ∞-operad to its underlying ∞-category. -/
@[expose]
def underlyingFunctor : simplicialCategory.{u} ⟶ catInfinitySimplicial.{u} :=
  ⟨fun P ↦ underlying P, underlyingMap, eId_comp_underlyingMap, eComp_comp_underlyingMap⟩

end

end HigherAlgebra.Operad.SmallInfinityOperad
