module

public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherAlgebra.Operad.OperadCategory
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.NecklaceColimit

/-!
# The ∞-category of ∞-operads and bifibrant marked simplicial sets

This file compares the simplicial category of ∞-operads with two other constructions.

* The mapping space of two ∞-operads is the largest Kan complex in the ∞-category of maps of
  ∞-operads (`exists_hom_naturalPreoperad_iso`).
* Consider the model structure on the marked simplicial sets over `N(Fin∗)` in which the marked
  edges have inert image. Its bifibrant objects are the marked simplicial sets of ∞-operads. So the
  ∞-category of ∞-operads is equivalent to the coherent nerve of the bifibrant objects
  (`SmallInfinityOperad.isCategoricalEquivalence_bifibrant`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (bifibrantSimplicialCategory simplicialNerveFunctor)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The mapping space of the ∞-operads `p` and `q` is the largest Kan complex in the ∞-category of
maps of ∞-operads from `p` to `q`. -/
theorem exists_hom_naturalPreoperad_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q) :
    ∃ θ : (naturalPreoperad p ⟶[SSet.{u}] naturalPreoperad q) ≅
        (equivalenceCore (mapsOverSubcomplex p q (IsOperadMap p q)) : SSet.{u}),
      θ.hom ≫ (equivalenceCore (mapsOverSubcomplex p q (IsOperadMap p q))).ι ≫
        mapsOverInclusion p q (IsOperadMap p q) =
          homInclusion (naturalPreoperad p) (naturalPreoperad q) := by
  let m : (mapsOverSubcomplex p q (IsOperadMap p q) : SSet.{u}) ⟶
      (ihom (naturalPreoperad p).obj.left.obj).obj (naturalPreoperad q).obj.left.obj :=
    mapsOverInclusion p q (IsOperadMap p q)
  have : Mono m := mono_mapsOverInclusion p q _
  refine (isMarkedOperad_naturalPreoperad hq).exists_homIsoEquivalenceCore m fun {K} h ↦ ?_
  rw [marked_naturalPreoperad, marked_naturalPreoperad]
  refine (exists_comp_mapsOverInclusion_iff h).trans (and_congr_right fun hw ↦
    forall_congr' fun k ↦ ⟨fun hk a ha ↦ hk.2 a ha, fun hk ↦ ⟨?_, hk⟩⟩)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))

namespace SmallInfinityOperad

variable [ModelCategory (MarkedOver inertEdges.{u})]

/-- Suppose that the cofibrations are the monomorphisms and that the fibrant objects are the marked
∞-operads. Then the ∞-category of ∞-operads is equivalent to the coherent nerve of the simplicial
category of bifibrant objects. -/
theorem isCategoricalEquivalence_bifibrant
    (hC : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hF : ∀ Z : MarkedOver inertEdges.{u}, IsFibrant Z ↔ IsMarkedOperad Z) :
    ∃ b : ∀ P : SmallInfinityOperad.{u}, IsCofibrant P.preoperad ∧ IsFibrant P.preoperad,
      IsCategoricalEquivalence (simplicialNerveFunctor.map
        (⟨fun P ↦ ⟨⟨preoperad P, b P⟩⟩, fun _ _ ↦ 𝟙 _, fun _ ↦ Category.comp_id _,
          fun _ _ _ ↦ (Category.comp_id _).trans
            ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm⟩ :
          simplicialCategory.{u} ⟶
            bifibrantSimplicialCategory.{u, u + 1, u, 0} (MarkedOver inertEdges.{u}))) := by
  refine ⟨fun P ↦ ⟨(isCofibrant_iff _).2 ((hC _).2
    (cofibrations_initial const_mem_inertEdges _)),
    (hF _).2 (isMarkedOperad_naturalPreoperad P.isInfinityOperad)⟩, ?_⟩
  refine @IsCategoricalEquivalence.of_isIso _ _ _ ?_
  refine @Functor.map_isIso _ _ _ _ _ _ simplicialNerveFunctor _ ?_
  refine @HigherToposTheory.isIso_of_bijective_obj _ _ _ ⟨fun P Q h ↦ ?_, fun Z ↦ ?_⟩
    fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))
  · have h' : preoperad P = preoperad Q := congrArg (fun Z ↦ Z.down.obj) h
    exact Subtype.ext (congrArg (fun Z : MarkedOver inertEdges.{u} ↦
      (⟨Z.obj.left.obj, Z.obj.hom.hom⟩ : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u})) h')
  · obtain ⟨⟨Z, hZ⟩⟩ := Z
    obtain ⟨O, _, p, hp, rfl⟩ := ((hF Z).1 hZ.2).exists_eq_naturalPreoperad
    exact ⟨⟨⟨O, p⟩, ‹_›, hp⟩, rfl⟩

end SmallInfinityOperad

end HigherAlgebra.Operad
