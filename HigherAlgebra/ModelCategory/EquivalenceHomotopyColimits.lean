module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
import HigherAlgebra.ModelCategory.SimplicialResolutionFibrations
import HigherToposTheory.Chapter1.HomotopyLeftKanExtension

/-!
# Homotopy colimits along an equivalence of model categories

Let `E : A ⥤ B` be an equivalence of categories between combinatorial model categories that
preserves and reflects weak equivalences and reflects fibrations. We show that a cocone in `A` is a
homotopy colimit if and only if its image in `B` is one
(`isHomotopyColimit_mapCocone_iff_of_isEquivalence`).

Composition with `E` is an equivalence on diagrams, and so it preserves the lifting property that
defines projectively cofibrant diagrams. Hence `E` carries a projectively cofibrant replacement to
one, and it carries the comparison map to the comparison map. We also show that `E` preserves and
reflects cofibrations and cofibrant objects, if it preserves and reflects weak equivalences and
fibrations.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open HigherToposTheory

universe w v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {A : Type u₁} [Category.{v₁} A] [ModelCategory A] {B : Type u₂} [Category.{v₂} B]
  [ModelCategory B] (E : A ⥤ B) [E.IsEquivalence] {I : Type w} [SmallCategory I]

/-- Composition with an equivalence that reflects weak equivalences and fibrations preserves
projectively cofibrant diagrams. -/
private theorem isProjectivelyCofibrant_comp
    (hW : ∀ ⦃x y : A⦄ (f : x ⟶ y), WeakEquivalence (E.map f) → WeakEquivalence f)
    (hF : ∀ ⦃x y : A⦄ (f : x ⟶ y), Fibration (E.map f) → Fibration f)
    {G : I ⥤ A} (hG : IsProjectivelyCofibrant G) : IsProjectivelyCofibrant (G ⋙ E) := by
  refine (projectiveCofibrations_iff _).2 fun X Y p hp hw ↦ ?_
  let e : (I ⥤ A) ≌ (I ⥤ B) := E.asEquivalence.congrRight
  let hA : IsInitial ((Functor.const I).obj (⊥_ A)) := Functor.isInitialConst I initialIsInitial
  let hB : IsInitial ((Functor.const I).obj (⊥_ B)) := Functor.isInitialConst I initialIsInitial
  have q (k : I) : Arrow.mk (E.map ((e.inverse.map p).app k)) ≅ Arrow.mk (p.app k) :=
    Arrow.isoMk (E.asEquivalence.counitIso.app _) (E.asEquivalence.counitIso.app _)
      (E.asEquivalence.counitIso.hom.naturality (p.app k)).symm
  have h : HasLiftingProperty (e.functor.map (hA.to G)) p := by
    refine (e.toAdjunction.hasLiftingProperty_iff _ _).2
      ((projectiveCofibrations_iff _).1 hG _ ?_ ?_)
    · refine (projectiveFibrations_iff _).2 fun k ↦ hF _ ((fibration_iff _).2 ?_)
      exact (arrow_mk_iso_iff _ (q k)).2 ((fibration_iff _).1 ((projectiveFibrations_iff p).1 hp k))
    · refine (diagramWeakEquivalences_iff _).2 fun k ↦ hW _ ((weakEquivalence_iff _).2 ?_)
      exact (arrow_mk_iso_iff _ (q k)).2
        ((weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff p).1 hw k))
  have i : Arrow.mk (e.functor.map (hA.to G)) ≅ Arrow.mk (hB.to (G ⋙ E)) :=
    Arrow.isoMk ((hA.isInitialObj e.functor).uniqueUpToIso hB) (Iso.refl _)
      ((hA.isInitialObj e.functor).hom_ext _ _)
  exact (HasLiftingProperty.iff_of_arrow_iso_left i p).1 h

/-- An equivalence of model categories that preserves and reflects weak equivalences and fibrations
preserves and reflects cofibrations. -/
theorem cofibration_map_iff_of_isEquivalence
    (hW : ∀ ⦃x y : A⦄ (f : x ⟶ y), WeakEquivalence (E.map f) ↔ WeakEquivalence f)
    (hF : ∀ ⦃x y : A⦄ (f : x ⟶ y), Fibration (E.map f) ↔ Fibration f) {x y : A} (f : x ⟶ y) :
    Cofibration (E.map f) ↔ Cofibration f := by
  have hT ⦃x y : A⦄ (f : x ⟶ y) : trivialFibrations B (E.map f) ↔ trivialFibrations A f :=
    and_congr ((fibration_iff _).symm.trans ((hF f).trans (fibration_iff _)))
      ((weakEquivalence_iff _).symm.trans ((hW f).trans (weakEquivalence_iff _)))
  rw [cofibration_iff, cofibration_iff, ← trivialFibrations_llp, ← trivialFibrations_llp]
  have hE := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful E
  refine ⟨fun h X Y p hp ↦ (hE.hasLiftingProperty_map_iff (i := f) (p := p)).1 (h _ ((hT p).2 hp)),
    fun h X Y p hp ↦ ?_⟩
  have q : Arrow.mk (E.map (E.asEquivalence.inverse.map p)) ≅ Arrow.mk p :=
    Arrow.isoMk (E.asEquivalence.counitIso.app _) (E.asEquivalence.counitIso.app _)
      (E.asEquivalence.counitIso.hom.naturality p).symm
  refine (HasLiftingProperty.iff_of_arrow_iso_right _ q).1 (hE.hasLiftingProperty_map_iff.2
    (h _ ((hT _).1 ((arrow_mk_iso_iff _ q).2 hp))))

/-- An equivalence of model categories that preserves and reflects weak equivalences and fibrations
preserves and reflects cofibrant objects. -/
theorem isCofibrant_obj_iff_of_isEquivalence
    (hW : ∀ ⦃x y : A⦄ (f : x ⟶ y), WeakEquivalence (E.map f) ↔ WeakEquivalence f)
    (hF : ∀ ⦃x y : A⦄ (f : x ⟶ y), Fibration (E.map f) ↔ Fibration f) (x : A) :
    IsCofibrant (E.obj x) ↔ IsCofibrant x := by
  rw [isCofibrant_iff_of_isInitial (E.map (initial.to x)) (initialIsInitial.isInitialObj E),
    cofibration_map_iff_of_isEquivalence E hW hF, isCofibrant_iff]

/-- An equivalence of combinatorial model categories that preserves and reflects weak equivalences
and reflects fibrations preserves and reflects homotopy colimits. -/
theorem isHomotopyColimit_mapCocone_iff_of_isEquivalence
    (hA : IsCombinatorialModelCategory.{w} A) (hB : IsCombinatorialModelCategory.{w} B)
    (hW : ∀ ⦃x y : A⦄ (f : x ⟶ y), WeakEquivalence (E.map f) ↔ WeakEquivalence f)
    (hF : ∀ ⦃x y : A⦄ (f : x ⟶ y), Fibration (E.map f) → Fibration f)
    {F : I ⥤ A} (c : Cocone F) :
    letI := hA.isLocallyPresentable
    letI := hB.isLocallyPresentable
    IsHomotopyColimit (E.mapCocone c) ↔ IsHomotopyColimit c := by
  let := hA.isLocallyPresentable
  let := hB.isLocallyPresentable
  obtain ⟨J, K, _, _, -, -, hJ, hK⟩ := hA.exists_generators
  obtain ⟨J', K', _, _, -, -, hJ', hK'⟩ := hB.exists_generators
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hJ hK F
  let R' : ProjectiveCofibrantReplacement (F ⋙ E) :=
    { diagram := R.diagram ⋙ E
      hom := Functor.whiskerRight R.hom E
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun i ↦
        (hW _).2 ((diagramWeakEquivalences_iff _).1 R.weakEquivalence i)
      cofibrant := isProjectivelyCofibrant_comp E (fun _ _ f ↦ (hW f).1) hF R.cofibrant }
  have h : R'.comparison (E.mapCocone c) =
      (preservesColimitIso E R.diagram).inv ≫ E.map (R.comparison c) := by
    refine colimit.hom_ext fun i ↦ ?_
    refine (R'.ι_comparison _ i).trans ?_
    refine Eq.trans ?_ (ι_preservesColimitIso_inv_assoc E R.diagram i _).symm
    exact (E.map_comp _ _).symm.trans
      ((congrArg E.map (R.ι_comparison c i).symm).trans (E.map_comp _ _))
  rw [isHomotopyColimit_iff_of_projectiveReplacement hJ' hK' _ R', h,
    isHomotopyColimit_iff_of_projectiveReplacement hJ hK c R, weakEquivalence_precomp_iff, hW]

end HigherAlgebra
