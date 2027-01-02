module

public import HigherAlgebra.Operad.FreeAlgebras.UniversalArrows
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Adjunction.UniversalArrowSubcategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# The universal property of free algebras

Let `q : C ⟶ O` be a fibration of ∞-operads and let `i : A ⟶ B` and `j : B ⟶ O` be maps of
∞-operads. Composition with `i` is a functor `θ` from the `B`-algebras in `C` over `O` to the
`A`-algebras in `C` over `O`. If a morphism `f : F ⟶ θ F'` exhibits `F'` as a free algebra on `F`,
then composition with `f` is an equivalence from the maps `F' ⟶ F''` to the maps `F ⟶ θ F''`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherAlgebra.Adjunction
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace sectionSpaceHomEquiv
  HasSimplicialHomotopyInverse)
open HigherAlgebra.Quasicategory HigherAlgebra.Operad.StrictConcatenation
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {A B C O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} {i : A ⟶ B} {j : B ⟶ O}

private theorem isOperadMap_of_vertex (F : (relativeAlgebraSubcomplex r j q : SSet.{u}) _⦋0⦌) :
    IsOperadMap (j ≫ r) (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F.1).left := by
  rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion (Q := IsOperadMap (j ≫ r) (q ≫ r)) F]
  exact prop_of_mapsOverSubcomplex (Q := IsOperadMap (j ≫ r) (q ≫ r)) F

/-- The homotopy of an arrow between lifts is the uncurried form of the arrow. -/
private theorem sectionSpaceHomEquiv_eq_uncurry (e : Δ[1] ⟶ sectionSpace q j) :
    (sectionSpaceHomEquiv q j Δ[1] e).val =
      uncurry (e ≫ pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint j)) :=
  rfl

private theorem isUniversalArrowAt_of_eq_fullSubcategory {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {R : X ⟶ Y} {S : X.Subcomplex} {T : Y.Subcomplex}
    {P : ObjectProperty X.HomotopyCategory} {Q : ObjectProperty Y.HomotopyCategory}
    (hS : S = fullSubcategory X P) (hT : T = fullSubcategory Y Q) [(S : SSet.{u}).Quasicategory]
    [(T : SSet.{u}).Quasicategory] {θ : (S : SSet.{u}) ⟶ (T : SSet.{u})}
    (hθ : θ ≫ T.ι = S.ι ≫ R) {x : (T : SSet.{u}) _⦋0⦌} {y z : (S : SSet.{u}) _⦋0⦌}
    (f : Edge x (θ.app (op ⦋0⦌) y)) {f' : Edge x.1 (R.app (op ⦋0⦌) y.1)}
    (hf : f'.edge = f.edge.1) (hu : IsUniversalArrowAt R f' z.1) :
    HasSimplicialHomotopyInverse (UniversalMappingMap θ x y z f) := by
  subst hS hT
  exact isUniversalArrowAt_iff_hasSimplicialHomotopyInverse.1
    (IsUniversalArrowAt.of_fullSubcategory hθ f hf hu)

private theorem exists_eq_fullSubcategory (r : O ⟶ FinitePointed.nerve.{u}) (j : B ⟶ O)
    (q : C ⟶ O) :
    ∃ P : ObjectProperty (sectionSpace q j).HomotopyCategory,
      relativeAlgebraSubcomplex r j q = fullSubcategory (sectionSpace q j) P :=
  ⟨fun F ↦ IsOperadMap (j ≫ r) (q ≫ r)
    (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) (HomotopyCategory.objEquiv F)).left, rfl⟩

/-- Free algebras have the universal property. Let `θ` be the restriction of algebras along the map
of ∞-operads `i : A ⟶ B`, and let the morphism `f : F ⟶ θ F'` exhibit `F'` as a free algebra on `F`.
Then composition with `f` is an equivalence from the maps `F' ⟶ F''` to the maps `F ⟶ θ F''`. -/
theorem hasSimplicialHomotopyInverse_of_exhibitsFreeAlgebra [A.Quasicategory]
    [B.Quasicategory] [C.Quasicategory] [O.Quasicategory]
    {pA : A ⟶ FinitePointed.nerve.{u}} {p : B ⟶ FinitePointed.nerve.{u}}
    {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})}
    [(relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}).Quasicategory]
    (hpA : IsInfinityOperad pA) (hp : IsInfinityOperad p)
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (hconcat : ConcatenatesOperadicColimits r q) (hi : IsOperadMap pA p i)
    (hj : IsOperadMap p r j) (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
    {θ : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u})}
    (hθ : θ ≫ (relativeAlgebraSubcomplex r (i ≫ j) q).ι =
      (relativeAlgebraSubcomplex r j q).ι ≫ sectionSpaceRestrictTo q i rfl)
    {F : (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}) _⦋0⦌}
    {F' : (relativeAlgebraSubcomplex r j q : SSet.{u}) _⦋0⦌} (f : Edge F (θ.app (op ⦋0⦌) F'))
    (hf : ExhibitsFreeAlgebra r q j pA p g
      (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F'.1).left
      (uncurry (SSet.yonedaEquiv.symm f.edge ≫ (relativeAlgebraSubcomplex r (i ≫ j) q).ι ≫
        pullback.fst _ _)))
    (F'' : (relativeAlgebraSubcomplex r j q : SSet.{u}) _⦋0⦌) :
    HasSimplicialHomotopyInverse (UniversalMappingMap θ F F' F'' f) := by
  obtain rfl : j ≫ r = p := hj.1
  obtain rfl : (i ≫ j) ≫ r = pA := (Category.assoc _ _ _).trans hi.1
  have := hq.quasicategory_relativeAlgebraSubcomplex (α := j)
  have hqi : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hX : (sectionSpace q j).Quasicategory := quasicategory_sectionSpace_of_innerFibration _ _
  have hY : (sectionSpace q (i ≫ j)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration _ _
  have hθ' : (θ.app (op ⦋0⦌) F').1 = (sectionSpaceRestrictTo q i rfl).app (op ⦋0⦌) F'.1 :=
    congrArg (fun k : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶ sectionSpace q (i ≫ j) ↦
      k.app (op ⦋0⦌) F') hθ
  let f' : Edge F.1 ((sectionSpaceRestrictTo q i rfl).app (op ⦋0⦌) F'.1) :=
    Edge.mk f.edge.1 (congrArg Subtype.val f.src_eq) ((congrArg Subtype.val f.tgt_eq).trans hθ')
  have e : SSet.yonedaEquiv.symm f.edge ≫ (relativeAlgebraSubcomplex r (i ≫ j) q).ι =
      SSet.yonedaEquiv.symm f'.edge :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
  obtain ⟨P, hP⟩ := exists_eq_fullSubcategory r j q
  obtain ⟨Q, hQ⟩ := exists_eq_fullSubcategory r (i ≫ j) q
  refine isUniversalArrowAt_of_eq_fullSubcategory (X := sectionSpace q j)
    (Y := sectionSpace q (i ≫ j)) hP hQ hθ f (f' := f') rfl
      (isUniversalArrowAt_of_exhibitsFreeAlgebra hpA hp hr hs hq hconcat hi hj hg f'
        (isOperadMap_of_vertex F) (isOperadMap_of_vertex F') (isOperadMap_of_vertex F'') ?_)
  rw [sectionSpaceHomEquiv_eq_uncurry, ← e]
  exact hf

end HigherAlgebra.Operad
