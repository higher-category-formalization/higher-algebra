module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.Quasicategories.NerveHomotopyCategory
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The inclusion of the projective objects in degree zero

Let `A` be an abelian category, and let `M` be the nerve of the complexes of projective objects of
`A` that vanish in low degrees. A projective object gives a complex that is concentrated in degree
zero. This defines a map from the ordinary nerve of the category of projective objects to `M`, which
sends a chain of maps to a simplex without higher homotopies. We show that there is exactly one such
map, that its values are in the heart, and that homology in degree zero is an inverse on its values.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory HigherAlgebra.Homology
open HigherAlgebra.Quasicategories
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The zero object is projective. -/
instance containsZero_isProjective : (isProjective A).ContainsZero :=
  ⟨_, isZero_zero A, Projective.zero_projective⟩

/-- The functor that sends a projective object to the complex that is concentrated in degree zero,
as a bounded below complex of projective objects. -/
@[expose] noncomputable def degreeZeroComplex : (isProjective A).FullSubcategory ⥤
    (boundedBelow (isProjective A).FullSubcategory).FullSubcategory :=
  (boundedBelow _).lift (HomologicalComplex.single _ (.down ℤ) 0) fun _ ↦
    Filter.eventually_atBot.2 ⟨-1, fun _ h ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩

/-- A projective object is the homology in degree zero of its complex in degree zero. -/
noncomputable def degreeZeroComplexHomologyIso : degreeZeroComplex A ⋙ (boundedBelow _).ι ⋙
    (isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      (isProjective A).ι :=
  Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex (isProjective A).ι
    (.down ℤ) 0) (HomologicalComplex.homologyFunctor _ _ 0) ≪≫
      Functor.isoWhiskerLeft (isProjective A).ι
        (HomologicalComplex.homologyFunctorSingleIso A (.down ℤ) 0)

variable {A}

namespace NerveModel

variable (M : (fullChainComplexDGCategory
  (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- A map from the nerve of the category of projective objects is the inclusion in degree zero if it
sends a chain of maps to the family of the chain of complexes that are concentrated in degree zero.
This family has no higher homotopies. -/
@[expose] def IsDegreeZeroInclusion
    (j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet) :
    Prop :=
  ∀ (n : ℕ) (s : ComposableArrows (isProjective A).FullSubcategory n),
    (M.equiv n (j.app (.op ⦋n⦌) s)).1 =
      ofComposableArrows fullChainMapEquivZeroCycles (s ⋙ degreeZeroComplex A)

/-- There is exactly one inclusion in degree zero. -/
theorem existsUnique_isDegreeZeroInclusion : ∃! j, M.IsDegreeZeroInclusion j := by
  let u {X Y : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory} :
      (X ⟶ Y) ≃ (fullChainComplexDGCategory _).zeroCycles X Y := fullChainMapEquivZeroCycles
  obtain ⟨φ, hφ, -⟩ := M.exists_nerve_iso_strictSubcomplex u
    (fun X ↦ chainMapEquivZeroCycles_id X.obj)
      fun _ _ _ f g ↦ chainMapEquivZeroCycles_comp f.hom g.hom
  let j : CategoryTheory.nerve (isProjective A).FullSubcategory ⟶ M.toSSet :=
    { app Δ := ↾fun c ↦ (φ.hom ≫ M.strictSubcomplex.ι).app Δ (c ⋙ degreeZeroComplex A)
      naturality _ _ α := ConcreteCategory.hom_ext _ _ fun c ↦
        ConcreteCategory.congr_hom ((φ.hom ≫ M.strictSubcomplex.ι).naturality α)
          (c ⋙ degreeZeroComplex A) }
  have hj : M.IsDegreeZeroInclusion j := fun n s ↦ hφ n _
  exact ⟨j, hj, fun j' hj' ↦ SSet.hom_ext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    (M.equiv Δ.unop.len).injective (Subtype.ext ((hj' _ c).trans (hj _ c).symm))⟩

variable {M} {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶
  M.toSSet}

/-- The complex of a value of the inclusion in degree zero. -/
theorem IsDegreeZeroInclusion.vertex_eq (hj : M.IsDegreeZeroInclusion j)
    (x : ComposableArrows (isProjective A).FullSubcategory 0) :
    M.vertex (j.app (.op ⦋0⦌) x) = (degreeZeroComplex A).obj (x.obj 0) :=
  congrArg (fun y : (fullChainComplexDGCategory _).Family 0 ↦ y.1 0) (hj 0 x)

/-- The chain map of the image of an edge is the morphism of the edge, as a map of complexes that
are concentrated in degree zero. -/
theorem IsDegreeZeroInclusion.mk₁_edgeEquivFullChainMap (hj : M.IsDegreeZeroInclusion j)
    {x y : CategoryTheory.nerve (isProjective A).FullSubcategory _⦋0⦌} (t : Edge x y) :
    ComposableArrows.mk₁ (M.edgeEquivFullChainMap _ _ (t.map j)) =
      ComposableArrows.mk₁ (nerve.homEquiv t) ⋙ degreeZeroComplex A :=
  ofComposableArrows_injective (D := fullChainComplexDGCategory _) fullChainMapEquivZeroCycles
    ((equiv_edge_eq_ofComposableArrows_fullChainMap _).symm.trans ((hj 1 t.edge).trans
      (congrArg (fun F : ComposableArrows _ 1 ↦ ofComposableArrows fullChainMapEquivZeroCycles
        (F ⋙ degreeZeroComplex A))
          ((nerve.mk₁_homEquiv_apply t).trans (ComposableArrows.mk₁_hom t.edge)).symm)))

/-- Let `H` be a functor on the homotopy category of `M` that sends each edge to the value of `E` on
its chain map. Then the inclusion in degree zero followed by `H` sends a projective object to the
value of `E` on the complex that is concentrated in degree zero. -/
theorem IsDegreeZeroInclusion.mapHomotopyCategory_comp_eq (hj : M.IsDegreeZeroInclusion j)
    {B : Type*} [Category* B] {H : M.toSSet.HomotopyCategory ⥤ B}
    {E : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory ⥤ B}
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
      Arrow.mk (H.map (homMk t)) = Arrow.mk (E.map (M.edgeEquivFullChainMap x y t))) :
    mapHomotopyCategory j ⋙ H = nerveHomotopyCategoryFunctor _ ⋙ degreeZeroComplex A ⋙ E :=
  homotopyCategory_functor_ext fun _ _ t ↦ (hH _ _ (t.map j)).trans
    ((congrArg (fun F : ComposableArrows _ 1 ↦ E.mapArrow.obj (ComposableArrows.arrowEquiv F))
      (hj.mk₁_edgeEquivFullChainMap t)).trans
        (congrArg (fun f ↦ Arrow.mk (E.map ((degreeZeroComplex A).map f)))
          (nerveHomotopyCategoryFunctor_map _ t).symm))

/-- The values of the inclusion in degree zero are in the heart. -/
theorem IsDegreeZeroInclusion.mem_heart (hj : M.IsDegreeZeroInclusion j)
    (X : (CategoryTheory.nerve (isProjective A).FullSubcategory).HomotopyCategory) :
    (M.connective ⊓ M.coconnective) ((mapHomotopyCategory j).obj X) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  have h (n : ℤ) (hn : n ≠ 0) : IsZero ((M.complex (j.app _ x)).homology n) := by
    refine (congrArg (fun K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory ↦
      IsZero ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K.obj).homology n))
        (hj.vertex_eq x)).mpr ?_
    exact (HomologicalComplex.isZero_single_obj_homology (.down ℤ) 0 _ n hn).of_iso
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (isProjective A).ι (.down ℤ) 0).app _))
  exact ⟨connective_mk_iff.2 fun n hn ↦ h n hn.ne, coconnective_mk_iff.2 fun n hn ↦ h n hn.ne'⟩

/-- Homology in degree zero is a left inverse of the inclusion in degree zero. -/
theorem IsDegreeZeroInclusion.nonempty_homology_iso (hj : M.IsDegreeZeroInclusion j)
    {H : M.toSSet.HomotopyCategory ⥤ A} (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
      ComposableArrows.mk₁ (H.map (homMk t)) =
        ComposableArrows.mk₁ (homologyMap (complexMap t) 0)) :
    Nonempty (mapHomotopyCategory j ⋙ H ≅ nerveHomotopyCategoryFunctor _ ⋙ (isProjective A).ι) := by
  let E := (boundedBelow (isProjective A).FullSubcategory).ι ⋙
    (isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 0
  exact ⟨eqToIso (hj.mapHomotopyCategory_comp_eq (E := E) fun x y t ↦
    congrArg ComposableArrows.arrowEquiv (hH x y t)) ≪≫
      Functor.isoWhiskerLeft _ (degreeZeroComplexHomologyIso A)⟩

end NerveModel

end HigherAlgebra.DGCategory
