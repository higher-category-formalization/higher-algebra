module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
import HigherAlgebra.DGCategory.Nerve.DerivedHeart
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction

/-!
# Projective objects in the nerve of complexes

Let `A` be an abelian category, and let `M` be the nerve of the complexes of projective objects of
`A` that vanish in low degrees. We consider the inclusion of the projective objects in `M`, as
complexes that are concentrated in degree zero.

If `A` has enough projective objects, then this inclusion is fully faithful. Its values are in the
heart, which is equivalent to the nerve of `A` by homology in degree zero, and homology in degree
zero recovers the projective object.

The inclusion also preserves finite coproducts in the homotopy category. The homotopy category of
`M` is a full subcategory of the homotopy category of complexes, and there the inclusion in degree
zero is an additive functor.

Finally, a chain map from a projective object in degree zero to a complex without homology in degree
zero is null-homotopic. So a projective object in degree zero has only one map to an object of the
connective part, shifted by one (`IsDegreeZeroInclusion.subsingleton_hom`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory HigherAlgebra.Homology
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet (Edge mapHomotopyCategory)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A chain map from a complex of projective objects that is concentrated in degree zero is
null-homotopic if the target has no homology in degree zero. -/
private theorem nonempty_homotopy_zero {X Y : ChainComplex (isProjective A).FullSubcategory ℤ}
    (f : X ⟶ Y) (hX : ∀ n ≠ 0, IsZero (X.X n))
    (hY : IsZero ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj Y).homology 0)) :
    Nonempty (Homotopy f 0) := by
  let K := ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj Y
  have h₁ : (ComplexShape.down ℤ).Rel 1 0 := by simp
  have h₂ : (ComplexShape.down ℤ).Rel 0 (-1) := by simp
  have hK : (K.sc' 1 0 (-1)).Exact :=
    (HomologicalComplex.exactAt_iff' _ 1 0 (-1) (ComplexShape.prev_eq' _ h₁)
      (ComplexShape.next_eq' _ h₂)).1 ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hY)
  have : Projective (X.X 0).obj := (X.X 0).property
  have hf : f.f 0 ≫ Y.d 0 (-1) = 0 := by
    rw [f.comm, (hX (-1) (by lia)).eq_of_src (f.f (-1)) 0, comp_zero]
  obtain ⟨h, hh⟩ : ∃ h : (X.X 0).obj ⟶ (Y.X 1).obj, h ≫ (Y.d 1 0).hom = (f.f 0).hom :=
    ⟨hK.liftFromProjective (f.f 0).hom (congrArg (fun g ↦ g.hom) hf),
      hK.liftFromProjective_comp _ _⟩
  let φ (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) : X.X i ⟶ Y.X j :=
    if hi : i = 0 then (X.XIsoOfEq hi).hom ≫ ObjectProperty.homMk h ≫
      (Y.XIsoOfEq (by have : i + 1 = j := hij; lia)).hom else 0
  have key : f = Homotopy.nullHomotopicMap' φ := by
    ext n : 1
    by_cases hn : n = 0
    · subst hn
      rw [Homotopy.nullHomotopicMap'_f h₁ h₂, (hX (-1) (by lia)).eq_of_tgt (X.d 0 (-1)) 0]
      refine ObjectProperty.hom_ext _ ?_
      simp [φ, hh]
    · exact (hX n hn).eq_of_src _ _
  exact ⟨(Homotopy.ofEq key).trans (Homotopy.nullHomotopy' φ)⟩

variable {M : (fullChainComplexDGCategory
    (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}

/-- The inclusion of the projective objects in degree zero is fully faithful. -/
theorem IsDegreeZeroInclusion.isFullyFaithful [EnoughProjectives A]
    (hj : M.IsDegreeZeroInclusion j) : SimplicialMap.IsFullyFaithful j := by
  let E := (boundedBelow (isProjective A).FullSubcategory).ι ⋙
    (isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 0
  obtain ⟨G, -, hG⟩ := M.exists_homologyFunctor 0
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_hom_nerve G
  have hjΨ : j ≫ Ψ = nerveMap (degreeZeroComplex A ⋙ E) := by
    refine (existsUnique_hom_nerve (mapHomotopyCategory j ⋙ G)).unique
      (fun s ↦ (hΨ (j.app _ s)).trans (congrArg (ComposableArrows.arrowEquiv.symm <|
        G.mapArrow.obj ·) (SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
          (Edge.mk' (j.app _ s)).toTruncated ((Edge.mk' s).map j).toTruncated rfl))) fun s ↦ ?_
    rw [hj.mapHomotopyCategory_comp_eq (E := E) hG]
    refine Eq.trans ?_ (congrArg (fun f ↦ ComposableArrows.mk₁ ((degreeZeroComplex A ⋙ E).map f))
      (nerveHomotopyCategoryFunctor_map _ (Edge.mk' s)).symm)
    exact (congrArg ((nerveMap (degreeZeroComplex A ⋙ E)).app _)
      ((nerve.mk₁_homEquiv_apply (Edge.mk' s)).trans (ComposableArrows.mk₁_hom s)).symm).trans
        (nerveMap_app_mk₁ _ _)
  let j' : CategoryTheory.nerve _ ⟶ (M.heart : SSet) := SSet.Subcomplex.lift j
    (range_le_fullSubcategory_of_vertices _ j fun x ↦ hj.mem_heart (.mk x))
  have hj' : j' ≫ M.heart.ι = j := SSet.Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful (M.heart.ι ≫ Ψ) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_heart fun t ↦ (hΨ t.1).trans
          (congrArg ComposableArrows.arrowEquiv.symm (hG _ _ (Edge.mk' t.1)))))).1
  have hj'' : SimplicialMap.IsFullyFaithful (j' ≫ M.heart.ι ≫ Ψ) := by
    rw [← Category.assoc, hj', hjΨ]
    exact isFullyFaithful_nerveMap
      ((isProjective A).fullyFaithfulι.ofIso (degreeZeroComplexHomologyIso A).symm)
  have := M.quasicategory
  rw [← hj']
  exact (hj''.of_comp hι).comp (isFullyFaithful_fullSubcategory_ι _)

/-- The inclusion of the projective objects in degree zero preserves finite coproducts in the
homotopy category. -/
theorem IsDegreeZeroInclusion.preservesFiniteCoproducts (hj : M.IsDegreeZeroInclusion j) :
    PreservesFiniteCoproducts (mapHomotopyCategory j) := by
  obtain ⟨F, _, _, -, -, -, hF⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  have h : mapHomotopyCategory j ⋙ F = nerveHomotopyCategoryFunctor _ ⋙
      HomologicalComplex.single _ (.down ℤ) 0 ⋙ HomotopyCategory.quotient _ _ :=
    hj.mapHomotopyCategory_comp_eq (E := (boundedBelow _).ι ⋙ HomotopyCategory.quotient _ _) hF
  have : PreservesFiniteCoproducts (mapHomotopyCategory j ⋙ F) := h ▸ inferInstance
  exact ⟨fun n ↦ preservesColimitsOfShape_of_reflects_of_preserves (mapHomotopyCategory j) F⟩

/-- Let the complex of `x` be concentrated in degree zero, and let `y` have no homology in degree
zero. Then every two maps from `x` to `y` in the homotopy category are equal. -/
private theorem subsingleton_hom_of_isZero_homology_zero {x y : M.toSSet _⦋0⦌}
    (hx : ∀ n ≠ 0, IsZero ((M.vertex x).obj.X n)) (hy : IsZero ((M.complex y).homology 0)) :
    Subsingleton (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
  have := M.quasicategory
  obtain ⟨F, _, _, -, hobj, -, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  suffices h : ∀ g h : F.obj (.mk x) ⟶ F.obj (.mk y), g = h from
    ⟨fun g h' ↦ F.map_injective (h _ _)⟩
  rw [hobj, hobj]
  suffices h : ∀ g : (HomotopyCategory.quotient (isProjective A).FullSubcategory (.down ℤ)).obj
      (M.vertex x).obj ⟶ (HomotopyCategory.quotient _ _).obj (M.vertex y).obj, g = 0 from
    fun g g' ↦ (h g).trans (h g').symm
  intro g
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  exact (HomotopyCategory.eq_of_homotopy _ _ (nonempty_homotopy_zero f hx hy).some).trans
    (CategoryTheory.Functor.map_zero _ _ _)

/-- An object of `M` given by a projective object in degree zero has no maps to the first class of
the t-structure, shifted by one. -/
theorem IsDegreeZeroInclusion.subsingleton_hom [EnoughProjectives A]
    (hj : M.IsDegreeZeroInclusion j)
    (x : (CategoryTheory.nerve (isProjective A).FullSubcategory) _⦋0⦌)
    (Y : M.toSSet.HomotopyCategory) (hY : shift M.connective 1 Y) :
    Subsingleton (SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) x) ⟶ Y) := by
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  refine subsingleton_hom_of_isZero_homology_zero (fun n hn ↦ ?_)
    (shift_connective_mk_iff.1 hY 0 zero_lt_one)
  exact (congrArg (fun K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory ↦
    IsZero (K.obj.X n)) (hj.vertex_eq x)).mpr
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

end HigherAlgebra.DGCategory.NerveModel
