module

public import HigherAlgebra.AdjointableDiagrams.SubobjectArrows
public import HigherAlgebra.SimplicialCategory.CatInfinityFunctorComposition
public import HigherAlgebra.SimplicialCategory.FibrantArrows
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Monoidal.InternalHomComposition
import HigherAlgebra.SimplicialSet.InternalHomLift
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherToposTheory.Chapter5.CompactDiagramShapes
import HigherToposTheory.Chapter5.EnrichedPresheafWeightedRealization
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# The functor categories `Fun(A, C)` as a simplicial functor of `C`

Let `A` be a small simplicial set. We define the simplicial functor `diagramCategoryFunctor A` from
the simplicial category of small ∞-categories to itself that sends `C` to `Fun(A, C)`, and show that
it induces a right adjoint functor `Cat∞ ⟶ Cat∞` (`exists_leftAdjoint_diagramCategoryFunctor`).

For a monomorphism `i : A ⟶ B` the restriction `Fun(B, C) ⟶ Fun(A, C)` is a categorical fibration.
This gives a simplicial functor `diagramRestriction i` to the simplicial category of fibrant arrows,
whose source and target are the functors `Fun(B, -)` and `Fun(A, -)`.
-/

public section

open CategoryTheory HigherAlgebra.InternalHom MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison simplicialULiftExpComparison_pre isIso_simplicialULiftExpComparison
  IsQuasicategoryLeftAdjoint simplicialNerveFunctor simplicialGeometricWeakEquivalences)
open HigherToposTheory.EnrichedPresheafWeightedRealization (uncurry_tensorHom_eComp)
open HigherToposTheory.CocompletionInclusionAdjoint LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

private theorem eq_comp_of_eq {𝒱 : Type*} [Category* 𝒱] {X Y Z T : 𝒱} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} (h : a ≫ b = c) (d : Z ⟶ T) : a ≫ b ≫ d = c ≫ d := by
  rw [← Category.assoc, h]

private theorem comp_iso_aux {𝒱 : Type*} [Category* 𝒱] {X₀ X₁ X₂ X₃ X₄ Y : 𝒱} (a : X₀ ⟶ X₁)
    (b : X₁ ⟶ X₂) (e : Y ≅ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    (a ≫ b ≫ e.inv) ≫ e.hom ≫ c ≫ d = a ≫ (b ≫ c) ≫ d := by simp

section Internal

variable {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [MonoidalClosed 𝒱]

/-- Composition with a diagram, as a map from `[C, D]` to `[[A, C], [A, D]]`. -/
private def post (A C D : 𝒱) : (ihom C).obj D ⟶ (ihom ((ihom A).obj C)).obj ((ihom A).obj D) :=
  curry (MonoidalClosed.comp A C D)

private theorem id_post (A C : 𝒱) : MonoidalClosed.id C ≫ post A C C = MonoidalClosed.id _ := by
  rw [post, ← curry_natural_left]
  refine congrArg curry ?_
  exact (Iso.inv_comp_eq _).1 (MonoidalClosed.comp_id A C) |>.trans (Category.comp_id _)

private theorem comp_post (A C D E : 𝒱) : MonoidalClosed.comp C D E ≫ post A C E =
    (post A C D ⊗ₘ post A D E) ≫ MonoidalClosed.comp _ _ _ := by
  apply uncurry_injective
  rw [← enrichedCategorySelf_comp ((ihom A).obj C), uncurry_tensorHom_eComp, uncurry_natural_left,
    post, post, post, uncurry_curry, uncurry_curry, uncurry_curry, MonoidalClosed.assoc]

private theorem post_pre {A B : 𝒱} (i : A ⟶ B) (C D : 𝒱) :
    post B C D ≫ (ihom _).map ((pre i).app D) = post A C D ≫ (pre ((pre i).app C)).app _ := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_pre_app, post, post, uncurry_curry, uncurry_curry]
  simpa using tensorHom_comp_pre_app (𝟙 _) (𝟙 _) i

private theorem curry'_eq_id_comp {C D : 𝒱} (f : C ⟶ D) :
    curry' f = MonoidalClosed.id C ≫ (ihom C).map f := by
  rw [← curry'_id, curry'_ihom_map, Category.id_comp]

private theorem curry'_post (A : 𝒱) {C D : 𝒱} (f : C ⟶ D) :
    curry' f ≫ post A C D = curry' ((ihom A).map f) := by
  rw [post, ← curry_natural_left, whiskerLeft_curry'_comp]
  rfl

/-- The universal property of `η : A ⊗ C ⟶ R` in terms of composition with diagrams. -/
private theorem post_pre_curry {A C R : 𝒱} (η : A ⊗ C ⟶ R) (D : 𝒱) :
    post A R D ≫ (pre (curry η)).app _ = (pre η).app D ≫ ihomCurry A C D := by
  apply uncurry_injective
  apply uncurry_injective
  have h := uncurry_tensorHom_eComp (curry η) (𝟙 ((ihom R).obj D))
  rw [enrichedCategorySelf_comp, tensorHom_id, uncurry_curry, uncurry_id_eq_ev] at h
  rw [uncurry_pre_app, post, uncurry_curry, h, uncurry_natural_left, uncurry_natural_left,
    uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev]

end Internal

section Lift

/-- The mapping space of two ∞-categories as a part of the ∞-category of functors. -/
private def homι (C D : SmallQuasicategory.{u}) :
    ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) ⟶ L.obj ((ihom C.1).obj D.1) :=
  (catInfinity.homIsoULiftEquivalenceCore C D).hom ≫ L.map (equivalenceCore _).ι

private theorem homι_comp (C D : SmallQuasicategory.{u}) :
    homι C D ≫ simplicialULiftExpComparison.{u, u + 1} C.1 D.1 = catInfinity.homInclusion C D :=
  (Category.assoc _ _ _).trans (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D)

/-- The ∞-category of functors `Fun(A, C)`. -/
abbrev diagramCategory (A : SSet.{u}) (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u} :=
  ⟨(ihom A).obj C.1, have := C.2; inferInstance⟩

variable (A : SSet.{u})

/-- The action of `Fun(A, -)` on mapping spaces. -/
def diagramCategoryMap (C D : SmallQuasicategory.{u}) :
    ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) ⟶
      ((diagramCategory A C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] diagramCategory A D) :=
  (catInfinity.homIsoULiftEquivalenceCore C D).hom ≫
    L.map (equivalenceCoreMap (post A C.1 D.1)) ≫
      (catInfinity.homIsoULiftEquivalenceCore (diagramCategory A C) (diagramCategory A D)).inv

private theorem diagramCategoryMap_homι (C D : SmallQuasicategory.{u}) :
    diagramCategoryMap A C D ≫ homι _ _ = homι C D ≫ L.map (post A C.1 D.1) := by
  simp only [diagramCategoryMap, homι, Category.assoc, Iso.inv_hom_id_assoc, ← L.map_comp]
  exact congrArg (fun t ↦ _ ≫ L.map t) (equivalenceCoreMap_ι _)

private theorem diagramCategoryMap_homInclusion (C D : SmallQuasicategory.{u}) :
    diagramCategoryMap A C D ≫
        catInfinity.homInclusion (diagramCategory A C) (diagramCategory A D) =
      homι C D ≫ L.map (post A C.1 D.1) ≫ simplicialULiftExpComparison.{u, u + 1} _ _ := by
  rw [← homι_comp, ← Category.assoc, diagramCategoryMap_homι, Category.assoc]

private theorem eId_homι (C : SmallQuasicategory.{u}) :
    eId SSet.{u + 1} (C : catInfinitySimplicial.{u}) ≫ homι C C =
      Functor.LaxMonoidal.ε L ≫ L.map (MonoidalClosed.id C.1) := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 C.1
  rw [← cancel_mono (simplicialULiftExpComparison.{u, u + 1} C.1 C.1), Category.assoc, homι_comp]
  refine (catInfinity.eId_homInclusion C).trans ?_
  have h := map_id_simplicialULiftExpComparison.{u, u + 1} (X := C.1) (MonoidalClosed.id C.1) (𝟙 _)
    (Category.comp_id _)
  rw [← h, L.map_id, Category.id_comp]

private theorem eComp_homι (C D E : SmallQuasicategory.{u}) :
    eComp SSet.{u + 1} (C : catInfinitySimplicial.{u}) D E ≫ homι C E =
      (homι C D ⊗ₘ homι D E) ≫ Functor.LaxMonoidal.μ L _ _ ≫
        L.map (MonoidalClosed.comp C.1 D.1 E.1) := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 E.1
  rw [← cancel_mono (simplicialULiftExpComparison.{u, u + 1} C.1 E.1), Category.assoc, homι_comp]
  refine (catInfinity.eComp_homInclusion C D E).trans ?_
  have h := map_comp_simplicialULiftExpComparison.{u, u + 1} (MonoidalClosed.comp C.1 D.1 E.1)
    (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
  rw [L.map_id, L.map_id, L.map_id, Category.id_comp, Category.id_comp, Category.id_comp] at h
  rw [Category.assoc, h, tensorHom_comp_tensorHom_assoc, homι_comp, homι_comp]

/-- The simplicial functor that sends an ∞-category `C` to `Fun(A, C)`. -/
@[expose]
def diagramCategoryFunctor : catInfinitySimplicial.{u} ⟶ catInfinitySimplicial.{u} where
  obj C := diagramCategory A C
  map C D := diagramCategoryMap A C D
  map_id C := by
    refine (cancel_mono (catInfinity.homInclusion _ _)).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (diagramCategoryMap_homInclusion A C C)).trans ?_
    exact (eq_comp_of_eq (eId_homι C) _).trans ((map_id_simplicialULiftExpComparison.{u, u + 1}
      _ _ (id_post A C.1)).trans (catInfinity.eId_homInclusion (diagramCategory A C)).symm)
  map_comp C D E := by
    refine (cancel_mono (catInfinity.homInclusion _ _)).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (diagramCategoryMap_homInclusion A C E)).trans ?_
    refine (eq_comp_of_eq (eComp_homι C D E) _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (catInfinity.eComp_homInclusion _ _ _))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (map_comp_simplicialULiftExpComparison.{u, u + 1} _ _ _ _
        (comp_post A C.1 D.1 E.1))).trans ?_)
    refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
    exact congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ _) (diagramCategoryMap_homInclusion A C D).symm
      (diagramCategoryMap_homInclusion A D E).symm

private theorem homPointEquiv_homι {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    catInfinity.homPointEquiv C D f ≫ homι C D =
      Functor.LaxMonoidal.ε L ≫ L.map (curry' f) := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  rw [← cancel_mono (simplicialULiftExpComparison.{u, u + 1} C.1 D.1), Category.assoc, homι_comp]
  refine (catInfinity.homPointEquiv_homInclusion f).trans ?_
  have h := map_id_simplicialULiftExpComparison.{u, u + 1} (X := C.1) (MonoidalClosed.id C.1) (𝟙 _)
    (Category.comp_id _)
  rw [L.map_id, Category.id_comp, Category.assoc] at h
  rw [curry'_eq_id_comp f, L.map_comp, Category.assoc, Category.assoc,
    simplicialULiftExpComparison_ihom_map, reassoc_of% h]
  exact curry'_eq_id_comp _

/-- `Fun(A, -)` sends a functor `f` to the composition with `f`. -/
theorem homPointEquiv_diagramCategoryMap {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    catInfinity.homPointEquiv C D f ≫ diagramCategoryMap A C D =
      catInfinity.homPointEquiv (diagramCategory A C) (diagramCategory A D) ((ihom A).map f) := by
  refine (cancel_mono (catInfinity.homInclusion _ _)).1 ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (diagramCategoryMap_homInclusion A C D)).trans ?_)
  refine (eq_comp_of_eq (homPointEquiv_homι f) _).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (homι_comp _ _)).symm.trans
    (eq_comp_of_eq (homPointEquiv_homι (C := diagramCategory A C) (D := diagramCategory A D)
      ((ihom A).map f)) _)).symm
  rw [← curry'_post, L.map_comp]
  simp only [Category.assoc]

/-- `Fun(A, -)` sends a vertex of the mapping space to the composition with the functor that belongs
to this vertex. -/
theorem homVertexEquiv_diagramCategoryMap {C D : SmallQuasicategory.{u}}
    (v : ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv _ _ ((diagramCategoryMap A C D).app _ v) =
      (ihom A).map (catInfinity.homVertexEquiv C D v) := by
  rw [← Equiv.eq_symm_apply]
  obtain ⟨f, rfl⟩ := (catInfinity.homVertexEquiv C D).symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun t ↦ SSet.unitHomEquiv _ t) (homPointEquiv_diagramCategoryMap A f)

private theorem diagramCategoryMap_whiskerRight {C R : SmallQuasicategory.{u}}
    (f : C.1 ⟶ (ihom A).obj R.1) (D : SmallQuasicategory.{u}) :
    diagramCategoryMap A R D ≫ eHomWhiskerRight SSet.{u + 1}
        (functorHom (C := C) (D := diagramCategory A R) f)
        (quasicategoryObj (diagramCategory A D)) =
      (catInfinity.homIsoULiftEquivalenceCore R D).hom ≫
        L.map (equivalenceCoreMap (post A R.1 D.1 ≫ (pre f).app ((ihom A).obj D.1))) ≫
          (catInfinity.homIsoULiftEquivalenceCore C (diagramCategory A D)).inv := by
  have e : equivalenceCoreMap (post A R.1 D.1 ≫ (pre f).app ((ihom A).obj D.1)) =
      equivalenceCoreMap (post A R.1 D.1) ≫ equivalenceCoreMap ((pre f).app ((ihom A).obj D.1)) :=
    equivalenceCoreFunctor.map_comp _ _
  refine (congrArg (_ ≫ ·) (eHomWhiskerRight_functorHom_eq _ _)).trans ?_
  rw [e, L.map_comp]
  exact comp_iso_aux _ _ _ _ _

private theorem weakEquivalence_of_iso {X Y X' Y' : SSet.{u}} (e : X ≅ X') (e' : Y ≅ Y')
    {k : X' ⟶ Y'} (hk : simplicialGeometricWeakEquivalences k) :
    simplicialGeometricWeakEquivalences (e.hom ≫ k ≫ e'.inv) := by
  rw [HigherToposTheory.simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    at hk ⊢
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The functor `Fun(A, -)` from the ∞-category of small ∞-categories to itself has a left
adjoint. -/
theorem exists_leftAdjoint_diagramCategoryFunctor :
    ∃ F, IsQuasicategoryLeftAdjoint F (simplicialNerveFunctor.map (diagramCategoryFunctor A)) := by
  have hK (C D : catInfinitySimplicial.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
    catInfinity.kanComplex_hom C D
  let η (C : SmallQuasicategory.{u}) := quasicategoryReplacementUnit.app (A ⊗ C.1)
  let F₀ (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u} :=
    ⟨quasicategoryReplacement.obj (A ⊗ C.1), inferInstance⟩
  refine (exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    (A := catInfinitySimplicial.{u}) (B := catInfinitySimplicial.{u}) (diagramCategoryFunctor A) F₀
    (fun C ↦ catInfinity.homPointEquiv C (diagramCategory A (F₀ C)) (curry (η C)))
    fun C D ↦ ?_).imp fun _ h ↦ h.1
  have := C.2
  have := D.2
  have := (F₀ C).2
  let t := post A (F₀ C).1 D.1 ≫ (pre (curry (η C))).app ((ihom A).obj D.1)
  have ht : SSet.categoricalEquivalences t := by
    rw [show t = _ from post_pre_curry (η C) D.1]
    exact MorphismProperty.comp_mem _ _ _ ((SSet.categoricalEquivalences_iff_pre _).1
      (HigherToposTheory.SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit
        (A ⊗ C.1)).categoricalEquivalences D.1)
      (MorphismProperty.of_isIso _ (ihomCurryIso A C.1 D.1).hom)
  have := kanComplex_equivalenceCore ((ihom (F₀ C).1).obj D.1)
  have := kanComplex_equivalenceCore ((ihom C.1).obj ((ihom A).obj D.1))
  have hc : simplicialGeometricWeakEquivalences (equivalenceCoreMap t) :=
    (HigherToposTheory.simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences ht))
  have h := weakEquivalence_of_iso (catInfinity.homIsoULiftEquivalenceCore (F₀ C) D)
    (catInfinity.homIsoULiftEquivalenceCore C (diagramCategory A D))
    ((HigherToposTheory.simplicialGeometricWeakEquivalences_ulift_iff.{u, u + 1} _).2 hc)
  rwa [← diagramCategoryMap_whiskerRight A (R := F₀ C) (curry (η C)) D] at h

end Lift

section Restriction

variable {A B : SSet.{u}} (i : A ⟶ B)

private theorem comp_aux {H H' K K' M M' N N' : SSet.{u}} {a : H ⟶ K} {b : H' ⟶ K'} {p : K ⟶ M}
    {q : K' ⟶ M'} {a' : H ⟶ M} {b' : H' ⟶ M'} {c : K ⊗ K' ⟶ N} {r : N ⟶ N'} {m : M ⊗ M' ⟶ N'}
    (ha : a ≫ p = a') (hb : b ≫ q = b') (hc : c ≫ r = (p ⊗ₘ q) ≫ m) :
    ((a ⊗ₘ b) ≫ c) ≫ r = (a' ⊗ₘ b') ≫ m := by
  rw [Category.assoc, hc, tensorHom_comp_tensorHom_assoc, ha, hb]

private theorem diagramCategoryMap_whisker (C D : SmallQuasicategory.{u}) :
    diagramCategoryMap B C D ≫ eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj (diagramCategory B C))
        (functorHom (C := diagramCategory B D) (D := diagramCategory A D) ((pre i).app D.1)) =
      diagramCategoryMap A C D ≫ eHomWhiskerRight SSet.{u + 1}
        (functorHom (C := diagramCategory B C) (D := diagramCategory A C) ((pre i).app C.1))
          (quasicategoryObj (diagramCategory A D)) := by
  refine (cancel_mono (catInfinity.homInclusion _ _)).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (_ ≫ ·) (eHomWhiskerLeft_functorHom_homInclusion _ _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (eHomWhiskerRight_functorHom_homInclusion _ _)).symm)
  refine (eq_comp_of_eq (diagramCategoryMap_homInclusion B C D) _).trans
    (Eq.trans ?_ (eq_comp_of_eq (diagramCategoryMap_homInclusion A C D) _).symm)
  simp only [Category.assoc]
  rw [← simplicialULiftExpComparison_ihom_map, ← simplicialULiftExpComparison_pre,
    ← L.map_comp_assoc, ← L.map_comp_assoc, post_pre]

variable [Mono i]

/-- The simplicial functor that sends `C` to the restriction from `Fun(B, C)` to `Fun(A, C)`. -/
@[expose]
def diagramRestriction :
    catInfinitySimplicial.{u} ⟶ FibrantArrow.category catInfinitySimplicial.{u} where
  obj C := AdjointableDiagrams.fibrantArrow (C := diagramCategory B C) (D := diagramCategory A C)
    ((pre i).app _)
    (by have := C.2; exact HigherToposTheory.categoricalFibrations_diagramRestriction i)
  map C D := Limits.pullback.lift (diagramCategoryMap B C D) (diagramCategoryMap A C D)
    (by exact diagramCategoryMap_whisker i C D)
  map_id C := by
    apply Limits.pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        (((diagramCategoryFunctor B).map_id C).trans (Limits.pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
        (((diagramCategoryFunctor A).map_id C).trans (Limits.pullback.lift_snd _ _ _).symm))
  map_comp C D E := by
    apply Limits.pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        (((diagramCategoryFunctor B).map_comp C D E).trans (comp_aux
          (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
          (Limits.pullback.lift_fst _ _ _)).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
        (((diagramCategoryFunctor A).map_comp C D E).trans (comp_aux
          (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _)
          (Limits.pullback.lift_snd _ _ _)).symm))

/-- On mapping spaces, the source of `diagramRestriction i` is the functor `Fun(B, -)`. -/
theorem diagramRestriction_homSrc (C D : SmallQuasicategory.{u}) :
    (diagramRestriction i).map C D ≫ FibrantArrow.homSrc _ _ = diagramCategoryMap B C D :=
  Limits.pullback.lift_fst _ _ _

/-- On mapping spaces, the target of `diagramRestriction i` is the functor `Fun(A, -)`. -/
theorem diagramRestriction_homTgt (C D : SmallQuasicategory.{u}) :
    (diagramRestriction i).map C D ≫ FibrantArrow.homTgt _ _ = diagramCategoryMap A C D :=
  Limits.pullback.lift_snd _ _ _

private theorem homVertexEquiv_comp {C D : SmallQuasicategory.{u}} {X Y : SSet.{u + 1}}
    (v : X _⦋0⦌) {f : X ⟶ Y} {g : Y ⟶ ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D)}
    {k : X ⟶ ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D)} (h : f ≫ g = k) :
    catInfinity.homVertexEquiv C D (g.app _ (f.app _ v)) =
      catInfinity.homVertexEquiv C D (k.app _ v) := by
  subst h
  rfl

/-- On vertices of mapping spaces, the source of `diagramRestriction i` sends a functor to the
composition with it. -/
theorem homVertexEquiv_diagramRestriction_homSrc {C D : SmallQuasicategory.{u}}
    (v : ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv (diagramCategory B C) (diagramCategory B D)
      ((FibrantArrow.homSrc ((diagramRestriction i).obj C) ((diagramRestriction i).obj D)).app _
        (((diagramRestriction i).map C D).app _ v)) =
      (ihom B).map (catInfinity.homVertexEquiv C D v) :=
  (homVertexEquiv_comp v (diagramRestriction_homSrc i C D)).trans
    (homVertexEquiv_diagramCategoryMap B v)

/-- On vertices of mapping spaces, the target of `diagramRestriction i` sends a functor to the
composition with it. -/
theorem homVertexEquiv_diagramRestriction_homTgt {C D : SmallQuasicategory.{u}}
    (v : ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv (diagramCategory A C) (diagramCategory A D)
      ((FibrantArrow.homTgt ((diagramRestriction i).obj C) ((diagramRestriction i).obj D)).app _
        (((diagramRestriction i).map C D).app _ v)) =
      (ihom A).map (catInfinity.homVertexEquiv C D v) :=
  (homVertexEquiv_comp v (diagramRestriction_homTgt i C D)).trans
    (homVertexEquiv_diagramCategoryMap A v)

/-- The source of `diagramRestriction i` is the functor `Fun(B, -)`. -/
theorem diagramRestriction_srcFunctor :
    diagramRestriction i ≫ FibrantArrow.srcFunctor _ = diagramCategoryFunctor B :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun C D ↦
    (Category.comp_id _).trans (diagramRestriction_homSrc i C D)

/-- The target of `diagramRestriction i` is the functor `Fun(A, -)`. -/
theorem diagramRestriction_tgtFunctor :
    diagramRestriction i ≫ FibrantArrow.tgtFunctor _ = diagramCategoryFunctor A :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun C D ↦
    (Category.comp_id _).trans (diagramRestriction_homTgt i C D)

end Restriction

end

end HigherAlgebra.SimplicialCategory
