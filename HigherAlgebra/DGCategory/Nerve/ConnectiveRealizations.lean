module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
public import HigherAlgebra.Limits.ColimitsOfShape
-- For the private theorem `isMappingPullback`.
import all HigherAlgebra.DGCategory.Nerve.ChainComplexesStable
import HigherAlgebra.DGCategory.Nerve.ConnectiveComplexes
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.DGCategory.Nerve.DiagramFamilies
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.DoldKan.JoinComplexes
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ColimitConesOfResolutions
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LeftCompleteRealizations
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Connective objects as geometric realizations of projective objects

Let `A` be an abelian category with enough projective objects and let `M` be the differential graded
nerve of the bounded below chain complexes of projective objects of `A`. We prove that every object
of `M` without homology in negative degrees is the geometric realization of a simplicial object
whose terms are projective objects in degree zero (`exists_realization_of_connective`).

A simplicial projective object `X` gives for each ordinal `n`, also for the empty one, the
simplicial object `m ↦ X ([m]ᵒᵖ ⋆ n)`. The complexes of these simplicial objects form an augmented
simplicial object `F X` of `M`. Its term of degree `n ≥ 0` is homotopy equivalent to `X [n]`, and
its value at the empty ordinal is the complex of `X` with the opposite order. By the Dold–Kan
correspondence every complex of projective objects in degrees `≥ 0` has this form up to homotopy
equivalence. So it is enough to show that `F X` is a colimit diagram.

Let `Y` be the simplicial object `m ↦ X ([m] ⋆ [0])`. Then `F Y` has an extra degeneracy, so it is a
colimit diagram. The projection `Y ⟶ X` is a split epimorphism in each degree. Its kernel `K` gives
a fiber sequence `F K ⟶ F Y ⟶ F X`. This holds for each `X`, so the theorem on resolutions in a
stable ∞-category with a t-structure shows that `F X` is a colimit diagram.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory
open HigherAlgebra.DGCategory HigherAlgebra.MappingComplex HigherAlgebra.DGNerve
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.Homology HigherAlgebra.DoldKan
open HigherAlgebra.Quasicategories HigherAlgebra.Limits
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

/-! ### The shape of the cones -/

section Shape

/-- The two models of the opposite simplex category as a small category are isomorphic. -/
private def shapeIso :
    simplicialObjectShape.{u} ≅ (simplexCategoryNerve.{u}).op :=
  nerveFunctor.mapIso (X := Cat.of (AsSmall.{u} SimplexCategoryᵒᵖ))
    (Y := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ)
    { hom := (AsSmall.down ⋙ AsSmall.up.op).toCatHom
      inv := (AsSmall.down.op ⋙ AsSmall.up).toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl } ≪≫ nerveOpIso (AsSmall.{u} SimplexCategory)

/-- The cone on the opposite simplex category is the opposite augmented simplex category. -/
private noncomputable def coneIso :
    simplicialJoin simplicialObjectShape.{u} (Δ[0] : SSet.{u}) ≅
      augmentedSimplicialObjectIndex.{u} :=
  simplicialJoinBifunctor.mapIso (Iso.prod shapeIso (Iso.refl _)) ≪≫ simplicialObjectAugmentationIso

/-- The base of the cone is the inclusion of the simplex category. -/
private theorem inl_coneIso_hom : simplicialJoinInl _ _ ≫ coneIso.{u}.hom =
    nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion.op ⋙ AsSmall.up.op) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (simplicialJoinInl_naturality _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) simplicialObjectAugmentationIso_inl).trans ?_)))
  rw [simplicialObjectAugmentationInclusion_eq]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans rfl)

/-- The apex of the cone is the empty ordinal. -/
private theorem inr_coneIso_hom : simplicialJoinInr _ _ ≫ coneIso.{u}.hom =
    simplicialObjectAugmentationPoint := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (simplicialJoinInr_naturality _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) simplicialObjectAugmentationIso_inr).trans (Category.id_comp _))))

private theorem isColimitDiagram_coneIso_iff {C : SSet.{u}} [C.Quasicategory]
    (F : augmentedSimplicialObjectIndex.{u} ⟶ C) :
    IsColimitDiagram (coneIso.hom ≫ F) ↔
      IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ F) :=
  ((isColimitDiagram_restrict_iff (isCofinal_of_isIso shapeIso.hom)
    (simplicialObjectAugmentationIso.hom ≫ F)).trans (by rfl)).symm

private theorem eq_or_exists_inl_coneIso_app (s : augmentedSimplicialObjectIndex.{u} _⦋0⦌) :
    s = nerveVertex (op ⟨WithInitial.star⟩) ∨
      ∃ k, (simplicialJoinInl _ _ ≫ coneIso.{u}.hom).app (op ⦋0⦌) k = s := by
  obtain ⟨⟨⟨a⟩⟩, rfl⟩ : ∃ a, nerveVertex a = s := ⟨s.obj 0, ComposableArrows.ext₀ rfl⟩
  rw [inl_coneIso_hom]
  cases a with
  | star => exact .inl rfl
  | of n => exact .inr ⟨nerveVertex (AsSmall.up.obj (op n)), ComposableArrows.ext₀ rfl⟩

/-- There are no edges from the empty ordinal to the other ordinals in the opposite category. -/
private theorem isEmpty_edge_inl_coneIso_app (k : simplicialObjectShape.{u} _⦋0⦌) :
    IsEmpty (SSet.Edge (nerveVertex (op ⟨WithInitial.star⟩) : augmentedSimplicialObjectIndex _⦋0⦌)
      ((simplicialJoinInl _ _ ≫ coneIso.{u}.hom).app (op ⦋0⦌) k)) := by
  rw [inl_coneIso_hom]
  exact ⟨fun e ↦ (nerve.homEquiv e).unop.down.elim⟩

end Shape

/-! ### The augmented simplicial object of a simplicial object -/

section Resolutions

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasZeroObject B]

variable (B) in
/-- The bounded below complexes as the underlying category of their differential graded category. -/
private noncomputable abbrev underlying :=
  fullChainComplexUnderlyingCategory (boundedBelow B)

/-- The complexes of the simplicial objects `X ∘ G i`, for the objects `i` of a small category. -/
private noncomputable abbrev joinDiagram {I : Type} [SmallCategory I]
    (G : I ⥤ SimplexCategory ⥤ SimplexCategory) (X : SimplicialObject B) :
    (AsSmall.{max u v} I)ᵒᵖ ⥤ (boundedBelow B).FullSubcategory :=
  AsSmall.down.op ⋙ (restrictAlong G).obj X ⋙ boundedFaceMapComplex B

omit [HasZeroObject B] in
private theorem isHomotopyInverse_of_iso {X Y : (boundedBelow B).FullSubcategory} (e : X ≅ Y) :
    (underlying B).IsHomotopyInverse e.hom e.inv :=
  isHomotopyInverse_chainComplex (f := e.hom.hom) (g := e.inv.hom)
    ⟨.ofEq (congrArg (fun f ↦ f.hom) e.hom_inv_id)⟩
    ⟨.ofEq (congrArg (fun f ↦ f.hom) e.inv_hom_id)⟩

variable (M : (fullChainComplexDGCategory (boundedBelow B)).NerveModel)

/-- The complexes of `X ([m]ᵒᵖ ⋆ n)` for the ordinals `n` as an augmented simplicial object of the
differential graded nerve. -/
private noncomputable def joinObject (X : SimplicialObject B) :
    AugmentedSimplicialObjectIn M.toSSet :=
  M.ofDiagram (underlying B) (joinDiagram augmentedRevJoin X)

private theorem areHomotopic_joinObject_shiftRight [M.toSSet.Quasicategory]
    (X : SimplicialObject B) :
    AreHomotopic (joinObject M (shiftRight X)) (EndpointSimplexCategory.augmentationInclusion ≫
      M.ofDiagram (underlying B)
        (joinDiagram (EndpointSimplexCategory.toSimplexCategory ⋙ revJoin) X)) := by
  have hF : EndpointSimplexCategory.augmentationInclusion ≫ M.ofDiagram (underlying B)
      (joinDiagram (EndpointSimplexCategory.toSimplexCategory ⋙ revJoin) X) =
        M.ofDiagram (underlying B)
      (AsSmall.down.op ⋙ (EndpointSimplexCategory.inclusion.op ⋙ (restrictAlong
        (EndpointSimplexCategory.toSimplexCategory ⋙ revJoin)).obj X) ⋙
          boundedFaceMapComplex B) := M.nerveMap_ofDiagram _ _ _
  rw [hF]
  let e := Functor.isoWhiskerLeft AsSmall.down.{0, 0, max u v}.op
    (Functor.isoWhiskerRight (restrictAlongShiftRightIso X) (boundedFaceMapComplex B))
  exact M.areHomotopic_ofDiagram e.hom fun j ↦ ⟨_, isHomotopyInverse_of_iso (e.app j)⟩

/-- The augmented simplicial object of the shift is a colimit diagram, because it has an extra
degeneracy. -/
private theorem isColimitDiagram_joinObject_shiftRight [M.toSSet.Quasicategory]
    (X : SimplicialObject B) :
    IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ joinObject M (shiftRight X)) := by
  have h := (AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension _
    (M.ofDiagram (underlying B)
      (joinDiagram (EndpointSimplexCategory.toSimplexCategory ⋙ revJoin) X)) rfl).2
  rw [augmentedSimplicialObjectConeEquiv_apply] at h
  exact (isColimitDiagram_iff_of_areHomotopic (AreHomotopic.comp_left _
    (areHomotopic_joinObject_shiftRight M X))).2 h

variable {X T K : (boundedBelow B).FullSubcategory} {a : X ⟶ T} {p : T ⟶ K} {w : a.hom ≫ p.hom = 0}

omit [HasZeroObject B] in
private theorem isMappingPullback (h : IsDegreewiseSplit (.mk a.hom p.hom w))
    {Z : (boundedBelow B).FullSubcategory} (hZ : Limits.IsZero Z.obj)
    (sq : CommSq a (ObjectProperty.homMk 0 : X ⟶ Z) p (ObjectProperty.homMk 0)) :
    (underlying B).IsMappingPullback sq where
  ext {Q _ _ _} h₁ h₂ :=
    (HigherAlgebra.isMappingPullback h hZ).ext (K := Q.obj) h₁ h₂
  exists_eq {Q _} x y hxy :=
    (HigherAlgebra.isMappingPullback h hZ).exists_eq (K := Q.obj) x y hxy

omit [HasZeroObject B] in
/-- A degreewise split sequence of complexes gives a fiber sequence. -/
private theorem isFiberSequence_square (h : IsDegreewiseSplit (.mk a.hom p.hom w))
    {Z : (boundedBelow B).FullSubcategory} (hZ : Limits.IsZero Z.obj)
    (sq : CommSq a (ObjectProperty.homMk 0 : X ⟶ Z) p (ObjectProperty.homMk 0)) :
    IsFiberSequence (M.square (underlying B) sq) := by
  refine ⟨M.isZero_of_homotopy_id_zero_of_property ⟨Z.obj, hZ, Z.property⟩ ?_,
    M.isPullbackSquare_square _ _ (isMappingPullback h hZ sq) fun Q q y ↦ ?_⟩
  · rw [M.vertex_square_zero_one (underlying B) sq]
    exact ⟨.ofEq (hZ.eq_of_src _ _)⟩
  · choose r s _ hs _ using h.exists_splitting
    refine ⟨(fun n ↦ (y : MappingComplex.Family Q.obj K.obj q) n ≫ s (n + q) :
        MappingComplex.Family Q.obj T.obj q),
      funext fun n ↦ (comp_chainMapEquivZeroCycles_left p.hom _ n).trans ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ (hs (n + q))).trans (Category.comp_id _))

/-- The augmented simplicial object of `X` is a cofiber of a map to the one of the shift of `X`. -/
private theorem exists_hasFiberSequence_joinObject [IsIdempotentComplete B]
    (hM : IsStable M.toSSet) [M.toSSet.Quasicategory] (X : SimplicialObject B) :
    ∃ (K : SimplicialObject B)
      (f : SSet.Edge (X := (ihom augmentedSimplicialObjectIndex.{max u v}).obj M.toSSet)
        (SSet.functionSpaceVertexEquiv _ _ (joinObject M K))
        (SSet.functionSpaceVertexEquiv _ _ (joinObject M (shiftRight X))))
      (g : SSet.Edge (X := (ihom augmentedSimplicialObjectIndex.{max u v}).obj M.toSSet)
        (SSet.functionSpaceVertexEquiv _ _ (joinObject M (shiftRight X)))
        (SSet.functionSpaceVertexEquiv _ _ (joinObject M X))), HasFiberSequence f g := by
  obtain ⟨K, i, w, hK⟩ := exists_splitting_of_section (shiftRightProjection X)
    (exists_section_shiftRightProjection X)
  let L : SimplicialObject B ⥤ (AsSmall.{max u v} AugmentedSimplexCategory)ᵒᵖ ⥤
      (boundedBelow B).FullSubcategory :=
    restrictAlong augmentedRevJoin ⋙ (Functor.whiskeringRight _ _ _).obj
      (boundedFaceMapComplex B) ⋙ (Functor.whiskeringLeft _ _ _).obj AsSmall.down.op
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z : ChainComplex B ℤ, Limits.IsZero Z :=
    HasZeroObject.zero (C := ChainComplex B ℤ)
  let Z : (boundedBelow B).FullSubcategory := ⟨Z₀, .of_forall fun n ↦ isZero_X_of_isZero hZ₀ n⟩
  let Z' := (Functor.const (AsSmall.{max u v} AugmentedSimplexCategory)ᵒᵖ).obj Z
  have hZ (Y : (boundedBelow B).FullSubcategory) (f f' : Z ⟶ Y) : f = f' :=
    ObjectProperty.hom_ext _ (hZ₀.eq_of_src _ _)
  have hZ' (Y : (boundedBelow B).FullSubcategory) (f f' : Y ⟶ Z) : f = f' :=
    ObjectProperty.hom_ext _ (hZ₀.eq_of_tgt _ _)
  have hw : L.map i ≫ L.map (shiftRightProjection X) = L.map 0 := by rw [← L.map_comp, w]
  have h₀ (j) : ((L.map (0 : K ⟶ X)).app j).hom = 0 :=
    (AlgebraicTopology.alternatingFaceMapComplex B ⋙
      (embeddingDownIntGE 0).extendFunctor B).map_zero _ _
  have sq : CommSq (L.map i)
      ({ app _ := ObjectProperty.homMk 0, naturality _ _ _ := hZ' _ _ _ } : _ ⟶ Z')
      (L.map (shiftRightProjection X))
      { app _ := ObjectProperty.homMk 0, naturality _ _ _ := hZ _ _ _ } := by
    refine ⟨hw.trans (NatTrans.ext (funext fun j ↦ ObjectProperty.hom_ext _ ((h₀ j).trans ?_)))⟩
    exact zero_comp.symm
  exact ⟨K, M.exists_hasFiberSequence_ofDiagram hM sq fun j ↦ isFiberSequence_square M
    (w := (congrArg (fun φ ↦ (φ.app j).hom) hw).trans (h₀ j))
    (isDegreewiseSplit_boundedFaceMapComplex (S := .mk (((restrictAlong augmentedRevJoin).map i).app
      (AsSmall.down.op.obj j)) (((restrictAlong augmentedRevJoin).map
        (shiftRightProjection X)).app (AsSmall.down.op.obj j)) (by
          rw [← NatTrans.comp_app, ← Functor.map_comp, w]
          rfl)) fun m ↦ hK _) hZ₀ _⟩

end Resolutions

/-! ### Complexes of projective objects -/

section Projective

variable {A : Type u} [Category.{v} A] [Abelian A]
  (M : (fullChainComplexDGCategory
    (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

private theorem connective_joinObject (X : SimplicialObject (isProjective A).FullSubcategory)
    (s : augmentedSimplicialObjectIndex.{max u v} _⦋0⦌) :
    M.connective (SSet.HomotopyCategory.mk ((joinObject M X).app (op ⦋0⦌) s)) :=
  connective_mk_iff.2 fun n hn ↦ isZero_homology_of_isZero
    ((congrArg (fun K ↦ Limits.IsZero (K.obj.X n)) (M.vertex_ofDiagram (underlying _)
      (joinDiagram augmentedRevJoin X) s)).mpr (isZero_X_boundedFaceMapComplex _ hn))

/-- The t-structure is separated: an object in all shifts of the connective part is zero. -/
private theorem isZero_of_shift_connective [EnoughProjectives A] {x : M.toSSet _⦋0⦌}
    (hx : ∀ n : ℕ, shift M.connective n (SSet.HomotopyCategory.mk x)) :
    LeanFormalizations.Quasicategories.IsZero M.toSSet x := by
  have := M.quasicategory
  have hM := M.isStable_of_projective
  have hz (n : ℤ) : IsZero ((M.complex x).homology n) :=
    shift_connective_mk_iff.1 (hx (n.toNat + 1)) n (by lia)
  obtain ⟨z, hz'⟩ := hM.1
  obtain ⟨E, -⟩ := M.exists_edge_complexMap_eq (x := x) (y := z) 0
  have := isIso_homMk_of_isIso_homologyMap E fun n ↦
    (hz n).isIso (M.isZero_homology_of_isZero_vertex hz' n) _
  exact isZero_of_nonempty_iso hz' ⟨(asIso (SSet.HomotopyCategory.homMk E)).symm⟩

/-- The augmented simplicial object of a simplicial projective object is a colimit diagram. -/
private theorem isColimitDiagram_joinObject [EnoughProjectives A] [M.toSSet.Quasicategory]
    (hM : HasColimitsOfShape simplicialObjectShape
      (fullSubcategory M.toSSet M.connective : SSet.{max u v}))
    (X : SimplicialObject (isProjective A).FullSubcategory) :
    IsColimitDiagram (coneIso.hom ≫ joinObject M X) := by
  have : augmentedSimplicialObjectIndex.{max u v}.Quasicategory :=
    inferInstanceAs
      (CategoryTheory.nerve (AsSmall.{max u v} AugmentedSimplexCategory)ᵒᵖ).Quasicategory
  have h := IsTStructure.isColimitDiagram_of_resolutions (M.isStable_of_projective)
    M.isTStructure_of_projective (fun x ↦ M.isZero_of_shift_connective)
    coneIso.{max u v}.hom (nerveVertex (op ⟨WithInitial.star⟩)) eq_or_exists_inl_coneIso_app
    isEmpty_edge_inl_coneIso_app hM
    (𝓚 := fun F ↦ ∃ X, F = SSet.functionSpaceVertexEquiv _ _ (joinObject M X)) ?_ ?_
    (B := SSet.functionSpaceVertexEquiv _ _ (joinObject M X)) ⟨X, rfl⟩
  · rwa [Equiv.symm_apply_apply] at h
  · rintro _ ⟨X, rfl⟩ s
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact connective_joinObject M X s
  · rintro _ ⟨X, rfl⟩
    obtain ⟨K, f, g, hfg⟩ := exists_hasFiberSequence_joinObject M (M.isStable_of_projective) X
    refine ⟨_, _, f, g, hfg, ⟨K, rfl⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact (isColimitDiagram_coneIso_iff _).2 (isColimitDiagram_joinObject_shiftRight M X)

/-- Homotopy equivalent complexes give isomorphic objects. -/
private theorem nonempty_iso_of_homotopyEquiv [EnoughProjectives A] {x y : M.toSSet _⦋0⦌}
    (e : HomotopyEquiv (M.vertex x).obj (M.vertex y).obj) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  let e' : HomotopyEquiv (M.complex x) (M.complex y) :=
    (isProjective A).ι.mapHomotopyEquiv e
  obtain ⟨E, hE⟩ := M.exists_edge_complexMap_eq e'.hom
  have := isIso_homMk_of_isIso_homologyMap E fun n ↦ by
    rw [hE]
    exact (e'.toHomologyIso n).isIso_hom
  exact ⟨asIso (SSet.HomotopyCategory.homMk E)⟩

/-- A simplicial projective object as a diagram in the nerve of the projective objects. -/
private def simplicialDiagram (X : SimplicialObject (isProjective A).FullSubcategory) :
    simplicialObjectShape.{max u v} ⟶
      CategoryTheory.nerve (isProjective A).FullSubcategory where
  app _ := ↾fun s ↦ s ⋙ AsSmall.down ⋙ X
  naturality _ _ _ := rfl

/-- The augmented simplicial object of `X`, restricted to the simplex category, is homotopic to the
diagram `X` of projective objects in degree zero. -/
private theorem areHomotopic_inl_joinObject [M.toSSet.Quasicategory]
    (X : SimplicialObject (isProjective A).FullSubcategory)
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j) :
    AreHomotopic (simplicialJoinInl _ _ ≫ coneIso.hom ≫ joinObject M X)
      (simplicialDiagram X ≫ j) := by
  obtain ⟨φ, hφ⟩ := exists_natTrans_boundedFaceMapComplex X
  let ψ : (AsSmall.down.{0, 0, max u v} : AsSmall SimplexCategoryᵒᵖ ⥤ _) ⋙
      (restrictAlong revJoin).obj X ⋙ boundedFaceMapComplex _ ⟶
        AsSmall.down ⋙ X ⋙ degreeZeroComplex A :=
    { app n := ObjectProperty.homMk (φ.app (AsSmall.down.obj n))
      naturality _ _ f := ObjectProperty.hom_ext _ (φ.naturality (AsSmall.down.map f)) }
  have h₁ : simplicialJoinInl _ _ ≫ coneIso.hom ≫ joinObject M X = M.ofDiagram (underlying _)
      ((AsSmall.down.{0, 0, max u v} : AsSmall SimplexCategoryᵒᵖ ⥤ _) ⋙
        (restrictAlong revJoin).obj X ⋙ boundedFaceMapComplex _) := by
    rw [← Category.assoc, inl_coneIso_hom]
    exact M.nerveMap_ofDiagram _ _ _
  have h₂ : simplicialDiagram X ≫ j = M.ofDiagram (underlying _)
      (AsSmall.down.{0, 0, max u v} ⋙ X ⋙ degreeZeroComplex A) := by
    have h (n : ℕ) (s : ComposableArrows (AsSmall.{max u v} SimplexCategoryᵒᵖ) n) :
        (simplicialDiagram X ≫ j).app (op ⦋n⦌) s = (M.ofDiagram (underlying _)
          (AsSmall.down.{0, 0, max u v} ⋙ X ⋙ degreeZeroComplex A)).app (op ⦋n⦌) s :=
      (M.equiv n).injective (Subtype.ext ((hj n (s ⋙ AsSmall.down ⋙ X)).trans
        (M.equiv_ofDiagram (underlying _) (AsSmall.down ⋙ X ⋙ degreeZeroComplex A) s).symm))
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ?_)
    induction n using SimplexCategory.rec with | _ n
    exact ConcreteCategory.hom_ext _ _ (h n)
  rw [h₁, h₂]
  refine M.areHomotopic_ofDiagram ψ fun n ↦ ?_
  obtain ⟨g, h, h'⟩ := hφ (AsSmall.down.obj n)
  exact ⟨ObjectProperty.homMk g, isHomotopyInverse_chainComplex h h'⟩

/-- Let `x` be a complex of projective objects without homology in negative degrees. Then `x` is the
geometric realization of a simplicial object of projective objects in degree zero. -/
theorem exists_realization_of_connective [EnoughProjectives A]
    {j₀ : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{max u v})}
    (hj : M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι))
    (x : (fullSubcategory M.toSSet M.connective : SSet.{max u v}) _⦋0⦌) :
    ∃ (U : simplicialObjectShape.{max u v} ⟶ CategoryTheory.nerve (isProjective A).FullSubcategory)
      (c : simplicialJoin simplicialObjectShape (Δ[0] : SSet.{max u v}) ⟶
        (fullSubcategory M.toSSet M.connective : SSet.{max u v})),
      IsColimitDiagram c ∧ AreHomotopic (simplicialJoinInl _ _ ≫ c) (U ≫ j₀) ∧
        Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ c)) ≅
          SSet.HomotopyCategory.mk x) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  have hM := IsTStructure.hasColimitsOfShape_simplicialObjectShape_left hC
    M.isTStructure_of_projective M.isLeftComplete_coconnective
  have hP := IsTStructure.isTruncationPair_left hC M.isTStructure_of_projective
  obtain ⟨p, hp, ⟨i⟩⟩ := exists_iso_of_isZero_homology
    (connective_mk_iff.1 ((mem_fullSubcategory_obj_zero _ _).1 x.2))
  obtain ⟨X, ⟨e⟩⟩ := exists_homotopyEquiv_boundedFaceMapComplex hp
  let c := SSet.Subcomplex.lift (coneIso.hom ≫ joinObject M X)
    (range_le_fullSubcategory_of_vertices M.connective _ fun s ↦ connective_joinObject M X _)
  have hc : c ≫ (fullSubcategory M.toSSet M.connective).ι = coneIso.hom ≫ joinObject M X :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨simplicialDiagram X, c, (hP.isColimitDiagram_comp_ι_iff hC c).1 ?_,
    PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι _ ?_, ?_⟩
  · rw [hc]
    exact isColimitDiagram_joinObject M hM X
  · rw [Category.assoc, Category.assoc, hc]
    exact areHomotopic_inl_joinObject M X hj
  · obtain ⟨φ⟩ := (isFullyFaithful_fullSubcategory_ι M.connective).ordinary
    refine Nonempty.map φ.preimageIso ?_
    have hv : (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ c)).1 =
        (joinObject M X).app (op ⦋0⦌) (nerveVertex (op ⟨WithInitial.star⟩)) := by
      have h : (simplicialJoinInr _ _ ≫ c) ≫ (fullSubcategory M.toSSet M.connective).ι =
          SSet.const ((joinObject M X).app (op ⦋0⦌) (nerveVertex (op ⟨WithInitial.star⟩))) := by
        rw [Category.assoc, hc, ← Category.assoc, inr_coneIso_hom]
        exact SSet.const_comp _ _
      exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
    have hw : M.vertex ((joinObject M X).app (op ⦋0⦌) (nerveVertex (op ⟨WithInitial.star⟩))) =
        (boundedFaceMapComplex _).obj (SimplexCategory.rev.op ⋙ X) :=
      M.vertex_ofDiagram (underlying _) (joinDiagram augmentedRevJoin X) _
    obtain ⟨i'⟩ := M.nonempty_iso_of_homotopyEquiv (y := p) (hw ▸ e)
    exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hv) ≪≫ i' ≪≫ i⟩

end Projective

end HigherAlgebra.DGCategory.NerveModel
