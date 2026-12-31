module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.JointReflection
import HigherAlgebra.Limits.LocalizedCones
import HigherAlgebra.Limits.SquareComparison
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategories.ConstantArrows
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# Equivalence criterion for left exact functors between recollements

We prove Higher Algebra, Proposition A.8.14: a left exact functor `F : C ⟶ C'` between
recollements `(C, P₀, P₁)` and `(C', P₀', P₁')` is a categorical equivalence if it restricts to
equivalences `C₀ ⟶ C₀'` and `C₁ ⟶ C₁'` and sends `P₀`-localization morphisms out of `C₁` to
`P₀'`-localization morphisms.

The proof decomposes every object `x` of a recollement as a pullback
`L₀ x ×_{L₀ L₁ x} L₁ x` using a naturality square of the `P₀`-localization unit along the
`P₁`-localization unit at `x`. Joint conservativity and left exactness of `(L₀, L₁)` show that
this square is a pullback. Applying `F` and the reflectors `L₀'`, `L₁'` shows that `F` sends all
`P₀`- and `P₁`-localization units to `P₀'`- and `P₁'`-localization morphisms, so `F` is an
equivalence on mapping spaces into objects of `C₀` and `C₁`. Pullback invariance of mapping-space
equivalences yields full faithfulness of `F`, and closure of the essential image under pullbacks
yields essential surjectivity.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory hiding rightMappingSpace rightMappingSpaceMap rightMappingSpace_kanComplex
  isPullback_rightMappingSpaceMap
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherAlgebra.Limits
open HigherAlgebra.Localization
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_iff_of_kan quasicategoryIsofibrations_pre_of_mono
  leftCylinderEndpoint categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

/-! ### Auxiliary lemmas on mapping spaces and Kan complexes -/

section MappingSpaceHelpers

private theorem isIso_geometricMap_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toSimplicialGeometricHomotopyCategory.map f) ↔ IsIso (toKanHomotopyCategory.map f) := by
  let L₁ := toSimplicialGeometricHomotopyCategory.{u}
  let L₂ := toKanHomotopyCategory.{u}
  let W := HigherToposTheory.simplicialGeometricWeakEquivalences.{u}
  exact (isIso_iff_of_reflects_iso (L₁.map f) (Localization.uniq L₁ L₂ W).functor).symm.trans
    (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ W) f)

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_isIso_homotopyHomMap
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) ↔
      IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have hnat := rightMappingSpaceHomotopyIso_naturality f x y
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_geometricMap_iff,
    ← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso _ _).hom, hnat, isIso_comp_left_iff]

private theorem hasSimplicialHomotopyInverse_of_comp_left {A B D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g := by
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have h := (isIso_toKanHomotopyCategory_map_iff_of_kan (f ≫ g)).2 hfg
  rw [Functor.map_comp] at h
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1 (IsIso.of_isIso_comp_left
    (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem hasSimplicialHomotopyInverse_of_comp_right {A B D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  have h := (isIso_toKanHomotopyCategory_map_iff_of_kan (f ≫ g)).2 hfg
  rw [Functor.map_comp] at h
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 (IsIso.of_isIso_comp_right
    (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_commSq
    {A B C D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D} (w : f ≫ g = h ≫ k)
    (x y : A _⦋0⦌)
    (hf : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y))
    (hk : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap k (h.app (op ⦋0⦌) x) (h.app (op ⦋0⦌) y))) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) ↔
    HasSimplicialHomotopyInverse (rightMappingSpaceMap h x y) := by
  have (X : SSet.{u}) [X.Quasicategory] (a b : X _⦋0⦌) :
      (rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have hfg : HasSimplicialHomotopyInverse (rightMappingSpaceMap (f ≫ g) x y) ↔
      HasSimplicialHomotopyInverse
        (rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact ⟨hasSimplicialHomotopyInverse_of_comp_left hf, hasSimplicialHomotopyInverse_comp hf⟩
  have hhk : HasSimplicialHomotopyInverse (rightMappingSpaceMap (h ≫ k) x y) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap h x y) := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact ⟨hasSimplicialHomotopyInverse_of_comp_right hk,
      fun hh ↦ hasSimplicialHomotopyInverse_comp hh hk⟩
  rw [← hfg, w, hhk]

private theorem isIso_pre_app {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (C : SSet.{u}) :
    IsIso ((pre f).app C) :=
  ⟨(pre (inv f)).app C, by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩

private theorem hasSimplicialHomotopyInverse_httRightMappingSpaceMap_iff
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  have := HigherToposTheory.rightMappingSpace_kanComplex (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have hnat := rightMappingSpaceIso_naturality f x y
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom),
    ← Functor.map_comp, hnat, Functor.map_comp, isIso_comp_left_iff]

private theorem categoricalEquivalences_httRightMappingSpaceMap_iff
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (x y : C _⦋0⦌) :
    SSet.categoricalEquivalences (HigherToposTheory.rightMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  have := HigherToposTheory.rightMappingSpace_kanComplex (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).trans
    (hasSimplicialHomotopyInverse_httRightMappingSpaceMap_iff f x y)

private theorem rightMappingSpaceMapOfEq_commSq
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
    (w : f ≫ g = h ≫ k)
    {x y : A _⦋0⦌} {xb yb : B _⦋0⦌} {xc yc : C _⦋0⦌} {xd yd : D _⦋0⦌}
    (hfx : f.app (op ⦋0⦌) x = xb) (hfy : f.app (op ⦋0⦌) y = yb)
    (hgx : g.app (op ⦋0⦌) xb = xd) (hgy : g.app (op ⦋0⦌) yb = yd)
    (hhx : h.app (op ⦋0⦌) x = xc) (hhy : h.app (op ⦋0⦌) y = yc)
    (hkx : k.app (op ⦋0⦌) xc = xd) (hky : k.app (op ⦋0⦌) yc = yd) :
    HigherToposTheory.rightMappingSpaceMapOfEq f hfx hfy ≫
        HigherToposTheory.rightMappingSpaceMapOfEq g hgx hgy =
      HigherToposTheory.rightMappingSpaceMapOfEq h hhx hhy ≫
        HigherToposTheory.rightMappingSpaceMapOfEq k hkx hky := by
  apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMapOfEq f hfx hfy),
    HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMapOfEq h hhx hhy),
    HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    Category.assoc, Category.assoc, w]

private theorem rightMappingSpaceMap_mapOfEq_commSq
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
    (w : f ≫ g = h ≫ k)
    {x y : A _⦋0⦌} {xc yc : C _⦋0⦌}
    (hhx : h.app (op ⦋0⦌) x = xc) (hhy : h.app (op ⦋0⦌) y = yc)
    (hgx : g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = k.app (op ⦋0⦌) xc)
    (hgy : g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y) = k.app (op ⦋0⦌) yc) :
    HigherToposTheory.rightMappingSpaceMap f x y ≫
        HigherToposTheory.rightMappingSpaceMapOfEq g hgx hgy =
      HigherToposTheory.rightMappingSpaceMapOfEq h hhx hhy ≫
        HigherToposTheory.rightMappingSpaceMap k xc yc := by
  apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap f x y),
    HigherToposTheory.rightMappingSpaceMap_homEquiv,
    HigherToposTheory.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMapOfEq h hhx hhy),
    HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    Category.assoc, Category.assoc, w]

private theorem rightMappingSpaceMap_commSq_mapOfEq
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
    (w : f ≫ g = h ≫ k)
    {x y : A _⦋0⦌}
    (hkx : k.app (op ⦋0⦌) (h.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
    (hky : k.app (op ⦋0⦌) (h.app (op ⦋0⦌) y) = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)) :
    HigherToposTheory.rightMappingSpaceMap f x y ≫
        HigherToposTheory.rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      HigherToposTheory.rightMappingSpaceMap h x y ≫
        HigherToposTheory.rightMappingSpaceMapOfEq k hkx hky := by
  apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [HigherToposTheory.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap f x y),
    HigherToposTheory.rightMappingSpaceMap_homEquiv,
    HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
    ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap h x y),
    HigherToposTheory.rightMappingSpaceMap_homEquiv,
    Category.assoc, Category.assoc, w]

end MappingSpaceHelpers

/-! ### Pullback squares and mapping spaces -/

section PullbackMappingSpaces

/-- The partial order `(Fin 2 × Fin 2)ᵒᵈ` lifted to universe `u`, whose opposite nerve is
`Δ[1] ⊗ Δ[1]`. -/
private structure SquareOp : Type u where
  val : (Fin 2 × Fin 2)ᵒᵈ

private instance : PartialOrder SquareOp.{u} :=
  PartialOrder.lift SquareOp.val fun a b h ↦ by
    cases a; cases b; congr

private def squareToNerveSquareOp : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve SquareOp.{u}ᵒᵖ where
  app n := TypeCat.ofHom fun x ↦
    ({ obj := fun i ↦ op ⟨OrderDual.toDual
          (stdSimplex.asOrderHom x.1 i, stdSimplex.asOrderHom x.2 i)⟩
       map := fun {i j} h ↦ (homOfLE (X := SquareOp.{u}) (OrderDual.toDual_le_toDual.2
          (Prod.mk_le_mk.2
            ⟨(stdSimplex.asOrderHom x.1).monotone (leOfHom h),
             (stdSimplex.asOrderHom x.2).monotone (leOfHom h)⟩))).op } :
      ComposableArrows SquareOp.{u}ᵒᵖ n.unop.len)
  naturality _ _ _ := by
    ext x i
    rfl

private def nerveSquareOpToSquare : nerve SquareOp.{u}ᵒᵖ ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app n := TypeCat.ofHom fun f ↦
    (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ (OrderDual.ofDual (f.obj i).unop.val).1,
       fun i j h ↦ by
         have h' : (f.obj j).unop ≤ (f.obj i).unop := leOfHom (f.map (homOfLE h)).unop
         exact (OrderDual.ofDual_le_ofDual.2 h').1⟩),
     stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ (OrderDual.ofDual (f.obj i).unop.val).2,
       fun i j h ↦ by
         have h' : (f.obj j).unop ≤ (f.obj i).unop := leOfHom (f.map (homOfLE h)).unop
         exact (OrderDual.ofDual_le_ofDual.2 h').2⟩))
  naturality _ _ _ := by
    ext f
    exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)

private def squareIsoNerveSquareOp : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ nerve SquareOp.{u}ᵒᵖ where
  hom := squareToNerveSquareOp
  inv := nerveSquareOpToSquare
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> (ext d x; exact stdSimplex.ext _ _ fun _ ↦ rfl)
  inv_hom_id := by
    ext d f i
    rfl

private theorem hom_ext_fullSubcategory_singleton {P : Type u} [PartialOrder P] {w : P}
    {K : SSet.{u}} (f g : K ⟶ fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w))) : f = g := by
  rw [← cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w))).ι]
  ext d x a
  have h (z : (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w)) : SSet.{u}).obj d) :
      posetObjProp (· = w) _ :=
    (mem_fullSubcategory_obj _ _).1 z.2 (SimplexCategory.const ⦋0⦌ d.unop a)
  exact unop_injective (Eq.trans (h (f.app d x)) (Eq.symm (h (g.app d x))))

private theorem isPointwiseLeftKan_const_square {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (posetObjProp (· = (⟨OrderDual.toDual ((0 : Fin 2), (0 : Fin 2))⟩ : SquareOp.{u})))
      (SSet.const y : nerve SquareOp.{u}ᵒᵖ ⟶ C) := by
  refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun u _ ↦ ?_
  rw [SSet.comp_const]
  refine isColimitDiagram_const_of_isWeaklyContractible
    (isWeaklyContractible_nerve_of_isInitial
      (c := op ⟨⟨OrderDual.toDual ((0 : Fin 2), (0 : Fin 2))⟩, ?_, rfl⟩)
      (IsInitial.ofUniqueHom (fun v ↦ (homOfLE (le_of_eq v.unop.2.2)).op) fun _ _ ↦
        Subsingleton.elim _ _)) y
  exact OrderDual.le_toDual.2 (Prod.mk_le_mk.2 ⟨Fin.zero_le _, Fin.zero_le _⟩)

/-- For a constant square at `y` and any square `σ` in a quasicategory `C`, evaluation at `(0, 0)`
induces a homotopy equivalence on right mapping spaces. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero_const
    {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap
      (evalAtVertex (squareShapeVertex 0 0) C)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C σ)) := by
  let w : SquareOp.{u} := ⟨OrderDual.toDual ((0 : Fin 2), (0 : Fin 2))⟩
  let i := (fullSubcategory (nerve SquareOp.{u}ᵒᵖ) (posetObjProp (· = w))).ι
  let k : (fullSubcategory (nerve SquareOp.{u}ᵒᵖ) (posetObjProp (· = w)) : SSet.{u}) _⦋0⦌ :=
    ⟨posetOpVertex w, (mem_fullSubcategory_obj_zero _ _).2 rfl⟩
  have : IsIso (evalAtVertex k C) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext k hom_ext_fullSubcategory_singleton
  have hv : squareIsoNerveSquareOp.{u}.hom.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      posetOpVertex w := by
    apply ComposableArrows.ext₀
    rfl
  have hv' : squareIsoNerveSquareOp.{u}.inv.app (op ⦋0⦌) (posetOpVertex w) =
      squareShapeVertex 0 0 := by
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app squareIsoNerveSquareOp.hom_inv_id _) _
  have he : evalAtVertex (squareShapeVertex 0 0) C =
      (pre squareIsoNerveSquareOp.inv).app C ≫ (pre i).app C ≫ evalAtVertex k C := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    exact congrArg (evalAtVertex · C) hv'.symm
  have := isIso_pre_app squareIsoNerveSquareOp.inv C
  have hi {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) [IsIso f]
      (a b : A _⦋0⦌) :=
    hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso f a b
  rw [he]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp (hi _ _ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp ?_ (hi _ _ _))
  rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre, SSet.comp_const]
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (CompactGlobalSectionsMate.trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan
        _ _ _ (isPointwiseLeftKan_const_square y)))

/-- Restriction from a pullback square `σ` to its cospan induces a homotopy equivalence on right
mapping spaces out of any constant diagram. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_pre_cospan
    {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap
      ((pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom)).app C)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C σ)) := by
  have hpre : (pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom)).app C =
      (pre horn22LeftConeIsoSquare.hom).app C ≫
      (pre (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))).app C :=
    congrArg (fun q ↦ q.app C)
      (MonoidalClosed.pre_map (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))
        horn22LeftConeIsoSquare.hom)
  have := isIso_pre_app horn22LeftConeIsoSquare.{u}.hom C
  rw [hpre]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _) ?_
  rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre, SSet.comp_const]
  exact (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_isIso_homotopyHomMap _ _ _).2
    ((SmallSetLocality.isLimitDiagram_iff_forall_isIso_homotopyHomMap_const
      (horn22LeftConeIsoSquare.hom ≫ σ)).1 hσ y)

/-- The internal hom functor `ihom (-) C` sends the pushout `Λ[2, 2] = Δ[1] ⊔_{Δ[0]} Δ[1]` to a
strict pullback square in `SSet`. -/
private theorem isPullback_ihom_horn22 (C : SSet.{u}) :
    IsPullback ((pre SSet.horn₂₂.ι₀₂).app C) ((pre SSet.horn₂₂.ι₁₂).app C)
      ((pre (stdSimplex.δ (0 : Fin 2))).app C) ((pre (stdSimplex.δ (0 : Fin 2))).app C) := by
  have hw : (pre SSet.horn₂₂.ι₀₂).app C ≫ (pre (stdSimplex.δ (0 : Fin 2))).app C =
      (pre SSet.horn₂₂.ι₁₂).app C ≫ (pre (stdSimplex.δ (0 : Fin 2))).app C := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, SSet.horn₂₂.isPushout.w]
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux'
      (PullbackCone.mk ((pre SSet.horn₂₂.ι₀₂).app C) ((pre SSet.horn₂₂.ι₁₂).app C) hw)
      fun s ↦ ?_)
  have hpo := SSet.horn₂₂.isPushout.{u}.map (MonoidalCategory.tensorRight (C := SSet.{u}) s.pt)
  have hsw : (stdSimplex.δ (0 : Fin 2) ▷ s.pt) ≫ uncurry s.fst =
      (stdSimplex.δ (0 : Fin 2) ▷ s.pt) ≫ uncurry s.snd := by
    rw [← uncurry_pre_app, ← uncurry_pre_app, s.condition]
  refine ⟨curry (hpo.desc (uncurry s.fst) (uncurry s.snd) hsw), ?_, ?_, fun hm₁ hm₂ ↦ ?_⟩
  · apply uncurry_injective
    change uncurry (curry _ ≫ (pre SSet.horn₂₂.ι₀₂).app C) = uncurry s.fst
    rw [uncurry_pre_app, uncurry_curry]
    exact hpo.inl_desc (uncurry s.fst) (uncurry s.snd) hsw
  · apply uncurry_injective
    change uncurry (curry _ ≫ (pre SSet.horn₂₂.ι₁₂).app C) = uncurry s.snd
    rw [uncurry_pre_app, uncurry_curry]
    exact hpo.inr_desc (uncurry s.fst) (uncurry s.snd) hsw
  · apply uncurry_injective
    rw [uncurry_curry]
    refine hpo.hom_ext ?_ ?_
    · rw [hpo.inl_desc]
      change SSet.horn₂₂.ι₀₂ ▷ s.pt ≫ uncurry _ = uncurry s.fst
      rw [← uncurry_pre_app]
      exact congrArg uncurry hm₁
    · rw [hpo.inr_desc]
      change SSet.horn₂₂.ι₁₂ ▷ s.pt ≫ uncurry _ = uncurry s.snd
      rw [← uncurry_pre_app]
      exact congrArg uncurry hm₂

private theorem const_app_zero {K C : SSet.{u}} (y : C _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const y : K ⟶ C).app (op ⦋0⦌) k = y := by
  simp [SSet.const_app]

private theorem hasSimplicialHomotopyInverse_ihom_arrow
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (F : C ⟶ C') (y : C _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ C)
    (h : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap ((ihom (Δ[1] : SSet.{u})).map F)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C e)) := by
  have w : evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C ≫ F =
      (ihom (Δ[1] : SSet.{u})).map F ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C' :=
    (ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) F).symm
  have hev (X : SSet.{u}) [X.Quasicategory] (a : X _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ X) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap
        (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X)
        (SSet.functionSpaceVertexEquiv _ X (SSet.const a))
        (SSet.functionSpaceVertexEquiv _ X g)) :=
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap
      _ _ _).2 (hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_zero a _)
  refine (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_commSq w
    (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
    (SSet.functionSpaceVertexEquiv _ C e) (hev C y e) (by
      rw [SSet.functionSpaceVertexEquiv_post, SSet.functionSpaceVertexEquiv_post, SSet.const_comp]
      exact hev C' (F.app (op ⦋0⦌) y) (e ≫ F))).1 ?_
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv,
    const_app_zero]
  exact h

private theorem hasSimplicialHomotopyInverse_ihom_point
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (F : C ⟶ C') (y : C _⦋0⦌) (v : (Δ[0] : SSet.{u}) ⟶ C)
    (h : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap ((ihom (Δ[0] : SSet.{u})).map F)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C v)) := by
  have w : evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C ≫ F =
      (ihom (Δ[0] : SSet.{u})).map F ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C' :=
    (ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) F).symm
  have hiso (X : SSet.{u}) : IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext _ fun f g ↦
      stdSimplex.isTerminalObj₀.hom_ext f g
  have := hiso C
  have := hiso C'
  refine (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_commSq w
    (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
    (SSet.functionSpaceVertexEquiv _ C v)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)).1 ?_
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv,
    const_app_zero]
  exact h

/-- A map between strict pullback squares of quasicategories whose bottom-right projections are
inner fibrations induces a categorical equivalence on right mapping spaces at the pullback vertices
whenever it does so at the other three vertices. -/
private theorem categoricalEquivalences_rightMappingSpaceMap_of_isPullback
    {A B D E A' B' D' E' : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] [D'.Quasicategory] [E'.Quasicategory]
    {f : A ⟶ B} {g : A ⟶ D} {h : B ⟶ E} {k : D ⟶ E}
    {f' : A' ⟶ B'} {g' : A' ⟶ D'} {h' : B' ⟶ E'} {k' : D' ⟶ E'}
    (sq : IsPullback f g h k) (sq' : IsPullback f' g' h' k')
    [InnerFibration h] [InnerFibration h']
    {mA : A ⟶ A'} {mB : B ⟶ B'} {mD : D ⟶ D'} {mE : E ⟶ E'}
    (wB : f ≫ mB = mA ≫ f') (wD : g ≫ mD = mA ≫ g')
    (wE₁ : h ≫ mE = mB ≫ h') (wE₂ : k ≫ mE = mD ≫ k')
    (x y : A _⦋0⦌)
    (hmB : SSet.categoricalEquivalences
      (HigherToposTheory.rightMappingSpaceMap mB (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)))
    (hmD : SSet.categoricalEquivalences
      (HigherToposTheory.rightMappingSpaceMap mD (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)))
    (hmE : SSet.categoricalEquivalences
      (HigherToposTheory.rightMappingSpaceMap mE
        (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)))) :
    SSet.categoricalEquivalences (HigherToposTheory.rightMappingSpaceMap mA x y) := by
  have sqC := (HigherToposTheory.isPullback_rightMappingSpaceMap sq x y).flip
  have sqC' := (HigherToposTheory.isPullback_rightMappingSpaceMap sq'
    (mA.app (op ⦋0⦌) x) (mA.app (op ⦋0⦌) y)).flip
  have hfC : quasicategoryIsofibrations (HigherToposTheory.rightMappingSpaceMap h
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_rightMappingSpaceMap h _ _)
  have hfC' : quasicategoryIsofibrations (HigherToposTheory.rightMappingSpaceMap h'
      (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y))) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_rightMappingSpaceMap h' _ _)
  have hxB : mB.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app wB (op ⦋0⦌)) x
  have hyB : mB.app (op ⦋0⦌) (f.app (op ⦋0⦌) y) = f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app wB (op ⦋0⦌)) y
  have hxD : mD.app (op ⦋0⦌) (g.app (op ⦋0⦌) x) = g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app wD (op ⦋0⦌)) x
  have hyD : mD.app (op ⦋0⦌) (g.app (op ⦋0⦌) y) = g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app wD (op ⦋0⦌)) y
  have hxE : mE.app (op ⦋0⦌) (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) =
      h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)) := by
    rw [← hxB]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app wE₁ (op ⦋0⦌)) _
  have hyE : mE.app (op ⦋0⦌) (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)) =
      h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y)) := by
    rw [← hyB]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app wE₁ (op ⦋0⦌)) _
  have hMapOfEq_eq {X Y : SSet.{u}} (φ : X ⟶ Y) {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌}
      (ha : φ.app (op ⦋0⦌) a = a') (hb : φ.app (op ⦋0⦌) b = b') :
      SSet.categoricalEquivalences (HigherToposTheory.rightMappingSpaceMapOfEq φ ha hb) ↔
        SSet.categoricalEquivalences (HigherToposTheory.rightMappingSpaceMap φ a b) := by
    subst ha hb
    have hEq : HigherToposTheory.rightMappingSpaceMapOfEq φ rfl rfl =
        HigherToposTheory.rightMappingSpaceMap φ a b := by
      apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
      apply Subtype.ext
      rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMapOfEq φ rfl rfl),
        ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap φ a b),
        HigherToposTheory.rightMappingSpaceMapOfEq_homEquiv,
        HigherToposTheory.rightMappingSpaceMap_homEquiv]
    rw [hEq]
  have : (HigherToposTheory.rightMappingSpace (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).Quasicategory := by
    have := HigherToposTheory.rightMappingSpace_kanComplex (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
    infer_instance
  have : (HigherToposTheory.rightMappingSpace
      (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).Quasicategory := by
    have := HigherToposTheory.rightMappingSpace_kanComplex
      (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (h.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))
    infer_instance
  have : (HigherToposTheory.rightMappingSpace
      (g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)) (g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y))).Quasicategory := by
    have := HigherToposTheory.rightMappingSpace_kanComplex
      (g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)) (g'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y))
    infer_instance
  have : (HigherToposTheory.rightMappingSpace
      (h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)))
      (h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y)))).Quasicategory := by
    have := HigherToposTheory.rightMappingSpace_kanComplex
      (h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) x)))
      (h'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (mA.app (op ⦋0⦌) y)))
    infer_instance
  exact categoricalEquivalences_of_pullbackMap sqC sqC' hfC hfC'
    (rightMappingSpaceMapOfEq_commSq wE₂ _ _ hxE hyE hxD hyD _ _)
    (rightMappingSpaceMap_mapOfEq_commSq wE₁ hxB hyB hxE hyE)
    ((hMapOfEq_eq _ _ _).2 hmD) ((hMapOfEq_eq _ _ _).2 hmE) ((hMapOfEq_eq _ _ _).2 hmB)
    (rightMappingSpaceMap_commSq_mapOfEq wD.symm hxD hyD)
    (rightMappingSpaceMap_commSq_mapOfEq wB.symm hxB hyB)

/-- If `F : C ⟶ C'` induces homotopy equivalences on mapping spaces from `y` to the three vertices
of a cospan `p : Λ[2, 2] ⟶ C`, then `(ihom Λ[2, 2]).map F` induces a homotopy equivalence on the
mapping space from `const y` to `p`. -/
private theorem hasSimplicialHomotopyInverse_ihom_horn22
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (F : C ⟶ C') (y : C _⦋0⦌) (p : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (h02 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y ((SSet.horn₂₂.ι₀₂ ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (h12 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y ((SSet.horn₂₂.ι₁₂ ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (h2 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y
        ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ p).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap ((ihom (Λ[2, 2] : SSet.{u})).map F)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C p)) := by
  rw [← categoricalEquivalences_httRightMappingSpaceMap_iff]
  have : InnerFibration ((pre (stdSimplex.δ (0 : Fin 2))).app C) :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (quasicategoryIsofibrations_pre_of_mono (stdSimplex.δ (0 : Fin 2)) C)).1
  have : InnerFibration ((pre (stdSimplex.δ (0 : Fin 2))).app C') :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (quasicategoryIsofibrations_pre_of_mono (stdSimplex.δ (0 : Fin 2)) C')).1
  refine categoricalEquivalences_rightMappingSpaceMap_of_isPullback
    (isPullback_ihom_horn22 C) (isPullback_ihom_horn22 C')
    ((MonoidalClosed.pre SSet.horn₂₂.ι₀₂).naturality F).symm
    ((MonoidalClosed.pre SSet.horn₂₂.ι₁₂).naturality F).symm
    ((MonoidalClosed.pre (stdSimplex.δ (0 : Fin 2))).naturality F).symm
    ((MonoidalClosed.pre (stdSimplex.δ (0 : Fin 2))).naturality F).symm
    (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
    (SSet.functionSpaceVertexEquiv _ C p) ?_ ?_ ?_
  · rw [categoricalEquivalences_httRightMappingSpaceMap_iff, SSet.functionSpaceVertexEquiv_pre,
      SSet.functionSpaceVertexEquiv_pre, SSet.comp_const]
    exact hasSimplicialHomotopyInverse_ihom_arrow F y (SSet.horn₂₂.ι₀₂ ≫ p) h02
  · rw [categoricalEquivalences_httRightMappingSpaceMap_iff, SSet.functionSpaceVertexEquiv_pre,
      SSet.functionSpaceVertexEquiv_pre, SSet.comp_const]
    exact hasSimplicialHomotopyInverse_ihom_arrow F y (SSet.horn₂₂.ι₁₂ ≫ p) h12
  · rw [categoricalEquivalences_httRightMappingSpaceMap_iff,
      SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre,
      SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre,
      SSet.comp_const, SSet.comp_const]
    exact hasSimplicialHomotopyInverse_ihom_point F y
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ p) h2

/-- If `F : C ⟶ C'` preserves a pullback square `σ` and induces homotopy equivalences on the
mapping spaces from `y` to the three cospan vertices of `σ`, then `F` induces a homotopy
equivalence on the mapping space from `y` to the upper-left vertex of `σ`. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isPullbackSquare
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    (F : C ⟶ C') (y : C _⦋0⦌) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hσ : IsPullbackSquare σ) (hσF : IsPullbackSquare (σ ≫ F))
    (h10 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h01 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h11 : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap F y (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  let cospanIncl : (Λ[2, 2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom
  let p : (Λ[2, 2] : SSet.{u}) ⟶ C := cospanIncl ≫ σ
  let y' : C' _⦋0⦌ := F.app (op ⦋0⦌) y
  have hsq1 : evalAtVertex (squareShapeVertex 0 0) C ≫ F =
      (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F ≫ evalAtVertex (squareShapeVertex 0 0) C' :=
    (ihom_map_comp_evalAtVertex (squareShapeVertex 0 0) F).symm
  suffices hSq : HasSimplicialHomotopyInverse (rightMappingSpaceMap
      ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F)
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C σ)) by
    have hev := (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_commSq hsq1
      (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
      (SSet.functionSpaceVertexEquiv _ C σ)
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero_const y σ)
      (by
        rw [SSet.functionSpaceVertexEquiv_post, SSet.functionSpaceVertexEquiv_post,
          SSet.const_comp]
        exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero_const
          y' (σ ≫ F))).2 hSq
    rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv,
      const_app_zero] at hev
    exact hev
  have hsq2 : (pre cospanIncl).app C ≫ (ihom (Λ[2, 2] : SSet.{u})).map F =
      (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F ≫ (pre cospanIncl).app C' :=
    (MonoidalClosed.pre cospanIncl).naturality F
  refine (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_commSq hsq2
    (SSet.functionSpaceVertexEquiv _ C (SSet.const y))
    (SSet.functionSpaceVertexEquiv _ C σ)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_pre_cospan y hσ)
    (by
      rw [SSet.functionSpaceVertexEquiv_post, SSet.functionSpaceVertexEquiv_post, SSet.const_comp]
      exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_pre_cospan y' hσF)).1 ?_
  rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre, SSet.comp_const]
  have hp02_eq : SSet.horn₂₂.ι₀₂ ≫ p = StronglySaturatedClasses.squareRightEdge σ :=
    HigherAlgebra.Limits.squareRightEdge σ
  have hp02_0 : (SSet.horn₂₂.ι₀₂ ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
    rw [hp02_eq]; rfl
  have hp02_1 : (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫ p).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [hp02_eq]; rfl
  have hp12_0 : (SSet.horn₂₂.ι₁₂ ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) :=
    (HigherAlgebra.Limits.squareComparison σ).2.2.1
  exact hasSimplicialHomotopyInverse_ihom_horn22 F y p
    (hp02_0.symm ▸ h10) (hp12_0.symm ▸ h01) (hp02_1.symm ▸ h11)

end PullbackMappingSpaces

/-! ### Recollement pullback decomposition and equivalence criterion -/

section RecollementEquivalence

/-- An edge between two final objects of a quasicategory is an equivalence. -/
private theorem isEquivalenceEdge_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h0 : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (h1 : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsEquivalenceEdge f := by
  have hsrc : C.δ 1 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have htgt : C.δ 0 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  obtain ⟨t0⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc ▸ h0)).isTerminal_homotopyCategory
  obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt ▸ h1)).isTerminal_homotopyCategory
  exact isIso_of_isTerminal t0 t1 _

/-- A localization morphism in terms of the homotopy category of Kan complexes and opposite
postcomposition. -/
private theorem isLocalizationMorphism_iff_postcompose_op {C : SSet.{u}} [C.Quasicategory]
    [C.op.Quasicategory] (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ↔
      P (mk b) ∧ ∀ z : C _⦋0⦌, P (mk z) →
        IsIso (toKanHomotopyCategory.map
          (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e))) := by
  rw [HigherToposTheory.isLocalizationMorphism_iff_isIso_precompose_edge]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have h₁ := HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose (opObjEquiv.symm z)
    (opEdge e)
  have h₂ := HigherToposTheory.geometricHomOppositeIso_postcompose (c := z)
    (homotopyEnrichmentEdge (opEdge e))
  rw [HigherToposTheory.geometricHomOppositeIso_edge] at h₂
  let α (c : C _⦋0⦌) := rightMappingSpaceHomotopyIso (opObjEquiv.symm z) (opObjEquiv.symm c) ≪≫
    geometricHomOppositeIso c z
  have w : toSimplicialGeometricHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e)) ≫ (α a).hom =
        (α b).hom ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
          (SimplicialMap.homotopyEnrichmentVertex C z) := by
    simp only [α, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  rw [← isIso_geometricMap_iff, ← isIso_comp_right_iff _ (α a).hom, w, isIso_comp_left_iff]

/-- In a commutative square with vertical isomorphisms, the top map is an isomorphism if and only
if the bottom map is. -/
private theorem isIso_iff_of_commSq {𝒞 : Type*} [Category* 𝒞] {X Y Z W : 𝒞}
    {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W} (w : a ≫ b = c ≫ d)
    (hb : IsIso b := by infer_instance) (hc : IsIso c := by infer_instance) :
    IsIso a ↔ IsIso d := by
  constructor
  · intro ha
    have : IsIso (c ≫ d) := w ▸ inferInstance
    exact IsIso.of_isIso_comp_left c d
  · intro hd
    have : IsIso (a ≫ b) := w.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right a b

/-- If `F : C ⟶ C'` is an equivalence on the full subcategory `P` (via `F₀ : C_P ⟶ C'_{P'}`) and
maps a `P`-localization edge `e : y ⟶ y₀` to a `P'`-localization edge, then `F` induces a
homotopy equivalence on the mapping space from `y` to any object `z` in `P`. -/
private theorem hasSimplicialHomotopyInverse_of_localizationEdge
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {P' : ObjectProperty C'.HomotopyCategory}
    {F : C ⟶ C'} {F₀ : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory C' P' : SSet.{u})}
    (hF₀ : F₀ ≫ (fullSubcategory C' P').ι = (fullSubcategory C P).ι ≫ F)
    (hEq : SSet.categoricalEquivalences F₀)
    {y y₀ : C _⦋0⦌} (e : Edge y y₀)
    (he : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    (heF : IsLocalizationMorphism P' (SSet.yonedaEquiv.symm e.edge ≫ F))
    (z : C _⦋0⦌) (hz : P (mk z)) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap F y z) := by
  have : C.op.Quasicategory := quasicategory_op
  have : C'.op.Quasicategory := quasicategory_op
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hy₀ : P (mk y₀) := ((isLocalizationMorphism_iff_postcompose_op P e).1 he).1
  have hFF_F₀ : SimplicialMap.IsFullyFaithful F₀ :=
    ((SimplicialMap.isGeometricEquivalence_iff F₀).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F₀ hEq)).1
  have hFF_comp : SimplicialMap.IsFullyFaithful ((fullSubcategory C P).ι ≫ F) := by
    rw [← hF₀]
    exact hFF_F₀.comp (isFullyFaithful_fullSubcategory_ι P')
  let y₀P : (fullSubcategory C P : SSet.{u}) _⦋0⦌ := ⟨y₀, (mem_fullSubcategory_obj_zero P _).2 hy₀⟩
  let zP : (fullSubcategory C P : SSet.{u}) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero P _).2 hz⟩
  have hF_y₀z : HasSimplicialHomotopyInverse (rightMappingSpaceMap F y₀ z) := by
    have h₁ := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      ((fullSubcategory C P).ι ≫ F)).1 hFF_comp y₀P zP
    have h₂ := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      (fullSubcategory C P).ι).1 (isFullyFaithful_fullSubcategory_ι P) y₀P zP
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex y₀P zP
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex y₀ z
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (F.app (op ⦋0⦌) y₀) (F.app (op ⦋0⦌) z)
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h₁
    exact hasSimplicialHomotopyInverse_of_comp_left h₂ h₁
  have hop_iff (a b : C _⦋0⦌) :
      IsIso (toKanHomotopyCategory.map
        (rightMappingSpaceMap (opFunctor.map F) (opObjEquiv.symm b) (opObjEquiv.symm a))) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap F a b) := by
    rw [hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_isIso_homotopyHomMap,
      ← isIso_geometricMap_iff]
    exact (isIso_iff_of_commSq (rightMappingSpaceHomotopyIso_naturality (opFunctor.map F)
      (opObjEquiv.symm b) (opObjEquiv.symm a))).trans
      (isIso_iff_of_commSq (geometricHomOppositeIso_naturality F a b)
        (Iso.isIso_hom _) (Iso.isIso_hom _))
  have hFz : P' (mk (F.app (op ⦋0⦌) z)) := by
    have hz' : F.app (op ⦋0⦌) z = (fullSubcategory C' P').ι.app (op ⦋0⦌) (F₀.app (op ⦋0⦌) zP) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF₀ (op ⦋0⦌)) zP).symm
    rw [hz']
    exact (mem_fullSubcategory_obj_zero P' _).1 (F₀.app (op ⦋0⦌) zP).property
  have heF' : IsLocalizationMorphism P' (SSet.yonedaEquiv.symm (e.map F).edge) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact heF
  have hpreC : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e))) :=
    ((isLocalizationMorphism_iff_postcompose_op P e).1 he).2 z hz
  have hpreC' : IsIso (toKanHomotopyCategory.map
      (rightMappingSpacePostcompose ((opFunctor.map F).app (op ⦋0⦌) (opObjEquiv.symm z))
        (opEdge (e.map F)))) :=
    ((isLocalizationMorphism_iff_postcompose_op P' (e.map F)).1 heF').2 _ hFz
  have hF_op_y₀ : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceMap (opFunctor.map F) (opObjEquiv.symm z) (opObjEquiv.symm y₀))) :=
    (hop_iff y₀ z).2 hF_y₀z
  have hnat := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map F) (opObjEquiv.symm z) (opEdge e)
  have hopEdge : (opEdge e).map (opFunctor.map F) = opEdge (e.map F) :=
    Edge.ext rfl
  rw [hopEdge] at hnat
  exact (hop_iff y z).1 ((isIso_iff_of_commSq hnat hpreC' hpreC).1 hF_op_y₀)

/-- The naturality pullback square `x ⟶ L₁ x`, `x ⟶ L₀ x`, `L₀ x ⟶ L₀ L₁ x`, `L₁ x ⟶ L₀ L₁ x`
associated to an object `x` of a recollement. -/
private theorem recollement_pullbackSquare
    {C : SSet.{u}} [C.Quasicategory]
    {P₀ P₁ : ObjectProperty C.HomotopyCategory}
    (hLim : AdmitsFiniteLimits C)
    (hP₀ : P₀.IsClosedUnderIsomorphisms) (hP₁ : P₁.IsClosedUnderIsomorphisms)
    {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})}
    {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (hAdj₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (hAdj₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι)
    (hLex₀ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀))
    (hLex₁ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁))
    (hFin : ∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
    (hCons : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f)
    (η₀ : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι) (hη₀ : η₀.IsUnit)
    (η₁ : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι) (hη₁ : η₁.IsUnit)
    (x : C _⦋0⦌) :
    let e₁ : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η₁.h
    let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (e₁ ▷ (Δ[1] : SSet.{u})) ≫ η₀.h
    IsPullbackSquare σ ∧
    SSet.ι₀ ≫ σ = e₁ ∧
    SSet.ι₁ ≫ σ = e₁ ≫ L₀ ≫ (fullSubcategory C P₀).ι ∧
    leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ σ =
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η₀.h ∧
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ =
      lift (SSet.const ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
        (𝟙 (Δ[1] : SSet.{u})) ≫ η₀.h ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = (L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌) x ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      (L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)
        ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x) := by
  have : P₀.IsClosedUnderIsomorphisms := hP₀
  have : P₁.IsClosedUnderIsomorphisms := hP₁
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  intro e₁ σ
  have hloc₀ (z : C _⦋0⦌) : IsLocalizationMorphism P₀ (lift (SSet.const z) (𝟙 _) ≫ η₀.h) := by
    rw [← homEdge_yoneda η₀ z]
    exact (isUnit_iff_forall_isLocalizationMorphism η₀).1 hη₀ z
  have hloc₁ (z : C _⦋0⦌) : IsLocalizationMorphism P₁ (lift (SSet.const z) (𝟙 _) ≫ η₁.h) := by
    rw [← homEdge_yoneda η₁ z]
    exact (isUnit_iff_forall_isLocalizationMorphism η₁).1 hη₁ z
  have hι₀ : SSet.ι₀ ≫ σ = e₁ := by
    dsimp only [σ]
    rw [← Category.assoc, ι₀_comp, Category.assoc, η₀.h₀, Category.comp_id]
  have hι₁ : SSet.ι₁ ≫ σ = e₁ ≫ L₀ ≫ (fullSubcategory C P₀).ι := by
    dsimp only [σ]
    rw [← Category.assoc, ι₁_comp, Category.assoc, η₀.h₁]
  have he₁_0 : e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e₁ =
        SSet.const x := by
      dsimp only [e₁]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      have h' : lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp [SSet.ι₀, SSet.comp_const]
      rw [h', Category.assoc, η₁.h₀, Category.comp_id]
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, const_app_zero] using h'
  have he₁_1 : e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x := by
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e₁ =
        SSet.const ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x) := by
      dsimp only [e₁]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      have h' : lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp [SSet.ι₁, SSet.comp_const]
      rw [h', Category.assoc, η₁.h₁, SSet.const_comp]
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, const_app_zero] using h'
  have hl0 : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ σ =
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η₀.h := by
    dsimp only [σ]
    rw [← Category.assoc]
    have h' : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ e₁ ▷ (Δ[1] : SSet.{u}) =
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) := by
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ e₁ ▷ _ = _
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, he₁_0]
    rw [h']
  have hl1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ =
      lift (SSet.const ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
        (𝟙 (Δ[1] : SSet.{u})) ≫ η₀.h := by
    dsimp only [σ]
    rw [← Category.assoc]
    have h' : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ e₁ ▷ (Δ[1] : SSet.{u}) =
        lift (SSet.const ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
          (𝟙 (Δ[1] : SSet.{u})) := by
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ e₁ ▷ _ = _
      rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, he₁_1]
    rw [h']
  have hv00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι₀ (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans he₁_0
  have hv10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι₀ (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact h.trans he₁_1
  have hv01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) =
      (L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌) x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι₁ (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans (congrArg ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)) he₁_0)
  have hv11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      (L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)
        ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι₁ (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact h.trans (congrArg ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)) he₁_1)
  have hPb₀ : IsPullbackSquare (σ ≫ L₀) := by
    refine isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint (σ ≫ L₀) ?_ ?_
    · rw [← Category.assoc, hl0, isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₀]
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P₀ _).1 (hloc₀ x)).2
    · rw [← Category.assoc, hl1, isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₀]
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P₀ _).1 (hloc₀ _)).2
  have hPb₁ : IsPullbackSquare (σ ≫ L₁) := by
    refine isPullbackSquare_of_isEquivalenceEdge_ι (σ ≫ L₁) ?_ ?_
    · rw [← Category.assoc, hι₀, isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₁]
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P₁ _).1 (hloc₁ x)).2
    · rw [← Category.assoc, hι₁]
      refine isEquivalenceEdge_of_isFinal _ ?_ ?_
      · refine isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₁) ?_
        have hx0 : ((e₁ ≫ L₀ ≫ (fullSubcategory C P₀).ι) ≫ L₁ ≫
            (fullSubcategory C P₁).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌)
              ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌) x) := by
          change (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌)
            ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)
              (e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
          rw [he₁_0]
        change IsFinal C (((e₁ ≫ L₀ ≫ (fullSubcategory C P₀).ι) ≫ L₁ ≫
          (fullSubcategory C P₁).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        rw [hx0]
        exact hFin _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app (op ⦋0⦌) x).property)
      · refine isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₁) ?_
        change IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌)
          ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌)
            (e₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
        exact hFin _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app (op ⦋0⦌) _).property)
  let q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ C := horn22LeftConeIsoSquare.hom ≫ σ
  let p : (Λ[2, 2] : SSet.{u}) ⟶ C := simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q
  have : (Λ[2, 2] : SSet.{u}).Finite := inferInstance
  obtain ⟨l, hl_base, hl_lim⟩ := (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hLim
    (Λ[2, 2] : SSet.{u}) p
  have hPb : IsPullbackSquare σ := by
    let D : Bool → SSet.{u} := fun b ↦
      if b then (fullSubcategory C P₀ : SSet.{u}) else (fullSubcategory C P₁ : SSet.{u})
    have : ∀ b, (D b).Quasicategory := fun b ↦ by cases b <;> exact fullSubcategory_quasicategory _
    let G : ∀ b, C ⟶ D b := Bool.rec L₁ L₀
    refine isLimitDiagram_of_jointlyReflectsEquivalences (D := D) G
      (fun f hf ↦ hCons f (hf true) (hf false))
      hl_base.symm hl_lim
      (fun b ↦ by cases b; exact hLex₁ _ l hl_lim; exact hLex₀ _ l hl_lim)
      (fun b ↦ by
        cases b
        · rw [Category.assoc]; exact hPb₁
        · rw [Category.assoc]; exact hPb₀)
  exact ⟨hPb, hι₀, hι₁, hl0, hl1, hv00, hv10, hv01, hv11⟩

/-- Under the hypotheses of HA Proposition A.8.14, `F` carries all `P₀`- and `P₁`-localization
units to `P₀'`- and `P₁'`-localization morphisms. -/
private theorem recollement_preserves_unitLocalizations
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    {P₀ P₁ : ObjectProperty C.HomotopyCategory}
    {P₀' P₁' : ObjectProperty C'.HomotopyCategory}
    (F : C ⟶ C')
    (hLim : AdmitsFiniteLimits C)
    (hP₀ : P₀.IsClosedUnderIsomorphisms) (hP₁ : P₁.IsClosedUnderIsomorphisms)
    {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})}
    {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (hAdj₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (hAdj₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι)
    (hLex₀ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀))
    (hLex₁ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁))
    (hFin : ∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
    (hCons : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f)
    (hP₀' : P₀'.IsClosedUnderIsomorphisms) (hP₁' : P₁'.IsClosedUnderIsomorphisms)
    {L₀' : C' ⟶ (fullSubcategory C' P₀' : SSet.{u})}
    {L₁' : C' ⟶ (fullSubcategory C' P₁' : SSet.{u})}
    (hAdj₀' : IsQuasicategoryLeftAdjoint L₀' (fullSubcategory C' P₀').ι)
    (hAdj₁' : IsQuasicategoryLeftAdjoint L₁' (fullSubcategory C' P₁').ι)
    (hLex₀' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀'))
    (hLex₁' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁'))
    (hFin' : ∀ x : C' _⦋0⦌, P₀' (mk x) →
      IsFinal C' ((L₁' ≫ (fullSubcategory C' P₁').ι).app (op ⦋0⦌) x))
    {F₀ : (fullSubcategory C P₀ : SSet.{u}) ⟶ (fullSubcategory C' P₀' : SSet.{u})}
    (hF₀ : F₀ ≫ (fullSubcategory C' P₀').ι = (fullSubcategory C P₀).ι ≫ F)
    {F₁ : (fullSubcategory C P₁ : SSet.{u}) ⟶ (fullSubcategory C' P₁' : SSet.{u})}
    (hF₁ : F₁ ≫ (fullSubcategory C' P₁').ι = (fullSubcategory C P₁).ι ≫ F)
    (hLexF : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hLoc : ∀ α : (Δ[1] : SSet.{u}) ⟶ C, P₁ (mk (edgeSource α)) → IsLocalizationMorphism P₀ α →
      IsLocalizationMorphism P₀' (α ≫ F))
    (η₀ : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι) (hη₀ : η₀.IsUnit)
    (η₁ : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι) (hη₁ : η₁.IsUnit)
    (y : C _⦋0⦌) :
    IsLocalizationMorphism P₀' ((lift (SSet.const y) (𝟙 _) ≫ η₀.h) ≫ F) ∧
    IsLocalizationMorphism P₁' ((lift (SSet.const y) (𝟙 _) ≫ η₁.h) ≫ F) := by
  have : P₀.IsClosedUnderIsomorphisms := hP₀
  have : P₁.IsClosedUnderIsomorphisms := hP₁
  have : P₀'.IsClosedUnderIsomorphisms := hP₀'
  have : P₁'.IsClosedUnderIsomorphisms := hP₁'
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P₀' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P₁' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (Λ[2, 2] : SSet.{u}).Finite := inferInstance
  have hloc₀ (z : C _⦋0⦌) : IsLocalizationMorphism P₀ (lift (SSet.const z) (𝟙 _) ≫ η₀.h) := by
    rw [← homEdge_yoneda η₀ z]
    exact (isUnit_iff_forall_isLocalizationMorphism η₀).1 hη₀ z
  have hFP₀ (z : C _⦋0⦌) (hz : P₀ (mk z)) : P₀' (mk (F.app (op ⦋0⦌) z)) := by
    let zP : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero P₀ _).2 hz⟩
    have h : F.app (op ⦋0⦌) z = (fullSubcategory C' P₀').ι.app (op ⦋0⦌) (F₀.app (op ⦋0⦌) zP) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF₀ (op ⦋0⦌)) zP).symm
    rw [h]
    exact (mem_fullSubcategory_obj_zero P₀' _).1 (F₀.app (op ⦋0⦌) zP).property
  have hFP₁ (z : C _⦋0⦌) (hz : P₁ (mk z)) : P₁' (mk (F.app (op ⦋0⦌) z)) := by
    let zP : (fullSubcategory C P₁ : SSet.{u}) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero P₁ _).2 hz⟩
    have h : F.app (op ⦋0⦌) z = (fullSubcategory C' P₁').ι.app (op ⦋0⦌) (F₁.app (op ⦋0⦌) zP) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ (op ⦋0⦌)) zP).symm
    rw [h]
    exact (mem_fullSubcategory_obj_zero P₁' _).1 (F₁.app (op ⦋0⦌) zP).property
  obtain ⟨hPb, hι₀, _, hl0, hl1, _, _, hv01, hv11⟩ := recollement_pullbackSquare hLim hP₀ hP₁
    hAdj₀ hAdj₁ hLex₀ hLex₁ hFin hCons η₀ hη₀ η₁ hη₁ y
  let e₁ : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ η₁.h
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (e₁ ▷ (Δ[1] : SSet.{u})) ≫ η₀.h
  have hPbF : IsPullbackSquare (σ ≫ F) := by
    rw [IsPullbackSquare, ← Category.assoc]
    exact hLexF (Λ[2, 2] : SSet.{u}) _ hPb
  constructor
  · have hRight : IsLocalizationMorphism P₀'
        ((leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ) ≫ F) := by
      refine hLoc _ ?_ (hl1 ▸ hloc₀ _)
      have hsrc : edgeSource (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ) =
          (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) y := by
        rw [hl1, ← homEdge_yoneda η₀ _, edgeSource_yonedaEquiv_symm]
        rfl
      rw [hsrc]
      exact (mem_fullSubcategory_obj_zero P₁ _).1 (L₁.app (op ⦋0⦌) y).property
    have hRightEq : IsEquivalenceEdge
        (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ (σ ≫ F) ≫ L₀') := by
      rw [← Category.assoc, ← Category.assoc,
        isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₀']
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P₀' _).1 hRight).2
    have hPbL₀' : IsPullbackSquare ((σ ≫ F) ≫ L₀') := by
      rw [IsPullbackSquare, ← Category.assoc]
      exact hLex₀' (Λ[2, 2] : SSet.{u}) _ hPbF
    have hLeftEq : IsEquivalenceEdge
        (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ (σ ≫ F) ≫ L₀') :=
      (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _ hRightEq).1 hPbL₀'
    rw [← Category.assoc, ← Category.assoc, hl0] at hLeftEq
    refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy P₀' _).2 ⟨?_, ?_⟩
    · have htgt : edgeTarget ((lift (SSet.const y) (𝟙 _) ≫ η₀.h) ≫ F) =
          F.app (op ⦋0⦌) ((L₀ ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌) y) := by
        rw [← homEdge_yoneda η₀ y, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge,
          edgeTarget_yonedaEquiv_symm]
      rw [htgt]
      exact hFP₀ _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app (op ⦋0⦌) y).property)
    · exact (isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₀' _).1 hLeftEq
  · have hBotEq : IsEquivalenceEdge (SSet.ι₁ ≫ (σ ≫ F) ≫ L₁') := by
      refine isEquivalenceEdge_of_isFinal _ ?_ ?_
      · refine isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₁') ?_
        change IsFinal C' ((L₁' ≫ (fullSubcategory C' P₁').ι).app (op ⦋0⦌)
          (F.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
        rw [hv01]
        exact hFin' _ (hFP₀ _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app (op ⦋0⦌) y).property))
      · refine isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₁') ?_
        change IsFinal C' ((L₁' ≫ (fullSubcategory C' P₁').ι).app (op ⦋0⦌)
          (F.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))))
        rw [hv11]
        exact hFin' _ (hFP₀ _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app (op ⦋0⦌) _).property))
    have hPbL₁' : IsPullbackSquare ((σ ≫ F) ≫ L₁') := by
      rw [IsPullbackSquare, ← Category.assoc]
      exact hLex₁' (Λ[2, 2] : SSet.{u}) _ hPbF
    have hTopEq : IsEquivalenceEdge (SSet.ι₀ ≫ (σ ≫ F) ≫ L₁') :=
      (isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ hBotEq).1 hPbL₁'
    rw [← Category.assoc, ← Category.assoc, hι₀] at hTopEq
    refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy P₁' _).2 ⟨?_, ?_⟩
    · have htgt : edgeTarget ((lift (SSet.const y) (𝟙 _) ≫ η₁.h) ≫ F) =
          F.app (op ⦋0⦌) ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) y) := by
        rw [← homEdge_yoneda η₁ y, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge,
          edgeTarget_yonedaEquiv_symm]
      rw [htgt]
      exact hFP₁ _ ((mem_fullSubcategory_obj_zero P₁ _).1 (L₁.app (op ⦋0⦌) y).property)
    · exact (isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy hAdj₁' _).1 hTopEq

/-- Essential surjectivity of a fully faithful left exact functor into a recollement whose
essential image contains both pieces of the recollement. -/
private theorem recollement_essSurj
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    {P₀' P₁' : ObjectProperty C'.HomotopyCategory}
    (F : C ⟶ C')
    (hLim : AdmitsFiniteLimits C)
    (hLexF : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hFF : SimplicialMap.IsFullyFaithful F)
    (hLim' : AdmitsFiniteLimits C')
    (hP₀' : P₀'.IsClosedUnderIsomorphisms) (hP₁' : P₁'.IsClosedUnderIsomorphisms)
    {L₀' : C' ⟶ (fullSubcategory C' P₀' : SSet.{u})}
    {L₁' : C' ⟶ (fullSubcategory C' P₁' : SSet.{u})}
    (hAdj₀' : IsQuasicategoryLeftAdjoint L₀' (fullSubcategory C' P₀').ι)
    (hAdj₁' : IsQuasicategoryLeftAdjoint L₁' (fullSubcategory C' P₁').ι)
    (hLex₀' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀'))
    (hLex₁' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁'))
    (hFin' : ∀ x : C' _⦋0⦌, P₀' (mk x) →
      IsFinal C' ((L₁' ≫ (fullSubcategory C' P₁').ι).app (op ⦋0⦌) x))
    (hCons' : ∀ f : (Δ[1] : SSet.{u}) ⟶ C',
      IsEquivalenceEdge (f ≫ L₀') → IsEquivalenceEdge (f ≫ L₁') → IsEquivalenceEdge f)
    (hEss₀ : ∀ z' : C' _⦋0⦌, P₀' (mk z') → (mapHomotopyCategory F).essImage (mk z'))
    (hEss₁ : ∀ z' : C' _⦋0⦌, P₁' (mk z') → (mapHomotopyCategory F).essImage (mk z')) :
    (mapHomotopyCategory F).EssSurj := by
  have : (fullSubcategory C' P₀' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P₁' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (Λ[2, 2] : SSet.{u}).Finite := inferInstance
  obtain ⟨η₀', hη₀'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj₀'
  obtain ⟨η₁', hη₁'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj₁'
  refine ⟨fun y' ↦ ?_⟩
  induction y' using SSet.HomotopyCategory.rec with
  | mk y' =>
    obtain ⟨hPb', _, _, _, _, hv00', hv10', hv01', hv11'⟩ := recollement_pullbackSquare
      hLim' hP₀' hP₁' hAdj₀' hAdj₁' hLex₀' hLex₁' hFin' hCons' η₀' hη₀' η₁' hη₁' y'
    let e₁' : (Δ[1] : SSet.{u}) ⟶ C' := lift (SSet.const y') (𝟙 (Δ[1] : SSet.{u})) ≫ η₁'.h
    let σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C' := (e₁' ▷ (Δ[1] : SSet.{u})) ≫ η₀'.h
    have hApex : SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ σ') = y' := by
      let q' := horn22LeftConeIsoSquare.hom ≫ σ'
      let p' := simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ q'
      let c' := (simplicialOvercategoryVertexEquiv p').symm ⟨q', rfl⟩
      have hproj := HigherAlgebra.Limits.squareCone_projection σ'
      have heq := congrArg SSet.yonedaEquiv
        (simplicialOvercategoryProjection_homEquiv p' (SSet.yonedaEquiv.symm c'))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        ← simplicialOvercategoryVertexEquiv_apply_val] at heq
      have hc' : (simplicialOvercategoryVertexEquiv p' c').val = q' :=
        congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p').apply_symm_apply ⟨q', rfl⟩)
      rw [hc'] at heq
      exact heq.symm.trans (hproj.trans hv00')
    rw [← hApex]
    refine SimplicialMap.IsFullyFaithful.mem_essImage_of_isLimitDiagram hFF
      ((admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hLim (Λ[2, 2] : SSet.{u}))
      (fun c hc ↦ hLexF (Λ[2, 2] : SSet.{u}) c hc)
      (horn22LeftConeIsoSquare.hom ≫ σ') hPb' ?_
    intro k
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, k.val = stdSimplex.obj₀Equiv.symm i :=
      ⟨stdSimplex.obj₀Equiv k.val, (stdSimplex.obj₀Equiv.symm_apply_apply k.val).symm⟩
    fin_cases i
    · have hk : k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
        Subtype.ext hi
      rw [hk]
      have hval : (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ σ').app (op ⦋0⦌)
          (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          σ'.app (op ⦋0⦌) (squareShapeVertex 1 0) :=
        congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C' ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
          (HigherAlgebra.Limits.squareRightEdge σ')
      rw [hval, hv10']
      exact hEss₁ _ ((mem_fullSubcategory_obj_zero P₁' _).1 (L₁'.app _ y').property)
    · have hk : k = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
        Subtype.ext hi
      rw [hk]
      have hval : (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ σ').app (op ⦋0⦌)
          (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          σ'.app (op ⦋0⦌) (squareShapeVertex 0 1) :=
        (HigherAlgebra.Limits.squareComparison σ').2.2.1
      rw [hval, hv01']
      exact hEss₀ _ ((mem_fullSubcategory_obj_zero P₀' _).1 (L₀'.app _ y').property)
    · have hk : k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
        Subtype.ext hi
      rw [hk]
      have hval : (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ σ').app (op ⦋0⦌)
          (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
          σ'.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
        congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C' ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
          (HigherAlgebra.Limits.squareRightEdge σ')
      rw [hval, hv11']
      exact hEss₀ _ ((mem_fullSubcategory_obj_zero P₀' _).1 (L₀'.app _ _).property)

/-- **Higher Algebra, Proposition A.8.14.** Let `F : C ⟶ C'` be a left exact functor between
recollements `(C, P₀, P₁)` and `(C', P₀', P₁')` which restricts to equivalences `C₀ ⟶ C₀'` and
`C₁ ⟶ C₁'` and sends `P₀`-localization morphisms with source in `C₁` to `P₀'`-localization
morphisms. Then `F` is a categorical equivalence. -/
theorem categoricalEquivalences_of_recollement
    {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    {P₀ P₁ : ObjectProperty C.HomotopyCategory}
    {P₀' P₁' : ObjectProperty C'.HomotopyCategory}
    (F : C ⟶ C')
    (hLim : AdmitsFiniteLimits C)
    (hP₀ : P₀.IsClosedUnderIsomorphisms) (hP₁ : P₁.IsClosedUnderIsomorphisms)
    {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})}
    {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (hAdj₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (hAdj₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι)
    (hLex₀ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀))
    (hLex₁ : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁))
    (hFin : ∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
    (hCons : ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f)
    (hLim' : AdmitsFiniteLimits C')
    (hP₀' : P₀'.IsClosedUnderIsomorphisms) (hP₁' : P₁'.IsClosedUnderIsomorphisms)
    {L₀' : C' ⟶ (fullSubcategory C' P₀' : SSet.{u})}
    {L₁' : C' ⟶ (fullSubcategory C' P₁' : SSet.{u})}
    (hAdj₀' : IsQuasicategoryLeftAdjoint L₀' (fullSubcategory C' P₀').ι)
    (hAdj₁' : IsQuasicategoryLeftAdjoint L₁' (fullSubcategory C' P₁').ι)
    (hLex₀' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₀'))
    (hLex₁' : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C'),
      IsLimitDiagram c → IsLimitDiagram (c ≫ L₁'))
    (hFin' : ∀ x : C' _⦋0⦌, P₀' (mk x) →
      IsFinal C' ((L₁' ≫ (fullSubcategory C' P₁').ι).app (op ⦋0⦌) x))
    (hCons' : ∀ f : (Δ[1] : SSet.{u}) ⟶ C',
      IsEquivalenceEdge (f ≫ L₀') → IsEquivalenceEdge (f ≫ L₁') → IsEquivalenceEdge f)
    {F₀ : (fullSubcategory C P₀ : SSet.{u}) ⟶ (fullSubcategory C' P₀' : SSet.{u})}
    (hF₀ : F₀ ≫ (fullSubcategory C' P₀').ι = (fullSubcategory C P₀).ι ≫ F)
    (hEq₀ : SSet.categoricalEquivalences F₀)
    {F₁ : (fullSubcategory C P₁ : SSet.{u}) ⟶ (fullSubcategory C' P₁' : SSet.{u})}
    (hF₁ : F₁ ≫ (fullSubcategory C' P₁').ι = (fullSubcategory C P₁).ι ≫ F)
    (hEq₁ : SSet.categoricalEquivalences F₁)
    (hLexF : ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hLoc : ∀ α : (Δ[1] : SSet.{u}) ⟶ C, P₁ (mk (edgeSource α)) → IsLocalizationMorphism P₀ α →
      IsLocalizationMorphism P₀' (α ≫ F)) :
    SSet.categoricalEquivalences F := by
  have : P₀.IsClosedUnderIsomorphisms := hP₀
  have : P₁.IsClosedUnderIsomorphisms := hP₁
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P₀' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory C' P₁' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (Λ[2, 2] : SSet.{u}).Finite := inferInstance
  obtain ⟨η₀, hη₀⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj₀
  obtain ⟨η₁, hη₁⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj₁
  have hF_loc (y : C _⦋0⦌) := recollement_preserves_unitLocalizations F hLim hP₀ hP₁
    hAdj₀ hAdj₁ hLex₀ hLex₁ hFin hCons hP₀' hP₁' hAdj₀' hAdj₁' hLex₀' hLex₁' hFin'
    hF₀ hF₁ hLexF hLoc η₀ hη₀ η₁ hη₁ y
  have hMap_P₀ (y z : C _⦋0⦌) (hz : P₀ (mk z)) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap F y z) :=
    hasSimplicialHomotopyInverse_of_localizationEdge hF₀ hEq₀ (homEdge η₀ y)
      ((isUnit_iff_forall_isLocalizationMorphism η₀).1 hη₀ y)
      (by rw [homEdge_yoneda]; exact (hF_loc y).1) z hz
  have hMap_P₁ (y z : C _⦋0⦌) (hz : P₁ (mk z)) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap F y z) :=
    hasSimplicialHomotopyInverse_of_localizationEdge hF₁ hEq₁ (homEdge η₁ y)
      ((isUnit_iff_forall_isLocalizationMorphism η₁).1 hη₁ y)
      (by rw [homEdge_yoneda]; exact (hF_loc y).2) z hz
  have hMap_all (y x : C _⦋0⦌) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap F y x) := by
    obtain ⟨hPb, _, _, _, _, hv00, hv10, hv01, hv11⟩ := recollement_pullbackSquare hLim hP₀ hP₁
      hAdj₀ hAdj₁ hLex₀ hLex₁ hFin hCons η₀ hη₀ η₁ hη₁ x
    let e₁ : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η₁.h
    let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (e₁ ▷ (Δ[1] : SSet.{u})) ≫ η₀.h
    have hPbF : IsPullbackSquare (σ ≫ F) := by
      rw [IsPullbackSquare, ← Category.assoc]
      exact hLexF (Λ[2, 2] : SSet.{u}) _ hPb
    have h := hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isPullbackSquare F y σ
      hPb hPbF
      (by rw [hv10]; exact hMap_P₁ y _ ((mem_fullSubcategory_obj_zero P₁ _).1 (L₁.app _ x).property))
      (by rw [hv01]; exact hMap_P₀ y _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app _ x).property))
      (by rw [hv11]; exact hMap_P₀ y _ ((mem_fullSubcategory_obj_zero P₀ _).1 (L₀.app _ _).property))
    rwa [hv00] at h
  have hFF : SimplicialMap.IsFullyFaithful F :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).2
      hMap_all
  have hEssSub {P : ObjectProperty C.HomotopyCategory} {P' : ObjectProperty C'.HomotopyCategory}
      {G : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory C' P' : SSet.{u})}
      (hG : G ≫ (fullSubcategory C' P').ι = (fullSubcategory C P).ι ≫ F)
      (hEqG : SSet.categoricalEquivalences G)
      (z' : C' _⦋0⦌) (hz' : P' (mk z')) : (mapHomotopyCategory F).essImage (mk z') := by
    have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have : (fullSubcategory C' P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have : (mapHomotopyCategory G).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences G
        hEqG).isEquivalence_mapHomotopyCategory
    let z'P : (fullSubcategory C' P' : SSet.{u}) _⦋0⦌ :=
      ⟨z', (mem_fullSubcategory_obj_zero P' _).2 hz'⟩
    obtain ⟨w, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory G) (mk z'P)
    induction w using SSet.HomotopyCategory.rec with
    | mk w =>
      have e := (mapHomotopyCategory (fullSubcategory C' P').ι).mapIso i
      have heq : ((mapHomotopyCategory (fullSubcategory C' P').ι).obj
          ((mapHomotopyCategory G).obj (mk w))) =
          (mapHomotopyCategory F).obj (mk ((fullSubcategory C P).ι.app (op ⦋0⦌) w)) :=
        congrArg mk (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) w)
      exact ⟨mk ((fullSubcategory C P).ι.app (op ⦋0⦌) w), ⟨eqToIso heq.symm ≪≫ e⟩⟩
  have hEss : (mapHomotopyCategory F).EssSurj := recollement_essSurj F hLim hLexF hFF
    hLim' hP₀' hP₁' hAdj₀' hAdj₁' hLex₀' hLex₁' hFin' hCons'
    (hEssSub hF₀ hEq₀) (hEssSub hF₁ hEq₁)
  exact (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).2
    ⟨hEss, hMap_all⟩

end RecollementEquivalence

end HigherAlgebra.Recollements
