module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.Cofiber
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.UniversalProperty
import all HigherAlgebra.Limits.PointUndercategory
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
import LeanFormalizations.Quasicategories.FixedSourceArrows
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Stability criterion via spectrum evaluation

[Higher Algebra, Proposition 1.4.2.21](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=146).
For a quasicategory `D` admitting finite limits, `D` is stable if and only if
the evaluation functor `Ω∞ : Sp(D) ⟶ D` at a pointed zero-sphere is an
equivalence of ∞-categories.

The reverse direction follows from stability of `Sp(D)` (HA 1.4.2.17) and
invariance of stability under categorical equivalences. For the forward
direction, we combine the universal property of finite spaces (HA 1.4.2.6)
with the free-pointing / cofiber comparison between `Sp(D)` and right exact
functors `finiteSpaces ⟶ D`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Quasicategory
open HigherAlgebra.Stable
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherToposTheory.FilteredDiagonalBaseChange (isQuasicategoryLeftAdjoint_ihom_map)
open HigherToposTheory.LiteralColimitPreservingPresentability (areHomotopic_pre)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex uncurry_app_vertex)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsPointed IsZero
  IsStableQuasicategory arrowEndpoint exists_edge_of_homotopyCategory_hom
  fixedSourceArrows fixedSourceArrowsInclusion fixedSourceArrowsHomEquiv
  fixedSourceArrowsTarget pointUndercategoryToFixedSourceArrows
  pointUndercategoryToFixedSourceArrows_computation pointUndercategoryToFixedSourceArrows_target
  cylinderToPrefixPointJoin simplicialJoinUnderLeftAdjunction)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Spectra

/-! ### Auxiliary lemmas on equivalences, edges, and evaluations -/

private theorem yonedaEquiv_symm_edge_app_zero {C : SSet.{u + 1}} {a b : C _⦋0⦌} (e : Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (1 : Fin 2)
  rw [Equiv.apply_symm_apply, e.src_eq, stdSimplex.δ_one_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const] at h
  exact h

private theorem yonedaEquiv_symm_edge_app_one {C : SSet.{u + 1}} {a b : C _⦋0⦌} (e : Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (0 : Fin 2)
  rw [Equiv.apply_symm_apply, e.tgt_eq, stdSimplex.δ_zero_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const] at h
  exact h

private theorem isEquivalenceEdge_of_isFinal {C : SSet.{u + 1}} [C.Quasicategory]
    {e : (Δ[1] : SSet.{u + 1}) ⟶ C}
    (h₀ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsEquivalenceEdge e := by
  have hsrc : C.δ 1 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  have htgt : C.δ 0 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc ▸ h₀)).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt ▸ h₁)).isTerminal_homotopyCategory
  exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩

private theorem areHomotopic_evalAtVertex_of_iso {A C : SSet.{u + 1}}
    [A.Quasicategory] [C.Quasicategory] {x y : A _⦋0⦌}
    (i : mk x ≅ mk y) :
    AreHomotopic (evalAtVertex x C) (evalAtVertex y C) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hEdge : AreHomotopic (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ A)
      (SSet.yonedaEquiv.symm e.edge) :=
    areHomotopic_const_of_isIso e (he.symm ▸ (inferInstance : IsIso i.hom))
  have hConst : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ A) (SSet.const y) := by
    have h := hEdge.comp_left (SSet.stdSimplex.δ (0 : Fin 2))
    have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.const x =
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ A) := SSet.comp_const _ _
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ A) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact e.tgt_eq
    rwa [h0, h1] at h
  have hPre := (PresheafToposCotensors.areHomotopic_pre_app hConst C).comp_right
    (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C)
  rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex,
    const_app_zero_vertex, const_app_zero_vertex] at hPre
  exact hPre

private theorem isFinal_finiteSpaces_pt :
    IsFinal (finiteSpaces.{u} : SSet.{u + 1})
      ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  have hval : finiteSpaces.{u}.ι.app (op ⦋0⦌)
      ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = spaces.ofKan onePointSpace.{u} := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toColimitClosure_ι (fun K => K.Finite) onePointSpaceVertex) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans (const_app_zero_vertex (spaces.ofKan onePointSpace.{u}) _)
  exact isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
    (hval.symm ▸ isFinal_onePointSpace)

private theorem trivialKanFibrations_ihom_map {K X Y : SSet.{u + 1}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : trivialKanFibrations ((ihom K).map p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction K) i p).1
    (hp ((tensorLeft K).map i) (inferInstance : Mono ((tensorLeft K).map i)))

private theorem categoricalEquivalences_of_trivialKanFibrations {X Y : SSet.{u + 1}}
    {p : X ⟶ Y} (hp : trivialKanFibrations p) : categoricalEquivalences p :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms.le _ hp)

/-! ### Free pointing followed by cofiber on pointed objects is homotopic to the identity -/

/-- Pointwise maximum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, sending `(k, t)` to `max k t`. -/
private def joinMap : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun p =>
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i => max ((stdSimplex.objEquiv p.1).toOrderHom i)
        ((stdSimplex.objEquiv p.2).toOrderHom i), fun _ _ h =>
        max_le_max ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext p
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl

private theorem ι₀_comp_joinMap :
    SSet.ι₀ ≫ joinMap.{u} = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change max ((stdSimplex.objEquiv x).toOrderHom i) (0 : Fin 2) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact max_eq_left (Fin.zero_le _)

private theorem ι₁_comp_joinMap :
    SSet.ι₁ ≫ joinMap.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change max ((stdSimplex.objEquiv x).toOrderHom i) (1 : Fin 2) = (1 : Fin 2)
  exact max_eq_right (Fin.le_last _)

private theorem lift_zero_id_comp_joinMap :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      joinMap.{u} = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change max (0 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact max_eq_right (Fin.zero_le _)

private theorem lift_one_id_comp_joinMap :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      joinMap.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change max (1 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) = (1 : Fin 2)
  exact max_eq_left (Fin.le_last _)

private theorem const_app_zero {X Y : SSet.{u + 1}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const (X := X) y).app (op ⦋0⦌) x = y := by
  have h : SSet.yonedaEquiv.symm x ≫ SSet.const (X := X) y = SSet.const y := SSet.comp_const _ _
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'

private theorem range_comp_pointedObjectsTarget_le {C : SSet.{u + 1}} [C.Quasicategory]
    {G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)}
    (hG₀ : ∀ x : (pointedObjects C : SSet.{u + 1}) _⦋0⦌,
      IsZero (pointedObjects C : SSet.{u + 1})
        ((arrowEndpoint (pointedObjects C : SSet.{u + 1}) 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x))) :
    Subcomplex.range (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)) ≤
      pointedObjects C := by
  let P : SSet.{u + 1} := pointedObjects C
  refine le_of_le_of_eq ?_ (pointedObjects_eq_fullSubcategory C).symm
  refine range_le_fullSubcategory_of_vertices _ _ fun x => ?_
  have hstep : (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C) ≫ arrowEndpoint C 0 =
      arrowEndpoint P 0 ≫ pointedObjectsTarget C := by
    rw [arrowEndpoint_eq_evalAtVertex, arrowEndpoint_eq_evalAtVertex, ihom_map_comp_evalAtVertex]
  have hval : (arrowEndpoint C 0).app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)).app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) =
      (pointedObjectsTarget C).app (op ⦋0⦌)
        ((arrowEndpoint P 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hstep (op ⦋0⦌)) (G.app (op ⦋0⦌) x)
  rw [BandedGerbeMappingSpaces.mapHomotopyCategory_obj_mk, stronglyFinal_iff_isFinal]
  change IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌)
    (((ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)).app (op ⦋0⦌) (G.app (op ⦋0⦌) x)))
  rw [hval]
  exact (isFinal_pointedObjects_iff _).1 (hG₀ x).2

private theorem pointed_uncurry_app {C : SSet.{u + 1}}
    (G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C))
    (i j : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (x : (pointedObjects C : SSet.{u + 1}) _⦋0⦌) :
    (uncurry (uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι))).app (op ⦋0⦌)
        (i, ((j, x) : ((Δ[1] : SSet.{u + 1}) ⊗ (pointedObjects C : SSet.{u + 1})) _⦋0⦌)) =
      (evalAtVertex i C).app (op ⦋0⦌)
        (((pointedObjects C).ι).app (op ⦋0⦌)
          ((evalAtVertex j (pointedObjects C : SSet.{u + 1})).app (op ⦋0⦌) (G.app (op ⦋0⦌) x))) := by
  let P : SSet.{u + 1} := pointedObjects C
  let g : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj C) :=
    G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι
  let jx : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌ := (j, x)
  have h1 := uncurry_app_vertex (uncurry g) i jx
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h1
  have h2 := uncurry_app_vertex g j x
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h2
  have h3 : g ≫ evalAtVertex j ((ihom (Δ[1] : SSet.{u + 1})).obj C) =
      G ≫ evalAtVertex j P ≫ (pointedObjects C).ι := by
    dsimp only [g]; rw [Category.assoc, ihom_map_comp_evalAtVertex]
  have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) x
  exact h1.trans (congrArg ((evalAtVertex i C).app (op ⦋0⦌)) (h2.trans h4))

private theorem lift_app_zero {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : A ⟶ C) (a : A _⦋0⦌) :
    (lift f g).app (op ⦋0⦌) a = ((f.app (op ⦋0⦌) a, g.app (op ⦋0⦌) a) : (B ⊗ C) _⦋0⦌) :=
  rfl

private theorem comp_lift_lift_app_zero {A B C D E : SSet.{u + 1}}
    (f : A ⟶ B) (g : A ⟶ C) (h : A ⟶ D) (m : B ⊗ (C ⊗ D) ⟶ E) (a : A _⦋0⦌) :
    (lift f (lift g h) ≫ m).app (op ⦋0⦌) a =
      m.app (op ⦋0⦌) (f.app (op ⦋0⦌) a, ((g.app (op ⦋0⦌) a, h.app (op ⦋0⦌) a) : (C ⊗ D) _⦋0⦌)) :=
  rfl

private theorem lift_const_whisker_proj {P : SSet.{u + 1}} (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (x : P _⦋0⦌) :
    lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1}))) ≫
      lift (fst (Δ[1] : SSet.{u + 1}) (P ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd, Category.comp_id, CartesianMonoidalCategory.lift_snd]

private noncomputable def pointedHomotopy1 {C : SSet.{u + 1}}
    (G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)) :
    (pointedObjects C : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C :=
  let P : SSet.{u + 1} := pointedObjects C
  let M : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P) ⟶ C :=
    uncurry (uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι))
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  curry (lift ktJ (lift kP xP) ≫ M)

private noncomputable def pointedHomotopy2 {C : SSet.{u + 1}}
    (G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)) :
    (pointedObjects C : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C :=
  let P : SSet.{u + 1} := pointedObjects C
  let M : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P) ⟶ C :=
    uncurry (uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι))
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  curry (lift kP (lift ktJ xP) ≫ M)

private theorem pointed_homotopy_first {C : SSet.{u + 1}} [C.Quasicategory]
    {G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)}
    (hG₀ : ∀ x : (pointedObjects C : SSet.{u + 1}) _⦋0⦌,
      IsZero (pointedObjects C : SSet.{u + 1})
        ((arrowEndpoint (pointedObjects C : SSet.{u + 1}) 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x))) :
    AreHomotopic (SSet.ι₀ ≫ pointedHomotopy1 G) (SSet.ι₁ ≫ pointedHomotopy1 G) := by
  let P : SSet.{u + 1} := pointedObjects C
  let M : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P) ⟶ C :=
    uncurry (uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι))
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine areHomotopic_of_pointwise_isEquivalenceEdge (pointedHomotopy1 G) fun x => ?_
  rw [isEquivalenceEdge_iff_pointwise]
  intro k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  match i with
  | 0 =>
    have hedge : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ pointedHomotopy1 G) =
        lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (SSet.const x)) ≫ M := by
      dsimp only [pointedHomotopy1]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          Category.assoc (lift (SSet.const _) (𝟙 _)), lift_const_whisker_proj,
          lift_zero_id_comp_joinMap, CartesianMonoidalCategory.lift_fst]
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hedge]
    refine isEquivalenceEdge_of_isFinal ?_ ?_
    · rw [comp_lift_lift_app_zero, const_app_zero, const_app_zero]
      change IsFinal C (M.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
        ((stdSimplex.obj₀Equiv.symm 0, x) : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌)))
      rw [pointed_uncurry_app]
      exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
    · rw [comp_lift_lift_app_zero, const_app_zero, const_app_zero]
      change IsFinal C (M.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1,
        ((stdSimplex.obj₀Equiv.symm 0, x) : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌)))
      rw [pointed_uncurry_app]
      exact (isFinal_pointedObjects_iff _).1 (hG₀ x).2
  | 1 =>
    let p1x : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), x)
    let p11x : ((Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P)) _⦋0⦌ :=
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p1x)
    have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ pointedHomotopy1 G) =
        SSet.const (M.app (op ⦋0⦌) p11x) := by
      dsimp only [pointedHomotopy1]
      rw [uncurry_natural_left, uncurry_curry]
      have hcomp : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1}))) ≫
          lift ktJ (lift kP xP) = SSet.const p11x := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [ktJ, kP, tP]
          rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
            ← Category.assoc, ← Category.assoc, Category.assoc (lift (SSet.const _) (𝟙 _)),
            lift_const_whisker_proj, lift_one_id_comp_joinMap, SSet.const_comp]
          rfl
        · apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst,
              SSet.const_comp, SSet.const_comp]
            dsimp only [kP]
            rw [CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
            rfl
          · rw [Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
              SSet.const_comp, SSet.const_comp]
            dsimp only [xP]
            rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd_assoc,
              SSet.comp_const]
            rfl
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hcomp, SSet.const_comp]
    rw [hconst]
    exact isEquivalenceEdge_const _

private theorem pointed_homotopy_second {C : SSet.{u + 1}} [C.Quasicategory]
    (G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)) :
    AreHomotopic (SSet.ι₀ ≫ pointedHomotopy2 G) (SSet.ι₁ ≫ pointedHomotopy2 G) := by
  let P : SSet.{u + 1} := pointedObjects C
  let M : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P) ⟶ C :=
    uncurry (uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι))
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine areHomotopic_of_pointwise_isEquivalenceEdge (pointedHomotopy2 G) fun x => ?_
  rw [isEquivalenceEdge_iff_pointwise]
  intro k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  match i with
  | 0 =>
    have hedge : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ pointedHomotopy2 G) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x)) ≫ M := by
      dsimp only [pointedHomotopy2]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
            CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            Category.assoc (lift (SSet.const _) (𝟙 _)), lift_const_whisker_proj,
            lift_zero_id_comp_joinMap, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_fst]
        · simp
    rw [hedge]
    refine isEquivalenceEdge_of_isFinal ?_ ?_
    · rw [comp_lift_lift_app_zero, const_app_zero, const_app_zero]
      change IsFinal C (M.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
        ((stdSimplex.obj₀Equiv.symm 0, x) : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌)))
      rw [pointed_uncurry_app]
      exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
    · rw [comp_lift_lift_app_zero, const_app_zero, const_app_zero]
      change IsFinal C (M.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
        ((stdSimplex.obj₀Equiv.symm 1, x) : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌)))
      rw [pointed_uncurry_app]
      exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
  | 1 =>
    let p1x : ((Δ[1] : SSet.{u + 1}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), x)
    let p11x : ((Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P)) _⦋0⦌ :=
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p1x)
    have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        uncurry (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ pointedHomotopy2 G) =
        SSet.const (M.app (op ⦋0⦌) p11x) := by
      dsimp only [pointedHomotopy2]
      rw [uncurry_natural_left, uncurry_curry]
      have hcomp : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1}))) ≫
          lift kP (lift ktJ xP) = SSet.const p11x := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
          dsimp only [kP]
          rw [CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
          rfl
        · apply CartesianMonoidalCategory.hom_ext
          · dsimp only [ktJ, kP, tP]
            rw [Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst,
              ← Category.assoc, ← Category.assoc, Category.assoc (lift (SSet.const _) (𝟙 _)),
              lift_const_whisker_proj, lift_one_id_comp_joinMap, SSet.const_comp, SSet.const_comp]
            rfl
          · rw [Category.assoc, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
              SSet.const_comp, SSet.const_comp]
            dsimp only [xP]
            rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd_assoc,
              SSet.comp_const]
            rfl
      rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hcomp, SSet.const_comp]
    rw [hconst]
    exact isEquivalenceEdge_const _

private theorem pointed_homotopy_endpoints_01 {C : SSet.{u + 1}}
    (G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)) :
    SSet.ι₀ ≫ pointedHomotopy1 G = SSet.ι₀ ≫ pointedHomotopy2 G ∧
    SSet.ι₁ ≫ pointedHomotopy1 G = G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C) := by
  let P : SSet.{u + 1} := pointedObjects C
  let g : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj C) :=
    G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  have hkt0 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫ ktJ = fst (Δ[1] : SSet.{u + 1}) P := by
    dsimp only [ktJ, kP, tP]
    have heq : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫
        lift (fst (Δ[1] : SSet.{u + 1}) (P ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
        fst (Δ[1] : SSet.{u + 1}) P ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← Category.assoc, heq, Category.assoc, ι₀_comp_joinMap, Category.comp_id]
  have hkt1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫ ktJ =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    dsimp only [ktJ, kP, tP]
    have heq : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
        lift (fst (Δ[1] : SSet.{u + 1}) (P ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
        fst (Δ[1] : SSet.{u + 1}) P ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, heq, Category.assoc, ι₁_comp_joinMap, SSet.comp_const]
  refine ⟨?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left]
    dsimp only [pointedHomotopy1, pointedHomotopy2]
    rw [uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, hkt0]; simp; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀),
          CartesianMonoidalCategory.lift_snd, Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀),
          CartesianMonoidalCategory.lift_fst, Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀),
          CartesianMonoidalCategory.lift_snd, Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀),
          CartesianMonoidalCategory.lift_fst, hkt0]; simp; rfl
      · simp [SSet.ι₀]
  · apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [pointedHomotopy1]
    rw [uncurry_curry]
    have htarget : G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C) =
        g ≫ (ihom (Δ[1] : SSet.{u + 1})).map
          (evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C) := by
      dsimp only [g]
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      rfl
    have hrhs : uncurry (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)) =
        uncurry g ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C := by
      rw [htarget, uncurry_natural_right]
    rw [hrhs, comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hkt1, CartesianMonoidalCategory.lift_fst]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁] <;> exact (Category.id_comp _).symm

private theorem pointed_homotopy_endpoint_two {C : SSet.{u + 1}}
    {G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)}
    (hG₁ : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (pointedObjects C) = 𝟙 _) :
    SSet.ι₁ ≫ pointedHomotopy2 G = (pointedObjects C).ι := by
  let P : SSet.{u + 1} := pointedObjects C
  let g : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj C) :=
    G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjects C).ι
  let M : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ P) ⟶ C := uncurry (uncurry g)
  let kP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := fst _ _
  let xP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ P := snd _ _ ≫ fst _ _
  let tP : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := snd _ _ ≫ snd _ _
  let ktJ : (Δ[1] : SSet.{u + 1}) ⊗ (P ⊗ Δ[1]) ⟶ Δ[1] := lift kP tP ≫ joinMap
  have hkt1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫ ktJ =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    dsimp only [ktJ, kP, tP]
    have heq : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
        lift (fst (Δ[1] : SSet.{u + 1}) (P ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
        fst (Δ[1] : SSet.{u + 1}) P ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, heq, Category.assoc, ι₁_comp_joinMap, SSet.comp_const]
  apply uncurry_injective
  rw [uncurry_natural_left]
  dsimp only [pointedHomotopy2]
  rw [uncurry_curry]
  have hg1 : g ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      ((ihom (Δ[1] : SSet.{u + 1})).obj C) = (pointedObjects C).ι := by
    dsimp only [g]
    rw [Category.assoc, ihom_map_comp_evalAtVertex]
    have hG₁' : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) P = 𝟙 P := hG₁
    rw [← Category.assoc, hG₁', Category.id_comp]
  have h1b : lift (fst (Δ[1] : SSet.{u + 1}) P)
      (lift (SSet.const (X := (Δ[1] : SSet.{u + 1}) ⊗ P) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (snd (Δ[1] : SSet.{u + 1}) P)) ≫ M = uncurry (pointedObjects C).ι := by
    rw [← hg1, comp_evalAtVertex, uncurry_natural_left]
    dsimp only [M]
    congr 1
  rw [← h1b, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁),
        CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
      exact hkt1
    · simp [SSet.ι₁]; rfl

/-- Applying the forgetful functor `pointedObjectsTarget` to arrows from a zero object in
`pointedObjects C` lands back in `pointedObjects C` and is homotopic to the identity. -/
private theorem exists_pointed_rightAdjoint_homotopic_id {C : SSet.{u + 1}} [C.Quasicategory]
    {G : (pointedObjects C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C)}
    (hG₁ : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (pointedObjects C) = 𝟙 _)
    (hG₀ : ∀ x : (pointedObjects C : SSet.{u + 1}) _⦋0⦌,
      IsZero (pointedObjects C : SSet.{u + 1})
        ((arrowEndpoint (pointedObjects C : SSet.{u + 1}) 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x))) :
    ∃ R₀ : (pointedObjects C : SSet.{u + 1}) ⟶ (pointedObjects C : SSet.{u + 1}),
      R₀ ≫ (pointedObjects C).ι = G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C) ∧
      AreHomotopic R₀ (𝟙 (pointedObjects C : SSet.{u + 1})) := by
  let P : SSet.{u + 1} := pointedObjects C
  let : P.Quasicategory := pointedObjects_quasicategory C
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let R₀ : P ⟶ P := Subcomplex.lift _ (range_comp_pointedObjectsTarget_le hG₀)
  have hR₀ : R₀ ≫ (pointedObjects C).ι =
      G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C) := Subcomplex.lift_ι _ _
  refine ⟨R₀, hR₀, ?_⟩
  have hfull : ∃ Q', pointedObjects C = fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C) Q' :=
    ⟨_, pointedObjects_eq_fullSubcategory C⟩
  apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hfull
  rw [Category.id_comp, hR₀]
  obtain ⟨h0, h1⟩ := pointed_homotopy_endpoints_01 G
  have h2 := pointed_homotopy_endpoint_two hG₁
  have hH₁ := pointed_homotopy_first hG₀
  have hH₂ := pointed_homotopy_second G
  exact (h1 ▸ hH₁.symm).trans ((h0 ▸ hH₂).trans (h2 ▸ AreHomotopic.refl _))

/-- Applying a free-pointing left adjoint `f : C ⟶ C∗` to each pointed arrow and taking its
cofiber in `C∗` recovers the identity functor on `C∗` up to homotopy. -/
private theorem areHomotopic_pointedCofiber_leftAdjoint {C : SSet.{u + 1}} [C.Quasicategory]
    (hP : IsPointed (pointedObjects C : SSet.{u + 1}))
    {f : C ⟶ (pointedObjects C : SSet.{u + 1})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    {sP : (ihom (Δ[1] : SSet.{u + 1})).obj (pointedObjects C : SSet.{u + 1}) ⟶
      (cofiberSequences (pointedObjects C : SSet.{u + 1}) : SSet.{u + 1})}
    (hsP : sP ≫ topEdge (pointedObjects C : SSet.{u + 1}) = 𝟙 _) :
    AreHomotopic ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f ≫ cofiberFunctor sP)
      (𝟙 (pointedObjects C : SSet.{u + 1})) := by
  let P : SSet.{u + 1} := pointedObjects C
  let : P.Quasicategory := pointedObjects_quasicategory C
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj P).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero hP)
  let G : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P := r ≫ (arrowsFromZero P).ι
  have hG₁ : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) P = 𝟙 P := by
    rw [Category.assoc, hr]
  have hG₀_kan : ∀ x : P _⦋0⦌,
      FullInclusionKanExtension.IsPointwiseLeftKan targetVertex
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) P).symm (G.app (op ⦋0⦌) x)) :=
    fun x => (mem_fullSubcategory_obj_zero _ _).1 (r.app (op ⦋0⦌) x).2
  have hG₀_zero : ∀ x : P _⦋0⦌,
      IsZero P ((arrowEndpoint P 0).app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) := fun x => by
    have h := (isPointwiseLeftKan_targetVertex_iff_isZero hP _).1 (hG₀_kan x)
    rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
  have hadj_cof : IsQuasicategoryLeftAdjoint (cofiberFunctor sP) G :=
    isQuasicategoryLeftAdjoint_cofiberFunctor hP hsP hG₁ hG₀_kan
  have hadj_ihom : IsQuasicategoryLeftAdjoint
      ((ihom (Δ[1] : SSet.{u + 1})).map f)
      ((ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)) :=
    isQuasicategoryLeftAdjoint_ihom_map hf (Δ[1] : SSet.{u + 1})
  have hadj_comp : IsQuasicategoryLeftAdjoint
      ((ihom (Δ[1] : SSet.{u + 1})).map f ≫ cofiberFunctor sP)
      (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pointedObjectsTarget C)) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj_ihom hadj_cof
  obtain ⟨R₀, hR₀_ι, hR₀_id⟩ := exists_pointed_rightAdjoint_homotopic_id hG₁ hG₀_zero
  have hff_ι : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
    rw [pointedObjects_eq_fullSubcategory C]
    exact isFullyFaithful_fullSubcategory_ι _
  have hff_id : SimplicialMap.IsFullyFaithful (𝟙 P) :=
    ((SimplicialMap.isGeometricEquivalence_iff (𝟙 P)).1
      (SimplicialMap.IsCategoricalEquivalence.id P)).1
  have hadj_res : IsQuasicategoryLeftAdjoint
      ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f ≫ cofiberFunctor sP) R₀ := by
    refine isQuasicategoryLeftAdjoint_of_fullyFaithful hff_ι hff_id hadj_comp ?_ ?_
    · rw [Category.comp_id]; exact AreHomotopic.refl _
    · rw [Category.id_comp, hR₀_ι]; exact AreHomotopic.refl _
  have hadj_id : IsQuasicategoryLeftAdjoint
      ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f ≫ cofiberFunctor sP) (𝟙 P) :=
    hadj_res.of_areHomotopic_right hR₀_id
  exact areHomotopic_of_isQuasicategoryLeftAdjoint hadj_id
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl P))

/-! ### Applying a family of diagrams inside a functor category -/

/-- Given a family `M : P ⟶ Fun(K, P)`, evaluate any functor `X : P ⟶ D` along `M`. -/
private noncomputable def evalFamily {K P D : SSet.{u + 1}} (M : P ⟶ (ihom K).obj P) :
    (ihom P).obj D ⟶ (ihom P).obj ((ihom K).obj D) :=
  curry (curry ((α_ K P ((ihom P).obj D)).inv ≫ (uncurry M ▷ (ihom P).obj D) ≫ (ihom.ev P).app D))

private theorem evalFamily_comp_pre {K K' P D : SSet.{u + 1}}
    (M : P ⟶ (ihom K).obj P) (i : K' ⟶ K) :
    evalFamily (D := D) M ≫ (ihom P).map ((pre i).app D) =
      evalFamily (D := D) (M ≫ (pre i).app P) := by
  apply uncurry_injective
  apply uncurry_injective
  dsimp only [evalFamily]
  rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry, uncurry_curry,
    uncurry_curry, uncurry_pre_app, comp_whiskerRight, Category.assoc]
  exact associator_inv_naturality_left_assoc i P ((ihom P).obj D) _

private theorem evalFamily_comp_evalAtVertex {K P D : SSet.{u + 1}}
    (M : P ⟶ (ihom K).obj P) (k : K _⦋0⦌) :
    evalFamily (D := D) M ≫ (ihom P).map (evalAtVertex k D) =
      (pre (M ≫ evalAtVertex k P)).app D := by
  apply uncurry_injective
  dsimp only [evalFamily]
  rw [uncurry_natural_right, uncurry_curry, comp_evalAtVertex, uncurry_curry,
    ← Category.id_comp ((pre (M ≫ evalAtVertex k P)).app D), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem evalFamily_comp_evalAtVertex_outer {K P D : SSet.{u + 1}}
    (M : P ⟶ (ihom K).obj P) (y : P _⦋0⦌) :
    evalFamily (D := D) M ≫ evalAtVertex y ((ihom K).obj D) =
      (pre ((functionSpaceVertexEquiv K P).symm (M.app (op ⦋0⦌) y))).app D := by
  apply uncurry_injective
  dsimp only [evalFamily]
  rw [comp_evalAtVertex, uncurry_curry, uncurry_natural_left, uncurry_curry,
    ← Category.id_comp ((pre _).app D), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
  congr 1
  have hα : (K ◁ lift (SSet.const y) (𝟙 ((ihom P).obj D))) ≫
      (α_ K P ((ihom P).obj D)).inv =
      (lift (𝟙 K) (SSet.const y) ▷ (ihom P).obj D) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [hα, ← comp_whiskerRight]
  congr 1
  have h := curry_vertex (uncurry M) y
  rw [curry_uncurry] at h
  rw [h]

private theorem evalFamily_app_vertex {K P D : SSet.{u + 1}} (M : P ⟶ (ihom K).obj P)
    (y : P _⦋0⦌) (F : P ⟶ D) :
    (uncurry (evalFamily (D := D) M)).app (op ⦋0⦌) (y, functionSpaceVertexEquiv P D F) =
      functionSpaceVertexEquiv K D
        ((functionSpaceVertexEquiv K P).symm (M.app (op ⦋0⦌) y) ≫ F) := by
  have h1 : (uncurry (evalFamily (D := D) M)).app (op ⦋0⦌) (y, functionSpaceVertexEquiv P D F) =
      (evalFamily (D := D) M ≫ evalAtVertex y ((ihom K).obj D)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv P D F) := by
    rw [uncurry_app_vertex]
    change _ = (evalAtVertex y ((ihom K).obj D)).app (op ⦋0⦌)
      ((evalFamily (D := D) M).app (op ⦋0⦌) (functionSpaceVertexEquiv P D F))
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  rw [h1, evalFamily_comp_evalAtVertex_outer, functionSpaceVertexEquiv_pre]

private theorem pre_comp_cofiberOnPointedObjects {C D : SSet.{u + 1}}
    (f : C ⟶ (pointedObjects C : SSet.{u + 1}))
    (s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})) :
    (pre f).app D ≫ cofiberOnPointedObjects C s =
      evalFamily (D := D) ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f) ≫
        (ihom (pointedObjects C : SSet.{u + 1})).map (cofiberFunctor s) := by
  dsimp only [cofiberOnPointedObjects, evalFamily]
  rw [← Category.assoc]
  congr 1

private theorem cofiberOnPointedObjects_comp_evalAtVertex {C D : SSet.{u + 1}}
    (s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1}))
    (z : (pointedObjects C : SSet.{u + 1}) _⦋0⦌) :
    cofiberOnPointedObjects C s ≫ evalAtVertex z D =
      (pre ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm z.val)).app D ≫
        cofiberFunctor s := by
  dsimp only [cofiberOnPointedObjects]
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
  congr 1

/-! ### Binary coproducts in the homotopy category and their cofibers -/

private theorem exists_pushoutSquare_of_span {C : SSet.{u + 1}} (hp : AdmitsPushouts C)
    {f g : (Δ[1] : SSet.{u + 1}) ⟶ C}
    (hw : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g) :
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ∧
      squareTopEdge σ = f ∧ squareLeftEdge σ = g := by
  let p : (Λ[2, 0] : SSet.{u + 1}) ⟶ C := SSet.horn₂₀.isPushout.desc f g hw
  obtain ⟨q, hq_base, hq_col⟩ := hp p
  let σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ q
  have hσ_po : IsPushoutSquare σ := by
    unfold IsPushoutSquare
    rwa [show horn20RightConeIsoSquare.hom ≫ σ = q from Iso.hom_inv_id_assoc _ _]
  have htop : squareTopEdge σ = f := by
    have h1 : SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.{u + 1}.hom = SSet.ι₀ := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    have hsq : (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [squareTopEdge, ← hsq, ← h1, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq_base]
    exact SSet.horn₂₀.isPushout.inl_desc f g hw
  have hleft : squareLeftEdge σ = g := by
    have h1 : SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.{u + 1}.hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    rw [squareLeftEdge, ← h1, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq_base]
    exact SSet.horn₂₀.isPushout.inr_desc f g hw
  exact ⟨σ, hσ_po, htop, hleft⟩

private noncomputable def isColimit_binaryCofan_of_eq {C : SSet.{u + 1}} [C.Quasicategory]
    {a₁ a₂ b₁ b₂ c : C _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {e₁ : Edge a₁ c} {e₁' : Edge a₂ c} (h₁ : e₁.edge = e₁'.edge)
    {e₂ : Edge b₁ c} {e₂' : Edge b₂ c} (h₂ : e₂.edge = e₂'.edge)
    (hcol : IsColimit (BinaryCofan.mk (homMk e₁) (homMk e₂))) :
    IsColimit (BinaryCofan.mk (homMk e₁') (homMk e₂')) := by
  subst ha; subst hb
  rw [Edge.ext h₁.symm, Edge.ext h₂.symm]
  exact hcol

private theorem binaryCofan_lift_iff {D : SSet.{u + 1}} [D.Quasicategory] {x w : D _⦋0⦌}
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D))) _⦋0⦌)
    (v₀ v₁ : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D))
    (hv₀ : v₀ ≫ simplicialUndercategoryProjection (SSet.const x) = SSet.const w)
    (hv₁ : v₁ ≫ simplicialUndercategoryProjection (SSet.const x) = SSet.const w)
    {f g : mk x ⟶ mk w} (hf : pointLeg hv₀ = f) (hg : pointLeg hv₁ = g)
    (e₀ e₁ : Edge x ((simplicialUndercategoryProjection
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)))).app (op ⦋0⦌) c))
    (hproj : ∀ i : ULift.{u + 1} Bool,
      SSet.yonedaEquiv.symm ((simplicialUndercategoryChange
        (r := (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D))
        (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)))
        (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 D)
        (by rw [Category.comp_id, Sigma.ι_comp_desc])).app (op ⦋0⦌) c) ≫
        simplicialUndercategoryProjection (SSet.const x) = SSet.const _)
    (hpleg_false : pointLeg (hproj ⟨false⟩) = homMk e₀)
    (hpleg_true : pointLeg (hproj ⟨true⟩) = homMk e₁)
    (k : Edge ((simplicialUndercategoryProjection
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)))).app (op ⦋0⦌) c) w) :
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ D) := fun _ => SSet.const x
    let E := simplicialUndercategoryCoproductHomEquiv
      (B := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) q
    let legs : ∀ i : ULift.{u + 1} Bool,
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory (q i) := fun i =>
      if i.down then v₁ else v₀
    let hlegs : ∀ i, legs i ≫ simplicialUndercategoryProjection (q i) = SSet.const w := fun i =>
      by cases i with | up b => cases b <;> assumption
    let v : simplicialUndercategory (Sigma.desc q) _⦋0⦌ :=
      SSet.yonedaEquiv ((E Δ[0]).symm ⟨(SSet.const w, legs), hlegs⟩)
    (∃ l : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory (Sigma.desc q),
      stdSimplex.δ 1 ≫ l = SSet.yonedaEquiv.symm c ∧
      stdSimplex.δ 0 ≫ l = SSet.yonedaEquiv.symm v ∧
      l ≫ simplicialUndercategoryProjection (Sigma.desc q) = SSet.yonedaEquiv.symm k.edge) ↔
    (homMk e₀ ≫ homMk k = f ∧ homMk e₁ ≫ homMk k = g) := by
  intro q E legs hlegs v
  let leg (i : ULift.{u + 1} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 D)
    (by rw [Category.comp_id, Sigma.ι_comp_desc])
  have hfac {Y : SSet.{u + 1}}
      (z : { w : (Y ⟶ D) × (∀ i, Y ⟶ simplicialUndercategory (q i)) //
        ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 }) (i : ULift.{u + 1} Bool) :
      (E Y).symm z ≫ leg i = z.val.2 i :=
    (simplicialUndercategoryCoproductHomEquiv_apply_snd q ((E Y).symm z) i).symm.trans
      (congrArg (fun w => w.val.2 i) ((E Y).apply_symm_apply z))
  have hfac_fst {Y : SSet.{u + 1}}
      (z : { w : (Y ⟶ D) × (∀ i, Y ⟶ simplicialUndercategory (q i)) //
        ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 }) :
      (E Y).symm z ≫ simplicialUndercategoryProjection (Sigma.desc q) = z.val.1 :=
    (simplicialUndercategoryCoproductHomEquiv_apply_fst q ((E Y).symm z)).symm.trans
      (congrArg (fun w => w.val.1) ((E Y).apply_symm_apply z))
  have hleg_c (i : ULift.{u + 1} Bool) :
      SSet.yonedaEquiv.symm c ≫ leg i = SSet.yonedaEquiv.symm ((leg i).app (op ⦋0⦌) c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hleg_v (i : ULift.{u + 1} Bool) :
      SSet.yonedaEquiv.symm v ≫ leg i = legs i := by
    dsimp only [v]
    rw [Equiv.symm_apply_apply, hfac]
  constructor
  · rintro ⟨l, h1, h0, hl⟩
    have hcomp (i : ULift.{u + 1} Bool) : pointLeg (hproj i) ≫ homMk k = pointLeg (hlegs i) := by
      refine (exists_pointEdge_iff (hproj i) (hlegs i) k).1 ⟨l ≫ leg i, ?_, ?_, ?_⟩
      · rw [← Category.assoc, h1, hleg_c]
      · rw [← Category.assoc, h0, hleg_v]
      · rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id, hl]
    exact ⟨by simpa only [hpleg_false, hf] using hcomp ⟨false⟩,
      by simpa only [hpleg_true, hg] using hcomp ⟨true⟩⟩
  · rintro ⟨h0, h1⟩
    have htri (i : ULift.{u + 1} Bool) :
        pointLeg (hproj i) ≫ homMk k = pointLeg (hlegs i) := by
      rcases i with ⟨_ | _⟩
      · simpa only [hpleg_false, hf] using h0
      · simpa only [hpleg_true, hg] using h1
    choose li hli1 hli0 hlir using fun i => (exists_pointEdge_iff (hproj i) (hlegs i) k).2 (htri i)
    let l := (E Δ[1]).symm ⟨(SSet.yonedaEquiv.symm k.edge, li), hlir⟩
    refine ⟨l, (E Δ[0]).injective (Subtype.ext ?_), (E Δ[0]).injective (Subtype.ext ?_),
      hfac_fst _⟩
    · dsimp only [l]
      rw [simplicialUndercategoryCoproductHomEquiv_naturality, Equiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [simplicialUndercategoryCoproductHomEquiv_apply_fst, k.δ_one_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · funext i
        dsimp only
        rw [simplicialUndercategoryCoproductHomEquiv_apply_snd, hli1 i, hleg_c i]
    · dsimp only [l]
      rw [simplicialUndercategoryCoproductHomEquiv_naturality, Equiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [simplicialUndercategoryCoproductHomEquiv_apply_fst, k.δ_zero_yonedaEquiv_symm]
        dsimp only [v]
        rw [Equiv.symm_apply_apply, hfac_fst, SSet.yonedaEquiv_symm_zero]
      · funext i
        dsimp only
        rw [simplicialUndercategoryCoproductHomEquiv_apply_snd, hli0 i, hleg_v i]

/-- A binary ∞-coproduct of two copies of `x` yields a binary coproduct in `D.HomotopyCategory`. -/
private theorem nonempty_isColimit_binaryCofan_of_isInfinityColimit_const {D : SSet.{u + 1}}
    [D.Quasicategory] {x : D _⦋0⦌}
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D))) _⦋0⦌)
    (hc : IsInfinityColimit _ c) :
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ D) := fun _ => SSet.const x
    let leg (i : ULift.{u + 1} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 D)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    let y := (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) c
    ∃ (e₀ e₁ : Edge x y),
      SSet.yonedaEquiv.symm e₀.edge = undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c) ∧
      SSet.yonedaEquiv.symm e₁.edge = undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c) ∧
      Nonempty (IsColimit (BinaryCofan.mk (homMk e₀) (homMk e₁))) := by
  intro q leg y
  let : (simplicialUndercategory (Sigma.desc q)).Quasicategory :=
    quasicategory_simplicialUndercategory (Sigma.desc q)
  have hproj (i : ULift.{u + 1} Bool) :
      SSet.yonedaEquiv.symm ((leg i).app (op ⦋0⦌) c) ≫
        simplicialUndercategoryProjection (SSet.const x) = SSet.const y := by
    have h : SSet.yonedaEquiv.symm ((leg i).app (op ⦋0⦌) c) =
        SSet.yonedaEquiv.symm c ≫ leg i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h, Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  have hsrc (w : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)) _⦋0⦌) :
      D.δ 1 (SSet.yonedaEquiv (undercategoryArrow w)) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [undercategoryArrow, ← Category.assoc, h0,
      (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0] (SSet.yonedaEquiv.symm w)).property,
      SSet.yonedaEquiv_const]
  have htgt (i : ULift.{u + 1} Bool) :
      D.δ 0 (SSet.yonedaEquiv (undercategoryArrow ((leg i).app (op ⦋0⦌) c))) = y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [undercategoryArrow, ← Category.assoc, h0,
      ← simplicialUndercategoryProjection_homEquiv, hproj i, SSet.yonedaEquiv_const]
  let e₀ : Edge x y := Edge.mk (SSet.yonedaEquiv (undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c)))
    (hsrc _) (htgt ⟨false⟩)
  let e₁ : Edge x y := Edge.mk (SSet.yonedaEquiv (undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c)))
    (hsrc _) (htgt ⟨true⟩)
  refine ⟨e₀, e₁, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, ?_⟩
  have hpleg_false : pointLeg (hproj ⟨false⟩) = homMk e₀ := rfl
  have hpleg_true : pointLeg (hproj ⟨true⟩) = homMk e₁ := rfl
  obtain ⟨ini⟩ := (SimplicialMap.IsHInitial.of_isInitial hc).isInitial_homotopyCategory
  let E := simplicialUndercategoryCoproductHomEquiv
    (B := fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) q
  have hfac_fst {Y : SSet.{u + 1}}
      (z : { w : (Y ⟶ D) × (∀ i, Y ⟶ simplicialUndercategory (q i)) //
        ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 }) :
      (E Y).symm z ≫ simplicialUndercategoryProjection (Sigma.desc q) = z.val.1 :=
    (simplicialUndercategoryCoproductHomEquiv_apply_fst q ((E Y).symm z)).symm.trans
      (congrArg (fun w => w.val.1) ((E Y).apply_symm_apply z))
  have key (T : D.HomotopyCategory) (f g : mk x ⟶ T) :
      ∃ k : mk y ⟶ T, (homMk e₀ ≫ k = f ∧ homMk e₁ ≫ k = g) ∧
        ∀ k', homMk e₀ ≫ k' = f → homMk e₁ ≫ k' = g → k' = k := by
    induction T using SSet.HomotopyCategory.rec with | mk w
    obtain ⟨v₀, hv₀, hf⟩ := exists_pointLeg f
    obtain ⟨v₁, hv₁, hg⟩ := exists_pointLeg g
    let legs : ∀ i : ULift.{u + 1} Bool,
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory (q i) := fun i =>
      if i.down then v₁ else v₀
    let hlegs : ∀ i, legs i ≫ simplicialUndercategoryProjection (q i) = SSet.const w := fun i =>
      by cases i with | up b => cases b <;> assumption
    let v : simplicialUndercategory (Sigma.desc q) _⦋0⦌ :=
      SSet.yonedaEquiv ((E Δ[0]).symm ⟨(SSet.const w, legs), hlegs⟩)
    have hproj_v : (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) v = w := by
      dsimp only [v]
      rw [← SSet.yonedaEquiv_comp, hfac_fst, SSet.yonedaEquiv_const]
    have hlift_iff (k : Edge y w) :=
      binaryCofan_lift_iff c v₀ v₁ hv₀ hv₁ hf hg e₀ e₁ hproj hpleg_false hpleg_true k
    obtain ⟨ev₀, hev⟩ := exists_edge_of_homotopyCategory_hom (ini.to (mk v))
    let ev : Edge c v := ev₀
    let ek : Edge y w :=
      (ev.map (simplicialUndercategoryProjection (Sigma.desc q))).ofEq rfl hproj_v
    have hek_proj : SSet.yonedaEquiv.symm ev.edge ≫
        simplicialUndercategoryProjection (Sigma.desc q) = SSet.yonedaEquiv.symm ek.edge := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    have hek_fac : homMk e₀ ≫ homMk ek = f ∧ homMk e₁ ≫ homMk ek = g :=
      (hlift_iff ek).1 ⟨SSet.yonedaEquiv.symm ev.edge, ev.δ_one_yonedaEquiv_symm,
        ev.δ_zero_yonedaEquiv_symm, hek_proj⟩
    refine ⟨homMk ek, hek_fac, fun k' hk'0 hk'1 => ?_⟩
    obtain ⟨ek'₀, rfl⟩ := exists_edge_of_homotopyCategory_hom k'
    let ek' : Edge y w := ek'₀
    obtain ⟨l, h1, h0, hl⟩ := (hlift_iff ek').2 ⟨hk'0, hk'1⟩
    let el : Edge c v := Edge.mk (SSet.yonedaEquiv l)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply])
    have hel : homMk el = homMk ev := (ini.hom_ext (homMk el) (ini.to (mk v))).trans hev.symm
    have hmap := congrArg (mapHomotopyCategory (simplicialUndercategoryProjection (Sigma.desc q))).map hel
    change homMk (el.map _) = homMk (ev.map _) at hmap
    have h1' : (el.map (simplicialUndercategoryProjection (Sigma.desc q))).ofEq rfl hproj_v = ek' := by
      apply Edge.ext
      change (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋1⦌) (SSet.yonedaEquiv l) = _
      rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    have aux {a b b' : D _⦋0⦌} (h : b = b') {u₁ u₂ : Edge a b} (huv : homMk u₁ = homMk u₂) :
        homMk (u₁.ofEq rfl h) = homMk (u₂.ofEq rfl h) := by
      subst h; exact huv
    have hof := aux hproj_v hmap
    rwa [h1'] at hof
  choose d hd1 hd2 using fun s : BinaryCofan (mk x) (mk x) => key s.pt s.inl s.inr
  exact ⟨BinaryCofan.isColimitMk d (fun s => (hd1 s).1) (fun s => (hd1 s).2) hd2⟩

private noncomputable def cofiberSquareOfEdge {D : SSet.{u + 1}}
    (s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1}))
    {X Y : D _⦋0⦌} (e : Edge X Y) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D :=
  (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D).symm
    ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (SSet.yonedaEquiv.symm e.edge)))

private theorem cofiberSquareOfEdge_top {D : SSet.{u + 1}}
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X Y : D _⦋0⦌} (e : Edge X Y) :
    SSet.ι₀ ≫ cofiberSquareOfEdge s e = SSet.yonedaEquiv.symm e.edge := by
  apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).injective
  dsimp only [cofiberSquareOfEdge]
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  change (s ≫ topEdge D).app (op ⦋0⦌) _ = _
  rw [hs]; rfl

private noncomputable def cofiberProjEdge {D : SSet.{u + 1}}
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X Y : D _⦋0⦌} (e : Edge X Y) :
    Edge Y ((cofiberSquareOfEdge s e).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
  Edge.mk (SSet.yonedaEquiv (squareRightEdge (cofiberSquareOfEdge s e)))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have h1 : (squareRightEdge (cofiberSquareOfEdge s e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (SSet.ι₀ ≫ cofiberSquareOfEdge s e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := rfl
      rw [h1, cofiberSquareOfEdge_top hs e]
      exact yonedaEquiv_symm_edge_app_one e)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)

private theorem cofiberSequences_rightEdge_eval0 {D : SSet.{u + 1}} :
    (cofiberSequences D).ι ≫ rightEdge D ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) D =
      topEdge D ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) D := by
  dsimp only [rightEdge, topEdge]
  rw [Category.assoc, pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
  rfl

private theorem δ_comp_ι₁_leftSquare :
    stdSimplex.δ (2 : Fin 3) ≫ (SSet.ι₁ : (Δ[2] : SSet.{u + 1}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₁ ≫ leftSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_fst, Category.comp_id,
      leftSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, SSet.ι₁,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
      leftSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_snd, SSet.ι₁,
      CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id]

private theorem δ_comp_ι₁_rightSquare :
    stdSimplex.δ (0 : Fin 3) ≫ (SSet.ι₁ : (Δ[2] : SSet.{u + 1}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₁ ≫ rightSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_fst, Category.comp_id,
      rightSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, SSet.ι₁,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
      rightSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_snd, SSet.ι₁,
      CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id]

private theorem δ_comp_ι₁_outerSquare :
    stdSimplex.δ (1 : Fin 3) ≫ (SSet.ι₁ : (Δ[2] : SSet.{u + 1}) ⟶ Δ[2] ⊗ Δ[1]) =
      SSet.ι₁ ≫ outerSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_fst, Category.comp_id,
      outerSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, SSet.ι₁,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
      outerSquareInclusion, Category.assoc, CartesianMonoidalCategory.tensorHom_snd, SSet.ι₁,
      CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id]

/-- For a pushout square `M` of `X ← z → X` with `z` zero and `σ'` the chosen cofiber sequence
of its bottom edge `j₂`, the composite of the right edge `j₁` with the cofiber projection `p'`
is an isomorphism in `D.HomotopyCategory`. -/
private theorem isIso_inl_comp_cofiber_of_pushout {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsStable D)
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X : D _⦋0⦌} :
    ∃ (Y' : D _⦋0⦌) (j₁' j₂' : Edge X Y'),
      Nonempty (IsColimit (BinaryCofan.mk (homMk j₁') (homMk j₂'))) ∧
      IsIso (homMk j₁' ≫ homMk (cofiberProjEdge hs j₂')) := by
  obtain ⟨z, hz⟩ := hD.1
  obtain ⟨zx, hzx₁, hzx₀⟩ := hz.1.exists_hom X
  let e_zx : Edge z X := Edge.mk zx hzx₁ hzx₀
  let f_zx : (Δ[1] : SSet.{u + 1}) ⟶ D := SSet.yonedaEquiv.symm e_zx.edge
  have hPush : AdmitsPushouts D := fun sp => hD.admitsFiniteColimits _ sp
  obtain ⟨M, hM_po, hM_top, hM_left⟩ := exists_pushoutSquare_of_span hPush (f := f_zx) (g := f_zx) rfl
  obtain ⟨xa, xb, j₁, j₂, hM_sides⟩ := exists_isSquareWithSides M
  have hM00 : M.app (op ⦋0⦌) (squareShapeVertex 0 0) = z :=
    (congrArg (fun k : (Δ[1] : SSet.{u + 1}) ⟶ D =>
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hM_top).trans (yonedaEquiv_symm_edge_app_zero e_zx)
  have hM10 : M.app (op ⦋0⦌) (squareShapeVertex 1 0) = X :=
    (congrArg (fun k : (Δ[1] : SSet.{u + 1}) ⟶ D =>
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hM_top).trans (yonedaEquiv_symm_edge_app_one e_zx)
  have hM01 : M.app (op ⦋0⦌) (squareShapeVertex 0 1) = X :=
    (congrArg (fun k : (Δ[1] : SSet.{u + 1}) ⟶ D =>
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hM_left).trans (yonedaEquiv_symm_edge_app_one e_zx)
  let Y' := M.app (op ⦋0⦌) (squareShapeVertex 1 1)
  let j₁' : Edge X Y' := Edge.mk j₁.edge (j₁.src_eq.trans hM10) j₁.tgt_eq
  let j₂' : Edge X Y' := Edge.mk j₂.edge (j₂.src_eq.trans hM01) j₂.tgt_eq
  obtain ⟨hcolM⟩ := nonempty_isColimit_binaryCofan hM_po hM_sides (hM00 ▸ hz.1)
  have hcolM' : IsColimit (BinaryCofan.mk (homMk j₁') (homMk j₂')) :=
    isColimit_binaryCofan_of_eq hM10 hM01 rfl rfl hcolM
  refine ⟨Y', j₁', j₂', ⟨hcolM'⟩, ?_⟩
  let σ' := cofiberSquareOfEdge s j₂'
  let p' := cofiberProjEdge hs j₂'
  have hσ'_cof : IsCofiberSequence σ' := (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) _).2
  have hσ'_top : SSet.ι₀ ≫ σ' = SSet.yonedaEquiv.symm j₂'.edge := cofiberSquareOfEdge_top hs j₂'
  have hmatch : squareRightEdge ((β_ _ _).hom ≫ M) = squareLeftEdge ((β_ _ _).hom ≫ σ') := by
    have hbot : squareRightEdge ((β_ _ _).hom ≫ M) = SSet.yonedaEquiv.symm j₂'.edge := by
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (β_ _ _).hom ≫ M = _
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      exact hM_sides.right.symm
    have htop : squareLeftEdge ((β_ _ _).hom ≫ σ') = SSet.yonedaEquiv.symm j₂'.edge := by
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (β_ _ _).hom ≫ σ' = _
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      have hsq : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [hsq, hσ'_top]
    exact hbot.trans htop.symm
  obtain ⟨R, hRl, hRr⟩ := exists_rectangle ((β_ _ _).hom ≫ M) ((β_ _ _).hom ≫ σ') hmatch
  have hOpo : IsPushoutSquare (outerSquareInclusion ≫ R) :=
    (isPushoutSquare_right_iff_outer_of_left R
      (hRl.symm ▸ (isPushoutSquare_braiding_iff M).2 hM_po)).1
      (hRr.symm ▸ (isPushoutSquare_braiding_iff σ').2 hσ'_cof.2)
  have hOtop_eq : IsEquivalenceEdge (SSet.ι₀ ≫ outerSquareInclusion ≫ R) := by
    refine isEquivalenceEdge_of_isFinal ?_ ?_
    · have hv : (SSet.ι₀ ≫ outerSquareInclusion ≫ R).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = M.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
        change (leftSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 0 0) =
          ((β_ _ _).hom ≫ M).app (op ⦋0⦌) (squareShapeVertex 0 0)
        exact congrArg (fun k : _ ⟶ D => k.app (op ⦋0⦌) (squareShapeVertex 0 0)) hRl
      rw [hv, hM00]; exact hz.2
    · have hv : (SSet.ι₀ ≫ outerSquareInclusion ≫ R).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) = σ'.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
        change (rightSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 1 0) =
          ((β_ _ _).hom ≫ σ').app (op ⦋0⦌) (squareShapeVertex 1 0)
        exact congrArg (fun k : _ ⟶ D => k.app (op ⦋0⦌) (squareShapeVertex 1 0)) hRr
      rw [hv]; exact hσ'_cof.1.2
  have hObot_eq : IsEquivalenceEdge (SSet.ι₁ ≫ outerSquareInclusion ≫ R) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ hOtop_eq).1 hOpo
  let T : (Δ[2] : SSet.{u + 1}) ⟶ D := SSet.ι₁ ≫ R
  have hι₁_braid : (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) ≫
      (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ T = SSet.yonedaEquiv.symm j₁'.edge := by
    rw [← Category.assoc, δ_comp_ι₁_leftSquare, Category.assoc, hRl, ← Category.assoc, hι₁_braid]
    exact hM_sides.bottom.symm
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.yonedaEquiv.symm p'.edge := by
    rw [← Category.assoc, δ_comp_ι₁_rightSquare, Category.assoc, hRr, ← Category.assoc, hι₁_braid]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv (squareRightEdge σ')).symm
  have hT1 : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ outerSquareInclusion ≫ R := by
    rw [← Category.assoc, δ_comp_ι₁_outerSquare, Category.assoc]
  let e_out : Edge X (σ'.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    Edge.mk (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R))
      (by
        have hδ11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
              stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
            stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
              stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
          rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
          exact congrArg stdSimplex.map (by decide)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hT1, ← Category.assoc, hδ11,
          Category.assoc, hT2, j₁'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        have hδ01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
              stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
            stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
              stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
          rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
          exact congrArg stdSimplex.map (by decide)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hT1, ← Category.assoc, hδ01,
          Category.assoc, hT0, p'.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hcomp : homMk j₁' ≫ homMk p' = homMk e_out :=
    SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv T)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT2, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT1]; rfl))
  rw [hcomp]
  exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R)))
    e_out rfl hObot_eq

private theorem rightEdge_app_cofiberSquareOfEdge {D : SSet.{u + 1}}
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X Y : D _⦋0⦌} (e : Edge X Y) :
    (s ≫ (cofiberSequences D).ι ≫ rightEdge D).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (SSet.yonedaEquiv.symm e.edge)) =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D
        (SSet.yonedaEquiv.symm (cofiberProjEdge hs e).edge) := by
  let v := (s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (SSet.yonedaEquiv.symm e.edge))
  change ((rightEdge D).app (op ⦋0⦌)) v =
    functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (squareRightEdge (cofiberSquareOfEdge s e))))
  rw [Equiv.symm_apply_apply]
  dsimp only [rightEdge]
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D) v,
    functionSpaceVertexEquiv_pre]
  rfl

/-- Naturality of the chosen cofiber projection along an isomorphism between arrows out of `X`. -/
private theorem exists_cofiberProj_iso_comm {D : SSet.{u + 1}} [D.Quasicategory]
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X Y' Y : D _⦋0⦌}
    (j₂' : Edge X Y') (i₂ : Edge X Y) (e_edge : Edge Y' Y)
    [IsIso (homMk e_edge)]
    (hsq_eq : homMk j₂' ≫ homMk e_edge = homMk (Edge.id X) ≫ homMk i₂) :
    ∃ q_right' : Edge ((cofiberSquareOfEdge s j₂').app (op ⦋0⦌) (squareShapeVertex 1 1))
      ((cofiberSquareOfEdge s i₂).app (op ⦋0⦌) (squareShapeVertex 1 1)),
      IsIso (homMk q_right') ∧
      homMk (cofiberProjEdge hs j₂') ≫ homMk q_right' = homMk e_edge ≫ homMk (cofiberProjEdge hs i₂) := by
  let σ' := cofiberSquareOfEdge s j₂'
  let σ := cofiberSquareOfEdge s i₂
  let p' := cofiberProjEdge hs j₂'
  let p := cofiberProjEdge hs i₂
  obtain ⟨G, hG⟩ := SliceClassification.exists_square_of_comp_eq j₂' (Edge.id X) e_edge i₂ hsq_eq
  let aG : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D := curry G
  have haG_eq : IsEquivalenceEdge aG := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro k
    obtain ⟨idx, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    rw [uncurry_curry]
    match idx with
    | 0 =>
      rw [hG.top.symm]
      exact isIso_homMk_of_edge_eq (Edge.id X) _ (Equiv.apply_symm_apply _ _).symm
        (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    | 1 =>
      rw [hG.bottom.symm]
      exact isIso_homMk_of_edge_eq e_edge _ (Equiv.apply_symm_apply _ _).symm inferInstance
  let aQ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D :=
    aG ≫ s ≫ (cofiberSequences D).ι ≫ rightEdge D
  have haQ_eq : IsEquivalenceEdge aQ :=
    UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor haG_eq _
  let Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D := uncurry aQ
  obtain ⟨q_top, q_left, q_right, q_bot, hQ_sides⟩ := exists_isSquareWithSides Q
  have haG0 : aG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (SSet.yonedaEquiv.symm j₂'.edge) := by
    rw [curry_app_vertex, ← hG.left]
  have haG1 : aG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (SSet.yonedaEquiv.symm i₂.edge) := by
    rw [curry_app_vertex, ← hG.right]
  have hQ_top : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Q =
      SSet.yonedaEquiv.symm p'.edge := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).injective
    have h1 := curry_app_vertex Q (stdSimplex.obj₀Equiv.symm 0)
    rw [curry_uncurry] at h1
    rw [← h1]
    change (s ≫ (cofiberSequences D).ι ≫ rightEdge D).app (op ⦋0⦌)
      (aG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [haG0]
    exact rightEdge_app_cofiberSquareOfEdge hs j₂'
  have hQ_bot : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Q =
      SSet.yonedaEquiv.symm p.edge := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).injective
    have h1 := curry_app_vertex Q (stdSimplex.obj₀Equiv.symm 1)
    rw [curry_uncurry] at h1
    rw [← h1]
    change (s ≫ (cofiberSequences D).ι ≫ rightEdge D).app (op ⦋0⦌)
      (aG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
    rw [haG1]
    exact rightEdge_app_cofiberSquareOfEdge hs i₂
  have hQ_left : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ Q =
      SSet.yonedaEquiv.symm e_edge.edge := by
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ Q =
        aQ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D := by
      rw [comp_evalAtVertex]
    rw [h1]
    dsimp only [aQ]
    rw [Category.assoc, Category.assoc, Category.assoc (cofiberSequences D).ι,
      cofiberSequences_rightEdge_eval0, ← Category.assoc s, hs, Category.id_comp,
      comp_evalAtVertex, uncurry_curry]
    exact hG.bottom.symm
  have hq_right_iso : IsIso (homMk q_right) := by
    have h1 := (isEquivalenceEdge_iff_pointwise aQ).1 haQ_eq (stdSimplex.obj₀Equiv.symm 1)
    rw [← hQ_sides.bottom] at h1
    exact isIso_homMk_of_edge_eq _ q_right (Equiv.apply_symm_apply _ _) h1
  have h1 : homMk q_top ≫ homMk q_right = homMk q_left ≫ homMk q_bot := hQ_sides.homMk_comp_eq
  have hl_eq : q_left.edge = e_edge.edge :=
    SSet.yonedaEquiv.symm.injective (hQ_sides.top.trans hQ_left)
  have ht_eq : q_top.edge = p'.edge :=
    SSet.yonedaEquiv.symm.injective (hQ_sides.left.trans hQ_top)
  have hb_eq : q_bot.edge = p.edge :=
    SSet.yonedaEquiv.symm.injective (hQ_sides.right.trans hQ_bot)
  have h00 : Q.app (op ⦋0⦌) (squareShapeVertex 0 0) = Y' :=
    (q_left.src_eq.symm.trans (congrArg (D.δ (1 : Fin 2)) hl_eq)).trans e_edge.src_eq
  have h01 : Q.app (op ⦋0⦌) (squareShapeVertex 0 1) = Y :=
    (q_left.tgt_eq.symm.trans (congrArg (D.δ (0 : Fin 2)) hl_eq)).trans e_edge.tgt_eq
  have h10 : Q.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ'.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    (q_top.tgt_eq.symm.trans (congrArg (D.δ (0 : Fin 2)) ht_eq)).trans p'.tgt_eq
  have h11 : Q.app (op ⦋0⦌) (squareShapeVertex 1 1) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    (q_bot.tgt_eq.symm.trans (congrArg (D.δ (0 : Fin 2)) hb_eq)).trans p.tgt_eq
  let q_right' : Edge (σ'.app (op ⦋0⦌) (squareShapeVertex 1 1))
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    Edge.mk q_right.edge (q_right.src_eq.trans h10) (q_right.tgt_eq.trans h11)
  have hq_right'_iso : IsIso (homMk q_right') :=
    isIso_homMk_of_edge_eq q_right q_right' rfl hq_right_iso
  refine ⟨q_right', hq_right'_iso, ?_⟩
  have h_aux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : D _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      {u₁ : Edge a₁ c₁} {u₂ : Edge a₂ c₂} (hu : u₁.edge = u₂.edge)
      {v₁ : Edge c₁ d₁} {v₂ : Edge c₂ d₂} (hv : v₁.edge = v₂.edge)
      {w₁ : Edge a₁ b₁} {w₂ : Edge a₂ b₂} (hw : w₁.edge = w₂.edge)
      {z₁ : Edge b₁ d₁} {z₂ : Edge b₂ d₂} (hz : z₁.edge = z₂.edge),
      homMk u₁ ≫ homMk v₁ = homMk w₁ ≫ homMk z₁ →
      homMk u₂ ≫ homMk v₂ = homMk w₂ ≫ homMk z₂ := by
    rintro a _ b _ c _ d _ rfl rfl rfl rfl u₁ u₂ hu v₁ v₂ hv w₁ w₂ hw z₁ z₂ hz h
    rw [Edge.ext hu.symm, Edge.ext hv.symm, Edge.ext hw.symm, Edge.ext hz.symm]; exact h
  exact h_aux h00 h01 h10 h11 ht_eq rfl hl_eq hb_eq h1

/-- In a stable quasicategory, if `i₁, i₂ : X ⟶ Y` exhibit `Y` as a binary coproduct `X ⊔ X`
in the homotopy category, then composing `i₁` with the cofiber projection of `i₂` is an
isomorphism in the homotopy category. -/
private theorem isIso_inl_comp_cofiber_of_binaryCofan {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsStable D)
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _) {X Y : D _⦋0⦌} {i₁ i₂ : Edge X Y}
    (hcol : IsColimit (BinaryCofan.mk (homMk i₁) (homMk i₂))) :
    IsIso (homMk i₁ ≫ homMk (cofiberProjEdge hs i₂)) := by
  obtain ⟨Y', j₁', j₂', ⟨hcolM'⟩, hjp'_iso⟩ := isIso_inl_comp_cofiber_of_pushout hD hs (X := X)
  let e : mk Y' ≅ mk Y := IsColimit.coconePointUniqueUpToIso hcolM' hcol
  have he₁ : homMk j₁' ≫ e.hom = homMk i₁ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcolM' hcol ⟨WalkingPair.left⟩
  have he₂ : homMk j₂' ≫ e.hom = homMk i₂ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcolM' hcol ⟨WalkingPair.right⟩
  obtain ⟨e_edge₀, he_edge⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let e_edge : Edge Y' Y := e_edge₀
  have he_edge' : homMk e_edge = e.hom := he_edge
  have : IsIso (homMk e_edge) := by rw [he_edge']; infer_instance
  have hsq_eq : homMk j₂' ≫ homMk e_edge = homMk (Edge.id X) ≫ homMk i₂ := by
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp, he_edge', he₂]
  obtain ⟨q_right', hq_right'_iso, hcomm⟩ := exists_cofiberProj_iso_comm hs j₂' i₂ e_edge hsq_eq
  have hfinal : homMk i₁ ≫ homMk (cofiberProjEdge hs i₂) =
      (homMk j₁' ≫ homMk (cofiberProjEdge hs j₂')) ≫ homMk q_right' := by
    rw [← he₁, ← he_edge', Category.assoc, ← hcomm, Category.assoc]
  rw [hfinal]
  have : IsIso (homMk j₁' ≫ homMk (cofiberProjEdge hs j₂')) := hjp'_iso
  have : IsIso (homMk q_right') := hq_right'_iso
  infer_instance

/-! ### Comparison of `Sp(D)` with right exact functors on finite spaces -/

private noncomputable abbrev finiteSpacePoint : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

private noncomputable abbrev rightExactFiniteSpaces (D : SSet.{u + 1}) :
    ((ihom (finiteSpaces.{u} : SSet.{u + 1})).obj D).Subcomplex :=
  fullSubcategory ((ihom (finiteSpaces.{u} : SSet.{u + 1})).obj D) fun x =>
    IsRightExact ((functionSpaceVertexEquiv (finiteSpaces.{u} : SSet.{u + 1}) D).symm
      (HomotopyCategory.objEquiv x))

private theorem finalUndercategoryToPointed_app_eq_undercategoryArrow {C : SSet.{u + 1}}
    {t : C _⦋0⦌} (ht : IsFinal C t)
    (w : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ C)) _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm
      (((finalUndercategoryToPointed ht).app (op ⦋0⦌) w).val) = undercategoryArrow w := by
  let a : (Δ[0] : SSet.{u + 1}) ⟶
      LeanFormalizations.Quasicategories.joinExtensions (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ C) :=
    SSet.yonedaEquiv.symm w ≫ (simplicialUndercategoryIsoShared (SSet.const t)).hom
  have hyon {X : SSet.{u + 1}} (f : (Δ[0] : SSet.{u + 1}) ⟶ X) :
      SSet.yonedaEquiv f = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
    have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u + 1})) f
    rw [Category.id_comp] at h
    rw [h]
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.ext (by omega)
  have h1 : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm
      (((finalUndercategoryToPointed ht).app (op ⦋0⦌) w).val) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        (fixedSourceArrowsHomEquiv t (a ≫ pointUndercategoryToFixedSourceArrows t)).val := by
    have hι := ConcreteCategory.congr_hom
      (NatTrans.congr_app (finalUndercategoryToPointed_ι ht) (op ⦋0⦌)) w
    change ((finalUndercategoryToPointed ht).app (op ⦋0⦌) w).val =
      ((undercategoryToFixedSource rfl ≫ fixedSourceArrowsInclusion t).app (op ⦋0⦌)) w at hι
    rw [hι]
    have hmap : ((undercategoryToFixedSource rfl ≫ fixedSourceArrowsInclusion t).app (op ⦋0⦌)) w =
        (a ≫ pointUndercategoryToFixedSourceArrows t ≫ fixedSourceArrowsInclusion t).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
      dsimp only [a, undercategoryToFixedSource]
      have hw : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫
          ((simplicialUndercategoryIsoShared (SSet.const t)).hom ≫
            pointUndercategoryToFixedSourceArrows t) ≫ fixedSourceArrowsInclusion t) =
          (((simplicialUndercategoryIsoShared (SSet.const t)).hom ≫
            pointUndercategoryToFixedSourceArrows t) ≫ fixedSourceArrowsInclusion t).app (op ⦋0⦌) w := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hw]
      simp only [Category.assoc]
      exact hyon _
    rw [hmap]
    have hcur := curry_vertex (uncurry (a ≫ pointUndercategoryToFixedSourceArrows t ≫
      fixedSourceArrowsInclusion t)) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    rw [curry_uncurry] at hcur
    rw [hcur, ← Category.assoc, LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry]
  rw [h1, pointUndercategoryToFixedSourceArrows_computation t a]
  have hright : (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv
      (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const t))).symm a).right =
      (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm w)).val := by
    let u := ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv
      (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const t))).symm a
    have happ := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_homEquiv_app_right u
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hsym : ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv
        (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const t))) u = a :=
      Equiv.apply_symm_apply _ a
    rw [hsym] at happ
    have hid : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hid] at happ
    have hmapid : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) = 𝟙 _ := by
      change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _) = 𝟙 _
      exact CategoryTheory.Functor.map_id _ _
    have happ' : (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).right = u.right :=
      happ.trans ((congrArg (· ≫ u.right) hmapid).trans (Category.id_comp u.right))
    have ha0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        (simplicialUndercategoryIsoShared (SSet.const t)).hom.app (op ⦋0⦌) w := by
      rw [← hyon a]
      dsimp only [a]
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact happ'.symm.trans ((congrArg Under.Hom.right ha0).trans
      ((simplicialUndercategoryIsoShared_hom_app_right (SSet.const t) (op ⦋0⦌) w).trans
        (by rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply])))
  have hjoin : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
      cylinderToPrefixPointJoin.{u + 1} 0 =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom).1
    rw [Iso.inv_hom_id, Category.assoc,
      LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std,
      CartesianMonoidalCategory.lift_fst]
  have hassoc : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
      cylinderToPrefixPointJoin.{u + 1} 0 ≫
        (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv
          (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const t))).symm a).right =
      (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        cylinderToPrefixPointJoin.{u + 1} 0) ≫
        (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u + 1})).homEquiv
          (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const t))).symm a).right :=
    (Category.assoc _ _ _).symm
  exact hassoc.trans ((congrArg (· ≫ _) hjoin).trans
    (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) hright))

/-- For stable `D`, evaluating spectrum objects along `f : Sfin ⟶ Sfin∗` and then applying
`cofiberReduction` is homotopic to the identity on `Sp(D)`. -/
private theorem areHomotopic_preFree_comp_cofiberReduction {D : SSet.{u + 1}}
    (hDq : IsStableQuasicategory D)
    {f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})))
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _)
    (φ : (spectrumObjects D : SSet.{u + 1}) ⟶ (rightExactFiniteSpaces D : SSet.{u + 1}))
    (hφ : φ ≫ (rightExactFiniteSpaces D).ι = (spectrumObjects D).ι ≫ (pre f).app D)
    (ψ : (rightExactFiniteSpaces D : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}))
    (hψ : ψ ≫ (spectrumObjects D).ι =
      (rightExactFiniteSpaces D).ι ≫ cofiberOnPointedObjects (finiteSpaces.{u} : SSet.{u + 1}) s) :
    AreHomotopic (φ ≫ ψ) (𝟙 (spectrumObjects D : SSet.{u + 1})) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : D.Quasicategory := hDq.quasicategory
  have hD : IsStable D := .of_isStableQuasicategory hDq
  let : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  have hPushP : AdmitsPushouts P := fun sp => admitsFiniteColimits_pointedFiniteSpaces _ sp
  obtain ⟨sP, hsP⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_topEdge isPointed_pointedFiniteSpaces
      (hasCofiber_of_admitsPushouts isPointed_pointedFiniteSpaces hPushP))
  let Φ : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P :=
    (pointedObjects S).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f
  let σP : P ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj P :=
    Φ ≫ sP ≫ (cofiberSequences P).ι
  let L : P ⟶ P := Φ ≫ cofiberFunctor sP
  have hL : AreHomotopic L (𝟙 P) :=
    areHomotopic_pointedCofiber_leftAdjoint isPointed_pointedFiniteSpaces hf hsP
  -- Lift `(spectrumObjects D).ι ≫ evalFamily σP` into `(ihom P).obj (cofiberSequences D)`.
  have hmem : Subcomplex.range (uncurry ((spectrumObjects D).ι ≫ evalFamily (D := D) σP)) ≤
      cofiberSequences D := by
    refine range_le_fullSubcategory_of_vertices _ _ fun p => ?_
    obtain ⟨y, x⟩ := p
    obtain ⟨X, hX⟩ := (functionSpaceVertexEquiv P D).surjective x.1
    have hX_exc : IsExcisive X := by
      have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2.1
      change IsExcisive ((functionSpaceVertexEquiv P D).symm x.1) at hx
      rwa [← hX, Equiv.symm_apply_apply] at hx
    have hX_red : IsReduced X := by
      have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2.2
      change IsReduced ((functionSpaceVertexEquiv P D).symm x.1) at hx
      rwa [← hX, Equiv.symm_apply_apply] at hx
    have happ : (uncurry ((spectrumObjects D).ι ≫ evalFamily (D := D) σP)).app (op ⦋0⦌) (y, x) =
        functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D
          ((functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) P).symm
            (σP.app (op ⦋0⦌) y) ≫ X) := by
      rw [uncurry_natural_left]
      change (uncurry (evalFamily (D := D) σP)).app (op ⦋0⦌) (y, x.1) = _
      rw [← hX]
      exact evalFamily_app_vertex σP y X
    change IsCofiberSequence ((functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D).symm
      ((uncurry ((spectrumObjects D).ι ≫ evalFamily (D := D) σP)).app (op ⦋0⦌) (y, x)))
    rw [happ, Equiv.symm_apply_apply]
    have hσP_cof : IsCofiberSequence
        ((functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) P).symm (σP.app (op ⦋0⦌) y)) :=
      (mem_fullSubcategory_obj_zero _ _).1 ((Φ ≫ sP).app (op ⦋0⦌) y).2
    refine ⟨?_, (hD.isPushoutSquare_iff_isPullbackSquare _).2 (hX_exc _ hσP_cof.2)⟩
    obtain ⟨zD, hzD⟩ := hD.1
    exact isZero_of_isFinal hzD (hX_red _ hσP_cof.1.2)
  let L₁ : (spectrumObjects D : SSet.{u + 1}) ⟶ (ihom P).obj (cofiberSequences D : SSet.{u + 1}) :=
    curry (Subcomplex.lift (uncurry ((spectrumObjects D).ι ≫ evalFamily (D := D) σP)) hmem)
  let L₂ : (spectrumObjects D : SSet.{u + 1}) ⟶ (ihom P).obj (cofiberSequences D : SSet.{u + 1}) :=
    (spectrumObjects D).ι ≫ evalFamily (D := D) Φ ≫ (ihom P).map s
  have hL₁_ι : L₁ ≫ (ihom P).map (cofiberSequences D).ι =
      (spectrumObjects D).ι ≫ evalFamily (D := D) σP := by
    apply uncurry_injective
    dsimp only [L₁]
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  have htop_eq : L₁ ≫ (ihom P).map (topEdge D) = L₂ ≫ (ihom P).map (topEdge D) := by
    have hL₁_top : L₁ ≫ (ihom P).map (topEdge D) =
        (spectrumObjects D).ι ≫ evalFamily (D := D) Φ := by
      change L₁ ≫ (ihom P).map ((cofiberSequences D).ι ≫ (pre SSet.ι₀).app D) = _
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hL₁_ι, Category.assoc,
        evalFamily_comp_pre]
      have hσ_top : σP ≫ (pre SSet.ι₀).app P = Φ := by
        dsimp only [σP]
        change Φ ≫ (sP ≫ topEdge P) = Φ
        rw [hsP, Category.comp_id]
      rw [hσ_top]
    have hL₂_top : L₂ ≫ (ihom P).map (topEdge D) =
        (spectrumObjects D).ι ≫ evalFamily (D := D) Φ := by
      dsimp only [L₂]
      rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, hs,
        CategoryTheory.Functor.map_id, Category.comp_id]
    exact hL₁_top.trans hL₂_top.symm
  let : (cofiberSequences D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom P).obj (cofiberSequences D : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom P).obj ((ihom (Δ[1] : SSet.{u + 1})).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have htriv : categoricalEquivalences ((ihom P).map (topEdge D)) :=
    categoricalEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_ihom_map (trivialKanFibrations_topEdge hD.1 hD.hasCofiber))
  obtain ⟨inv, hinv₁, _⟩ := PresheafToposCotensors.exists_homotopyInverse htriv
  have hL₁₂ : AreHomotopic L₁ L₂ := by
    have h1 : AreHomotopic L₁ (L₁ ≫ (ihom P).map (topEdge D) ≫ inv) := by
      simpa only [Category.comp_id] using (hinv₁.symm.comp_left L₁)
    have h2 : AreHomotopic (L₂ ≫ (ihom P).map (topEdge D) ≫ inv) L₂ := by
      simpa only [Category.comp_id] using (hinv₁.comp_left L₂)
    rw [← Category.assoc, htop_eq, Category.assoc] at h1
    exact h1.trans h2
  let ev11 : (ihom P).obj (cofiberSequences D : SSet.{u + 1}) ⟶ (ihom P).obj D :=
    (ihom P).map ((cofiberSequences D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D)
  have h1 : L₁ ≫ ev11 = (spectrumObjects D).ι ≫ (pre L).app D := by
    dsimp only [ev11]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hL₁_ι, Category.assoc,
      evalFamily_comp_evalAtVertex]
    rfl
  have h2 : L₂ ≫ ev11 = (φ ≫ ψ) ≫ (spectrumObjects D).ι := by
    dsimp only [L₂, ev11]
    rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp]
    let cofMap : (ihom S).obj D ⟶ (ihom P).obj D := cofiberOnPointedObjects S s
    have hpre : (pre f).app D ≫ cofMap =
        evalFamily (D := D) Φ ≫ (ihom P).map (cofiberFunctor s) :=
      pre_comp_cofiberOnPointedObjects (C := S) f s
    have hψ' : ψ ≫ (spectrumObjects D).ι = (rightExactFiniteSpaces D).ι ≫ cofMap := hψ
    change (spectrumObjects D).ι ≫ evalFamily (D := D) Φ ≫ (ihom P).map (cofiberFunctor s) = _
    rw [← hpre, ← Category.assoc, ← hφ, Category.assoc, ← hψ', Category.assoc]
  have hcomp_ι : AreHomotopic ((φ ≫ ψ) ≫ (spectrumObjects D).ι) (spectrumObjects D).ι := by
    have ha : AreHomotopic ((φ ≫ ψ) ≫ (spectrumObjects D).ι) ((spectrumObjects D).ι ≫ (pre L).app D) :=
      h2 ▸ h1 ▸ (hL₁₂.symm.comp_right ev11)
    have hb : AreHomotopic ((spectrumObjects D).ι ≫ (pre L).app D) (spectrumObjects D).ι := by
      have k := (areHomotopic_pre (D := D) hL).comp_left (spectrumObjects D).ι
      rwa [pre_id, NatTrans.id_app, Category.comp_id] at k
    exact ha.trans hb
  have hSp_full : ∃ Q', spectrumObjects D = fullSubcategory ((ihom P).obj D) Q' :=
    ⟨fun x => IsExcisive ((functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv x)) ∧
        IsReduced ((functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv x)),
      by ext n x; exact forall_and.symm⟩
  apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hSp_full
  rwa [Category.id_comp]

/-- Pushing a binary coproduct of `finiteSpacePoint` forward along a right exact functor into
stable `D` makes the composite of the first leg with the cofiber projection of the second leg
an isomorphism in `D.HomotopyCategory`. -/
private theorem isIso_rightExact_coproduct_cofiber {D : SSet.{u + 1}}
    (hDq : IsStableQuasicategory D)
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _)
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool =>
        (SSet.const finiteSpacePoint.{u} : (Δ[0] : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1})))) _⦋0⦌)
    (hc : IsInfinityColimit _ c)
    {F : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ D} (hF_rex : IsRightExact F) :
    let S : SSet.{u + 1} := finiteSpaces.{u}
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const finiteSpacePoint.{u}
    let leg (i : ULift.{u + 1} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    let b₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c)
    let a₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c)
    let σF := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D).symm
      ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (a₀ ≫ F)))
    let : D.Quasicategory := hDq.quasicategory
    ∀ (x₁ x₂ x₃ : D _⦋0⦌) (u₁ : Edge x₁ x₂) (u₂ : Edge x₂ x₃),
      u₁.edge = SSet.yonedaEquiv (b₀ ≫ F) →
      u₂.edge = SSet.yonedaEquiv (squareRightEdge σF) →
      IsIso (homMk u₁ ≫ homMk u₂) := by
  intro S q leg b₀ a₀ σF _ x₁ x₂ x₃ u₁ u₂ hu₁ hu₂
  let : S.Quasicategory := finiteSpaces_quasicategory
  have hD : IsStable D := .of_isStableQuasicategory hDq
  have hF_fin : PreservesFiniteColimits F := by
    have hkc := (FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits S).mpr
      admitsFiniteColimits_finiteSpaces
    have h := (isRightExact_iff_preservesFiniteColimits hkc F).1 hF_rex
    exact fun K _ q' hq' => h inferInstance hq'
  let qD : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ D) :=
    fun _ => SSet.const (F.app (op ⦋0⦌) finiteSpacePoint.{u})
  have hqF : Sigma.desc q ≫ F = Sigma.desc qD := by
    apply Sigma.hom_ext; intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact SSet.const_comp _ _
  let ch := simplicialUndercategoryChange (Sigma.desc q) (𝟙 _) F (by rw [Category.id_comp, hqF])
  let cF : simplicialUndercategory (Sigma.desc qD) _⦋0⦌ := ch.app (op ⦋0⦌) c
  have hcF : IsInfinityColimit (Sigma.desc qD) cF := by
    have hdiag : IsColimitDiagram ((simplicialUndercategoryVertexEquiv (Sigma.desc q) c).val ≫ F) :=
      hF_fin _ _ ((isInfinityColimit_iff_isColimitDiagram _ _).1 hc)
    rw [isInfinityColimit_iff_isColimitDiagram]
    have heq : (simplicialUndercategoryVertexEquiv (Sigma.desc qD) cF).val =
        (simplicialUndercategoryVertexEquiv (Sigma.desc q) c).val ≫ F := by
      dsimp only [cF]
      rw [simplicialUndercategoryVertexEquiv_apply_val,
        simplicialUndercategoryVertexEquiv_apply_val]
      have h2 : SSet.yonedaEquiv.symm (ch.app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ ch := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h2, simplicialUndercategoryHomEquiv_change]
      simp
      rfl
    rwa [heq]
  obtain ⟨eF0, eF1, heF0, heF1, ⟨hcolF⟩⟩ :=
    nonempty_isColimit_binaryCofan_of_isInfinityColimit_const cF hcF
  have hlegF (i : ULift.{u + 1} Bool) :
      undercategoryArrow
        ((simplicialUndercategoryChange (r := qD i) (Sigma.desc qD)
          (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 D)
          (by rw [Category.comp_id, Sigma.ι_comp_desc])).app (op ⦋0⦌) cF) =
      undercategoryArrow ((leg i).app (op ⦋0⦌) c) ≫ F := by
    dsimp only [cF, undercategoryArrow]
    rw [Category.assoc]
    congr 1
    let legD := simplicialUndercategoryChange (r := qD i) (Sigma.desc qD)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 D)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    have hcomp : SSet.yonedaEquiv.symm (legD.app (op ⦋0⦌) (ch.app (op ⦋0⦌) c)) =
        (SSet.yonedaEquiv.symm c ≫ ch) ≫ legD := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
    rw [hcomp, simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
    have hleg_c : SSet.yonedaEquiv.symm ((leg i).app (op ⦋0⦌) c) =
        SSet.yonedaEquiv.symm c ≫ leg i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hleg_c, simplicialUndercategoryHomEquiv_change]
    simp [Category.assoc]
    rw [Category.id_comp]
  have hb₀F : SSet.yonedaEquiv.symm eF0.edge = b₀ ≫ F := heF0.trans (hlegF ⟨false⟩)
  have ha₀F : SSet.yonedaEquiv.symm eF1.edge = a₀ ≫ F := heF1.trans (hlegF ⟨true⟩)
  have hisoF := isIso_inl_comp_cofiber_of_binaryCofan hD hs hcolF
  let σF' := cofiberSquareOfEdge s eF1
  let pF := cofiberProjEdge hs eF1
  have hu₁_eq : u₁.edge = eF0.edge := by
    rw [hu₁, ← hb₀F, Equiv.apply_symm_apply]
  have hu₂_eq : u₂.edge = pF.edge := by
    change u₂.edge = SSet.yonedaEquiv (squareRightEdge σF')
    rw [hu₂]
    dsimp only [σF, σF', cofiberSquareOfEdge]
    rw [ha₀F]
  have hx₁ : x₁ = F.app (op ⦋0⦌) finiteSpacePoint.{u} :=
    (u₁.src_eq.symm.trans (congrArg (D.δ (1 : Fin 2)) hu₁_eq)).trans eF0.src_eq
  have hx₂ : x₂ = (simplicialUndercategoryProjection (Sigma.desc qD)).app (op ⦋0⦌) cF :=
    (u₁.tgt_eq.symm.trans (congrArg (D.δ (0 : Fin 2)) hu₁_eq)).trans eF0.tgt_eq
  have hx₃ : x₃ = σF'.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    (u₂.tgt_eq.symm.trans (congrArg (D.δ (0 : Fin 2)) hu₂_eq)).trans pF.tgt_eq
  have aux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : D _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
      {v₁ : Edge a₁ b₁} {v₂ : Edge a₂ b₂} (hv : v₁.edge = v₂.edge)
      {w₁ : Edge b₁ c₁} {w₂ : Edge b₂ c₂} (hw : w₁.edge = w₂.edge),
      IsIso (homMk v₂ ≫ homMk w₂) → IsIso (homMk v₁ ≫ homMk w₁) := by
    rintro a _ b _ c _ rfl rfl rfl v₁ v₂ hv w₁ w₂ hw h
    rw [Edge.ext hv, Edge.ext hw]; exact h
  exact aux hx₁ hx₂ hx₃ hu₁_eq hu₂_eq hisoF

/-- Helper: construct an edge in `Fun(A, D)` from a map `A ⟶ Fun(Δ[1], D)`. -/
private noncomputable def edgeOfArrowFamily {A D : SSet.{u + 1}}
    (α : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D) {f₀ f₁ : A ⟶ D}
    (h₀ : α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = f₀)
    (h₁ : α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = f₁) :
    Edge (functionSpaceVertexEquiv A D f₀) (functionSpaceVertexEquiv A D f₁) :=
  let e_map : (Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj D :=
    curry ((β_ A (Δ[1] : SSet.{u + 1})).hom ≫ uncurry α)
  have hflip (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      e_map.app (op ⦋0⦌) k = functionSpaceVertexEquiv A D (α ≫ evalAtVertex k D) := by
    dsimp only [e_map]
    rw [curry_app_vertex]
    congr 1
  Edge.mk (SSet.yonedaEquiv e_map)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const, hflip, h₀])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const, hflip, h₁])

private theorem edgeOfArrowFamily_map_evalAtVertex {A D : SSet.{u + 1}}
    (α : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D) {f₀ f₁ : A ⟶ D}
    (h₀ : α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = f₀)
    (h₁ : α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = f₁) (v : A _⦋0⦌) :
    ((edgeOfArrowFamily α h₀ h₁).map (evalAtVertex v D)).edge =
      SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).symm (α.app (op ⦋0⦌) v)) := by
  dsimp only [edgeOfArrowFamily]
  change (evalAtVertex v D).app (op ⦋1⦌)
    (SSet.yonedaEquiv (curry ((β_ A (Δ[1] : SSet.{u + 1})).hom ≫ uncurry α))) = _
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  rw [comp_evalAtVertex, uncurry_curry]
  have h := curry_vertex (uncurry α) v
  rw [curry_uncurry] at h
  rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom, ← h]

private theorem coproductLeg_src {S : SSet.{u + 1}} (pt : S _⦋0⦌)
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const pt : (Δ[0] : SSet.{u + 1}) ⟶ S))) _⦋0⦌)
    (i : ULift.{u + 1} Bool) :
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
    let leg := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    (undercategoryArrow (leg.app (op ⦋0⦌) c)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = pt := by
  intro q leg
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ undercategoryArrow (leg.app (op ⦋0⦌) c) = SSet.const pt := by
    dsimp only [undercategoryArrow]
    rw [← Category.assoc, h0]
    exact (simplicialUndercategoryHomEquiv (SSet.const pt) Δ[0]
      (SSet.yonedaEquiv.symm (leg.app (op ⦋0⦌) c))).property
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h2

private theorem coproductLeg_tgt {S : SSet.{u + 1}} (pt : S _⦋0⦌)
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool => (SSet.const pt : (Δ[0] : SSet.{u + 1}) ⟶ S))) _⦋0⦌)
    (i : ULift.{u + 1} Bool) :
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
    let leg := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    (undercategoryArrow (leg.app (op ⦋0⦌) c)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) c := by
  intro q leg
  let x₀ : S _⦋0⦌ := (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) c
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
  have hproj : SSet.yonedaEquiv.symm (leg.app (op ⦋0⦌) c) ≫
      simplicialUndercategoryProjection (SSet.const pt) = SSet.const x₀ := by
    have h : SSet.yonedaEquiv.symm (leg.app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ leg := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h, Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ undercategoryArrow (leg.app (op ⦋0⦌) c) = SSet.const x₀ := by
    dsimp only [undercategoryArrow]
    rw [← Category.assoc, h0, ← simplicialUndercategoryProjection_homEquiv]
    exact hproj
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h2

private theorem rightEdge_evalAtVertex_one {D : SSet.{u + 1}} :
    rightEdge D ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) D =
      evalAtVertex (squareShapeVertex 1 1) D := by
  dsimp only [rightEdge]
  rw [pre_app_comp_evalAtVertex]
  congr 1

private theorem areHomotopic_evalAtPoint_cofiber {D : SSet.{u + 1}}
    (hDq : IsStableQuasicategory D)
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _)
    (c : simplicialUndercategory
      (Sigma.desc (fun _ : ULift.{u + 1} Bool =>
        (SSet.const finiteSpacePoint.{u} : (Δ[0] : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1})))) _⦋0⦌)
    (hc : IsInfinityColimit _ c) :
    let S : SSet.{u + 1} := finiteSpaces.{u}
    let R := rightExactFiniteSpaces.{u} D
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const finiteSpacePoint.{u}
    let leg (i : ULift.{u + 1} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    let a₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c)
    AreHomotopic (R.ι ≫ evalAtVertex finiteSpacePoint.{u} D)
      (R.ι ≫ (pre a₀).app D ≫ cofiberFunctor s) := by
  intro S R q leg a₀
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : D.Quasicategory := hDq.quasicategory
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom (R : SSet.{u + 1})).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let pt : S _⦋0⦌ := finiteSpacePoint.{u}
  let b₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c)
  let x₀ : S _⦋0⦌ := (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) c
  let α₁ : (R : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D := R.ι ≫ (pre b₀).app D
  let α₂ : (R : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D :=
    R.ι ≫ (pre a₀).app D ≫ s ≫ (cofiberSequences D).ι ≫ rightEdge D
  have hα₁_0 : α₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = R.ι ≫ evalAtVertex pt D := by
    dsimp only [α₁]; rw [Category.assoc, pre_app_comp_evalAtVertex, coproductLeg_src pt c ⟨false⟩]
  have hα₁_1 : α₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R.ι ≫ evalAtVertex x₀ D := by
    dsimp only [α₁]; rw [Category.assoc, pre_app_comp_evalAtVertex, coproductLeg_tgt pt c ⟨false⟩]
  have hα₂_0 : α₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = R.ι ≫ evalAtVertex x₀ D := by
    dsimp only [α₂]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc (cofiberSequences D).ι,
      cofiberSequences_rightEdge_eval0, ← Category.assoc s, hs, Category.id_comp,
      pre_app_comp_evalAtVertex, coproductLeg_tgt pt c ⟨true⟩]
  have hα₂_1 : α₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
      R.ι ≫ (pre a₀).app D ≫ cofiberFunctor s := by
    dsimp only [α₂]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc (cofiberSequences D).ι,
      rightEdge_evalAtVertex_one]
    rfl
  let edge1 := edgeOfArrowFamily α₁ hα₁_0 hα₁_1
  let edge2 := edgeOfArrowFamily α₂ hα₂_0 hα₂_1
  obtain ⟨edge3₀, hedge3⟩ := exists_edge_of_homotopyCategory_hom (homMk edge1 ≫ homMk edge2)
  let edge3 : Edge (functionSpaceVertexEquiv (R : SSet.{u + 1}) D (R.ι ≫ evalAtVertex pt D))
      (functionSpaceVertexEquiv (R : SSet.{u + 1}) D (R.ι ≫ (pre a₀).app D ≫ cofiberFunctor s)) :=
    edge3₀
  have hedge3' : homMk edge3 = homMk edge1 ≫ homMk edge2 := hedge3
  have hedge3_iso : IsIso (homMk edge3) := by
    have hpt : IsEquivalenceEdge (SSet.yonedaEquiv.symm edge3.edge) := by
      rw [isEquivalenceEdge_iff_pointwise]
      intro v
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv S D).surjective v.1
      have hF_rex : IsRightExact F := by
        have hv := (mem_fullSubcategory_obj_zero _ _).1 v.2
        change IsRightExact ((functionSpaceVertexEquiv S D).symm v.1) at hv
        rwa [← hF, Equiv.symm_apply_apply] at hv
      have heval : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          uncurry (SSet.yonedaEquiv.symm edge3.edge) =
          SSet.yonedaEquiv.symm edge3.edge ≫ evalAtVertex v D :=
        (comp_evalAtVertex _ _).symm
      rw [heval]
      have he3_eval : (mapHomotopyCategory (evalAtVertex v D)).map (homMk edge3) =
          (mapHomotopyCategory (evalAtVertex v D)).map (homMk edge1) ≫
            (mapHomotopyCategory (evalAtVertex v D)).map (homMk edge2) := by
        rw [← CategoryTheory.Functor.map_comp, hedge3']
      have hmap_isIso : IsIso ((mapHomotopyCategory (evalAtVertex v D)).map (homMk edge3)) := by
        rw [he3_eval]
        refine isIso_rightExact_coproduct_cofiber hDq hs c hc hF_rex _ _ _
          (edge1.map (evalAtVertex v D)) (edge2.map (evalAtVertex v D)) ?_ ?_
        · rw [edgeOfArrowFamily_map_evalAtVertex]
          congr 1
          have h1 : α₁.app (op ⦋0⦌) v = functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (b₀ ≫ F) := by
            change ((pre b₀).app D).app (op ⦋0⦌) v.1 = _
            rw [← hF, functionSpaceVertexEquiv_pre]
          rw [h1, Equiv.symm_apply_apply]
        · rw [edgeOfArrowFamily_map_evalAtVertex]
          congr 1
          have h1 : ((pre a₀).app D).app (op ⦋0⦌) v.1 =
              functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (a₀ ≫ F) := by
            rw [← hF, functionSpaceVertexEquiv_pre]
          have h2 : α₂.app (op ⦋0⦌) v =
              (rightEdge D).app (op ⦋0⦌) ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
                (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (a₀ ≫ F))) := by
            change (rightEdge D).app (op ⦋0⦌) ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
              (((pre a₀).app D).app (op ⦋0⦌) v.1)) = _
            rw [h1]
          rw [h2]
          let σFv := (s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
            (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D (a₀ ≫ F))
          change (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).symm
            (((rightEdge D).app (op ⦋0⦌)) σFv) = _
          dsimp only [rightEdge]
          rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) D)
            σFv, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
          rfl
      exact isIso_homMk_of_edge_eq (edge3.map (evalAtVertex v D)) _
        (by
          rw [Edge.map_edge]
          change _ = SSet.yonedaEquiv _
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]) hmap_isIso
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm edge3.edge)))
      edge3 (Equiv.apply_symm_apply _ _) hpt
  rw [areHomotopic_iff_nonempty_iso]
  exact ⟨@asIso _ _ _ _ (homMk edge3) hedge3_iso⟩

/-- Composing `cofiberReduction` (restricted to right exact functors on finite spaces) with
`omegaInfinity` is homotopic to evaluation at the one-point space. -/
private theorem areHomotopic_cofiberReduction_comp_omegaInfinity {D : SSet.{u + 1}}
    (hDq : IsStableQuasicategory D)
    {s : (ihom (Δ[1] : SSet.{u + 1})).obj D ⟶ (cofiberSequences D : SSet.{u + 1})}
    (hs : s ≫ topEdge D = 𝟙 _)
    (ψ : (rightExactFiniteSpaces D : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}))
    (hψ : ψ ≫ (spectrumObjects D).ι =
      (rightExactFiniteSpaces D).ι ≫ cofiberOnPointedObjects (finiteSpaces.{u} : SSet.{u + 1}) s)
    (s₀ : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    AreHomotopic (ψ ≫ omegaInfinity D s₀)
      ((rightExactFiniteSpaces D).ι ≫ evalAtVertex finiteSpacePoint.{u} D) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let R := rightExactFiniteSpaces.{u} D
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : D.Quasicategory := hDq.quasicategory
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let pt : S _⦋0⦌ := finiteSpacePoint.{u}
  have ht : IsFinal S pt := isFinal_finiteSpaces_pt
  let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
  let leg (i : ULift.{u + 1} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) i) (𝟙 S)
    (by rw [Category.comp_id, Sigma.ι_comp_desc])
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
    admitsFiniteColimits_finiteSpaces _ (Sigma.desc q)
  let z₀ : P _⦋0⦌ := (leg ⟨true⟩ ≫ finalUndercategoryToPointed ht).app (op ⦋0⦌) c
  have hz₀ : IsZeroSphere z₀ := ⟨ht, c, hc, ⟨Iso.refl _⟩⟩
  obtain ⟨iso_z⟩ := nonempty_iso_of_isZeroSphere s₀.2 hz₀
  let cofMap : (ihom S).obj D ⟶ (ihom P).obj D := cofiberOnPointedObjects S s
  have hψ' : ψ ≫ (spectrumObjects D).ι = R.ι ≫ cofMap := hψ
  have hstep1 : AreHomotopic (ψ ≫ omegaInfinity D s₀)
      (R.ι ≫ cofMap ≫ evalAtVertex z₀ D) := by
    have h := (areHomotopic_evalAtVertex_of_iso (C := D) iso_z).comp_left
      (ψ ≫ (spectrumObjects D).ι)
    have hL : ψ ≫ omegaInfinity D s₀ = (ψ ≫ (spectrumObjects D).ι) ≫ evalAtVertex s₀.val D := by
      rw [omegaInfinity, Category.assoc]
    have hR : R.ι ≫ cofMap ≫ evalAtVertex z₀ D =
        (ψ ≫ (spectrumObjects D).ι) ≫ evalAtVertex z₀ D := by
      rw [hψ', Category.assoc]
    rw [hL, hR]
    exact h
  let a₀ : (Δ[1] : SSet.{u + 1}) ⟶ S := undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c)
  have ha₀_eq : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm z₀.val = a₀ :=
    finalUndercategoryToPointed_app_eq_undercategoryArrow ht ((leg ⟨true⟩).app (op ⦋0⦌) c)
  have hev_z₀ : R.ι ≫ cofMap ≫ evalAtVertex z₀ D =
      R.ι ≫ (pre a₀).app D ≫ cofiberFunctor s := by
    have h : cofMap ≫ evalAtVertex z₀ D =
        (pre ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm z₀.val)).app D ≫
          cofiberFunctor s := cofiberOnPointedObjects_comp_evalAtVertex (C := S) s z₀
    rw [ha₀_eq] at h
    exact congrArg (R.ι ≫ ·) h
  have hstep2 : AreHomotopic (R.ι ≫ evalAtVertex pt D)
      (R.ι ≫ (pre a₀).app D ≫ cofiberFunctor s) :=
    areHomotopic_evalAtPoint_cofiber hDq hs c hc
  exact hstep1.trans (hev_z₀ ▸ hstep2.symm)

/-- Composing precomposition by a free-pointing left adjoint with evaluation at the point is
homotopic to `omegaInfinity`. -/
private theorem areHomotopic_preFree_comp_evalAtPoint {D : SSet.{u + 1}} [D.Quasicategory]
    {f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})))
    (φ : (spectrumObjects D : SSet.{u + 1}) ⟶ (rightExactFiniteSpaces D : SSet.{u + 1}))
    (hφ : φ ≫ (rightExactFiniteSpaces D).ι = (spectrumObjects D).ι ≫ (pre f).app D)
    (s₀ : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    AreHomotopic (φ ≫ (rightExactFiniteSpaces D).ι ≫ evalAtVertex finiteSpacePoint.{u} D)
      (omegaInfinity D s₀) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let pt : S _⦋0⦌ := finiteSpacePoint.{u}
  have hpt : IsFinal S pt := isFinal_finiteSpaces_pt
  have hf_zero : IsZeroSphere (f.app (op ⦋0⦌) pt) := by
    have key (g : ULift.{u + 1} Bool → S _⦋0⦌) (hg : g = fun _ => pt)
        (c' : simplicialUndercategory
          (Sigma.desc fun i => (SSet.const (g i) : (Δ[0] : SSet.{u + 1}) ⟶ S)) _⦋0⦌)
        (hc' : IsInfinityColimit _ c')
        (hiso : Nonempty (mk (f.app (op ⦋0⦌) pt) ≅
          mk ((simplicialUndercategoryChange
            (r := (SSet.const (g ⟨true⟩) : (Δ[0] : SSet.{u + 1}) ⟶ S))
            (Sigma.desc fun i => (SSet.const (g i) : (Δ[0] : SSet.{u + 1}) ⟶ S))
            (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
            (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc]) ≫
            finalUndercategoryToPointed (show IsFinal S (g ⟨true⟩) from hg.symm ▸ hpt)).app
              (op ⦋0⦌) c'))) :
        IsZeroSphere (f.app (op ⦋0⦌) pt) := by
      subst hg
      exact ⟨hpt, c', hc', hiso⟩
    let g : ULift.{u + 1} Bool → S _⦋0⦌ := fun i => if i.down then pt else pt
    have hg : g = fun _ => pt := by funext i; simp [g]
    obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
      admitsFiniteColimits_finiteSpaces _
      (Sigma.desc fun i => (SSet.const (g i) : (Δ[0] : SSet.{u + 1}) ⟶ S))
    exact key g hg c hc (nonempty_iso_leftAdjoint_coproductPointing hpt hf pt c hc)
  obtain ⟨iso⟩ := nonempty_iso_of_isZeroSphere hf_zero s₀.2
  have heq : φ ≫ (rightExactFiniteSpaces D).ι ≫ evalAtVertex pt D =
      (spectrumObjects D).ι ≫ evalAtVertex (f.app (op ⦋0⦌) pt) D := by
    rw [← Category.assoc, hφ, Category.assoc, pre_app_comp_evalAtVertex]
  rw [heq, omegaInfinity]
  exact (areHomotopic_evalAtVertex_of_iso (C := D) iso).comp_left (spectrumObjects D).ι

/-! ### Main stability criterion (Higher Algebra, Proposition 1.4.2.21) -/

/-- **Higher Algebra, Proposition 1.4.2.21.** For a quasicategory `D` admitting finite limits and
any representative `s` of the pointed zero-sphere, `D` is stable if and only if the spectrum
evaluation functor `Ω∞ : Sp(D) ⟶ D` is a categorical equivalence. -/
theorem isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity
    (D : SSet.{u + 1}) [D.Quasicategory]
    (hlim : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q)
    (s₀ : {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere s}) :
    IsStableQuasicategory D ↔ SimplicialMap.IsCategoricalEquivalence (omegaInfinity D s₀) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  constructor
  · intro hDq
    have hD : IsStable D := .of_isStableQuasicategory hDq
    let R := rightExactFiniteSpaces.{u} D
    let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    obtain ⟨f, hf⟩ := exists_leftAdjoint_pointedObjectsTarget
      exists_isFinal_finiteSpaces admitsFiniteColimits_finiteSpaces
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
      (trivialKanFibrations_topEdge hD.1 hD.hasCofiber)
    have hφ_mem : Subcomplex.range ((spectrumObjects D).ι ≫ (pre f).app D) ≤ R := by
      refine range_le_fullSubcategory_of_vertices _ _ fun x => ?_
      obtain ⟨X, hX⟩ := (functionSpaceVertexEquiv P D).surjective x.1
      have hX_exc : IsExcisive X := by
        have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2.1
        change IsExcisive ((functionSpaceVertexEquiv P D).symm x.1) at hx
        rwa [← hX, Equiv.symm_apply_apply] at hx
      have hX_red : IsReduced X := by
        have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2.2
        change IsReduced ((functionSpaceVertexEquiv P D).symm x.1) at hx
        rwa [← hX, Equiv.symm_apply_apply] at hx
      have hX_col : PreservesFiniteColimits X :=
        (reduced_excisive_iff_preservesFiniteColimits isPointed_pointedFiniteSpaces
          admitsFiniteColimits_pointedFiniteSpaces hD).1 ⟨hX_red, hX_exc⟩
      have hfX_col : PreservesFiniteColimits (f ≫ X) := fun K _ q hq => by
        have hcomp : q ≫ f ≫ X = (q ≫ f) ≫ X := (Category.assoc q f X).symm
        rw [hcomp]
        exact hX_col K (q ≫ f) (hf.isColimitDiagram_comp q hq)
      change IsRightExact ((functionSpaceVertexEquiv S D).symm
        (((pre f).app D).app (op ⦋0⦌) x.1))
      have hpre_eq : ((pre f).app D).app (op ⦋0⦌) x.1 =
          functionSpaceVertexEquiv S D (f ≫ X) := by
        rw [← hX]
        exact functionSpaceVertexEquiv_pre (A := S) (B := P) f X
      rw [hpre_eq, Equiv.symm_apply_apply]
      have hkc := (FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits S).mpr
        admitsFiniteColimits_finiteSpaces
      exact (isRightExact_iff_preservesFiniteColimits hkc (f ≫ X)).2 fun {K} hK q hq =>
        letI : K.Finite := hK
        hfX_col K q hq
    let φ : (spectrumObjects D : SSet.{u + 1}) ⟶ (R : SSet.{u + 1}) :=
      Subcomplex.lift ((spectrumObjects D).ι ≫ (pre f).app D) hφ_mem
    have hφ : φ ≫ R.ι = (spectrumObjects D).ι ≫ (pre f).app D := Subcomplex.lift_ι _ _
    have hR_le : R ≤ excisiveFunctors S D := by
      dsimp only [R, rightExactFiniteSpaces, S]
      rw [← excisiveFunctors_inf_initialToFinal_eq_rightExact admitsFiniteColimits_finiteSpaces hD]
      exact inf_le_left
    let ψ : (R : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}) :=
      Subcomplex.homOfLE hR_le ≫ cofiberReduction S hDq s hs
    have hψ : ψ ≫ (spectrumObjects D).ι = R.ι ≫ cofiberOnPointedObjects S s := by
      dsimp only [ψ, spectrumObjects]
      have h1 := cofiberReduction_ι S hDq s hs
      have h2 := Subcomplex.homOfLE_ι hR_le
      calc (Subcomplex.homOfLE hR_le ≫ cofiberReduction S hDq s hs) ≫
            (reducedExcisiveFunctors (pointedObjects S) D).ι
          = Subcomplex.homOfLE hR_le ≫ (cofiberReduction S hDq s hs ≫
            (reducedExcisiveFunctors (pointedObjects S) D).ι) := Category.assoc _ _ _
        _ = Subcomplex.homOfLE hR_le ≫ ((excisiveFunctors S D).ι ≫
            cofiberOnPointedObjects S s) := by rw [h1]
        _ = (Subcomplex.homOfLE hR_le ≫ (excisiveFunctors S D).ι) ≫
            cofiberOnPointedObjects S s := (Category.assoc _ _ _).symm
        _ = R.ι ≫ cofiberOnPointedObjects S s := by rw [h2]
    have hev_eq : SimplicialMap.IsCategoricalEquivalence (R.ι ≫ evalAtVertex finiteSpacePoint.{u} D) :=
      isCategoricalEquivalence_evalAtPoint_rightExact D hD.admitsFiniteColimits
    obtain ⟨g, hRg, hDg⟩ := PresheafToposCotensors.exists_homotopyInverse
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hev_eq)
    have hφψ : AreHomotopic (φ ≫ ψ) (𝟙 (spectrumObjects D : SSet.{u + 1})) :=
      areHomotopic_preFree_comp_cofiberReduction hDq hf hs φ hφ ψ hψ
    have hψΩ : AreHomotopic (ψ ≫ omegaInfinity D s₀) (R.ι ≫ evalAtVertex finiteSpacePoint.{u} D) :=
      areHomotopic_cofiberReduction_comp_omegaInfinity hDq hs ψ hψ s₀
    have hφev : AreHomotopic (φ ≫ R.ι ≫ evalAtVertex finiteSpacePoint.{u} D) (omegaInfinity D s₀) :=
      areHomotopic_preFree_comp_evalAtPoint hf φ hφ s₀
    have hleft : AreHomotopic (omegaInfinity D s₀ ≫ (g ≫ ψ)) (𝟙 (spectrumObjects D : SSet.{u + 1})) := by
      have h1 : AreHomotopic (omegaInfinity D s₀ ≫ (g ≫ ψ))
          ((φ ≫ R.ι ≫ evalAtVertex finiteSpacePoint.{u} D) ≫ (g ≫ ψ)) :=
        hφev.symm.comp_right (g ≫ ψ)
      have h2 : AreHomotopic ((φ ≫ R.ι ≫ evalAtVertex finiteSpacePoint.{u} D) ≫ (g ≫ ψ))
          (φ ≫ ψ) := by
        have k := (hRg.comp_left φ).comp_right ψ
        simpa only [Category.assoc, Category.comp_id] using k
      exact h1.trans (h2.trans hφψ)
    have hright : AreHomotopic ((g ≫ ψ) ≫ omegaInfinity D s₀) (𝟙 D) := by
      have h1 : AreHomotopic ((g ≫ ψ) ≫ omegaInfinity D s₀)
          (g ≫ (R.ι ≫ evalAtVertex finiteSpacePoint.{u} D)) := by
        simpa only [Category.assoc] using hψΩ.comp_left g
      exact h1.trans hDg
    refine (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 ?_
    exact (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨g ≫ ψ, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hleft,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hright⟩
  · intro hEq
    have ht : ∃ t, IsFinal D t :=
      exists_isFinal_of_admitsFiniteColimits_op
        ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).mpr hlim)
    have hp : AdmitsPullbacks D := fun p => hlim _ p
    have hSp : IsStable (spectrumObjects D : SSet.{u + 1}) := isStable_spectrumObjects ht hp
    have hD : IsStable D :=
      (isStable_iff_of_categoricalEquivalences
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hEq)).1 hSp
    exact isStable_iff_isStableQuasicategory.1 hD

/-- **Higher Algebra, Proposition 1.4.2.21.** Pointed zero-spheres exist, and for every
quasicategory `D` admitting finite limits and every zero-sphere `s`, `D` is stable if and only if
`Ω∞ : Sp(D) ⟶ D` is a categorical equivalence. -/
theorem stabilityBySpectrumEvaluation :
    let Sphere := {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere s}
    Nonempty Sphere ∧
      ∀ (D : SSet.{u + 1}) [D.Quasicategory],
        (∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
          simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
        ∀ s : Sphere, IsStableQuasicategory D ↔
          SimplicialMap.IsCategoricalEquivalence (omegaInfinity D s) :=
  ⟨nonempty_zeroSphere.{u}, fun D _ hlim s =>
    isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity D hlim s⟩

end HigherAlgebra.Spectra
