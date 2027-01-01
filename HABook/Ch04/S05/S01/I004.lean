module

public import HASpec.Ch04.S05.S01.I004
import all HASpec.Ch04.S05.S01.I001
import all HASpec.Ch04.S05.S01.I003
import HABook.Ch02.S03.S02.I005
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S02.S02.I008
import HigherAlgebra.Nerve.HomotopyDiagram
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Nerve.StructuredArrowCones
import all HigherAlgebra.Nerve.CostructuredArrowCones
import all HigherAlgebra.Limits.RestrictionAlongInclusion
import all HigherAlgebra.Limits.SquareCone
import HigherAlgebra.Quasicategory.FullSubcategory
import all HigherAlgebra.Quasicategory.RelativeRightKanExtension
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherAlgebra.Operad.Generalized.SquareExtensions
import all HigherAlgebra.Operad.Generalized.PullbackFibers
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherToposTheory.Chapter2.OrdinaryCorrespondences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import all HigherToposTheory.Chapter4.PushoutPasting
import all Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Adjunction.Restrict
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Widesubcategory
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import all HigherAlgebra.Limits.KanExtensionAtObject
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.StrictKanSquareSections
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.StrictPushoutSquares
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.ProductWedgeComparison

open CategoryTheory Limits HigherAlgebra HigherToposTheory MonoidalCategory Opposite SSet
open HASpec.Ch04S05S01 hiding nerveEdge_comp_nerveMap
open HigherAlgebra.Quasicategory (exists_homotopy_of_iso isCocartesianEdge_comp_iff_of_homotopy)
open HigherToposTheory.PointwiseKanExtension (quasicategory_sectionSpace_of_innerFibration)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HABook

variable {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})

private theorem precomp_eq_sectionSpaceRestrictTo {A B : SSet.{u}}
    (f : A ⟶ B) {q : B ⟶ FinitePointed.nerve.{u}} {r : A ⟶ FinitePointed.nerve.{u}}
    (w : f ≫ q = r) :
    overMappingSpacePrecomp r q f w p = sectionSpaceRestrictTo p f w := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply sectionSpace_hom_ext
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp r q f w p).app n x))).val =
      (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo p f w).app n x))).val
  rw [← SSet.yonedaEquiv_symm_comp (f := sectionSpaceRestrictTo p f w),
    sectionSpaceHomEquiv_restrictTo]
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      ((sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem overVertexMap_eq {A : SSet.{u}} (q : A ⟶ FinitePointed.nerve.{u})
    (z : (overMappingSpace (Over.mk q) (Over.mk p)) _⦋0⦌) :
    overVertexMap q p z = (overMappingSpaceVertexEquiv (Over.mk q) (Over.mk p) z).left := rfl

private theorem aInfLeftModules_inclusion_fibration
    [C.Quasicategory] [InnerFibration p] : categoricalFibrations (aInfLeftModules p).ι := by
  let A := overMappingSpace (Over.mk γProj.{u}) (Over.mk p)
  have : A.Quasicategory := quasicategory_sectionSpace_of_innerFibration p γProj
  let P : ObjectProperty A.HomotopyCategory := fun z ↦
    HomotopyCategory.objEquiv z ∈ (aInfLeftModules p).obj (op ⦋0⦌)
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    intro a b e ha
    have : (Over.mk p).left.Quasicategory := ‹C.Quasicategory›
    obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso
      (X := Over.mk γProj.{u}) (Y := Over.mk p) (F := HomotopyCategory.objEquiv a)
      (G := HomotopyCategory.objEquiv b) e
    have inert_iff (s : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ Δ[1]) :
        isInertEdge p (s ≫ overVertexMap γProj p (HomotopyCategory.objEquiv a)) ↔
          isInertEdge p (s ≫ overVertexMap γProj p (HomotopyCategory.objEquiv b)) := by
      rw [overVertexMap_eq, overVertexMap_eq]
      have hz (z : A _⦋0⦌) :
          (overMappingSpaceVertexEquiv (Over.mk γProj) (Over.mk p) z).left ≫ p = γProj :=
        Over.w (overMappingSpaceVertexEquiv _ _ z)
      dsimp only [isInertEdge]
      rw [Category.assoc s, Category.assoc s, hz, hz]
      exact and_congr_right fun _ ↦ isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH s
    change _ ∈ (aInfLeftModules p).obj (op ⦋0⦌) at ha ⊢
    dsimp only [aInfLeftModules] at ha ⊢
    rw [mem_fullSubcategory_obj_zero] at ha ⊢
    have unwrap (c : A.HomotopyCategory) :
        HomotopyCategory.objEquiv (HomotopyCategory.mk (HomotopyCategory.objEquiv c)) =
          HomotopyCategory.objEquiv c := rfl
    simp only [unwrap] at ha ⊢
    exact ⟨fun s hs ↦ (inert_iff (s ≫ deltaOpInclOne)).1 (by simpa only [Category.assoc] using ha.1 s hs),
      fun m n α hα hlast ↦ (inert_iff _).1 (ha.2.1 m n α hα hlast),
      fun n ↦ (inert_iff _).1 (ha.2.2 n)⟩
  have hFull : fullSubcategory A P = aInfLeftModules p := by
    conv_rhs => unfold aInfLeftModules
    congr 1
    funext z
    exact propext (mem_fullSubcategory_obj_zero _ _)
  rw [← hFull]
  exact categoricalFibrations_fullSubcategory_ι P

private theorem lmodAInfToAlgAInf_fibration
    [C.Quasicategory] [InnerFibration p] (hp : categoricalFibrations p) :
    categoricalFibrations (lmodAInfToAlgAInf p) := by
  let : Mono deltaOpInclOne.{u} := by unfold deltaOpInclOne; infer_instance
  have h := categoricalFibrations_sectionSpaceRestrictTo hp deltaOpInclOne.{u}
    deltaOpInclOne_comp_γProj
  rw [← precomp_eq_sectionSpaceRestrictTo p] at h
  have hcomp := categoricalFibrations.comp_mem _ _
    (aInfLeftModules_inclusion_fibration p) h
  have hw : lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι =
      (aInfLeftModules p).ι ≫ overMappingSpacePrecomp cutProj γProj deltaOpInclOne
        deltaOpInclOne_comp_γProj p := by
    unfold lmodAInfToAlgAInf overMappingSpacePrecompLift
    exact Subcomplex.lift_ι _ _
  rw [← hw] at hcomp
  intro X Y i hi
  have := hcomp i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ambient : CommSq f i (lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι) (g ≫ (aInfAlgebras p).ι) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨ambient.lift, ambient.fac_left, ?_⟩
  apply (cancel_mono (aInfAlgebras p).ι).1
  exact (Category.assoc ..).trans ambient.fac_right

variable [C.Quasicategory]

private theorem commModSquare_cartesian_iff_gap (hp : isInfinityOperad C p) :
    IsJoyalHomotopyCartesian (commModToLModAInf p) (commModulesToCAlg p)
      (lmodAInfToAlgAInf p) (calgToAlgAInf p) ↔
      categoricalEquivalences (joyalPullbackGap (commModSquare p) (𝟙 _) (𝟙 _)
        (Category.id_comp (lmodAInfToAlgAInf p)) (Category.id_comp (calgToAlgAInf p))) := by
  have h := Operad.HasInertLifts.categoricalFibrations hp.1
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (commAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (aInfAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact isJoyalHomotopyCartesian_iff_of_fibrantCospan (commModSquare p)
    (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _)
    (lmodAInfToAlgAInf_fibration p h) (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _)

end HABook

namespace HABook

/-- All pointed maps from ⟨1⟩ are semi-inert, so the source category I₀ is the undercategory. -/
private theorem semiInert_from_one {N : FinitePointed.{u}}
    (f : FinitePointed.obj.{u} 1 ⟶ N) : isSemiInertFinStar f := by
  intro i x y hx hy
  cases x with
  | none => simp [f.map_point] at hx
  | some x =>
    cases y with
    | none => simp [f.map_point] at hy
    | some y => exact congrArg some (Subsingleton.elim x y)

/-- The inclusion of I₀ into the category of semi-inert arrows with varying source. -/
private def underOneToSemiInert : Under (FinitePointed.obj.{u} 1) ⥤ SemiInertFinStar.{u} where
  obj f := ⟨Arrow.mk f.hom, semiInert_from_one f.hom⟩
  map f := Arrow.homMk (𝟙 _) f.right (by simp)
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl

/-- The functor of cuts with source ⟨1⟩, using the same cuts as Construction 4.5.1.3. -/
private def stepToUnderOne : Step1Cat.{u} ⥤ Under (FinitePointed.obj.{u} 1) where
  obj X := Under.mk (HASpec.Ch04S05S01.cutHom.{u} X.arrow).toFinStar
  map f := Under.homMk (HASpec.Ch04S05S01.cutHom.{u} (Step1Hom.hom f)).toFinStar (by
    change (HASpec.Ch04S05S01.cutHom.{u} _ ≫ HASpec.Ch04S05S01.cutHom.{u} _).toFinStar = (HASpec.Ch04S05S01.cutHom.{u} _).toFinStar
    rw [← cutHom_comp, Step1Hom.comm f])
  map_id X := by
    apply Under.UnderMorphism.ext
    exact congrArg AssocHom.toFinStar (cutHom_id.{u} X.len.down)
  map_comp f g := by
    apply Under.UnderMorphism.ext
    exact congrArg AssocHom.toFinStar (cutHom_comp.{u} (Step1Hom.hom g) (Step1Hom.hom f))

private theorem stepToUnderOne_comp_underOneToSemiInert :
    stepToUnderOne.{u} ⋙ underOneToSemiInert.{u} =
      step1ToSemiInertAssoc.{u} ⋙
        { obj := fun f ↦ ⟨assocForget.mapArrow.obj f.arrow, f.semiInert⟩
          map := fun α ↦ assocForget.mapArrow.map α } := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

private abbrev PhiDomain := AsSmall.{u} SimplexCategoryᵒᵖ × ULift.{u} (Fin 2)

private def phiStep : PhiDomain.{u} ⥤ Step1Cat.{u} where
  obj x := γStepObj.{u} (AsSmall.down.obj x.1).unop.len x.2.down
  map f := γStepHom.{u} (AsSmall.down.map f.1).unop (leOfHom (X := ULift.{u} (Fin 2)) f.2)
  map_id x := by
    change γStepHom (AsSmall.down.map (𝟙 x.1)).unop _ = _
    rw [AsSmall.down.map_id]
    exact γStepHom_id _ _
  map_comp f g := by
    change γStepHom (AsSmall.down.map (f.1 ≫ g.1)).unop _ = _
    rw [AsSmall.down.map_comp]
    exact (γStepHom_comp _ _
      (leOfHom (X := ULift.{u} (Fin 2)) f.2) (leOfHom (X := ULift.{u} (Fin 2)) g.2)).symm

/-- The functor Φ of HA p. 594. -/
private def phi : PhiDomain.{u} ⥤ Under (FinitePointed.obj.{u} 1) :=
  phiStep.{u} ⋙ stepToUnderOne.{u}

/-- The nerve of Φ projects to the precise base diagram of the reviewed A∞ model. -/
private theorem phi_nerve_base :
    (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
      (nerveProdIso _ _).inv ≫ nerveMap phi.{u} ≫ nerveMap (Under.forget _) = γProj.{u} := by
  rw [← γStepMap_comp_step1Proj]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · rfl
  · rfl

/-- A moving instance of Φ: the vertical edge in simplicial degree zero kills the
distinguished ordinary element of ⟨1⟩. -/
private theorem phi_zero_vertical_target :
    let x := AsSmall.up.obj (op ⦋0⦌)
    let e : ((x, ULift.up 0) : PhiDomain.{u}) ⟶ (x, ULift.up 1) :=
      (𝟙 x, homOfLE (by decide))
    ((phi.{u}.map e).right).toFun (some ⟨Fin.last 0⟩) = none := by
  rfl

open HigherToposTheory.OrdinaryCorrespondence

private abbrev I₀ := Under (FinitePointed.obj.{u} 1)

/-- The mixed homs of I are maps from the left object to Φ of the right object. -/
private def cylinderHoms : Correspondence I₀.{u} PhiDomain.{u} where
  obj xy := xy.1.unop ⟶ phi.{u}.obj xy.2
  map f := TypeCat.ofHom fun a ↦ f.1.unop ≫ a ≫ phi.{u}.map f.2
  map_id _ := by ext a; simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    change g.1.unop ≫ f.1.unop ≫ a ≫ phi.{u}.map (f.2 ≫ g.2) =
      g.1.unop ≫ (f.1.unop ≫ a ≫ phi.{u}.map f.2) ≫ phi.{u}.map g.2
    rw [phi.map_comp]
    simp only [Category.assoc]

private abbrev Cylinder := Collage cylinderHoms.{u}

private def includeLeft : I₀.{u} ⥤ Cylinder.{u} where
  obj x := Sum.inl x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def includeRight : PhiDomain.{u} ⥤ Cylinder.{u} where
  obj x := Sum.inr x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The retraction r used for both left Kan extension sections on p. 595. -/
private def retract : Cylinder.{u} ⥤ I₀.{u} where
  obj
    | .inl x => x
    | .inr x => phi.{u}.obj x
  map := by
    rintro (x | x) (y | y) f
    · exact f
    · exact f
    · exact PEmpty.elim f
    · exact phi.{u}.map f
  map_id := by
    rintro (x | x)
    · rfl
    · exact phi.{u}.map_id x
  map_comp := by
    rintro (x | x) (y | y) (z | z) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    · rfl
    · change x ⟶ y at f
      change y ⟶ phi.{u}.obj z at g
      change f ≫ g ≫ phi.{u}.map (𝟙 z) = f ≫ g
      rw [phi.map_id, Category.comp_id]
    · change x ⟶ phi.{u}.obj y at f
      change y ⟶ z at g
      change 𝟙 x ≫ f ≫ phi.{u}.map g = f ≫ phi.{u}.map g
      rw [Category.id_comp]
    · exact phi.{u}.map_comp f g

private theorem includeLeft_retract : includeLeft.{u} ⋙ retract.{u} = 𝟭 I₀.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)

private theorem includeRight_retract : includeRight.{u} ⋙ retract.{u} = phi.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- The full inclusion I₀ → I has r as right adjoint. Its counit at a right
object is the canonical arrow represented by the identity of Φ of that object. -/
private def includeLeftAdjunction : includeLeft.{u} ⊣ retract.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ y ↦ match y with
        | .inl _ => Equiv.refl _
        | .inr _ => Equiv.refl _
      homEquiv_naturality_left_symm := by
        rintro x x' (y | y) f a
        · rfl
        · change x' ⟶ phi.{u}.obj y at a
          change f ≫ a = f ≫ a ≫ phi.{u}.map (𝟙 y)
          calc
            f ≫ a = f ≫ a ≫ 𝟙 _ := by rw [Category.comp_id]
            _ = f ≫ a ≫ phi.{u}.map (𝟙 y) :=
              congrArg (f ≫ a ≫ ·) (phi.{u}.map_id y).symm
      homEquiv_naturality_right := by
        rintro x (y | y) (y' | y') f g
        all_goals try exact PEmpty.elim g
        · rfl
        · change x ⟶ y at f
          change y ⟶ phi.{u}.obj y' at g
          change f ≫ g ≫ phi.{u}.map (𝟙 y') = f ≫ g
          rw [phi.map_id, Category.comp_id]
        · change x ⟶ phi.{u}.obj y at f
          change y ⟶ y' at g
          change 𝟙 x ≫ f ≫ phi.{u}.map g = f ≫ phi.{u}.map g
          rw [Category.id_comp] }

private def inNullBlock : ObjectProperty Cylinder.{u} := fun x ↦ match x with
  | Sum.inl x => isNullFinStar x.hom
  | Sum.inr x => x.2.down = 1

private def inRightKanDomain : ObjectProperty Cylinder.{u} := fun x ↦ match x with
  | Sum.inl x => isNullFinStar x.hom
  | Sum.inr _ => True

private theorem inNullBlock_le_inRightKanDomain :
    inNullBlock.{u} ≤ inRightKanDomain.{u} := by
  rintro (x | x) h
  · exact h
  · trivial

private theorem retract_phi_isNull {x : PhiDomain.{u}} (h : x.2.down = 1) :
    isNullFinStar (phi.{u}.obj x).hom := by
  intro i
  change (HASpec.Ch04S05S01.cutHom.{u} (γStepObj.{u} (AsSmall.down.obj x.1).unop.len x.2.down).arrow).toFinStar.toFun i =
    none
  rw [h]
  cases i with
  | none => rfl
  | some i =>
    change (cutFun (constZero _) i.down).map ULift.up = none
    rw [cutFun_constZero]
    rfl

end HABook

namespace HABook

private def underOneFiber : I₀.{u} ⥤ semiInertFinStarE0.{u}.Fiber (FinitePointed.obj.{u} 1) :=
  Functor.Fiber.inducedFunctor
    (F := underOneToSemiInert.{u}) (CategoryTheory.Functor.ext (fun _ ↦ rfl))

private def underOneFiberFullyFaithful : underOneFiber.{u}.FullyFaithful where
  preimage {x y} f := Under.homMk f.val.right (by
    have hf := f.property
    have hl := IsHomLift.fac' semiInertFinStarE0.{u} (𝟙 (FinitePointed.obj.{u} 1)) f.val
    change f.val.left = 𝟙 (FinitePointed.obj.{u} 1) at hl
    have h := f.val.w
    change f.val.left ≫ y.hom = x.hom ≫ f.val.right at h
    rw [hl] at h
    exact h.symm.trans (Category.id_comp y.hom))
  map_preimage f := by
    apply Subtype.ext
    apply Arrow.hom_ext
    · have h := f.property
      have hl := IsHomLift.fac' semiInertFinStarE0.{u} (𝟙 (FinitePointed.obj.{u} 1)) f.val
      change f.val.left = 𝟙 (FinitePointed.obj.{u} 1) at hl
      exact hl.symm
    · rfl
  preimage_map f := Under.UnderMorphism.ext rfl

private theorem underOneFiber_bijective : Function.Bijective underOneFiber.{u}.obj where
  left x y h := by
    have eq := congrArg (fun f ↦ f.val.arrow) h
    obtain ⟨X, a, rfl⟩ := Under.mk_surjective x
    obtain ⟨Y, b, rfl⟩ := Under.mk_surjective y
    change Arrow.mk a = Arrow.mk b at eq
    cases eq
    rfl
  right := by
    rintro ⟨⟨⟨A, B, f⟩, hf⟩, ha⟩
    change A = FinitePointed.obj.{u} 1 at ha
    subst A
    exact ⟨Under.mk f, Subtype.ext rfl⟩

/-- The nerve of I₀ is the simplicial fiber of source evaluation on semi-inert arrows. -/
private theorem exists_nerveUnderOneFiber :
    ∃ e : nerve I₀.{u} ≅ HigherAlgebra.Quasicategory.nerveFiber kCommE0.{u}
        (FinitePointed.obj.{u} 1),
      e.hom ≫ HigherAlgebra.Quasicategory.nerveFiberι kCommE0.{u}
        (FinitePointed.obj.{u} 1) = nerveMap underOneToSemiInert.{u} := by
  let _ := underOneFiberFullyFaithful.{u}.full
  let _ := underOneFiberFullyFaithful.{u}.faithful
  obtain ⟨e, he⟩ := HigherAlgebra.Quasicategory.exists_iso_nerveFiber
    underOneFiber.{u} underOneFiber_bijective
  exact ⟨e, by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact he n⟩

private def nullUnderOne : ObjectProperty I₀.{u} :=
  fun f ↦ isNullFinStar f.hom

private def nullUnderOneForget : nullUnderOne.{u}.FullSubcategory ⥤ FinitePointed.{u} where
  obj x := x.obj.right
  map f := f.hom.right

private def nullUnderOneSection : FinitePointed.{u} ⥤ nullUnderOne.{u}.FullSubcategory where
  obj N := ⟨Under.mk ⟨fun _ ↦ none, rfl⟩, fun _ ↦ rfl⟩
  map f := ObjectProperty.homMk (Under.homMk f (by
    apply Pointed.Hom.ext
    exact funext fun _ ↦ f.map_point))
  map_id _ := by
    apply ObjectProperty.hom_ext
    exact Under.UnderMorphism.ext rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    exact Under.UnderMorphism.ext rfl

private theorem nullUnderOneForget_section :
    nullUnderOneForget.{u} ⋙ nullUnderOneSection.{u} = 𝟭 _ := by
  have h (x : nullUnderOne.{u}.FullSubcategory) :
      (nullUnderOneForget.{u} ⋙ nullUnderOneSection.{u}).obj x = x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨N, f, rfl⟩ := Under.mk_surjective x
    apply ObjectProperty.FullSubcategory.ext
    apply congrArg Under.mk
    exact Pointed.Hom.ext (funext fun i ↦ (hx i).symm)
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  have ff : nullUnderOneForget.{u}.Faithful := ⟨fun h ↦ by
    apply ObjectProperty.hom_ext
    exact Under.UnderMorphism.ext h⟩
  apply nullUnderOneForget.{u}.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.hom.right = eqToHom _ ≫ f.hom.right ≫ eqToHom _
  rfl

/-- The actual null block of I₀ is isomorphic to N(Fin∗) over target evaluation. -/
private def nerveNullUnderOneIso : nerve nullUnderOne.{u}.FullSubcategory ≅ FinitePointed.nerve.{u} where
  hom := nerveMap nullUnderOneForget.{u}
  inv := nerveMap nullUnderOneSection.{u}
  hom_inv_id := by
    ext n x
    change x ⋙ (nullUnderOneForget.{u} ⋙ nullUnderOneSection.{u}) = x
    exact (congrArg (x ⋙ ·) nullUnderOneForget_section).trans (Functor.comp_id x)
  inv_hom_id := rfl

private theorem strictPullback_isPullback {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    IsPullback (strictPullbackFst f g) (strictPullbackSnd f g) f g := by
  refine IsPullback.of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    exact fun x ↦ x.2
  · rintro x y ⟨h₁, h₂⟩
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro a b h
    exact ⟨⟨(a, b), h⟩, rfl, rfl⟩

/-- Identify the indexing shape with the levelwise strict pullback used in the specification. -/
private theorem exists_nerveUnderOneStrictFiber :
    let oneVertex : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))
    ∃ e : nerve I₀.{u} ≅ strictPullback oneVertex kCommE0.{u},
      e.hom ≫ strictPullbackSnd oneVertex kCommE0.{u} = nerveMap underOneToSemiInert.{u} := by
  intro oneVertex
  obtain ⟨e, he⟩ := exists_nerveUnderOneFiber.{u}
  let q := (strictPullback_isPullback oneVertex kCommE0.{u}).flip
  refine ⟨e ≪≫ q.isoPullback.symm, ?_⟩
  have hq : q.isoPullback.inv ≫ strictPullbackSnd oneVertex kCommE0.{u} = pullback.fst _ _ :=
    (congrArg (q.isoPullback.inv ≫ ·) q.isoPullback_hom_fst.symm).trans
      (Iso.inv_hom_id_assoc _ _)
  rw [Iso.trans_hom, Category.assoc]
  exact (congrArg (e.hom ≫ ·) hq).trans he

end HABook

namespace HABook

private theorem cutFun_lastJump (n : ℕ) :
    cutFun (lastJump n) (Fin.last 0) = some (Fin.last n) := by
  have h : lcutFun (lastJump n) (Fin.last 0).castSucc = some ((Fin.last n).castSucc) := by
    apply (lcutFun_eq_some_iff _ _ _).2
    constructor
    · change (if n ≤ n then (0 : Fin 2) else 1) ≤ 0
      simp
    · intro i hi
      change (if i.val ≤ n then (0 : Fin 2) else 1) ≤ 0 at hi
      change i.val ≤ n
      split_ifs at hi <;> omega
  rw [cutFun, h, Option.bind_some, thetaFin_castSucc]

private theorem noNullToRightZero {x : I₀.{u}} {y : PhiDomain.{u}} (hx : isNullFinStar x.hom)
    (hy : y.2.down = 0) (f : includeLeft.{u}.obj x ⟶ includeRight.{u}.obj y) : False := by
  obtain ⟨y, j⟩ := y
  have hj : j = ULift.up 0 := ULift.ext hy
  subst j
  change (x : Under (FinitePointed.obj.{u} 1)) ⟶ phi.{u}.obj (y, ULift.up 0) at f
  have h := congrArg (fun k : FinitePointed.obj.{u} 1 ⟶ (phi.{u}.obj (y, ULift.up 0)).right ↦
    k.toFun (some ⟨Fin.last 0⟩)) (Under.w f)
  change f.right.toFun (x.hom.toFun (some ⟨Fin.last 0⟩)) =
    (HASpec.Ch04S05S01.cutHom.{u} (γStepObj.{u} (AsSmall.down.obj y).unop.len 0).arrow).toFinStar.toFun
      (some ⟨Fin.last 0⟩) at h
  rw [hx, f.right.map_point] at h
  change none = (cutFun (lastJump _) (Fin.last 0)).map ULift.up at h
  rw [cutFun_lastJump, Option.map_some] at h
  exact Option.some_ne_none _ h.symm

/-- Every chain in I′′ is already in the null block or is entirely in the right block.
This is the covering of simplices used for the strict pullback of section spaces. -/
private theorem cylinderDiagram_inNull_or_right {m : ℕ} (F : ComposableArrows Cylinder.{u} m)
    (h : ∀ i, inRightKanDomain.{u} (F.obj i)) :
    (∀ i, inNullBlock.{u} (F.obj i)) ∨
      ∃ G : ComposableArrows PhiDomain.{u} m, G ⋙ includeRight.{u} = F := by
  classical
  by_cases hn : ∀ i, inNullBlock.{u} (F.obj i)
  · exact Or.inl hn
  · right
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hr : ∃ y : PhiDomain.{u}, F.obj i = Sum.inr y ∧ y.2.down = 0 := by
      cases e : F.obj i with
      | inl a =>
        have ha := h i
        rw [e] at ha hi
        exact (hi ha).elim
      | inr y =>
        refine ⟨y, rfl, ?_⟩
        rw [e] at hi
        have h' : y.2.down ≠ 1 := hi
        generalize y.2.down = k at h' ⊢
        fin_cases k
        · rfl
        · exact (h' rfl).elim
    obtain ⟨y, ey, hy⟩ := hr
    have hw (j) : ∃ z : PhiDomain.{u}, includeRight.{u}.obj z = F.obj j := by
      cases e : F.obj j with
      | inr z => exact ⟨z, rfl⟩
      | inl x =>
        rcases le_total j i with hji | hij
        · have hF := h j
          rw [e] at hF
          have f := F.map (homOfLE hji)
          rw [e, ey] at f
          exact (noNullToRightZero hF hy f).elim
        · have f := F.map (homOfLE hij)
          rw [ey, e] at f
          exact PEmpty.elim f
    choose Gobj hGobj using hw
    let liftHom {a b : Fin (m + 1)} (f : a ⟶ b) :
        includeRight.{u}.obj (Gobj a) ⟶ includeRight.{u}.obj (Gobj b) :=
      eqToHom (hGobj a) ≫ F.map f ≫ eqToHom (hGobj b).symm
    let G : ComposableArrows PhiDomain.{u} m :=
      { obj := Gobj
        map := fun f ↦ liftHom f
        map_id i := by
          change liftHom (𝟙 i) = 𝟙 (includeRight.{u}.obj (Gobj i))
          dsimp [liftHom]
          rw [F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        map_comp f g := by
          change liftHom (f ≫ g) = liftHom f ≫ liftHom g
          dsimp [liftHom]
          simp only [F.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
    exact ⟨G, CategoryTheory.Functor.ext hGobj (fun _ _ _ ↦ rfl)⟩

private def cylinderSubcomplex (P : ObjectProperty Cylinder.{u}) : (nerve Cylinder.{u}).Subcomplex :=
  fullSubcategory _ fun x ↦ P ((HomotopyCategory.objEquiv x).obj 0)

private theorem mem_cylinderSubcomplex (P : ObjectProperty Cylinder.{u}) {n : SimplexCategoryᵒᵖ}
    (x : (nerve Cylinder.{u}).obj n) :
    x ∈ (cylinderSubcomplex P).obj n ↔ ∀ i, P (x.obj i) := by
  rw [cylinderSubcomplex, mem_fullSubcategory_obj]
  constructor
  · intro h i
    exact h (SimplexCategory.const ⦋0⦌ n.unop i)
  · intro h v
    exact h (v.toOrderHom 0)

/-- The actual right Kan domain in the nerve is the union used by the printed gluing step. -/
private theorem cylinderRightKanDomain_eq_union :
    cylinderSubcomplex inRightKanDomain.{u} =
      cylinderSubcomplex inNullBlock.{u} ⊔ Subcomplex.range (nerveMap includeRight.{u}) := by
  ext n x
  change x ∈ (cylinderSubcomplex inRightKanDomain.{u}).obj n ↔
    x ∈ (cylinderSubcomplex inNullBlock.{u}).obj n ∨
      x ∈ (Subcomplex.range (nerveMap includeRight.{u})).obj n
  rw [mem_cylinderSubcomplex, mem_cylinderSubcomplex]
  constructor
  · intro h
    rcases cylinderDiagram_inNull_or_right x h with h | ⟨G, hG⟩
    · exact Or.inl h
    · exact Or.inr ⟨G, hG⟩
  · rintro (h | ⟨G, rfl⟩) i
    · exact inNullBlock_le_inRightKanDomain _ (h i)
    · trivial

end HABook

namespace HABook

open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpaceRestriction)

private def cylinderBase : nerve Cylinder.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (retract.{u} ⋙ Under.forget _)

private abbrev nullCylinder :=
  cylinderSubcomplex inNullBlock.{u}

private abbrev rightCylinder :=
  Subcomplex.range (nerveMap includeRight.{u})

private abbrev kanCylinder :=
  cylinderSubcomplex inRightKanDomain.{u}

private theorem cylinderGluing :
    Subcomplex.BicartSq (nullCylinder.{u} ⊓ rightCylinder.{u})
      nullCylinder.{u} rightCylinder.{u} kanCylinder.{u} :=
  ⟨cylinderRightKanDomain_eq_union.symm, rfl⟩

/-- The section-space pullback before imposing the vertex conditions (i′)–(iii′). -/
private theorem cylinderSectionGluing {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    let sq := cylinderGluing.{u}.isPushout
    let G := kanCylinder.{u}.ι ≫ cylinderBase.{u}
    let j := Subcomplex.homOfLE cylinderGluing.{u}.le₂₄
    let b := Subcomplex.homOfLE cylinderGluing.{u}.le₃₄
    let a := Subcomplex.homOfLE cylinderGluing.{u}.le₁₂
    let i := Subcomplex.homOfLE cylinderGluing.{u}.le₁₃
    IsPullback (sectionSpaceRestriction j p G) (sectionSpaceRestriction b p G)
      (sectionSpaceRestriction a p (j ≫ G))
      (sectionSpaceRestriction i p (b ≫ G) ≫ eqToHom (by rw [sq.w_assoc])) :=
  isPullback_sectionSpaceRestriction_of_isPushout cylinderGluing.{u}.isPushout p _

/-- The inclusion of I′′ as the given full subcategory of I, used for the pointwise right Kan step. -/
private def kanCylinderObjects : ObjectProperty (nerve Cylinder.{u}).HomotopyCategory :=
  fun x ↦ inRightKanDomain.{u} ((HomotopyCategory.objEquiv x).obj 0)

/-- HTT 4.3.2.15 on the opposites of the actual I′′ ↪ I and base diagram. -/
private theorem cylinderOppositeKanRestriction {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    trivialKanFibrations (pointwiseRestriction (oppositeObjectProperty kanCylinderObjects.{u})
      (opFunctor.map p) (opFunctor.map cylinderBase.{u})) := by
  have : (nerve Cylinder.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : FinitePointed.nerve.{u}.op.Quasicategory := HigherToposTheory.quasicategory_op
  exact trivialKanFibrations_pointwiseRestriction _ _ _
    ((categoricalFibrations_op_iff p).2 (Operad.HasInertLifts.categoricalFibrations hp.1))

/-- A right Kan extension of the specified I′′ diagram, over the same base, is exactly
the extension computed by the outgoing relative comma limits in step (a). -/
private theorem cylinderRelativeRightKanExtension_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C) (hF₀ : F₀ ≫ p = kanCylinder.{u}.ι ≫ cylinderBase.{u}) :
    (∃ F, IsPointwiseRelativeRightKanExtension kanCylinderObjects.{u} F₀ p cylinderBase.{u} F) ↔
      HasRelativeCommaLimits kanCylinderObjects.{u} F₀ p cylinderBase.{u} :=
  exists_pointwiseRelativeRightKanExtension_iff kanCylinderObjects.{u} F₀ p cylinderBase.{u}
    (Operad.HasInertLifts.categoricalFibrations hp.1) hF₀

end HABook

namespace HABook

open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge
  squareBottomEdge)

/-- The inert map β used in J₂ removes exactly the distinguished ordinary point. -/
private noncomputable def dropPoint {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    FinitePointed.obj.{u} (n + 1) ⟶ FinitePointed.obj.{u} n :=
  ⟨fun x ↦ match x with
    | none => none
    | some j => if h : j = i then none
        else some ⟨(Fin.exists_succAbove_eq (fun h' ↦ h (ULift.ext h'))).choose⟩, rfl⟩

private theorem dropPoint_preimage {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (j : ULift.{u} (Fin n)) (x : Option (ULift.{u} (Fin (n + 1)))) :
    (dropPoint i).toFun x = some j ↔ x = some ⟨i.down.succAbove j.down⟩ := by
  classical
  cases x with
  | none => simp [dropPoint]
  | some x =>
    change (if h : x = i then none else
        some ⟨(Fin.exists_succAbove_eq (fun h' ↦ h (ULift.ext h'))).choose⟩) = some j ↔
      some x = some ⟨i.down.succAbove j.down⟩
    split_ifs with h
    · subst x
      have hn : (i : ULift (Fin (n + 1))) ≠ ⟨i.down.succAbove j.down⟩ :=
        fun e ↦ Fin.succAbove_ne _ _ (congrArg ULift.down e).symm
      simp [hn]
    · let k := (Fin.exists_succAbove_eq (fun h' ↦ h (ULift.ext h'))).choose
      have hk := (Fin.exists_succAbove_eq (fun h' ↦ h (ULift.ext h'))).choose_spec
      constructor
      · intro hkj
        have eq : k = j.down := congrArg ULift.down (Option.some.inj hkj)
        exact congrArg some (ULift.ext (hk.symm.trans (congrArg i.down.succAbove eq)))
      · intro hx
        have eq : x.down = i.down.succAbove j.down := congrArg ULift.down (Option.some.inj hx)
        have hkj := Fin.succAbove_right_injective (hk.trans eq)
        exact congrArg some (ULift.ext hkj)

private def toNull (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj.{u} 0 :=
  ⟨fun _ ↦ none, rfl⟩

/-- The base square of the cone on J₂. -/
private theorem j2_decomposition {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    isInertDecompSquare (finStarRho _ i) (dropPoint i)
      (toNull (FinitePointed.obj.{u} 1)) (toNull (FinitePointed.obj.{u} n)) := by
  classical
  refine ⟨rfl, FinitePointed.isInert_ρ _ _, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨_, (dropPoint_preimage i j _).2 rfl, fun x hx ↦ (dropPoint_preimage i j x).1 hx⟩
  · exact fun j ↦ Fin.elim0 j.down
  · exact fun j ↦ Fin.elim0 j.down
  · intro j
    by_cases hj : j = i
    · subst j
      have hd : (dropPoint i).toFun (some i) = none := by simp [dropPoint]
      have hr : (finStarRho _ i).toFun (some i) ≠ none := by
        dsimp only [finStarRho]
        rw [ite_eq_left rfl]
        exact Option.some_ne_none _
      exact ⟨Or.inr hr, fun hn _ ↦ (hn hd).elim⟩
    · have hr : (finStarRho _ i).toFun (some j) = none := by
        dsimp only [finStarRho]
        rw [ite_eq_right (fun h ↦ hj (Option.some.inj h))]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h' ↦ hj (ULift.ext h'))
      have hd := (dropPoint_preimage i ⟨k⟩ (some j)).2 (congrArg some (ULift.ext hk.symm))
      exact ⟨Or.inl (hd ▸ Option.some_ne_none _), fun _ hn ↦ (hn hr).elim⟩

private noncomputable def j2BaseSquare {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  finStarSquare (finStarRho _ i) (dropPoint i) (toNull _) (toNull _) (j2_decomposition i).1

open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory.SliceClassification (exists_square_of_comp_eq)

private theorem j2_pushout {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    FinitePointed.IsInertPushoutSquare (finStarRho _ i) (dropPoint i)
      (toNull (FinitePointed.obj.{u} 1)) (toNull (FinitePointed.obj.{u} n)) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := j2_decomposition i
  exact ⟨h₀, h₁, h₂, h₃, h₄, fun j ↦
    ⟨(h₅ j).1.symm, fun a b ↦ (h₅ j).2 b a⟩⟩

private theorem j2_sides {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    IsSquareOf (finStarRho _ i) (dropPoint i) (toNull _) (toNull _) (j2BaseSquare i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · have e : j = 0 := Nat.lt_one_iff.1 hj
      subst j
      rfl

/-- HA 2.3.2.5 recognizes a coCartesian completion over the marked decomposition. -/
private theorem j2_relativeLimit
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
    (hp : isInfinityOperad C p) {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (d : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hd : d ≫ p = j2BaseSquare i)
    (hu : IsCocartesianEdge p (squareTopEdge d))
    (hv : IsCocartesianEdge p (squareLeftEdge d))
    (hw : IsCocartesianEdge p (squareRightEdge d))
    (hz : IsCocartesianEdge p (squareBottomEdge d)) :
    IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ d) := by
  obtain ⟨⟨_, hg⟩, _⟩ := (operadIffGeneralizedContractibleZero C p).2 ⟨inferInstance, hp⟩
  exact hg.2.2 _ _ _ _ _ _ _ _ (j2_pushout i) _ d (j2_sides i) hd hu hv hw hz

/-- Complete the prescribed J₂ diagram without changing its restriction or its base. -/
private theorem j2_completion
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
    (hp : isInfinityOperad C p) {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (t : (Λ[2, 2] : SSet.{u}) ⟶ C) (ht : t ≫ p = bookCospanInSquare ≫ j2BaseSquare i)
    (hr : IsCocartesianEdge p (horn₂₂.ι₀₂ ≫ t))
    (hs : IsCocartesianEdge p (horn₂₂.ι₁₂ ≫ t)) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, σ ≫ p = j2BaseSquare i ∧
      bookCospanInSquare ≫ σ = t ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsCocartesianEdge p (e ≫ σ)) ∧
      IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ σ) := by
  obtain ⟨d, hd⟩ := Quasicategories.exists_edge_yonedaEquiv_symm (horn₂₂.ι₀₂ ≫ t) rfl rfl
  obtain ⟨e, he⟩ := Quasicategories.exists_edge_yonedaEquiv_symm (horn₂₂.ι₁₂ ≫ t) rfl
    (congrArg (t.app _) ι₀₂_app_one.symm)
  have hd' : IsCocartesianLift p d (toNull (FinitePointed.obj 1)) := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff d _).1 ?_, hd.symm ▸ hr⟩
    rw [hd, Category.assoc, ht, reassoc_of% bookCospanInSquare_first]
    exact (j2_sides i).2.2.1
  have he' : IsCocartesianLift p e (toNull (FinitePointed.obj n)) := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff e _).1 ?_, he.symm ▸ hs⟩
    rw [he, Category.assoc, ht, reassoc_of% bookCospanInSquare_second]
    exact (j2_sides i).2.2.2
  obtain ⟨x, a, b, c, ha, hb, ⟨τ⟩, ⟨τ'⟩⟩ :=
    IsInfinityOperad.hasInertSquareExtensions (q := p) hp _ _ _ _ _ _ _ _
      (j2_pushout i) _ _ _ d e hd' he'
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq a b d e
    ((HomotopyCategory.homMk_comp_homMk τ).trans (HomotopyCategory.homMk_comp_homMk τ').symm)
  have hbase : σ ≫ p = j2BaseSquare i :=
    ((isSquareOf_comp_iff hσ).2 ⟨ha.1, hb.1, hd'.1, he'.1⟩).eq (j2_sides i)
  refine ⟨σ, hbase, ?_, ?_⟩
  · apply horn₂₂.isPushout.hom_ext
    · rw [reassoc_of% bookCospanInSquare_first]
      exact hσ.bottom.symm.trans hd
    · rw [reassoc_of% bookCospanInSquare_second]
      exact hσ.right.symm.trans he
  · have h := isCocartesianEdge_square hσ ha.2 hb.2 hd'.2 he'.2
    exact ⟨h, j2_relativeLimit hp i σ hbase (h _) (h _) (h _) (h _)⟩

end HABook

namespace HABook

private def rightAtOne : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ PhiDomain.{u} where
  obj x := (x, ULift.up 1)
  map f := (f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The overlap with the null block uses the reviewed level-one inclusion of the base. -/
private theorem rightAtOne_nerve :
    deltaOpInclOne.{u} ≫ (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
      (nerveProdIso _ _).inv = nerveMap rightAtOne.{u} := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · rfl
  · apply CategoryTheory.Prod.hom_ext
    · change x.map' i (i + 1) (Nat.le_succ _) hi =
        𝟙 _ ≫ x.map' i (i + 1) (Nat.le_succ _) hi ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
private theorem rightDiagram_atOne {n : ℕ} (G : ComposableArrows PhiDomain.{u} n)
    (hG : ∀ j, (G.obj j).2.down = 1) :
    G ⋙ CategoryTheory.Prod.fst _ _ ⋙ rightAtOne.{u} = G := by
  have h (x) : (G ⋙ CategoryTheory.Prod.fst _ _ ⋙ rightAtOne.{u}).obj x = G.obj x :=
    Prod.ext rfl (ULift.ext (hG x).symm)
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  apply CategoryTheory.Prod.hom_ext
  · change (G.map f).1 = ((eqToHom (h x)) ≫ G.map f ≫ eqToHom (h y).symm).1
    simp only [CategoryTheory.prod_comp_fst, CategoryTheory.eqToHom_fst, eqToHom_refl, Category.id_comp, Category.comp_id]
  · exact Subsingleton.elim _ _

private theorem cylinderBlockIntersection :
    nullCylinder.{u} ⊓ rightCylinder.{u} =
      Subcomplex.range (nerveMap (rightAtOne.{u} ⋙ includeRight.{u})) := by
  ext n x
  change (x ∈ nullCylinder.{u}.obj n ∧ x ∈ rightCylinder.{u}.obj n) ↔ _
  constructor
  · rintro ⟨h, G, rfl⟩
    have hg := (mem_cylinderSubcomplex inNullBlock.{u} _).1 h
    refine ⟨G ⋙ CategoryTheory.Prod.fst _ _, ?_⟩
    change ((G ⋙ CategoryTheory.Prod.fst _ _) ⋙ rightAtOne.{u}) ⋙ includeRight.{u} =
      G ⋙ includeRight.{u}
    exact congrArg (· ⋙ includeRight.{u}) (rightDiagram_atOne G hg)
  · rintro ⟨G, rfl⟩
    exact ⟨(mem_cylinderSubcomplex inNullBlock.{u} _).2 (fun _ ↦ rfl),
      ⟨G ⋙ rightAtOne.{u}, rfl⟩⟩

end HABook

namespace HABook

open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet.JoinPrism
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv_comp_parameter boundaryLastVertex)

private theorem j2_final {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} [InnerFibration p]
    {g : simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (x : (sectionSpace p g) _⦋0⦌)
    (hx : IsRelativeLimitDiagram p (overVertexMap g p x)) :
    IsRelativelyFinal (sectionSpaceRestrictTo p (simplicialJoinInr Δ[0] Λ[2, 2])
      (g := g) rfl) x := by
  intro n a s hw ha
  let D : SSet.{u} := Λ[2, 2]
  let J := simplicialJoin Δ[0] D
  let i : D ⟶ J := simplicialJoinInr Δ[0] D
  let f := sectionSpaceHomEquiv p g _ a
  let t := sectionSpaceHomEquiv p (i ≫ g) _ s
  have hb : i ▷ _ ≫ f.val = D ◁ (∂Δ[n+1]).ι ≫ t.val := by
    rw [← sectionSpaceHomEquiv_restrictTo p i (g := g) rfl a, hw,
      sectionSpaceHomEquiv_comp_parameter]
  have hl : IsRelativeLimitDiagram p
      (lift (𝟙 J) (SSet.const (boundaryLast n.succ_pos)) ≫ f.val) := by
    subst x
    have eq : lift (𝟙 J) (SSet.const (boundaryLast n.succ_pos)) ≫ f.val =
        overVertexMap g p (a.app _ (boundaryLastVertex n)) := by
      let v := stdSimplex.isTerminalObj₀.from J
      change _ = lift (𝟙 J) v ≫ (sectionSpaceHomEquiv p g Δ[0]
        (SSet.yonedaEquiv.symm (a.app _ (boundaryLastVertex n)))).val
      rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_parameter,
        SSet.yonedaEquiv_symm_zero, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]
      rfl
    exact eq.symm ▸ hx
  obtain ⟨l, hl', h₁, h₂⟩ := fill_cone D (n+1) n.succ_pos p (fst _ _ ≫ g) f.val t.val
    (by rw [f.property, whiskerLeft_fst_assoc]) (by rw [t.property, whiskerRight_fst_assoc]) hb hl
  refine ⟨(sectionSpaceHomEquiv p g _).symm ⟨l, hl'⟩, ?_, ?_⟩
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    exact h₁
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_restrictTo, Equiv.apply_symm_apply]
    exact h₂

private theorem j2_compare {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    {F G : simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ C}
    (hF : IsRelativeLimitDiagram p F) (hG : IsRelativeLimitDiagram p G)
    (hb : G ≫ p = F ≫ p)
    (ht : simplicialJoinInr Δ[0] Λ[2, 2] ≫ F = simplicialJoinInr Δ[0] Λ[2, 2] ≫ G)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u})) :
    IsCocartesianEdge p (e ≫ F) ↔ IsCocartesianEdge p (e ≫ G) := by
  let g := F ≫ p
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})
  let R := sectionSpaceRestrictTo p i (g := g) rfl
  let E := overMappingSpaceVertexEquiv (Over.mk g) (Over.mk p)
  let x := E.symm (Over.homMk F rfl)
  let y := E.symm (Over.homMk G hb)
  have hx : (E x).left = F := by rw [show x = _ from rfl, E.apply_symm_apply]; rfl
  have hy : (E y).left = G := by rw [show y = _ from rfl, E.apply_symm_apply]; rfl
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (sectionSpace p g).Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  have : (sectionSpace p (i ≫ g)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  have : Mono i := mono_simplicialLeftConeDiagram Λ[2, 2]
  have : InnerFibration R := ((quasicategoryIsofibrations_iff R).1
    (categoricalFibrations_le_quasicategoryIsofibrations R
      (categoricalFibrations_sectionSpaceRestrictTo
        (Operad.HasInertLifts.categoricalFibrations hp.1) i rfl))).1
  have hxy : R.app (op ⦋0⦌) x = R.app (op ⦋0⦌) y := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    apply sectionSpace_hom_ext
    unfold R
    rw [sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_restrictTo]
    have repr (z : Over.mk g ⟶ Over.mk p) :
        (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm (E.symm z))).val =
          fst _ _ ≫ z.left := by
      change (sectionSpaceHomEquiv p g Δ[0] (SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv ((sectionSpaceHomEquiv p g Δ[0]).symm _)))).val = _
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl
    unfold x y
    rw [repr, repr]
    change i ▷ Δ[0] ≫ fst (simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u})) Δ[0] ≫ F =
      i ▷ Δ[0] ≫ fst (simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u})) Δ[0] ≫ G
    rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) ht
  have fx : IsRelativelyFinal R x := j2_final (p := p) (g := g) x (by change IsRelativeLimitDiagram p (E x).left; rwa [hx])
  have fy : IsRelativelyFinal R y := j2_final (p := p) (g := g) y (by change IsRelativeLimitDiagram p (E y).left; rwa [hy])
  obtain ⟨k, -, hk⟩ := fx.exists_invStruct fy hxy
  have : IsIso (HomotopyCategory.homMk k) := (isIso_homMk_iff_nonempty_invStruct k).2 hk
  have : (Over.mk p).left.Quasicategory := ‹C.Quasicategory›
  have : (overMappingSpace (Over.mk g) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (X := Over.mk g) (Y := Over.mk p)
    (F := x) (G := y) (asIso (HomotopyCategory.homMk k))
  rw [← hx, ← hy]
  exact isCocartesianEdge_comp_iff_of_homotopy H hH e

end HABook

namespace HABook

open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge
  squareBottomEdge)

/-- Conditions (∗) and (∗′) on p. 597 agree for the prescribed J₂ square. -/
private theorem j2_relativeLimit_iff
    {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
    (hp : isInfinityOperad C p) {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (d : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hd : d ≫ p = j2BaseSquare i)
    (hw : IsCocartesianEdge p (squareRightEdge d))
    (hz : IsCocartesianEdge p (squareBottomEdge d)) :
    IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ d) ↔
      IsCocartesianEdge p (squareTopEdge d) ∧ IsCocartesianEdge p (squareLeftEdge d) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ j2_relativeLimit hp i d hd hu hv hw hz⟩
  obtain ⟨σ, hσ, ht, he, hl⟩ := j2_completion hp i (bookCospanInSquare ≫ d)
    (by rw [Category.assoc, hd])
    (by rw [reassoc_of% bookCospanInSquare_first]; exact hw)
    (by rw [reassoc_of% bookCospanInSquare_second]; exact hz)
  have H (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsCocartesianEdge p (e ≫ d) := by
    let E := horn22LeftConeIsoSquare.{u}
    have hb : (E.hom ≫ σ) ≫ p = (E.hom ≫ d) ≫ p := by
      rw [Category.assoc, Category.assoc, hσ, hd]
    have hr : simplicialJoinInr Δ[0] Λ[2, 2] ≫ E.hom ≫ d =
        simplicialJoinInr Δ[0] Λ[2, 2] ≫ E.hom ≫ σ := by
      rw [← Category.assoc, ← Category.assoc]
      unfold E
      rw [HigherAlgebra.Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom]
      exact ht.symm
    have comp := j2_compare hp h hl hb hr (e ≫ E.inv)
    change IsCocartesianEdge p ((e ≫ E.inv) ≫ E.hom ≫ d) ↔
      IsCocartesianEdge p ((e ≫ E.inv) ≫ E.hom ≫ σ) at comp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at comp
    exact comp.2 (he e)
  exact ⟨H _, H _⟩

end HABook

namespace HABook

open HigherAlgebra.Quasicategory CartesianMonoidalCategory

private abbrev KanDomain := inRightKanDomain.{u}.FullSubcategory

private def kanLeft : nullUnderOne.{u}.FullSubcategory ⥤ KanDomain.{u} where
  obj x := ⟨includeLeft.obj x.obj, x.property⟩
  map f := ObjectProperty.homMk (includeLeft.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

private def kanRight : PhiDomain.{u} ⥤ KanDomain.{u} where
  obj x := ⟨includeRight.obj x, trivial⟩
  map f := ObjectProperty.homMk (includeRight.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

private def zeroAt (j : Fin 2) : PhiDomain.{u} :=
  (AsSmall.up.obj (op ⦋0⦌), ULift.up j)

private def zeroVertical : kanRight.{u}.obj (zeroAt 0) ⟶ kanRight.obj (zeroAt 1) :=
  kanRight.map (𝟙 _, homOfLE (by decide))

private def zeroNull : nullUnderOne.{u}.FullSubcategory :=
  ⟨phi.obj (zeroAt 1), retract_phi_isNull rfl⟩

private def zeroCounit : kanLeft.{u}.obj zeroNull ⟶ kanRight.obj (zeroAt 1) :=
  ObjectProperty.homMk (includeLeftAdjunction.counit.app (includeRight.obj (zeroAt 1)))

private def zeroDrop (n : ℕ) : nullUnderOneSection.{u}.obj (FinitePointed.obj n) ⟶ zeroNull :=
  ObjectProperty.homMk (Under.homMk (toNull _) (by
    apply Pointed.Hom.ext
    exact funext fun i ↦ (zeroNull.property i).symm))

private def kanBase := nerveMap (inRightKanDomain.{u}.ι ⋙ retract ⋙ Under.forget _)

private def kanRightChart := (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
  (nerveProdIso _ _).inv ≫ nerveMap kanRight.{u}

private theorem zeroVertical_chart :
    lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
      SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋0⦌)) : deltaOpNerve.{u} _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ kanRightChart = nerveEdge zeroVertical := by
  apply SSet.yonedaEquiv.injective
  rw [show SSet.yonedaEquiv (nerveEdge zeroVertical.{u}) = ComposableArrows.mk₁ zeroVertical by
    exact Equiv.apply_symm_apply _ _]
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    rfl

private def zeroBottom (n : ℕ) := kanLeft.{u}.map (zeroDrop n) ≫ zeroCounit

private theorem zeroMeet (n : ℕ) :
    (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge zeroVertical =
      stdSimplex.δ 0 ≫ nerveEdge (zeroBottom n) :=
  (nerve.edgeMk zeroVertical).δ_zero_yonedaEquiv_symm.trans
    (nerve.edgeMk (zeroBottom n)).δ_zero_yonedaEquiv_symm.symm

private noncomputable def j2Horn (n : ℕ) : (Λ[2, 2] : SSet.{u}) ⟶ nerve KanDomain.{u} :=
  horn₂₂.isPushout.desc (nerveEdge zeroVertical) (nerveEdge (zeroBottom n)) (zeroMeet n)

private theorem zero_unique (x : Option (ULift.{u} (Fin 0))) : x = none := by
  cases x with
  | none => rfl
  | some j => exact Fin.elim0 j.down

private theorem j2Horn_base {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    j2Horn n ≫ kanBase = bookCospanInSquare ≫ j2BaseSquare i := by
  apply horn₂₂.isPushout.hom_ext
  · rw [reassoc_of% bookCospanInSquare_first]
    have h : horn₂₂.ι₀₂ ≫ j2Horn.{u} n = nerveEdge zeroVertical :=
      horn₂₂.isPushout.inl_desc _ _ _
    rw [← Category.assoc, h, kanBase, nerveEdge_comp_nerveMap]
    refine Eq.trans ?_ (j2_sides i).2.2.1.symm
    apply congrArg (fun f : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 0 ↦ nerveEdge f)
    apply Pointed.Hom.ext
    funext x
    exact zero_unique _
  · rw [reassoc_of% bookCospanInSquare_second]
    have h : horn₂₂.ι₁₂ ≫ j2Horn.{u} n = nerveEdge (zeroBottom n) :=
      horn₂₂.isPushout.inr_desc _ _ _
    rw [← Category.assoc, h, kanBase, nerveEdge_comp_nerveMap]
    refine Eq.trans ?_ (j2_sides i).2.2.2.symm
    apply congrArg (fun f : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 0 ↦ nerveEdge f)
    apply Pointed.Hom.ext
    funext x
    exact zero_unique _

variable {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
  (F : nerve KanDomain.{u} ⟶ C)

omit [C.Quasicategory] in
private theorem kanComposite {K : Type u} [SmallCategory K] (F : nerve K ⟶ C)
    [InnerFibration p] {x y z : K} (f : x ⟶ y) (g : y ⟶ z)
    (hf : IsCocartesianEdge p (nerveEdge f ≫ F))
    (hg : IsCocartesianEdge p (nerveEdge g ≫ F)) :
    IsCocartesianEdge p (nerveEdge (f ≫ g) ≫ F) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  have rep {a b : K} (k : a ⟶ b) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map F).edge = nerveEdge k ≫ F :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [← rep] at hf hg ⊢
  exact (isCocartesianEdge_iff_of_compStruct (τ.map F) hf).1 hg

private theorem zeroBottom_cocartesian [InnerFibration p]
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ F =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (nerveEdge zeroCounit ≫ F)))))
    (n : ℕ) : IsCocartesianEdge p (nerveEdge (zeroBottom n) ≫ F) := by
  have h : isOperadMap (𝟙 _) p (overVertexMap (𝟙 _) p A.val) := prop_fullSubcategory A
  have ha : isOperadMap (𝟙 _) p (nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ F) := by rw [hA]; exact h
  let e := nerveEdge (zeroDrop.{u} n)
  have he : isInertEdge (𝟙 _) (e ≫ nerveNullUnderOneIso.hom) := by
    refine ⟨⟨_, _, toNull (FinitePointed.obj n), ?_, fun j ↦ Fin.elim0 j.down⟩, ?_⟩
    · rw [Category.comp_id]
      exact nerveEdge_comp_nerveMap nullUnderOneForget (zeroDrop n)
    · exact (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
        fun _ {_ c} sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩
  have hh := (ha.2 _ he).2
  rw [Category.assoc, Iso.hom_inv_id_assoc] at hh
  unfold e at hh
  rw [← Category.assoc, nerveEdge_comp_nerveMap] at hh
  have hc := isCocartesianEdge_of_isIso_homMk p (Edge.mk' (SSet.yonedaEquiv (nerveEdge zeroCounit ≫ F)))
  change IsCocartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (nerveEdge zeroCounit ≫ F))) at hc
  rw [Equiv.symm_apply_apply] at hc
  exact kanComposite F (kanLeft.map (zeroDrop n)) zeroCounit hh hc


/-- The right and bottom edges of the restricted diagram are coCartesian by
(iii′) at [0], and by (i′) followed by (ii′) at [0], respectively. -/
private theorem j2_restriction (hp : isInfinityOperad C p) (hF : F ≫ p = kanBase)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ F =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (nerveEdge zeroCounit ≫ F)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ F = overVertexMap γProj p M.val)
    {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, σ ≫ p = j2BaseSquare i ∧
      bookCospanInSquare ≫ σ = j2Horn n ≫ F ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], IsCocartesianEdge p (e ≫ σ)) ∧
      HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram p
        (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  refine j2_completion hp i _ (by rw [Category.assoc, hF, j2Horn_base i]) ?_ ?_
  · have h : horn₂₂.ι₀₂ ≫ j2Horn.{u} n = nerveEdge zeroVertical :=
      horn₂₂.isPushout.inl_desc _ _ _
    rw [← Category.assoc, h, ← zeroVertical_chart, Category.assoc, hM]
    exact ((prop_fullSubcategory M).2.2 0).2
  · have h : horn₂₂.ι₁₂ ≫ j2Horn.{u} n = nerveEdge (zeroBottom n) :=
      horn₂₂.isPushout.inr_desc _ _ _
    rw [← Category.assoc, h]
    exact zeroBottom_cocartesian F A hA hε n

end HABook

namespace HABook

open HigherAlgebra.Quasicategory HigherAlgebra.Nerve HigherAlgebra.Limits
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SliceClassification (exists_square_of_comp_eq)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge)

private noncomputable def domainChart : nerve KanDomain.{u} ⟶ (kanCylinder.{u} : SSet.{u}) :=
  nerveToFullSubcategory kanCylinderObjects

private theorem domainChart_comp :
    domainChart.{u} ≫ kanCylinder.ι = nerveMap inRightKanDomain.ι :=
  nerveToFullSubcategory_ι (P := kanCylinderObjects)

private theorem domainChart_base :
    domainChart.{u} ≫ kanCylinder.ι ≫ cylinderBase = kanBase := by
  rw [← Category.assoc, domainChart_comp]
  rfl

private def marked {n : ℕ} (i : ULift.{u} (Fin (n+1))) : I₀.{u} :=
  Under.mk (Y := FinitePointed.obj (n+1)) ⟨fun x ↦ x.map fun _ ↦ i, rfl⟩

private theorem marked_outside {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    ¬ inRightKanDomain (includeLeft.obj (marked i)) :=
  fun h ↦ Option.some_ne_none i (h (some ⟨0⟩))

private def j2Top {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    includeLeft.obj (marked i) ⟶ includeRight.obj (zeroAt 0) := by
  change marked i ⟶ phi.obj (zeroAt 0)
  refine Under.homMk (finStarRho _ i) ?_
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some j =>
    have hj : j = ⟨Fin.last 0⟩ := Subsingleton.elim _ _
    subst j
    change (finStarRho _ i).toFun (some i) = (cutFun (lastJump 0) (Fin.last 0)).map ULift.up
    rw [cutFun_lastJump]
    dsimp only [finStarRho]
    rw [ite_eq_left rfl]
    rfl

private noncomputable def j2Left {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    includeLeft.obj (marked i) ⟶ (kanLeft.obj (nullUnderOneSection.obj (FinitePointed.obj n))).obj :=
  includeLeft.map (Under.homMk (dropPoint i) (by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some j =>
      change (dropPoint i).toFun (some i) = none
      simp [dropPoint]))

private theorem j2_comm {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    j2Top i ≫ inRightKanDomain.ι.map zeroVertical =
      j2Left i ≫ inRightKanDomain.ι.map (zeroBottom n) := by
  change (_ : marked i ⟶ phi.obj (zeroAt 1)) = _
  apply Under.UnderMorphism.ext
  apply Pointed.Hom.ext
  exact funext fun x ↦ (zero_unique _).trans (zero_unique _).symm

private theorem j2_index_square {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    ∃ d : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Cylinder.{u},
      squareTopEdge d = nerveEdge (j2Top i) ∧ squareLeftEdge d = nerveEdge (j2Left i) ∧
      bookCospanInSquare ≫ d = j2Horn n ≫ nerveMap inRightKanDomain.ι ∧
      d ≫ cylinderBase = j2BaseSquare i := by
  let f := j2Top i
  let g := j2Left i
  let h := inRightKanDomain.{u}.ι.map zeroVertical
  let k := inRightKanDomain.{u}.ι.map (zeroBottom n)
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f h (g ≫ k)).2 (j2_comm i)
  obtain ⟨τ'⟩ := (nerve.nonempty_compStruct_iff g k (g ≫ k)).2 rfl
  obtain ⟨d, hd⟩ := exists_square_of_comp_eq (nerve.edgeMk f) (nerve.edgeMk g)
    (nerve.edgeMk h) (nerve.edgeMk k)
    ((HomotopyCategory.homMk_comp_homMk τ).trans (HomotopyCategory.homMk_comp_homMk τ').symm)
  refine ⟨d, hd.left.symm, hd.top.symm, ?_, ?_⟩
  · apply horn₂₂.isPushout.hom_ext
    · have w : horn₂₂.ι₀₂ ≫ j2Horn.{u} n = nerveEdge zeroVertical :=
        horn₂₂.isPushout.inl_desc _ _ _
      rw [reassoc_of% bookCospanInSquare_first, ← Category.assoc, w, nerveEdge_comp_nerveMap]
      exact hd.bottom.symm
    · have w : horn₂₂.ι₁₂ ≫ j2Horn.{u} n = nerveEdge (zeroBottom n) :=
        horn₂₂.isPushout.inr_desc _ _ _
      rw [reassoc_of% bookCospanInSquare_second, ← Category.assoc, w, nerveEdge_comp_nerveMap]
      exact hd.right.symm
  · apply HigherAlgebra.Operad.IsSquareOf.eq _ (j2_sides i)
    apply (HigherAlgebra.Operad.isSquareOf_comp_iff hd).2
    have over {x y : Cylinder.{u}} (a : x ⟶ y) :
        EdgeOver cylinderBase (nerve.edgeMk a) ((retract ⋙ Under.forget _).map a) :=
      (Operad.symm_edge_comp_eq_nerveEdge_iff _ _).1
        (nerveEdge_comp_nerveMap (retract ⋙ Under.forget _) a)
    refine ⟨over f, over g, ?_, ?_⟩
    · have eq : (retract ⋙ Under.forget _).map h = toNull (FinitePointed.obj 1) :=
        Pointed.Hom.ext (funext fun _ ↦ zero_unique _)
      exact eq ▸ over h
    · have eq : (retract ⋙ Under.forget _).map k = toNull (FinitePointed.obj n) :=
        Pointed.Hom.ext (funext fun _ ↦ zero_unique _)
      exact eq ▸ over k

private theorem j2_comma {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    let x := nerveVertex (includeLeft.obj (marked i))
    ∃ s : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink kanCylinderObjects x,
      s ≫ rightCommaTarget kanCylinderObjects x = j2Horn n ≫ domainChart ∧
      simplicialLeftConeFunctor.map s ≫ rightCommaCone kanCylinderObjects x ≫ cylinderBase =
        horn22LeftConeIsoSquare.hom ≫ j2BaseSquare i := by
  intro x
  obtain ⟨d, htop, -, ht, hb⟩ := j2_index_square i
  have h₁ : simplicialLeftConePoint.app _ ≫ horn22LeftConeIsoSquare.hom ≫ d = SSet.const x := by
    change simplicialJoinInl Δ[0] Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ d = _
    erw [← Category.assoc, ← δ_one_leftConeEdge horn22LeftConeIsoSquare.hom
      (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)), leftConeEdge_horn22LeftConeIsoSquare_top,
      Category.assoc]
    exact (congrArg (stdSimplex.δ 1 ≫ ·) htop).trans (δ_one_nerveEdge _)
  have h₂ : simplicialLeftConeDiagram.app _ ≫ horn22LeftConeIsoSquare.hom ≫ d =
      (j2Horn n ≫ domainChart) ≫ kanCylinder.ι := by
    change simplicialJoinInr Δ[0] Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ d = _
    rw [← Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare_hom, ht, Category.assoc,
      domainChart_comp]
  obtain ⟨s, hs, hs'⟩ := exists_map_comp_rightCommaCone (T := kanCylinderObjects) _ _ h₁ h₂
  exact ⟨s, hs', by rw [← Category.assoc, hs]; exact (Category.assoc _ d _).trans (congrArg (horn22LeftConeIsoSquare.hom ≫ ·) hb)⟩

private theorem outside_marked (x : OutsideVertex kanCylinderObjects.{u}) :
    ∃ (n : ℕ) (i : ULift.{u} (Fin (n+1))), x.val = nerveVertex (includeLeft.obj (marked i)) := by
  obtain ⟨x, hx⟩ := x
  have h : ¬ inRightKanDomain (x.obj 0) := hx
  obtain ⟨a, ha⟩ : ∃ a, x = nerveVertex a := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  subst x
  change ¬ inRightKanDomain a at h
  cases a with
  | inr a => exact (h trivial).elim
  | inl a =>
    obtain ⟨⟨n⟩, f, rfl⟩ := Under.mk_surjective a
    cases he : f.toFun (some ⟨0⟩) with
    | none =>
      apply False.elim
      apply h
      intro j
      cases j with
      | none => exact f.map_point
      | some j => exact (Subsingleton.elim j ⟨0⟩) ▸ he
    | some i =>
      cases n with
      | zero => exact Fin.elim0 i.down
      | succ n =>
        refine ⟨n, i, ?_⟩
        have hf : Under.mk f = marked i := by
          apply congrArg Under.mk
          apply Pointed.Hom.ext
          funext j
          cases j with
          | none => exact f.map_point
          | some j =>
            have hj : j = ⟨0⟩ := Subsingleton.elim _ _
            subst j
            exact he
        exact congrArg (fun a ↦ nerveVertex (includeLeft.obj a)) hf

/-- A relative limit over the actual restriction of the outgoing comma diagram to J₂. -/
private theorem j2_comma_limit {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F : (kanCylinder.{u} : SSet.{u}) ⟶ C) (hF : F ≫ p = kanCylinder.ι ≫ cylinderBase)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (nerveEdge zeroCounit ≫ domainChart ≫ F)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ F = overVertexMap γProj p M.val)
    (x : OutsideVertex kanCylinderObjects.{u}) :
    ∃ (s : (Λ[2, 2] : SSet.{u}) ⟶ rightCommaLink kanCylinderObjects x.val)
      (c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ C),
      simplicialLeftConeDiagram.app _ ≫ c = s ≫ rightCommaTarget kanCylinderObjects x.val ≫ F ∧
      c ≫ p = simplicialLeftConeFunctor.map s ≫ rightCommaCone kanCylinderObjects x.val ≫
        cylinderBase ∧ IsRelativeLimitDiagram p c := by
  obtain ⟨n, i, hx⟩ := outside_marked x
  rw [hx]
  obtain ⟨s, hs, hb⟩ := j2_comma i
  obtain ⟨σ, hσ, ht, -, hl⟩ := j2_restriction (domainChart ≫ F) hp
    (by rw [Category.assoc, hF, domainChart_base]) A hA hε M hM i
  refine ⟨s, horn22LeftConeIsoSquare.hom ≫ σ, ?_, ?_, hl⟩
  · change simplicialJoinInr Δ[0] Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ = _
    rw [← Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare_hom, ht]
    exact (Category.assoc _ domainChart F).symm.trans
      ((congrArg (· ≫ F) hs.symm).trans (Category.assoc s _ F))
  · exact (Category.assoc _ σ p).trans
      ((congrArg (horn22LeftConeIsoSquare.hom ≫ ·) hσ).trans hb.symm)


private theorem lcut_castSucc (n : ℕ) (j : Fin (n + 1)) :
    lcutFun (castSuccHom n) j.castSucc = some j :=
  (lcutFun_eq_some_iff _ _ _).2 ⟨le_rfl, fun _ hr ↦ hr⟩

private theorem lcut_append_old {k l : ℕ} (h : ⦋l⦌ ⟶ ⦋k⦌) (j : Fin (k + 1)) :
    lcutFun (joinLast h) j.castSucc = (lcutFun h j).map Fin.castSucc := by
  cases w : lcutFun h j with
  | none =>
    apply (lcutFun_eq_none_iff _ _).2
    refine Fin.lastCases (by rw [joinLast_last]; exact j.isLt) fun r ↦ ?_
    rw [joinLast_castSucc]
    exact (lcutFun_eq_none_iff _ _).1 w r
  | some a =>
    have ha := (lcutFun_eq_some_iff _ _ _).1 w
    apply (lcutFun_eq_some_iff _ _ _).2
    refine ⟨by rw [joinLast_castSucc]; exact ha.1, ?_⟩
    refine Fin.lastCases (fun hr ↦ ?_) fun r hr ↦ ?_
    · rw [joinLast_last] at hr
      exact (not_le.2 j.isLt hr).elim
    · rw [joinLast_castSucc] at hr
      exact ha.2 r hr

/-- Split the marked input by moving it to the appended final slot. The other
inputs keep their old values via the inclusion of the old ordinal. -/
private def splitMark {a k : ℕ} (i : Fin a) (v : Option (Fin a) → Option (Fin (k + 1))) :
    Option (Fin a) → Option (Fin (k + 2)) :=
  fun j ↦ if j = some i then some (Fin.last (k + 1)) else (v j).map Fin.castSucc

private theorem splitMark_point {a k : ℕ} (i : Fin a)
    (v : Option (Fin a) → Option (Fin (k + 1))) (hv : v none = none) :
    splitMark i v none = none := by simp [splitMark, hv]

private theorem splitMark_isolated {a k : ℕ} (i : Fin a)
    (v : Option (Fin a) → Option (Fin (k + 1))) (j : Option (Fin a)) :
    splitMark i v j = some (Fin.last (k + 1)) ↔ j = some i := by
  by_cases e : j = some i
  · simp [splitMark, e]
  · cases h : v j with
    | none => simp [splitMark, e, h]
    | some r =>
      have hn : r.castSucc ≠ Fin.last (k + 1) := ne_of_lt r.castSucc_lt_last
      simp [splitMark, e, h, hn]

private theorem splitMark_inclusion {a k : ℕ} (i : Fin a)
    (v : Option (Fin a) → Option (Fin (k + 1)))
    (hi : v (some i) = some (Fin.last k)) (j : Option (Fin a)) :
    (splitMark i v j).bind (cutFun (joinLast (castSuccHom k))) = v j := by
  by_cases e : j = some i
  · subst j
    simp [splitMark, hi, cutFun_joinLast, lcutFun_last]
  · cases h : v j with
    | none => simp [splitMark, e, h]
    | some r => simp [splitMark, e, h, cutFun_joinLast, lcut_castSucc]

private theorem splitMark_map {a k l : ℕ} (i : Fin a) (h : ⦋l⦌ ⟶ ⦋k⦌)
    (v : Option (Fin a) → Option (Fin (k + 1)))
    (w : Option (Fin a) → Option (Fin (l + 1)))
    (hw : ∀ j, (v j).bind (cutFun (joinLast h)) = w j) (j : Option (Fin a)) :
    (splitMark i v j).bind (cutFun (joinLast (joinLast h))) = splitMark i w j := by
  by_cases e : j = some i
  · subst j
    simp [splitMark, cutFun_joinLast, lcutFun_last]
  · have he := hw j
    rw [splitMark, ite_eq_right e, splitMark, ite_eq_right e, ← he]
    cases hv : v j with
    | none => rfl
    | some r =>
      change cutFun (joinLast (joinLast h)) r.castSucc =
        (cutFun (joinLast h) r).map Fin.castSucc
      rw [cutFun_joinLast, cutFun_joinLast, lcut_append_old]

/-- The split arrow still lies over the fixed level-zero target. -/
private theorem splitMark_over {a k m : ℕ} (i : Fin a) (g : ⦋m⦌ ⟶ ⦋k⦌)
    (v : Option (Fin a) → Option (Fin (k + 1)))
    (w : Option (Fin a) → Option (Fin (m + 1)))
    (hi : v (some i) = some (Fin.last k))
    (hw : ∀ j, (v j).bind (cutFun (joinLast g)) = w j) (j : Option (Fin a)) :
    (splitMark i v j).bind (cutFun (joinLast (g ≫ castSuccHom k))) = w j := by
  have cut (r : Fin (k + 2)) :
      cutFun (joinLast (g ≫ castSuccHom k)) r =
        (cutFun (joinLast (castSuccHom k)) r).bind (cutFun (joinLast g)) := by
    simp only [cutFun_joinLast, lcutFun_comp]
  simp only [cut, ← Option.bind_assoc]
  rw [splitMark_inclusion i v hi, hw]


/-- Appending a final value respects both triangles used by the comma contraction. -/
private theorem splitMark_preserves_order_triangles {k l m : ℕ}
    (h : ⦋l⦌ ⟶ ⦋k⦌) (g : ⦋m⦌ ⟶ ⦋l⦌) :
    (g ≫ castSuccHom l) ≫ joinLast h = (g ≫ h) ≫ castSuccHom k ∧
    joinLast g ≫ joinLast h = joinLast (g ≫ h) :=
  ⟨by rw [Category.assoc, castSuccHom_comp_joinLast, ← Category.assoc],
    (joinLast_comp g h).symm⟩


private abbrev MarkedComma {n : ℕ} (i : ULift.{u} (Fin (n+1))) :=
  StructuredArrow (includeLeft.obj (marked i)) inRightKanDomain.{u}.ι

private def degreeAt (m : ℕ) (j : Fin 2) : PhiDomain.{u} :=
  (AsSmall.up.obj (op ⦋m⦌), ULift.up j)

private def degreeZeroMap {k l : ℕ} (h : ⦋l⦌ ⟶ ⦋k⦌) :
    degreeAt.{u} k 0 ⟶ degreeAt.{u} l 0 :=
  (AsSmall.up.map h.op, 𝟙 _)

private def degreeZeroOrder {k l : ℕ} (f : degreeAt.{u} k 0 ⟶ degreeAt.{u} l 0) :
    ⦋l⦌ ⟶ ⦋k⦌ := (AsSmall.down.map f.1).unop

private theorem degreeZeroMap_order {k l : ℕ} (f : degreeAt.{u} k 0 ⟶ degreeAt.{u} l 0) :
    degreeZeroMap (degreeZeroOrder f) = f :=
  Prod.ext rfl (Subsingleton.elim _ _)

private structure ZeroCrossing {n : ℕ} (i : Fin (n + 1)) where
  degree : ℕ
  value : Option (Fin (n + 1)) → Option (Fin (degree + 1))
  point : value none = none
  mark : value (some i) = some (Fin.last degree)

private def ZeroCrossing.isolated {n : ℕ} {i : Fin (n + 1)} (x : ZeroCrossing i) : Prop :=
  ∀ j, x.value j = some (Fin.last x.degree) → j = some i

private def ZeroCrossing.split {n : ℕ} {i : Fin (n + 1)} (x : ZeroCrossing i) :
    ZeroCrossing i where
  degree := x.degree + 1
  value := splitMark i x.value
  point := splitMark_point i x.value x.point
  mark := ite_eq_left rfl

private theorem ZeroCrossing.split_isolated {n : ℕ} {i : Fin (n + 1)} (x : ZeroCrossing i) :
    x.split.isolated := fun j ↦ (splitMark_isolated i x.value j).1

private def zeroCrossingPointed {n : ℕ} {i : Fin (n+1)} (x : ZeroCrossing i) :
    FinitePointed.obj.{u} (n+1) ⟶ FinitePointed.obj.{u} (x.degree+1) :=
  ⟨fun j ↦ (x.value (j.map ULift.down)).map ULift.up, by
    change (x.value none).map ULift.up = none
    rw [x.point]; rfl⟩

private def zeroCrossingArrow {n : ℕ} (i : ULift.{u} (Fin (n+1))) (x : ZeroCrossing i.down) :
    includeLeft.obj (marked i) ⟶ includeRight.obj (degreeAt x.degree 0) := by
  change marked i ⟶ phi.obj (degreeAt x.degree 0)
  refine Under.homMk (zeroCrossingPointed x) ?_
  apply Pointed.Hom.ext
  funext j
  cases j with
  | none =>
    change (x.value none).map ULift.up = none
    rw [x.point]; rfl
  | some j =>
    have e : j = ⟨Fin.last 0⟩ := Subsingleton.elim _ _
    subst j
    change (x.value (some i.down)).map ULift.up =
      (cutFun (lastJump x.degree) (Fin.last 0)).map ULift.up
    rw [x.mark, cutFun_lastJump]

private abbrev zeroCrossingObj {n : ℕ} (i : ULift.{u} (Fin (n+1))) (x : ZeroCrossing i.down) :
    MarkedComma i :=
  StructuredArrow.mk (Y := kanRight.obj (degreeAt x.degree 0)) (zeroCrossingArrow i x)

private def jZeroProperty {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    ObjectProperty (MarkedComma i) :=
  fun y ↦ inNullBlock y.right.obj ∨ ∃ x : ZeroCrossing i.down, x.isolated ∧ y = zeroCrossingObj i x

private theorem zeroCrossing_triangle {n : ℕ} (i : ULift.{u} (Fin (n+1)))
    (x y : ZeroCrossing i.down) (h : ⦋y.degree⦌ ⟶ ⦋x.degree⦌) :
    (zeroCrossingObj i x).hom ≫ inRightKanDomain.ι.map (kanRight.map (degreeZeroMap h)) =
      (zeroCrossingObj i y).hom ↔
      ∀ j, (x.value j).bind (cutFun (joinLast h)) = y.value j := by
  let comp := (zeroCrossingObj i x).hom ≫ inRightKanDomain.ι.map (kanRight.map (degreeZeroMap h))
  have value (j : Option (Fin (n+1))) :
      (show marked i ⟶ phi.obj (degreeAt y.degree 0) from comp).right.toFun (j.map ULift.up) =
        ((x.value j).bind (cutFun (joinLast h))).map ULift.up := by
    have hj : (j.map (ULift.up.{u})).map ULift.down = j := by cases j <;> rfl
    change ((𝟙 (marked i) ≫
      (show marked i ⟶ phi.obj (degreeAt x.degree 0) from zeroCrossingArrow i x) ≫
      phi.map (degreeZeroMap h)).right).toFun (j.map ULift.up) = _
    rw [Category.id_comp]
    change (phi.map (degreeZeroMap h)).right.toFun
      ((x.value ((j.map ULift.up).map ULift.down)).map ULift.up) = _
    rw [hj]
    cases x.value j <;> rfl
  have value' (j : Option (Fin (n+1))) :
      ((zeroCrossingObj i y).hom :
        marked i ⟶ phi.obj (degreeAt y.degree 0)).right.toFun (j.map ULift.up) =
        (y.value j).map ULift.up := by
    change (y.value ((j.map ULift.up).map ULift.down)).map ULift.up = _
    rw [show (j.map (ULift.up.{u})).map ULift.down = j by cases j <;> rfl]
  constructor
  · intro e j
    have he := congrArg (fun f : marked i ⟶ phi.obj (degreeAt y.degree 0) ↦
      f.right.toFun (j.map ULift.up)) e
    change (show marked i ⟶ phi.obj (degreeAt y.degree 0) from comp).right.toFun
      (j.map ULift.up) = _ at he
    rw [value, value'] at he
    have undo (q : Option (Fin (y.degree+1))) :
        (q.map ULift.up.{u}).map ULift.down = q := by cases q <;> rfl
    have hd := congrArg (Option.map ULift.down) he
    rw [undo, undo] at hd
    exact hd
  · intro e
    change (_ : marked i ⟶ phi.obj (degreeAt y.degree 0)) = _
    apply Under.UnderMorphism.ext
    apply Pointed.Hom.ext
    funext j
    have hj : j = (j.map ULift.down).map ULift.up := by cases j <;> rfl
    change (show marked i ⟶ phi.obj (degreeAt y.degree 0) from comp).right.toFun j =
      (show marked i ⟶ phi.obj (degreeAt y.degree 0) from (zeroCrossingObj i y).hom).right.toFun j
    exact (congrArg _ hj).trans ((value (j.map ULift.down)).trans
      ((congrArg (Option.map ULift.up) (e (j.map ULift.down))).trans
        ((value' (j.map ULift.down)).symm.trans (congrArg _ hj.symm))))

private def zeroCrossingHom {n : ℕ} (i : ULift.{u} (Fin (n+1)))
    {x y : ZeroCrossing i.down} (h : ⦋y.degree⦌ ⟶ ⦋x.degree⦌)
    (w : ∀ j, (x.value j).bind (cutFun (joinLast h)) = y.value j) :
    zeroCrossingObj i x ⟶ zeroCrossingObj i y :=
  StructuredArrow.homMk (kanRight.map (degreeZeroMap h)) ((zeroCrossing_triangle i x y h).2 w)

private def zeroCrossing_homOrder {n : ℕ} {i : ULift.{u} (Fin (n+1))}
    {x y : ZeroCrossing i.down} (f : zeroCrossingObj i x ⟶ zeroCrossingObj i y) :
    ⦋y.degree⦌ ⟶ ⦋x.degree⦌ :=
  degreeZeroOrder f.right.hom

private theorem zeroCrossing_hom_w {n : ℕ} {i : ULift.{u} (Fin (n+1))}
    {x y : ZeroCrossing i.down} (f : zeroCrossingObj i x ⟶ zeroCrossingObj i y) :
    ∀ j, (x.value j).bind (cutFun (joinLast (zeroCrossing_homOrder f))) = y.value j := by
  apply (zeroCrossing_triangle i x y _).1
  have h : kanRight.map (degreeZeroMap (zeroCrossing_homOrder f)) = f.right :=
    ObjectProperty.hom_ext _ (degreeZeroMap_order f.right.hom)
  rw [h]
  exact StructuredArrow.w f

private theorem zeroCrossing_hom_ext {n : ℕ} {i : ULift.{u} (Fin (n+1))}
    {x y : ZeroCrossing i.down} (f g : zeroCrossingObj i x ⟶ zeroCrossingObj i y)
    (e : zeroCrossing_homOrder f = zeroCrossing_homOrder g) : f = g := by
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  exact (degreeZeroMap_order f.right.hom).symm.trans
    ((congrArg degreeZeroMap e).trans (degreeZeroMap_order g.right.hom))

private def jZeroObject {n : ℕ} (i : ULift.{u} (Fin (n+1))) (x : ZeroCrossing i.down)
    (hi : x.isolated) : (jZeroProperty i).FullSubcategory :=
  ⟨zeroCrossingObj i x, Or.inr ⟨x, hi, rfl⟩⟩

private structure ZeroCommaData {n : ℕ} {i : ULift.{u} (Fin (n+1))} (y : ZeroCrossing i.down) : Type u where
  crossing : ZeroCrossing i.down
  isolated : crossing.isolated
  order : ⦋y.degree⦌ ⟶ ⦋crossing.degree⦌
  triangle : ∀ j, (crossing.value j).bind (cutFun (joinLast order)) = y.value j

private abbrev ZeroOver {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :=
  CostructuredArrow (jZeroProperty i).ι (zeroCrossingObj i y)

private def zeroCommaObject {n : ℕ} (i : ULift.{u} (Fin (n+1))) {y : ZeroCrossing i.down}
    (x : ZeroCommaData y) : ZeroOver i y :=
  CostructuredArrow.mk (Y := jZeroObject i x.crossing x.isolated)
    (zeroCrossingHom i x.order x.triangle)

private abbrev ZeroComma {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :=
  InducedCategory (ZeroOver i y) (zeroCommaObject i (y := y))

private def zeroCommaOrder {n : ℕ} {i : ULift.{u} (Fin (n+1))} {y : ZeroCrossing i.down}
    {x x' : ZeroComma i y} (f : x ⟶ x') :
    ⦋x'.crossing.degree⦌ ⟶ ⦋x.crossing.degree⦌ :=
  zeroCrossing_homOrder f.hom.left.hom

private theorem zeroCommaOrder_triangle {n : ℕ} {i : ULift.{u} (Fin (n+1))}
    {y : ZeroCrossing i.down} {x x' : ZeroComma i y} (f : x ⟶ x') :
    x'.order ≫ zeroCommaOrder f = x.order :=
  congrArg (fun g : zeroCrossingObj i x.crossing ⟶ zeroCrossingObj i y ↦
    zeroCrossing_homOrder g) (CostructuredArrow.w f.hom)

private theorem zeroCommaHom_ext {n : ℕ} {i : ULift.{u} (Fin (n+1))} {y : ZeroCrossing i.down}
    {x x' : ZeroComma i y} (f g : x ⟶ x') (e : zeroCommaOrder f = zeroCommaOrder g) : f = g :=
  InducedCategory.hom_ext (CostructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (zeroCrossing_hom_ext _ _ e)))

private def zeroCommaHom {n : ℕ} {i : ULift.{u} (Fin (n+1))} {y : ZeroCrossing i.down}
    {x x' : ZeroComma i y} (h : ⦋x'.crossing.degree⦌ ⟶ ⦋x.crossing.degree⦌)
    (hw : ∀ j, (x.crossing.value j).bind (cutFun (joinLast h)) = x'.crossing.value j)
    (ht : x'.order ≫ h = x.order) : x ⟶ x' :=
  InducedCategory.homMk (CostructuredArrow.homMk (ObjectProperty.homMk (zeroCrossingHom i h hw))
    (zeroCrossing_hom_ext _ _ ht))

private def zeroCommaCenter {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    ZeroComma i y where
  crossing := y.split
  isolated := y.split_isolated
  order := castSuccHom y.degree
  triangle := splitMark_inclusion i.down y.value y.mark

private def zeroCommaSplit {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    ZeroComma i y ⥤ ZeroComma i y where
  obj x :=
    { crossing := x.crossing.split
      isolated := x.crossing.split_isolated
      order := x.order ≫ castSuccHom x.crossing.degree
      triangle := splitMark_over i.down x.order x.crossing.value y.value x.crossing.mark x.triangle }
  map {x x'} f := zeroCommaHom (joinLast (zeroCommaOrder f))
    (splitMark_map i.down _ _ _ (zeroCrossing_hom_w f.hom.left.hom))
    ((splitMark_preserves_order_triangles (zeroCommaOrder f) x'.order).1.trans
      (congrArg (· ≫ castSuccHom x.crossing.degree) (zeroCommaOrder_triangle f)))
  map_id x := zeroCommaHom_ext _ _ (joinLast_id x.crossing.degree)
  map_comp f g := zeroCommaHom_ext _ _ (joinLast_comp (zeroCommaOrder g) (zeroCommaOrder f))

private def zeroCommaSplitToId {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    zeroCommaSplit i y ⟶ 𝟭 (ZeroComma i y) where
  app x := zeroCommaHom (castSuccHom x.crossing.degree)
    (splitMark_inclusion i.down x.crossing.value x.crossing.mark) rfl
  naturality _ _ f := zeroCommaHom_ext _ _ (castSuccHom_comp_joinLast (zeroCommaOrder f))

private def zeroCommaSplitToCenter {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    zeroCommaSplit i y ⟶ (Functor.const _).obj (zeroCommaCenter i y) where
  app x := zeroCommaHom (joinLast x.order)
    (splitMark_map i.down _ _ _ x.triangle) (castSuccHom_comp_joinLast x.order)
  naturality x x' f := by
    apply zeroCommaHom_ext
    change joinLast x'.order ≫ joinLast (zeroCommaOrder f) = joinLast x.order ≫ 𝟙 _
    rw [Category.comp_id, ← joinLast_comp, zeroCommaOrder_triangle f]

private theorem zeroCrossing_rep {n : ℕ} (i : ULift.{u} (Fin (n+1))) (Y : MarkedComma i)
    (hY : ¬ inNullBlock Y.right.obj) : ∃ y : ZeroCrossing i.down, Y = zeroCrossingObj i y := by
  obtain ⟨⟨b, hb⟩, f, rfl⟩ := StructuredArrow.mk_surjective Y
  cases b with
  | inl b => exact (hY hb).elim
  | inr b =>
    obtain ⟨⟨a⟩, ⟨j⟩⟩ := b
    have hj : j = 0 := by
      fin_cases j
      · rfl
      · exact (hY rfl).elim
    subst j
    obtain ⟨m, ha⟩ : ∃ m : ℕ, a = op ⦋m⦌ := ⟨a.unop.len, by simp⟩
    subst a
    let f' : marked i ⟶ phi.obj (degreeAt m 0) := f
    let v (r : Option (Fin (n+1))) : Option (Fin (m+1)) :=
      (f'.right.toFun (r.map ULift.up)).map ULift.down
    have hv : v none = none := by
      change (f'.right.toFun none).map ULift.down = none
      rw [f'.right.map_point]; rfl
    have hm : v (some i.down) = some (Fin.last m) := by
      have w := congrArg (fun g : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj.{u} (m+1) ↦
        g.toFun (some ⟨Fin.last 0⟩)) (Under.w f')
      change f'.right.toFun (some i) = (cutFun (lastJump m) (Fin.last 0)).map ULift.up at w
      change (f'.right.toFun (some i)).map ULift.down = _
      rw [w, cutFun_lastJump]; rfl
    let y : ZeroCrossing i.down := ⟨m, v, hv, hm⟩
    refine ⟨y, congrArg (StructuredArrow.mk (Y := kanRight.obj (degreeAt m 0))) ?_⟩
    change f' = (show marked i ⟶ phi.obj (degreeAt m 0) from zeroCrossingArrow i y)
    apply Under.UnderMorphism.ext
    apply Pointed.Hom.ext
    funext r
    have hr : (r.map ULift.down).map ULift.up = r := by cases r <;> rfl
    change f'.right.toFun r =
      ((f'.right.toFun ((r.map ULift.down).map ULift.up)).map ULift.down).map ULift.up
    rw [hr]
    cases f'.right.toFun r <;> rfl

private theorem zeroCrossing_noNull {n : ℕ} {i : ULift.{u} (Fin (n+1))}
    (y : ZeroCrossing i.down) (X : MarkedComma i) (h : inNullBlock X.right.obj)
    (f : X ⟶ zeroCrossingObj i y) : False := by
  obtain ⟨⟨b, hb⟩, a, rfl⟩ := StructuredArrow.mk_surjective X
  cases b with
  | inl b => exact noNullToRightZero h rfl f.right.hom
  | inr b =>
    have hf : b ⟶ degreeAt.{u} y.degree 0 := f.right.hom
    have ht : b.2 ≤ (ULift.up 0 : ULift.{u} (Fin 2)) := leOfHom hf.2
    have e : b.2.down = 1 := h
    change b.2.down ≤ 0 at ht
    rw [e] at ht
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) ht

private theorem zeroComma_surjective {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    Function.Surjective (zeroCommaObject i (y := y)) := by
  intro A
  obtain ⟨⟨X, hX⟩, f, rfl⟩ := CostructuredArrow.mk_surjective A
  rcases hX with hnull | ⟨x, hx, rfl⟩
  · exact (zeroCrossing_noNull y X hnull f).elim
  · refine ⟨⟨x, hx, zeroCrossing_homOrder f, zeroCrossing_hom_w f⟩, ?_⟩
    exact congrArg (CostructuredArrow.mk (Y := jZeroObject i x hx))
      (zeroCrossing_hom_ext _ _ rfl)

private theorem zeroOver_contractible {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : ZeroCrossing i.down) :
    IsWeaklyContractible (nerve (ZeroOver i y)) := by
  have hc : IsWeaklyContractible (nerve (ZeroComma i y)) :=
    isWeaklyContractible_nerve_of_zigzag_const (zeroCommaCenter i y)
      ((Zigzag.of_inv (zeroCommaSplitToId i y)).trans (Zigzag.of_hom (zeroCommaSplitToCenter i y)))
  let F : ZeroComma i y ⥤ ZeroOver i y := inducedFunctor (zeroCommaObject i (y := y))
  have : F.Full := (fullyFaithfulInducedFunctor _).full
  have : F.Faithful := (fullyFaithfulInducedFunctor _).faithful
  have : F.EssSurj :=
    ⟨fun x ↦ let ⟨a, ha⟩ := zeroComma_surjective i y x; ⟨a, ⟨eqToIso ha⟩⟩⟩
  have : F.IsEquivalence := {}
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence F)).1 hc

private theorem jZero_over_contractible {n : ℕ} (i : ULift.{u} (Fin (n+1))) (y : MarkedComma i) :
    IsWeaklyContractible (nerve (CostructuredArrow (jZeroProperty i).ι y)) := by
  classical
  by_cases hy : jZeroProperty i y
  · let t : (jZeroProperty i).FullSubcategory := ⟨y, hy⟩
    let f : (jZeroProperty i).ι.obj t ⟶ y := 𝟙 y
    let c : CostructuredArrow (jZeroProperty i).ι y := CostructuredArrow.mk f
    apply isWeaklyContractible_nerve_of_isTerminal (c := c)
    refine IsTerminal.ofUniqueHom (fun x ↦
      CostructuredArrow.homMk (ObjectProperty.homMk x.hom) (by
        change x.hom ≫ 𝟙 y = x.hom
        exact Category.comp_id _)) ?_
    intro x f
    exact CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ ((Category.comp_id _).symm.trans (CostructuredArrow.w f)))
  · obtain ⟨z, rfl⟩ := zeroCrossing_rep i y (fun w ↦ hy (Or.inl w))
    exact zeroOver_contractible i z

/-- The approved correction to the asserted adjoint on HA p. 596: the actual
comma categories over the marked crossings have weakly contractible nerves. -/
private theorem jZero_cofinal {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    LeanFormalizations.Quasicategories.IsLeftCofinal (nerveMap (jZeroProperty i).ι) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  let F := (jZeroProperty i).ι
  have ho : IsCofinal (nerveMap F.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (costructuredArrowOpEquivalence F d.unop).functor)).1
      ((isWeaklyContractible_nerve_op_iff _).2 (jZero_over_contractible i d.unop))
  change IsCofinal (SSet.opFunctor.map (nerveMap F))
  have e : SSet.opFunctor.map (nerveMap F) =
      (nerveOpIso _).inv ≫ nerveMap F.op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (ho.comp (isCofinal_of_isIso _))

private def cylinderLastVertex {X Y : Cylinder.{u}} (f : X ⟶ Y) : Prop :=
  match X, Y with
  | .inr _, .inr y =>
    y.2.down = 0 →
      ((AsSmall.down.map f.1).unop).toOrderHom (Fin.last _) = Fin.last _
  | _, _ => True

private theorem cylinderLastVertex_id (X : Cylinder.{u}) : cylinderLastVertex (𝟙 X) := by
  cases X with
  | inl x => trivial
  | inr x => intro _; rfl

private theorem cylinderLastVertex_null {X Y : Cylinder.{u}} (f : X ⟶ Y)
    (hY : inNullBlock Y) : cylinderLastVertex f := by
  cases X with
  | inl x => cases Y <;> trivial
  | inr x =>
    cases Y with
    | inl y => trivial
    | inr y =>
      intro hy
      exact (Fin.zero_ne_one (hy.symm.trans hY)).elim

private def jZeroLastVertex {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    MorphismProperty (jZeroProperty i).FullSubcategory :=
  fun {_ _} f ↦ cylinderLastVertex f.hom.right.hom

private theorem jZeroLastVertex_iff {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x y : ZeroCrossing i.down} {hx : x.isolated} {hy : y.isolated}
    (f : jZeroObject i x hx ⟶ jZeroObject i y hy) :
    jZeroLastVertex i f ↔
      (zeroCrossing_homOrder f.hom).toOrderHom (Fin.last y.degree) = Fin.last x.degree := by
  change ((0 : Fin 2) = 0 → _) ↔ _
  exact ⟨fun h ↦ h rfl, fun h _ ↦ h⟩

private instance jZeroLastVertex_multiplicative {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (jZeroLastVertex i).IsMultiplicative where
  id_mem X := cylinderLastVertex_id X.obj.right.obj
  comp_mem := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ f g hf hg
    rcases hZ with hZ | ⟨z, hz, rfl⟩
    · exact cylinderLastVertex_null (f ≫ g).hom.right.hom hZ
    rcases hY with hY | ⟨y, hy, rfl⟩
    · exact (zeroCrossing_noNull z _ hY g.hom).elim
    rcases hX with hX | ⟨x, hx, rfl⟩
    · exact (zeroCrossing_noNull y _ hX f.hom).elim
    apply (jZeroLastVertex_iff (hx := hx) (hy := hz) (f ≫ g)).2
    change (zeroCrossing_homOrder f.hom).toOrderHom
      ((zeroCrossing_homOrder g.hom).toOrderHom (Fin.last z.degree)) = _
    rw [(jZeroLastVertex_iff (hx := hy) (hy := hz) g).1 hg,
      (jZeroLastVertex_iff (hx := hx) (hy := hy) f).1 hf]

/-- The wide subcategory proposed for the second cofinality step on HA p. 596. -/
private abbrev JZeroPrime {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :=
  WideSubcategory (jZeroLastVertex i)

private abbrev jZeroPrimeInclusion {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    JZeroPrime i ⥤ (jZeroProperty i).FullSubcategory :=
  wideSubcategoryInclusion (jZeroLastVertex i)

private def collapseLast (k : ℕ) : ⦋k + 1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.σ (Fin.last k)

private theorem collapseLast_old {k : ℕ} (r : Fin (k + 1)) :
    (collapseLast k).toOrderHom r.castSucc = r :=
  Fin.predAbove_last_castSucc

private theorem collapseLast_last (k : ℕ) :
    (collapseLast k).toOrderHom (Fin.last (k + 1)) = Fin.last k :=
  Fin.predAbove_right_last

private theorem castSuccHom_comp_collapseLast (k : ℕ) :
    castSuccHom k ≫ collapseLast k = 𝟙 _ := by
  ext r
  exact congrArg Fin.val (collapseLast_old r)

private theorem collapseLast_naturality {k l : ℕ} (h : ⦋l⦌ ⟶ ⦋k⦌)
    (hh : h.toOrderHom (Fin.last l) = Fin.last k) :
    collapseLast l ≫ h = joinLast h ≫ collapseLast k := by
  ext r
  change (h.toOrderHom ((collapseLast l).toOrderHom r)).val =
    ((collapseLast k).toOrderHom ((joinLast h).toOrderHom r)).val
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · rw [collapseLast_last, joinLast_last, collapseLast_last, hh]
  · rw [collapseLast_old, joinLast_castSucc, collapseLast_old]

private theorem cut_collapseLast_old {k : ℕ} (r : Fin (k + 1)) (hr : r ≠ Fin.last k) :
    cutFun (joinLast (collapseLast k)) r = some r.castSucc := by
  rw [cutFun_joinLast, lcutFun_eq_some_iff]
  refine ⟨by rw [collapseLast_old], ?_⟩
  refine Fin.lastCases (fun h ↦ ?_) (fun s h ↦ ?_)
  · rw [collapseLast_last] at h
    exact (hr (le_antisymm (Fin.le_last r) h)).elim
  · rw [collapseLast_old] at h
    exact h

private theorem splitMark_collapse {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    (x : ZeroCrossing i.down) (hx : x.isolated) (j : Option (Fin (n + 1))) :
    (x.value j).bind (cutFun (joinLast (collapseLast x.degree))) = x.split.value j := by
  by_cases e : j = some i.down
  · subst j
    simp [ZeroCrossing.split, splitMark, x.mark, cutFun_joinLast, lcutFun_last]
  · have hn : ∀ r, x.value j = some r → r ≠ Fin.last x.degree := by
      intro r h he
      exact e (hx j (h.trans (congrArg some he)))
    change _ = splitMark i.down x.value j
    rw [splitMark, ite_eq_right e]
    cases h : x.value j with
    | none => rfl
    | some r => exact cut_collapseLast_old r (hn r h)

private abbrev PrimeOver {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) :=
  CostructuredArrow (jZeroPrimeInclusion i) (jZeroObject i y hy)

private def primeCommaObject {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    {y : ZeroCrossing i.down} (hy : y.isolated) (x : ZeroCommaData y) : PrimeOver i y hy := by
  let a : JZeroPrime i := ⟨jZeroObject i x.crossing x.isolated⟩
  refine CostructuredArrow.mk (S := jZeroPrimeInclusion i) (Y := a) ?_
  change jZeroObject i x.crossing x.isolated ⟶ jZeroObject i y hy
  exact ObjectProperty.homMk (zeroCrossingHom i x.order x.triangle)

private abbrev PrimeComma {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) :=
  InducedCategory (PrimeOver i y hy) (primeCommaObject i hy)

private def primeCommaOrder {n : ℕ} {i : ULift.{u} (Fin (n + 1))} {y : ZeroCrossing i.down}
    {hy : y.isolated} {x x' : PrimeComma i y hy} (f : x ⟶ x') :
    ⦋x'.crossing.degree⦌ ⟶ ⦋x.crossing.degree⦌ :=
  zeroCrossing_homOrder f.hom.left.hom.hom

private theorem primeCommaOrder_last {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {y : ZeroCrossing i.down} {hy : y.isolated} {x x' : PrimeComma i y hy} (f : x ⟶ x') :
    (primeCommaOrder f).toOrderHom (Fin.last x'.crossing.degree) = Fin.last x.crossing.degree :=
  (jZeroLastVertex_iff (hx := x.isolated) (hy := x'.isolated) f.hom.left.hom).1 f.hom.left.property

private theorem primeCommaOrder_triangle {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {y : ZeroCrossing i.down} {hy : y.isolated} {x x' : PrimeComma i y hy} (f : x ⟶ x') :
    x'.order ≫ primeCommaOrder f = x.order :=
  congrArg (fun g : jZeroObject i x.crossing x.isolated ⟶ jZeroObject i y hy ↦
    zeroCrossing_homOrder g.hom) (CostructuredArrow.w f.hom)

private theorem primeCommaHom_ext {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {y : ZeroCrossing i.down} {hy : y.isolated} {x x' : PrimeComma i y hy}
    (f g : x ⟶ x') (e : primeCommaOrder f = primeCommaOrder g) : f = g :=
  InducedCategory.hom_ext (CostructuredArrow.hom_ext _ _
    (WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (zeroCrossing_hom_ext _ _ e))))

private def primeCommaHom {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {y : ZeroCrossing i.down} {hy : y.isolated} {x x' : PrimeComma i y hy}
    (h : ⦋x'.crossing.degree⦌ ⟶ ⦋x.crossing.degree⦌)
    (hw : ∀ j, (x.crossing.value j).bind (cutFun (joinLast h)) = x'.crossing.value j)
    (hl : h.toOrderHom (Fin.last x'.crossing.degree) = Fin.last x.crossing.degree)
    (ht : x'.order ≫ h = x.order) : x ⟶ x' :=
  InducedCategory.homMk (CostructuredArrow.homMk
    ⟨ObjectProperty.homMk (zeroCrossingHom i h hw),
      (jZeroLastVertex_iff (hx := x.isolated) (hy := x'.isolated) _).2 hl⟩
    (ObjectProperty.hom_ext _ (zeroCrossing_hom_ext _ _ ht)))

private def primeCommaSplit {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) : PrimeComma i y hy ⥤ PrimeComma i y hy where
  obj x := (zeroCommaSplit i y).obj x
  map {x x'} f := primeCommaHom (joinLast (primeCommaOrder f))
    (splitMark_map i.down _ _ _ (zeroCrossing_hom_w f.hom.left.hom.hom))
    (joinLast_last _)
    ((splitMark_preserves_order_triangles (primeCommaOrder f) x'.order).1.trans
      (congrArg (· ≫ castSuccHom x.crossing.degree) (primeCommaOrder_triangle f)))
  map_id x := primeCommaHom_ext _ _ (joinLast_id x.crossing.degree)
  map_comp f g := primeCommaHom_ext _ _ (joinLast_comp (primeCommaOrder g) (primeCommaOrder f))

private def primeCommaIdToSplit {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) :
    𝟭 (PrimeComma i y hy) ⟶ primeCommaSplit i y hy where
  app x := primeCommaHom (collapseLast x.crossing.degree)
    (splitMark_collapse x.crossing x.isolated) (collapseLast_last _)
    (by
      change (x.order ≫ castSuccHom _) ≫ collapseLast _ = x.order
      rw [Category.assoc, castSuccHom_comp_collapseLast, Category.comp_id])
  naturality _ _ f := primeCommaHom_ext _ _
    (collapseLast_naturality (primeCommaOrder f) (primeCommaOrder_last f))

private def primeCommaSplitToCenter {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) :
    primeCommaSplit i y hy ⟶ (Functor.const (PrimeComma i y hy)).obj (zeroCommaCenter i y) where
  app x := primeCommaHom (joinLast x.order)
    (splitMark_map i.down _ _ _ x.triangle) (joinLast_last _)
    (castSuccHom_comp_joinLast x.order)
  naturality x x' f := by
    apply primeCommaHom_ext
    change joinLast x'.order ≫ joinLast (primeCommaOrder f) = joinLast x.order ≫ 𝟙 _
    rw [Category.comp_id, ← joinLast_comp, primeCommaOrder_triangle f]

private theorem primeComma_surjective {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) : Function.Surjective (primeCommaObject i hy) := by
  intro A
  obtain ⟨⟨⟨X, hX⟩⟩, f, rfl⟩ := CostructuredArrow.mk_surjective A
  rcases hX with hnull | ⟨x, hx, rfl⟩
  · exact (zeroCrossing_noNull y X hnull f.hom).elim
  · refine ⟨⟨x, hx, zeroCrossing_homOrder f.hom, zeroCrossing_hom_w f.hom⟩, ?_⟩
    apply congrArg (CostructuredArrow.mk (S := jZeroPrimeInclusion i) (Y := ⟨jZeroObject i x hx⟩))
    exact ObjectProperty.hom_ext _ (zeroCrossing_hom_ext _ _ rfl)

private theorem primeOver_contractible {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : ZeroCrossing i.down) (hy : y.isolated) :
    IsWeaklyContractible (nerve (PrimeOver i y hy)) := by
  have hc : IsWeaklyContractible (nerve (PrimeComma i y hy)) :=
    isWeaklyContractible_nerve_of_zigzag_const (zeroCommaCenter i y)
      ((Zigzag.of_hom (primeCommaIdToSplit i y hy)).trans
        (Zigzag.of_hom (primeCommaSplitToCenter i y hy)))
  let F : PrimeComma i y hy ⥤ PrimeOver i y hy := inducedFunctor (primeCommaObject i hy)
  have : F.Full := (fullyFaithfulInducedFunctor _).full
  have : F.Faithful := (fullyFaithfulInducedFunctor _).faithful
  have : F.EssSurj :=
    ⟨fun x ↦ let ⟨a, ha⟩ := primeComma_surjective i y hy x; ⟨a, ⟨eqToIso ha⟩⟩⟩
  have : F.IsEquivalence := {}
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence F)).1 hc

private theorem jZeroPrime_over_contractible {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (y : (jZeroProperty i).FullSubcategory) :
    IsWeaklyContractible (nerve (CostructuredArrow (jZeroPrimeInclusion i) y)) := by
  obtain ⟨Y, hY⟩ := y
  rcases hY with hy | ⟨z, hz, rfl⟩
  · let y : (jZeroProperty i).FullSubcategory := ⟨Y, Or.inl hy⟩
    let a : JZeroPrime i := ⟨y⟩
    let id : (jZeroPrimeInclusion i).obj a ⟶ y := by
      change y ⟶ y
      exact 𝟙 y
    let c : CostructuredArrow (jZeroPrimeInclusion i) y := CostructuredArrow.mk id
    apply isWeaklyContractible_nerve_of_isTerminal (c := c)
    refine IsTerminal.ofUniqueHom (fun x ↦ CostructuredArrow.homMk
      ⟨x.hom, cylinderLastVertex_null x.hom.hom.right.hom hy⟩ (by
        change x.hom ≫ 𝟙 y = x.hom
        exact Category.comp_id _)) ?_
    intro x f
    exact CostructuredArrow.hom_ext _ _
      (WideSubcategory.hom_ext _ ((Category.comp_id _).symm.trans (CostructuredArrow.w f)))
  · exact primeOver_contractible i z hz

private theorem jZeroPrime_cofinal {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    LeanFormalizations.Quasicategories.IsLeftCofinal (nerveMap (jZeroPrimeInclusion i)) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  let F := jZeroPrimeInclusion i
  have ho : IsCofinal (nerveMap F.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (costructuredArrowOpEquivalence F d.unop).functor)).1
      ((isWeaklyContractible_nerve_op_iff _).2 (jZeroPrime_over_contractible i d.unop))
  change IsCofinal (SSet.opFunctor.map (nerveMap F))
  have e : SSet.opFunctor.map (nerveMap F) =
      (nerveOpIso _).inv ≫ nerveMap F.op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (ho.comp (isCofinal_of_isIso _))

private def zeroSingleton {n : ℕ} (i : Fin (n + 1)) : ZeroCrossing i where
  degree := 0
  value j := if j = some i then some (Fin.last 0) else none
  point := by simp
  mark := by simp

private theorem zeroSingleton_isolated {n : ℕ} (i : Fin (n + 1)) :
    (zeroSingleton i).isolated := by
  intro j hj
  by_contra h
  simp [zeroSingleton, h] at hj

private abbrev jOneS {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JZeroPrime i :=
  ⟨jZeroObject i (zeroSingleton i.down) (zeroSingleton_isolated i.down)⟩

private theorem jOneS_hom {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (jOneS i).obj.obj.hom = j2Top i := by
  change (_ : marked i ⟶ phi.obj (zeroAt 0)) = _
  apply Under.UnderMorphism.ext
  apply Pointed.Hom.ext
  funext j
  change ((zeroSingleton i.down).value (j.map ULift.down)).map ULift.up =
    (finStarRho (FinitePointed.obj (n + 1)) i).toFun j
  cases j with
  | none => rfl
  | some j =>
    change ULift.{u} (Fin (n + 1)) at j
    change (if (some j.down : Option (Fin (n + 1))) = some i.down then some (Fin.last 0)
        else none).map ULift.up =
      if some j = some i then some (⟨0⟩ : ULift.{u} (Fin 1)) else none
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (fun eq ↦ e (ULift.ext (Option.some.inj eq))),
        ite_eq_right (fun eq ↦ e (Option.some.inj eq))]
      rfl

private def jOneProperty {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    ObjectProperty (JZeroPrime i) :=
  fun x ↦ inNullBlock x.obj.obj.right.obj ∨ x = jOneS i

private theorem jOne_all_arrows {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    {X Y : JZeroPrime i} (hX : jOneProperty i X) (hY : jOneProperty i Y)
    (f : X.obj ⟶ Y.obj) : jZeroLastVertex i f := by
  rcases hY with hY | rfl
  · exact cylinderLastVertex_null f.hom.right.hom hY
  rcases hX with hX | rfl
  · exact (zeroCrossing_noNull (zeroSingleton i.down) X.obj.obj hX f.hom).elim
  · exact (jZeroLastVertex_iff
        (hx := zeroSingleton_isolated i.down) (hy := zeroSingleton_isolated i.down) f).2
        (show (_ : Fin 1) = _ from Subsingleton.elim _ _)

private instance jOneInclusion_full {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    ((jOneProperty i).ι ⋙ jZeroPrimeInclusion i).Full where
  map_surjective {X Y} f := ⟨ObjectProperty.homMk ⟨f, jOne_all_arrows i X.property Y.property f⟩, rfl⟩

private def lastVertexMap (k : ℕ) : ⦋0⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ ↦ Fin.last k, fun _ _ _ ↦ le_rfl⟩

private theorem zeroSingleton_triangle {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) (j : Option (Fin (n + 1))) :
    (x.value j).bind (cutFun (joinLast (lastVertexMap x.degree))) = (zeroSingleton i.down).value j := by
  by_cases hj : j = some i.down
  · subst j
    simp [x.mark, zeroSingleton, cutFun_joinLast, lcutFun_last]
  · change _ = (if j = some i.down then some (Fin.last 0) else none)
    rw [ite_eq_right hj]
    cases e : x.value j with
    | none => rfl
    | some r =>
      change cutFun (joinLast (lastVertexMap x.degree)) r = none
      rw [cutFun_joinLast, lcutFun_eq_none_iff]
      intro a
      exact lt_of_le_of_ne (Fin.le_last r) (fun eq ↦ hj (hx j (e.trans (congrArg some eq))))

private abbrev primeCrossing {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : JZeroPrime i :=
  ⟨jZeroObject i x hx⟩

private def jOneToS {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : primeCrossing i x hx ⟶ jOneS i :=
  ⟨ObjectProperty.homMk (zeroCrossingHom i (lastVertexMap x.degree) (zeroSingleton_triangle i x hx)),
    (jZeroLastVertex_iff (hx := hx) (hy := zeroSingleton_isolated i.down) _).2 rfl⟩

private theorem jOneToS_unique {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) (f : primeCrossing i x hx ⟶ jOneS i) :
    f = jOneToS i x hx := by
  apply WideSubcategory.hom_ext _
  apply ObjectProperty.hom_ext
  apply zeroCrossing_hom_ext
  ext r
  change Fin 1 at r
  have hr : r = Fin.last 0 := Subsingleton.elim _ _
  subst r
  exact congrArg Fin.val
    ((jZeroLastVertex_iff (hx := hx) (hy := zeroSingleton_isolated i.down) f.hom).1 f.property)

private abbrev JOneComma {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) :=
  StructuredArrow (primeCrossing i x hx) (jOneProperty i).ι

private abbrev jOneCommaTarget {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} (Y : JOneComma i x hx) : KanDomain.{u} :=
  Y.right.obj.obj.obj.right

private abbrev jOneCommaOrderArrow {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} (Y : JOneComma i x hx) :
    kanRight.obj (degreeAt x.degree 0) ⟶ jOneCommaTarget Y :=
  Y.hom.hom.hom.right

private abbrev jOneCommaMap {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} {Y Z : JOneComma i x hx} (f : Y ⟶ Z) :
    jOneCommaTarget Y ⟶ jOneCommaTarget Z :=
  f.right.hom.hom.hom.right

private theorem jOneCommaMap_triangle {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} {Y Z : JOneComma i x hx} (f : Y ⟶ Z) :
    jOneCommaOrderArrow Y ≫ jOneCommaMap f = jOneCommaOrderArrow Z :=
  congrArg (fun f : primeCrossing i x hx ⟶ Z.right.obj ↦ f.hom.hom.right) (StructuredArrow.w f)

private theorem jOneCommaMap_ext {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} {Y Z : JOneComma i x hx} (f g : Y ⟶ Z)
    (h : jOneCommaMap f = jOneCommaMap g) : f = g :=
  StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
    (ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ h))))

private def jOneCommaLift {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} {Y Z : JOneComma i x hx}
    (f : jOneCommaTarget Y ⟶ jOneCommaTarget Z)
    (h : jOneCommaOrderArrow Y ≫ f = jOneCommaOrderArrow Z) : Y ⟶ Z := by
  let f₁ : Y.right.obj.obj.obj ⟶ Z.right.obj.obj.obj := StructuredArrow.homMk f (by
    have hY : (zeroCrossingObj i x).hom ≫ inRightKanDomain.ι.map (jOneCommaOrderArrow Y) =
        Y.right.obj.obj.obj.hom := StructuredArrow.w Y.hom.hom.hom
    rw [← hY, Category.assoc, ← Functor.map_comp, h]
    exact StructuredArrow.w Z.hom.hom.hom)
  let f₂ : Y.right.obj.obj ⟶ Z.right.obj.obj := ObjectProperty.homMk f₁
  let f₃ : Y.right.obj ⟶ Z.right.obj :=
    ⟨f₂, jOne_all_arrows i Y.right.property Z.right.property f₂⟩
  exact StructuredArrow.homMk (ObjectProperty.homMk f₃)
    (WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ h)))

private def degreeRise {k l : ℕ} (h : ⦋l⦌ ⟶ ⦋k⦌) :
    degreeAt.{u} k 0 ⟶ degreeAt.{u} l 1 :=
  (AsSmall.up.map h.op, homOfLE (show (0 : Fin 2) ≤ 1 by decide))

private def degreeOneMap {k l : ℕ} (h : ⦋l⦌ ⟶ ⦋k⦌) :
    degreeAt.{u} k 1 ⟶ degreeAt.{u} l 1 :=
  (AsSmall.up.map h.op, 𝟙 _)

private def jOneAtOne {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌) :
    JOneComma i x hx := by
  let f := kanRight.map (degreeRise h)
  let a := StructuredArrow.mkPostcomp (zeroCrossingObj i x).hom f
  let b : MarkedComma i :=
    StructuredArrow.mk (Y := kanRight.obj (degreeAt k 1))
      ((zeroCrossingObj i x).hom ≫ inRightKanDomain.ι.map f)
  let y : JZeroPrime i := ⟨⟨b, Or.inl rfl⟩⟩
  let z : (jOneProperty i).FullSubcategory := ⟨y, Or.inl rfl⟩
  refine StructuredArrow.mk (T := (jOneProperty i).ι) (Y := z) ?_
  change primeCrossing i x hx ⟶ y
  exact ⟨ObjectProperty.homMk a, cylinderLastVertex_null f.hom rfl⟩

private def jOneAtS {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : JOneComma i x hx := by
  let z : (jOneProperty i).FullSubcategory := ⟨jOneS i, Or.inr rfl⟩
  refine StructuredArrow.mk (T := (jOneProperty i).ι) (Y := z) ?_
  change primeCrossing i x hx ⟶ jOneS i
  exact jOneToS i x hx

private abbrev jOneAtTPrime {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : JOneComma i x hx :=
  jOneAtOne i x hx (𝟙 _)

private abbrev jOneAtSPrime {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : JOneComma i x hx :=
  jOneAtOne i x hx (lastVertexMap x.degree)

private def zeroOrdinalMap (k : ℕ) : ⦋k⦌ ⟶ ⦋0⦌ :=
  SimplexCategory.isTerminalZero.from _

private def jOneFromTPrime {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌) :
    jOneAtTPrime i x hx ⟶ jOneAtOne i x hx h :=
  jOneCommaLift (kanRight.map (degreeOneMap h)) (by
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · change 𝟙 _ ≫ AsSmall.up.map h.op = AsSmall.up.map h.op
      exact Category.id_comp _
    · exact Subsingleton.elim _ _)

private def jOneFromS {n : ℕ} (i : ULift.{u} (Fin (n + 1))) (x : ZeroCrossing i.down)
    (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌)
    (hc : zeroOrdinalMap k ≫ lastVertexMap x.degree = h) :
    jOneAtS i x hx ⟶ jOneAtOne i x hx h :=
  jOneCommaLift (kanRight.map (degreeRise (zeroOrdinalMap k))) (by
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · change AsSmall.up.map (lastVertexMap x.degree).op ≫ AsSmall.up.map (zeroOrdinalMap k).op =
        AsSmall.up.map h.op
      rw [← Functor.map_comp, ← op_comp, hc]
    · exact Subsingleton.elim _ _)

private def jOneFromSPrime {n : ℕ} (i : ULift.{u} (Fin (n + 1))) (x : ZeroCrossing i.down)
    (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌)
    (hc : zeroOrdinalMap k ≫ lastVertexMap x.degree = h) :
    jOneAtSPrime i x hx ⟶ jOneAtOne i x hx h :=
  jOneCommaLift (kanRight.map (degreeOneMap (zeroOrdinalMap k))) (by
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · change AsSmall.up.map (lastVertexMap x.degree).op ≫ AsSmall.up.map (zeroOrdinalMap k).op =
        AsSmall.up.map h.op
      rw [← Functor.map_comp, ← op_comp, hc]
    · exact Subsingleton.elim _ _)

private def jOneCospan {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : AsSmall.{u} WalkingCospan ⥤ JOneComma i x hx :=
  AsSmall.down ⋙ cospan
    (jOneFromS i x hx (lastVertexMap x.degree)
      (congrArg (· ≫ lastVertexMap x.degree) (Subsingleton.elim (zeroOrdinalMap 0) (𝟙 _)) |>.trans
        (Category.id_comp _)))
    (jOneFromTPrime i x hx (lastVertexMap x.degree))

private theorem jOneComma_cases {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) (Y : JOneComma i x hx) :
    Y = jOneAtS i x hx ∨ ∃ (k : ℕ) (h : ⦋k⦌ ⟶ ⦋x.degree⦌), Y = jOneAtOne i x hx h := by
  obtain ⟨⟨Z, hZ⟩, f, rfl⟩ := StructuredArrow.mk_surjective Y
  rcases hZ with hnull | rfl
  · right
    obtain ⟨⟨Z, hZ⟩⟩ := Z
    obtain ⟨⟨b, hb⟩, a, rfl⟩ := StructuredArrow.mk_surjective Z
    cases b with
    | inl b => exact PEmpty.elim f.hom.hom.right.hom
    | inr b =>
      obtain ⟨⟨b⟩, ⟨j⟩⟩ := b
      change j = 1 at hnull
      subst j
      obtain ⟨k, e⟩ : ∃ k : ℕ, b = op ⦋k⦌ := ⟨b.unop.len, by simp⟩
      subst b
      let g : degreeAt.{u} x.degree 0 ⟶ degreeAt.{u} k 1 := f.hom.hom.right.hom
      let h : ⦋k⦌ ⟶ ⦋x.degree⦌ := (AsSmall.down.map g.1).unop
      have eh : kanRight.map (degreeRise h) = f.hom.hom.right :=
        ObjectProperty.hom_ext _ (Prod.ext rfl (Subsingleton.elim _ _))
      have ea : (zeroCrossingObj i x).hom ≫ inRightKanDomain.ι.map (kanRight.map (degreeRise h)) = a :=
        (congrArg ((zeroCrossingObj i x).hom ≫ ·) (congrArg inRightKanDomain.ι.map eh)).trans
          (StructuredArrow.w f.hom.hom)
      clear_value h
      subst a
      refine ⟨k, h, ?_⟩
      apply congrArg (StructuredArrow.mk (T := (jOneProperty i).ι))
      exact WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ eh.symm))
  · left
    exact congrArg (StructuredArrow.mk (T := (jOneProperty i).ι))
      (jOneToS_unique i x hx f)

private theorem degreeMap_ext {k l : ℕ} {a b : Fin 2}
    (f g : degreeAt.{u} k a ⟶ degreeAt.{u} l b)
    (h : (AsSmall.down.map f.1).unop = (AsSmall.down.map g.1).unop) : f = g := by
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  have e : AsSmall.down.map f.1 = AsSmall.down.map g.1 := congrArg Quiver.Hom.op h
  exact congrArg AsSmall.up.map e

private theorem jOneComma_zeroSource_ext {n : ℕ} {i : ULift.{u} (Fin (n + 1))}
    {x : ZeroCrossing i.down} {hx : x.isolated} {Y Z : JOneComma i x hx}
    {k : ℕ} {a b : Fin 2}
    (hY : jOneCommaTarget Y = kanRight.obj (degreeAt 0 a))
    (hZ : jOneCommaTarget Z = kanRight.obj (degreeAt k b)) (f g : Y ⟶ Z) : f = g := by
  have u : ∀ (f g : jOneCommaTarget Y ⟶ jOneCommaTarget Z), f = g := by
    rw [hY, hZ]
    intro f g
    apply ObjectProperty.hom_ext
    exact degreeMap_ext _ _ (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact jOneCommaMap_ext f g (u _ _)

private theorem jOneFromTPrime_unique {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌)
    (f : jOneAtTPrime i x hx ⟶ jOneAtOne i x hx h) :
    f = jOneFromTPrime i x hx h := by
  apply jOneCommaMap_ext
  apply ObjectProperty.hom_ext
  apply degreeMap_ext
  have e := congrArg
    (fun f : kanRight.obj (degreeAt x.degree 0) ⟶ kanRight.obj (degreeAt k 1) ↦
      (AsSmall.down.map f.hom.1).unop) (jOneCommaMap_triangle f)
  change (AsSmall.down.map (jOneCommaMap f).hom.1).unop ≫ 𝟙 _ = h at e
  exact (Category.comp_id _).symm.trans e

private theorem lastVertex_constant {k m : ℕ} {h : ⦋k⦌ ⟶ ⦋m⦌}
    (g : ⦋k⦌ ⟶ ⦋0⦌) (w : g ≫ lastVertexMap m = h) :
    zeroOrdinalMap k ≫ lastVertexMap m = h :=
  (congrArg (· ≫ lastVertexMap m) (SimplexCategory.isTerminalZero.hom_ext _ _)).trans w

private theorem jOneCospan_terminal {D : Type u} [SmallCategory D]
    (F : AsSmall.{u} WalkingCospan ⥤ D) (Y : D)
    (a : AsSmall.{u} WalkingCospan) (q : F.obj a ⟶ Y)
    (ha : ∀ b, (F.obj b ⟶ Y) → (b ⟶ a))
    (hu : ∀ b, Subsingleton (F.obj b ⟶ Y)) :
    IsWeaklyContractible (nerve (CostructuredArrow F Y)) := by
  apply isWeaklyContractible_nerve_of_isTerminal (c := CostructuredArrow.mk q)
  refine IsTerminal.ofUniqueHom (fun x ↦ CostructuredArrow.homMk (ha x.left x.hom)
    ((hu x.left).elim _ _)) ?_
  intro B f
  apply CostructuredArrow.hom_ext
  exact congrArg AsSmall.up.map
    (Subsingleton.elim (AsSmall.down.map f.left) (AsSmall.down.map (ha B.left B.hom)))

private theorem jOneAtS_noOne {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌)
    (f : jOneAtOne i x hx h ⟶ jOneAtS i x hx) : False :=
  zeroCrossing_noNull (zeroSingleton i.down) (jOneAtOne i x hx h).right.obj.obj.obj rfl
    f.right.hom.hom.hom

private theorem jOneCospan_overS {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) :
    IsWeaklyContractible (nerve (CostructuredArrow (jOneCospan i x hx) (jOneAtS i x hx))) := by
  refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.left) (𝟙 _) ?_ ?_
  · rintro ⟨_ | (a | a)⟩ f
    · exact (jOneAtS_noOne i x hx (lastVertexMap x.degree) f).elim
    · exact 𝟙 _
    · exact (jOneAtS_noOne i x hx (𝟙 _) f).elim
  · rintro ⟨_ | (a | a)⟩
    · exact ⟨fun f _ ↦ (jOneAtS_noOne i x hx (lastVertexMap x.degree) f).elim⟩
    · exact ⟨fun f g ↦ jOneComma_zeroSource_ext (a := 0) (b := 0) rfl rfl f g⟩
    · exact ⟨fun f _ ↦ (jOneAtS_noOne i x hx (𝟙 _) f).elim⟩

private theorem jOneCospan_overOne {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋x.degree⦌) :
    IsWeaklyContractible (nerve (CostructuredArrow (jOneCospan i x hx) (jOneAtOne i x hx h))) := by
  have hu : ∀ a : AsSmall.{u} WalkingCospan,
      Subsingleton ((jOneCospan i x hx).obj a ⟶ jOneAtOne i x hx h) := by
    rintro ⟨_ | (a | a)⟩
    · exact ⟨fun f g ↦ jOneComma_zeroSource_ext (a := 1) (b := 1) rfl rfl f g⟩
    · exact ⟨fun f g ↦ jOneComma_zeroSource_ext (a := 0) (b := 1) rfl rfl f g⟩
    · exact ⟨fun f g ↦ (jOneFromTPrime_unique i x hx h f).trans
        (jOneFromTPrime_unique i x hx h g).symm⟩
  by_cases hc : zeroOrdinalMap k ≫ lastVertexMap x.degree = h
  · refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.one)
      (jOneFromSPrime i x hx h hc) ?_ hu
    rintro ⟨_ | (a | a)⟩ _
    · exact 𝟙 _
    · exact AsSmall.up.map WalkingCospan.Hom.inl
    · exact AsSmall.up.map WalkingCospan.Hom.inr
  · refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.right)
      (jOneFromTPrime i x hx h) ?_ hu
    rintro ⟨_ | (a | a)⟩ f
    · apply (hc (lastVertex_constant (AsSmall.down.map (jOneCommaMap f).hom.1).unop ?_)).elim
      exact congrArg
        (fun f : kanRight.obj (degreeAt x.degree 0) ⟶ kanRight.obj (degreeAt k 1) ↦
          (AsSmall.down.map f.hom.1).unop) (jOneCommaMap_triangle f)
    · apply (hc (lastVertex_constant (AsSmall.down.map (jOneCommaMap f).hom.1).unop ?_)).elim
      exact congrArg
        (fun f : kanRight.obj (degreeAt x.degree 0) ⟶ kanRight.obj (degreeAt k 1) ↦
          (AsSmall.down.map f.hom.1).unop) (jOneCommaMap_triangle f)
    · exact 𝟙 _

private theorem jOneCospan_cofinal {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) :
    LeanFormalizations.Quasicategories.IsLeftCofinal (nerveMap (jOneCospan i x hx)) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  let F := jOneCospan i x hx
  have ho : IsCofinal (nerveMap F.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
    apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (costructuredArrowOpEquivalence F d.unop).functor)).1
    apply (isWeaklyContractible_nerve_op_iff _).2
    rcases jOneComma_cases i x hx d.unop with e | ⟨k, h, e⟩
    · rw [e]
      exact jOneCospan_overS i x hx
    · rw [e]
      exact jOneCospan_overOne i x hx h
  change IsCofinal (SSet.opFunctor.map (nerveMap F))
  have e : SSet.opFunctor.map (nerveMap F) =
      (nerveOpIso _).inv ≫ nerveMap F.op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (ho.comp (isCofinal_of_isIso _))

open CartesianMonoidalCategory HigherAlgebra.Quasicategory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareBottomEdge)

private def jOneSimplexEdge (k : ℕ) : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  nerveEdge (AsSmall.up.map (lastVertexMap k).op)

private def jOneIndexSquare (k : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve KanDomain.{u} :=
  (jOneSimplexEdge k ▷ Δ[1]) ≫ kanRightChart

private theorem jOneIndexSquare_edges (k : ℕ) :
    squareTopEdge (jOneIndexSquare.{u} k) =
      nerveEdge (kanRight.map (degreeZeroMap (lastVertexMap k))) ∧
    squareLeftEdge (jOneIndexSquare.{u} k) =
      nerveEdge (kanRight.map (degreeRise (𝟙 ⦋k⦌))) ∧
    squareRightEdge (jOneIndexSquare.{u} k) = nerveEdge zeroVertical ∧
    squareBottomEdge (jOneIndexSquare.{u} k) =
      nerveEdge (kanRight.map (degreeOneMap (lastVertexMap k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · have e : j = 0 := Nat.lt_one_iff.1 hj
      subst j
      rfl

private theorem jOneTop_chart (k : ℕ) :
    lift (jOneSimplexEdge.{u} k)
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        SSet.const delta1VertexZero.{u}) ≫ kanRightChart =
      nerveEdge (kanRight.map (degreeZeroMap (lastVertexMap k))) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    rfl

private theorem jOneBottom_chart (k : ℕ) :
    jOneSimplexEdge.{u} k ≫ deltaOpInclOne ≫ kanRightChart =
      nerveEdge (kanRight.map (degreeOneMap (lastVertexMap k))) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    rfl

private theorem degreeVertical_chart (k : ℕ) :
    lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
      SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋k⦌)) : deltaOpNerve.{u} _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ kanRightChart =
      nerveEdge (kanRight.map (degreeRise (𝟙 ⦋k⦌))) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    rfl

private theorem degreeRise_last_base (k : ℕ) :
    (phi.{u} ⋙ Under.forget _).map (degreeRise (𝟙 ⦋k⦌)) =
      dropPoint (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1))) := by
  change (HASpec.Ch04S05S01.cutHom ((𝟙 ⦋k⦌) ≫ castSuccHom k)).toFinStar = _
  rw [Category.id_comp]
  apply Pointed.Hom.ext
  funext j
  cases j with
  | none => rfl
  | some j =>
    have e : j = ⟨j.down⟩ := rfl
    rw [e]
    refine Fin.lastCases ?_ (fun r ↦ ?_) j.down
    · change (cutFun (castSuccHom k) (Fin.last k)).map ULift.up =
        (dropPoint (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1)))).toFun (some ⟨Fin.last k⟩)
      rw [cutFun_castSuccHom, thetaFin_last]
      simp [dropPoint]
    · change (cutFun (castSuccHom k) r.castSucc).map ULift.up =
        (dropPoint (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1)))).toFun (some ⟨r.castSucc⟩)
      rw [cutFun_castSuccHom, thetaFin_castSucc, Option.map_some]
      exact ((dropPoint_preimage ⟨Fin.last k⟩ ⟨r⟩ _).2 (by rw [Fin.succAbove_last])).symm

private theorem degreeZero_last_base (k : ℕ) :
    (phi.{u} ⋙ Under.forget _).map (degreeZeroMap (lastVertexMap k)) =
      finStarRho (FinitePointed.obj.{u} (k + 1)) ⟨Fin.last k⟩ := by
  apply Pointed.Hom.ext
  funext j
  cases j with
  | none => rfl
  | some j =>
    change ULift.{u} (Fin (k + 1)) at j
    change (cutFun (joinLast (lastVertexMap k)) j.down).map ULift.up =
      (if some j = some (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1))) then some (⟨0⟩ : ULift.{u} (Fin 1)) else none)
    rw [cutFun_joinLast]
    by_cases h : j.down = Fin.last k
    · have he : some j = some (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1))) :=
        congrArg some (ULift.ext h)
      rw [h, lcutFun_last, ite_eq_left he]
      rfl
    · have e : lcutFun (lastVertexMap k) j.down = none :=
        (lcutFun_eq_none_iff _ _).2 (fun _ ↦ lt_of_le_of_ne (Fin.le_last _) h)
      have he : some j ≠ some (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1))) :=
        fun q ↦ h (congrArg ULift.down (Option.some.inj q))
      rw [e, ite_eq_right he]
      rfl

private theorem jOneIndexSquare_base (k : ℕ) :
    jOneIndexSquare.{u} k ≫ kanBase = j2BaseSquare (⟨Fin.last k⟩ : ULift.{u} (Fin (k + 1))) := by
  apply HigherAlgebra.Operad.IsSquareOf.eq _ (j2_sides _)
  obtain ⟨ht, hl, hr, hb⟩ := jOneIndexSquare_edges.{u} k
  have edgeOver {X Y : KanDomain.{u}} (f : X ⟶ Y) :
      nerveEdge f ≫ kanBase = nerveEdge ((inRightKanDomain.ι ⋙ retract ⋙ Under.forget _).map f) :=
    nerveEdge_comp_nerveMap _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change squareTopEdge (jOneIndexSquare k) ≫ kanBase = _
    rw [ht, edgeOver]
    exact congrArg nerveEdge (degreeZero_last_base k)
  · change squareLeftEdge (jOneIndexSquare k) ≫ kanBase = _
    rw [hl, edgeOver]
    exact congrArg nerveEdge (degreeRise_last_base k)
  · change squareRightEdge (jOneIndexSquare k) ≫ kanBase = _
    rw [hr, edgeOver]
    exact congrArg nerveEdge (Pointed.Hom.ext (funext fun _ ↦ zero_unique _))
  · change squareBottomEdge (jOneIndexSquare k) ≫ kanBase = _
    rw [hb, edgeOver]
    exact congrArg nerveEdge (Pointed.Hom.ext (funext fun _ ↦ zero_unique _))

private theorem jOneSquare_limit {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F : nerve KanDomain.{u} ⟶ C) (hF : F ≫ p = kanBase)
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ F = overVertexMap γProj p M.val) (k : ℕ) :
    IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ jOneIndexSquare k ≫ F) := by
  have hBase : (jOneIndexSquare k ≫ F) ≫ p = j2BaseSquare (⟨Fin.last k⟩ : ULift.{u} (Fin (k+1))) := by
    rw [Category.assoc, hF, jOneIndexSquare_base]
  obtain ⟨ht, hl, hr, hb⟩ := jOneIndexSquare_edges.{u} k
  have hlv (m : ℕ) : IsCocartesianEdge p (nerveEdge (kanRight.map (degreeRise (𝟙 ⦋m⦌))) ≫ F) := by
    rw [← degreeVertical_chart, Category.assoc, hM]
    exact ((prop_fullSubcategory M).2.2 m).2
  have hi : isInertSimplexHom (lastVertexMap k) := fun j ↦ Fin.elim0 j
  have hd : isInertDeltaOpEdge (jOneSimplexEdge.{u} k) := ⟨0, k, _, rfl, hi⟩
  refine j2_relativeLimit hp _ _ hBase ?_ ?_ ?_ ?_
  · change IsCocartesianEdge p (squareTopEdge (jOneIndexSquare k) ≫ F)
    rw [ht, ← jOneTop_chart, Category.assoc, hM]
    exact ((prop_fullSubcategory M).2.1 0 k (lastVertexMap k) hi rfl).2
  · change IsCocartesianEdge p (squareLeftEdge (jOneIndexSquare k) ≫ F)
    rw [hl]
    exact hlv k
  · change IsCocartesianEdge p (squareRightEdge (jOneIndexSquare k) ≫ F)
    rw [hr, ← zeroVertical_chart, Category.assoc, hM]
    exact ((prop_fullSubcategory M).2.2 0).2
  · change IsCocartesianEdge p (squareBottomEdge (jOneIndexSquare k) ≫ F)
    rw [hb, ← jOneBottom_chart, Category.assoc, Category.assoc, hM]
    exact ((prop_fullSubcategory M).1 _ hd).2

open HigherToposTheory.SimplicialObjectRestriction (FaceCospan)
open HigherToposTheory.LocalMorphismClasses (square_edge_cases)
open scoped CategoryTheory.Prod

private abbrev jOneVertices {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    ObjectProperty (nerve (JZeroPrime i)).HomotopyCategory :=
  fun x ↦ jOneProperty i ((HomotopyCategory.objEquiv x).obj 0)

private abbrev jZeroToKan {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JZeroPrime i ⥤ KanDomain.{u} :=
  jZeroPrimeInclusion i ⋙ (jZeroProperty i).ι ⋙ StructuredArrow.proj _ _

private theorem jOne_constant_zero (k : ℕ) :
    zeroOrdinalMap 0 ≫ lastVertexMap k = lastVertexMap k :=
  (congrArg (· ≫ lastVertexMap k) (Subsingleton.elim (zeroOrdinalMap 0) (𝟙 _))).trans
    (Category.id_comp _)

private def jOneSquareFunctor {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) : SquarePoset.{u} ⥤ JZeroPrime i :=
  commSquareDiagram
    (jOneAtS i x hx).hom
    (jOneAtTPrime i x hx).hom
    (jOneFromS i x hx (lastVertexMap x.degree) (jOne_constant_zero x.degree)).right.hom
    (jOneFromTPrime i x hx (lastVertexMap x.degree)).right.hom
    ((StructuredArrow.w (jOneFromS i x hx (lastVertexMap x.degree)
      (jOne_constant_zero x.degree))).trans
      (StructuredArrow.w (jOneFromTPrime i x hx (lastVertexMap x.degree))).symm)

private abbrev squareCospanInclusion : FaceCospan.{u} ⥤ SquarePoset.{u} :=
  SquareShapeComparison.faceCospanToCospanPoset ⋙ cospanPosetInclusion

private abbrev squareOrigin : SquarePoset.{u} := ⟨(0, 0)⟩

private abbrev squareCospanLeg (a : FaceCospan.{u}) :
    squareOrigin.{u} ⟶ squareCospanInclusion.obj a :=
  homOfLE (show (0, 0) ≤ (squareCospanInclusion.obj a).down from
    ⟨Fin.zero_le _, Fin.zero_le _⟩)

private noncomputable abbrev squareCospanCone :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ nerve SquarePoset.{u} :=
  faceSquareShapeIso.hom ≫ squareIsoNerve.hom

private theorem squareCospanCone_prefix :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ squareCospanCone.{u} =
      nerveMap squareCospanInclusion := by
  change ((simplicialJoinInr Δ[0] _ ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveFaceCospanIsoHorn.hom)) ≫
      horn22LeftConeIsoSquare.hom) ≫ squareIsoNerve.hom = _
  rw [simplicialJoinInr_naturality, Category.assoc, Category.assoc,
    simplicialJoinInr_horn22LeftConeIsoSquare]
  dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem squareCospanCone_point :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ squareCospanCone.{u} =
      SSet.const (nerveVertex squareOrigin.{u}) := by
  change ((simplicialJoinInl Δ[0] _ ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveFaceCospanIsoHorn.hom)) ≫
      horn22LeftConeIsoSquare.hom) ≫ squareIsoNerve.hom = _
  rw [simplicialJoinInl_naturality, Category.id_comp, Category.assoc,
    simplicialJoinInl_horn22LeftConeIsoSquare]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  rfl

private theorem jOneSquareFunctor_property {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) (a : FaceCospan.{u}) :
    jOneProperty i ((jOneSquareFunctor i x hx).obj (squareCospanInclusion.obj a)) := by
  obtain ⟨_ | (_ | _)⟩ := a
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem jOneSquareFunctor_cospan {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) :
    toComma (jOneSquareFunctor i x hx) squareCospanLeg (jOneSquareFunctor_property i x hx) =
      jOneCospan i x hx := by
  refine Functor.hext (fun a ↦ ?_) (fun a b f ↦ ?_)
  · obtain ⟨_ | (_ | _)⟩ := a <;> rfl
  · obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    change WidePullbackShape.Hom a b at f
    cases f with
    | id a =>
      change HEq ((toComma (jOneSquareFunctor i x hx) squareCospanLeg
        (jOneSquareFunctor_property i x hx)).map (𝟙 (AsSmall.up.obj a)))
        ((jOneCospan i x hx).map (𝟙 (AsSmall.up.obj a)))
      obtain _ | (_ | _) := a <;>
        exact heq_of_eq ((CategoryTheory.Functor.map_id _ _).trans (CategoryTheory.Functor.map_id _ _).symm)
    | term a => cases a <;> rfl

private theorem relativeLimit_restrict_iff {A B C E : SSet.{u}} [C.Quasicategory]
    [E.Quasicategory] (p : C ⟶ E) [InnerFibration p] {j : A ⟶ B}
    (hj : IsCofinal (opFunctor.map j)) (c : simplicialLeftCone B ⟶ C) :
    IsRelativeLimitDiagram p c ↔ IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map j ≫ c) := by
  have : C.op.Quasicategory := quasicategory_op
  have : E.op.Quasicategory := quasicategory_op
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  refine (isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      (opFunctor.map p) hj (oppositeLimitConeDiagram c)).trans
        (Iff.trans ?_ (isRelativeColimitDiagram_iff_relativeColimits _ _).symm))
  exact iff_of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p))
    (HigherAlgebra.Quasicategory.oppositeLimitConeDiagram_map_comp j c).symm)

private theorem jOne_relativeComma_restrict {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) [InnerFibration p] {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) (G : nerve (JZeroPrime i) ⟶ C) :
    IsRelativeLimitDiagram p (inducedRightCommaCone (jOneVertices i) G
      (nerveVertex (primeCrossing i x hx))) ↔
      IsRelativeLimitDiagram p
        (squareCospanCone ≫ nerveMap (jOneSquareFunctor i x hx) ≫ G) := by
  let P := jOneVertices i
  let d := primeCrossing i x hx
  let J := jOneSquareFunctor i x hx
  have key : ∀ σ : (Δ[0] : SSet.{u}) ⟶ nerve (JZeroPrime i), σ = SSet.const (nerveVertex d) →
      (IsRelativeLimitDiagram p (coLinkEvaluation (fullSubcategory (nerve (JZeroPrime i)) P).ι σ ≫ G) ↔
        IsRelativeLimitDiagram p (squareCospanCone ≫ nerveMap J ≫ G)) := by
    rintro _ rfl
    obtain ⟨e₀, he₀⟩ := HigherAlgebra.Limits.exists_iso_fullSubcategory P
    let e : nerve (jOneProperty i).FullSubcategory ≅
        (fullSubcategory (nerve (JZeroPrime i)) P : SSet.{u}) := e₀
    have he : e.hom ≫ (fullSubcategory (nerve (JZeroPrime i)) P).ι =
        nerveMap (jOneProperty i).ι := he₀
    let L := jOneCospan i x hx
    let M : pullback (nerveMap (jOneProperty i).ι) (simplicialUndercategoryProjection
        (SSet.const (nerveVertex d) : (Δ[0] : SSet.{u}) ⟶ nerve (JZeroPrime i))) ⟶
        relativeCoLink (fullSubcategory (nerve (JZeroPrime i)) P).ι (SSet.const (nerveVertex d)) :=
      (pullbackSymmetry _ _).hom ≫ pullback.map _ _ _ _ (𝟙 _) e.hom (𝟙 _)
        (by simp) (by
          rw [Category.comp_id]
          exact he.symm)
    have hM : IsIso M := by
      dsimp only [M]
      infer_instance
    let m := nerveMap L ≫ nerveStructuredArrowToPullback (jOneProperty i).ι d ≫ M
    have hm : IsCofinal (opFunctor.map m) := by
      rw [CategoryTheory.Functor.map_comp]
      exact ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (jOneCospan_cofinal i x hx)).comp
        (isCofinal_of_isIso _)
    have hfst : m ≫ pullback.fst _ _ = nerveMap L ≫
        nerveStructuredArrowToPullback (jOneProperty i).ι d ≫ pullback.snd _ _ := by
      dsimp only [m, M]
      simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
        pullbackSymmetry_hom_comp_fst]
    have hcone : simplicialLeftConeFunctor.map m ≫
        coLinkEvaluation (fullSubcategory (nerve (JZeroPrime i)) P).ι (SSet.const (nerveVertex d)) =
          squareCospanCone ≫ nerveMap J := by
      change simplicialJoinBifunctor.map (𝟙 _ ×ₘ m) ≫ _ = _
      rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, hfst]
      have h := HigherAlgebra.Limits.homEquiv_toComma J squareCospanLeg
        (jOneSquareFunctor_property i x hx) squareCospanCone_point squareCospanCone_prefix
      rw [jOneSquareFunctor_cospan] at h
      exact h
    let c : simplicialLeftCone (relativeCoLink (fullSubcategory (nerve (JZeroPrime i)) P).ι
      (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve (JZeroPrime i))) ⟶ C :=
        coLinkEvaluation (fullSubcategory (nerve (JZeroPrime i)) P).ι
          (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve (JZeroPrime i)) ≫ G
    refine (relativeLimit_restrict_iff p hm c).trans ?_
    apply iff_of_eq
    apply congrArg (IsRelativeLimitDiagram p)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) hcone).trans (Category.assoc _ _ _))
  exact key _ (SSet.yonedaEquiv_symm_zero _)

private theorem jOneSquareFunctor_projection {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (x : ZeroCrossing i.down) (hx : x.isolated) :
    squareIsoNerve.hom ≫ nerveMap (jOneSquareFunctor i x hx ⋙ jZeroToKan i) =
      jOneIndexSquare x.degree := by
  let J := jOneSquareFunctor i x hx ⋙ jZeroToKan i
  let σ := squareIsoNerve.{u}.hom ≫ nerveMap J
  let τ := jOneIndexSquare.{u} x.degree
  have edge_chart {a b : Fin 2 × Fin 2} (f : (⟨a⟩ : SquarePoset.{u}) ⟶ ⟨b⟩)
      (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (he : e ≫ squareIsoNerve.hom = nerveEdge f) :
      e ≫ σ = nerveEdge (J.map f) := by
    rw [show e ≫ σ = (e ≫ squareIsoNerve.hom) ≫ nerveMap J by exact (Category.assoc _ _ _).symm, he,
      nerveEdge_comp_nerveMap]
  have ht : squareTopEdge σ = squareTopEdge τ := by
    rw [(jOneIndexSquare_edges x.degree).1]
    apply edge_chart (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)) _ _
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · obtain rfl := Nat.lt_one_iff.1 hj
      rfl
  have hl : squareLeftEdge σ = squareLeftEdge τ := by
    rw [(jOneIndexSquare_edges x.degree).2.1]
    apply edge_chart (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)) _ _
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · obtain rfl := Nat.lt_one_iff.1 hj
      rfl
  have hr : squareRightEdge σ = squareRightEdge τ := by
    rw [(jOneIndexSquare_edges x.degree).2.2.1]
    let f : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
      homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
    have e : J.map f = zeroVertical := by
      change kanRight.map (degreeRise (zeroOrdinalMap 0)) = zeroVertical
      rw [show zeroOrdinalMap 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
      rfl
    refine (edge_chart f _ ?_).trans (congrArg nerveEdge e)
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · obtain rfl := Nat.lt_one_iff.1 hj
      rfl
  have hb : squareBottomEdge σ = squareBottomEdge τ := by
    rw [(jOneIndexSquare_edges x.degree).2.2.2]
    apply edge_chart (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)) _ _
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · obtain rfl := Nat.lt_one_iff.1 hj
      rfl
  have hd : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ τ := by
    let f : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
      homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide)
    have hf : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ squareIsoNerve.hom =
        nerveEdge f := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases j <;> rfl
      · obtain rfl := Nat.lt_one_iff.1 hj
        rfl
    rw [edge_chart f _ hf]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · obtain rfl := Nat.lt_one_iff.1 hj
      rfl
  change σ = τ
  refine HigherAlgebra.nerve_hom_ext_of_edges fun t ↦ ?_
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.surjective t
  suffices h : t ≫ σ = t ≫ τ from
    by simpa only [SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv h
  rcases square_edge_cases t with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a, b⟩ := v
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans
      (SSet.const_comp _ _).symm)
    have vertex {s t : (Δ[1] : SSet.{u}) ⟶ nerve KanDomain.{u}} (h : s = t) :
        s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) =
          t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) := by rw [h]
    fin_cases b
    · exact vertex ht
    · exact vertex hb
  · exact ht
  · exact hb
  · exact hl
  · exact hr
  · exact hd

private theorem jOneRightKan {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
    (hp : isInfinityOperad C p) (F : nerve KanDomain.{u} ⟶ C) (hF : F ≫ p = kanBase)
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ F = overVertexMap γProj p M.val)
    {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    let G := nerveMap (jZeroToKan i) ≫ F
    IsPointwiseRelativeRightKanExtension (jOneVertices i) ((fullSubcategory _ (jOneVertices i)).ι ≫ G)
      p (nerveMap (jZeroToKan i) ≫ kanBase) G := by
  let G := nerveMap (jZeroToKan i) ≫ F
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  refine ⟨rfl, (Category.assoc _ _ _).trans (congrArg (nerveMap (jZeroToKan i) ≫ ·) hF),
    fun v ↦ ?_⟩
  obtain ⟨d, rfl⟩ := nerveVertex_surjective v
  obtain ⟨⟨X, hX⟩⟩ := d
  rcases hX with hnull | ⟨x, hx, rfl⟩
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included _ p G _ (Or.inl hnull)
  · apply (jOne_relativeComma_restrict p i x hx G).2
    have e : squareCospanCone ≫ nerveMap (jOneSquareFunctor i x hx) ≫ G =
        faceSquareShapeIso.hom ≫ jOneIndexSquare x.degree ≫ F := by
      calc
        _ = faceSquareShapeIso.hom ≫
            (squareIsoNerve.hom ≫ nerveMap (jOneSquareFunctor i x hx ⋙ jZeroToKan i)) ≫ F := by
          simp only [squareCospanCone, G, Category.assoc]
          rfl
        _ = _ := by rw [jOneSquareFunctor_projection]
    let iso := nerveFaceCospanIsoHorn.{u}
    have he : IsCofinal (opFunctor.map iso.hom) := isCofinal_of_isIso _
    have hl := (relativeLimit_restrict_iff p he _).1 (jOneSquare_limit hp F hF M hM x.degree)
    have e' : simplicialLeftConeFunctor.map iso.hom ≫
        (horn22LeftConeIsoSquare.hom ≫ jOneIndexSquare x.degree ≫ F) =
        faceSquareShapeIso.hom ≫ jOneIndexSquare x.degree ≫ F :=
      (Category.assoc _ _ _).symm
    exact e.symm ▸ (e' ▸ hl)

private theorem extendRelativeColimitCone {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F : B ⟶ D} {p : D ⟶ E} [InnerFibration p]
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {G : B ⟶ E}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F)
    {c : simplicialRightCone (fullSubcategory B P : SSet.{u}) ⟶ D}
    {b : simplicialRightCone B ⟶ E}
    (hc : simplicialRightConeDiagram.app _ ≫ c = (fullSubcategory B P).ι ≫ F)
    (hb : simplicialRightConeDiagram.app _ ≫ b = F ≫ p)
    (hcb : c ≫ p = simplicialRightConeFunctor.map (fullSubcategory B P).ι ≫ b)
    (hl : HigherToposTheory.IsRelativeColimitDiagram p c) :
    ∃ a : simplicialRightCone B ⟶ D, simplicialRightConeDiagram.app _ ≫ a = F ∧
      a ≫ p = b ∧ simplicialRightConeFunctor.map (fullSubcategory B P).ι ≫ a = c ∧
      HigherToposTheory.IsRelativeColimitDiagram p a := by
  let j := (fullSubcategory B P).ι
  let u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (j ≫ F) :=
    (simplicialUndercategoryHomEquiv (j ≫ F) Δ[0]).symm ⟨c, hc⟩
  let v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (F ≫ p) :=
    (simplicialUndercategoryHomEquiv (F ≫ p) Δ[0]).symm ⟨b, hb⟩
  let z : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory j F p :=
    pullback.lift u v (by
      apply (simplicialUndercategoryHomEquiv (j ≫ F ≫ p) Δ[0]).injective
      apply Subtype.ext
      simp only [simplicialUndercategoryHomEquiv_change, u, v, Equiv.apply_symm_apply,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact hcb)
  let r := simplicialUndercategoryRelativeComparison j F p
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension hF
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hr
  let w := z ≫ s
  have hw : w ≫ r = z := by rw [show w = z ≫ s from rfl, Category.assoc, hs, Category.comp_id]
  have h₁ : w ≫ simplicialUndercategoryChange (r := j ≫ F) F j (𝟙 D) (by simp) = u := by
    rw [← simplicialUndercategoryRelativeComparison_fst, ← Category.assoc, hw, pullback.lift_fst]
  have h₂ : w ≫ simplicialUndercategoryChange (r := F ≫ p) F (𝟙 B) p (by simp) = v := by
    rw [← simplicialUndercategoryRelativeComparison_snd, ← Category.assoc, hw, pullback.lift_snd]
  let a := (simplicialUndercategoryHomEquiv F Δ[0] w).val
  have ha : simplicialRightConeDiagram.app _ ≫ a = F :=
    (simplicialUndercategoryHomEquiv F Δ[0] w).property
  have hr₁ : simplicialRightConeFunctor.map j ≫ a = c := by
    have e := simplicialUndercategoryHomEquiv_change (r := j ≫ F) F j (𝟙 D) (by simp) w
    rw [h₁] at e
    change simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ a = c
    simpa only [a, u, Equiv.apply_symm_apply, Category.comp_id] using e.symm
  have hr₂ : a ≫ p = b := by
    have e := simplicialUndercategoryHomEquiv_change (r := F ≫ p) F (𝟙 B) p (by simp) w
    rw [h₂] at e
    simpa only [a, v, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] using e.symm
  refine ⟨a, ha, hr₂, hr₁, (isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hF a ha).2 ?_⟩
  change HigherToposTheory.IsRelativeColimitDiagram p (simplicialRightConeFunctor.map j ≫ a)
  exact hr₁.symm ▸ hl

private theorem oppositeLimitCone_post {A B D : SSet.{u}}
    (c : simplicialLeftCone A ⟶ B) (f : B ⟶ D) :
    oppositeLimitConeDiagram (c ≫ f) = oppositeLimitConeDiagram c ≫ opFunctor.map f := by
  rw [oppositeLimitConeDiagram, oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp,
    Category.assoc]

private theorem extendRelativeLimitCone {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F : B ⟶ D} {p : D ⟶ E} [InnerFibration p]
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {G : B ⟶ E}
    (hF : IsPointwiseRelativeRightKanExtension P F₀ p G F)
    {c : simplicialLeftCone (fullSubcategory B P : SSet.{u}) ⟶ D}
    {b : simplicialLeftCone B ⟶ E}
    (hc : simplicialLeftConeDiagram.app _ ≫ c = (fullSubcategory B P).ι ≫ F)
    (hb : simplicialLeftConeDiagram.app _ ≫ b = F ≫ p)
    (hcb : c ≫ p = simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ b)
    (hl : IsRelativeLimitDiagram p c) :
    ∃ a : simplicialLeftCone B ⟶ D, simplicialLeftConeDiagram.app _ ≫ a = F ∧
      a ≫ p = b ∧ simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ a = c ∧
      IsRelativeLimitDiagram p a := by
  let : B.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  let e := fullSubcategoryOppositeIso P
  let c' := simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram c
  have hc' : simplicialRightConeDiagram.app _ ≫ c' =
      (fullSubcategory B.op (oppositeObjectProperty P)).ι ≫ opFunctor.map F := by
    rw [show c' = simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram c from rfl,
      ← simplicialRightConeDiagram.naturality_assoc, oppositeLimitConeDiagram_diagram, hc,
      CategoryTheory.Functor.map_comp, ← Category.assoc, ← fullSubcategoryOppositeIso_hom_ι]
    change (e.inv ≫ e.hom ≫ (fullSubcategory B.op (oppositeObjectProperty P)).ι) ≫
      opFunctor.map F = _
    rw [Iso.inv_hom_id_assoc]
  have hb' : simplicialRightConeDiagram.app B.op ≫ oppositeLimitConeDiagram b =
      opFunctor.map F ≫ opFunctor.map p := by
    rw [oppositeLimitConeDiagram_diagram, hb, CategoryTheory.Functor.map_comp]
  have hcb' : c' ≫ opFunctor.map p =
      simplicialRightConeFunctor.map (fullSubcategory B.op (oppositeObjectProperty P)).ι ≫
        oppositeLimitConeDiagram b := by
    rw [show c' = simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram c from rfl,
      Category.assoc, ← oppositeLimitCone_post, hcb, oppositeLimitConeDiagram_map_comp,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← fullSubcategoryOppositeIso_hom_ι,
      Iso.inv_hom_id_assoc]
  have hl' : HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p) c' := by
    exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      (opFunctor.map p) (isCofinal_of_isIso e.inv) _).1
      ((isRelativeColimitDiagram_iff_relativeColimits _ _).1 hl)
  have hF' := (isPointwiseRelativeRightKanExtension_iff_opposite P F₀ p G F).1 hF
  obtain ⟨a', ha', hap', hac', hal'⟩ := extendRelativeColimitCone hF' hc' hb' hcb' hl'
  obtain ⟨a, rfl⟩ := (oppositeLimitConeDiagram_bijective B D).2 a'
  refine ⟨a, ?_, ?_, ?_, (isRelativeColimitDiagram_iff_relativeColimits _ _).2 hal'⟩
  · rw [oppositeLimitConeDiagram_diagram] at ha'
    exact opEquivalence.fullyFaithfulFunctor.map_injective ha'
  · exact (oppositeLimitConeDiagram_bijective B E).1 ((oppositeLimitCone_post a p).trans hap')
  · apply (oppositeLimitConeDiagram_bijective _ _).1
    rw [oppositeLimitConeDiagram_map_comp, ← fullSubcategoryOppositeIso_hom_ι,
      CategoryTheory.Functor.map_comp, Category.assoc, hac']
    change _ ≫ (simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram c) = _
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

private abbrev JOne {n : ℕ} (i : ULift.{u} (Fin (n + 1))) := (jOneProperty i).FullSubcategory

private abbrev jOneNull {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : MarkedComma i) (hY : inNullBlock Y.right.obj) : JOne i :=
  ⟨⟨⟨Y, Or.inl hY⟩⟩, Or.inl hY⟩

private def jOneHom {n : ℕ} {i : ULift.{u} (Fin (n + 1))} {X Y : JOne i}
    (f : X.obj.obj.obj ⟶ Y.obj.obj.obj) : X ⟶ Y :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f, jOne_all_arrows i X.property Y.property _⟩

private theorem jOneHom_ext {n : ℕ} {i : ULift.{u} (Fin (n + 1))} {X Y : JOne i}
    (f g : X ⟶ Y) (h : f.hom.hom.hom = g.hom.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ h))

private abbrev jTwoRightStart {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JOne i :=
  ⟨jOneS i, Or.inr rfl⟩

private noncomputable def jTwoLeftMark {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    MarkedComma i :=
  StructuredArrow.mk (Y := kanLeft.obj (nullUnderOneSection.obj (FinitePointed.obj n))) (j2Left i)

private def jTwoRightMark {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : MarkedComma i :=
  StructuredArrow.mk (Y := kanRight.obj (zeroAt 1))
    ((jOneS i).obj.obj.hom ≫ inRightKanDomain.ι.map zeroVertical)

private noncomputable abbrev jTwoLeft {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JOne i :=
  jOneNull i (jTwoLeftMark i) (by intro _; rfl)

private abbrev jTwoCorner {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JOne i :=
  jOneNull i (jTwoRightMark i) rfl

private def jTwoRightLeg {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    jTwoRightStart i ⟶ jTwoCorner i :=
  jOneHom (StructuredArrow.homMk zeroVertical rfl)

private noncomputable def jTwoLeftLeg {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    jTwoLeft i ⟶ jTwoCorner i :=
  jOneHom (StructuredArrow.homMk (zeroBottom n)
    ((j2_comm i).symm.trans (congrArg (· ≫ inRightKanDomain.ι.map zeroVertical) (jOneS_hom i).symm)))

private noncomputable def jTwoCospan {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    AsSmall.{u} WalkingCospan ⥤ JOne i :=
  AsSmall.down ⋙ cospan (jTwoRightLeg i) (jTwoLeftLeg i)

private def nullDropFactor {n : ℕ} (i : ULift.{u} (Fin (n + 1))) {Q : FinitePointed.{u}}
    (f : FinitePointed.obj.{u} (n + 1) ⟶ Q) : FinitePointed.obj.{u} n ⟶ Q :=
  ⟨fun j ↦ f.toFun (j.map fun k ↦ ⟨i.down.succAbove k.down⟩), f.map_point⟩

private theorem nullDropFactor_comp {n : ℕ} (i : ULift.{u} (Fin (n + 1))) {Q : FinitePointed.{u}}
    (f : FinitePointed.obj.{u} (n + 1) ⟶ Q) (hf : f.toFun (some i) = none) :
    dropPoint i ≫ nullDropFactor i f = f := by
  apply Pointed.Hom.ext
  funext j
  cases j with
  | none => rfl
  | some j =>
    change ULift.{u} (Fin (n + 1)) at j
    by_cases e : j = i
    · subst j
      change (nullDropFactor i f).toFun ((dropPoint i).toFun (some i)) = f.toFun (some i)
      rw [show (dropPoint i).toFun (some i) = none by simp [dropPoint], (nullDropFactor i f).map_point, hf]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ e (ULift.ext h))
      have he : (dropPoint i).toFun (some j) = some ⟨k⟩ :=
        (dropPoint_preimage i ⟨k⟩ (some j)).2 (congrArg some (ULift.ext hk.symm))
      change (nullDropFactor i f).toFun ((dropPoint i).toFun (some j)) = f.toFun (some j)
      rw [he]
      exact congrArg f.toFun (congrArg some (ULift.ext hk))

private theorem dropPoint_hom_ext {n : ℕ} (i : ULift.{u} (Fin (n + 1))) {Q : FinitePointed.{u}}
    (f g : FinitePointed.obj.{u} n ⟶ Q) (h : dropPoint i ≫ f = dropPoint i ≫ g) : f = g := by
  apply Pointed.Hom.ext
  funext a
  cases a with
  | none => exact f.map_point.trans g.map_point.symm
  | some a =>
    have e := congrArg (fun p : FinitePointed.obj (n + 1) ⟶ Q ↦
      p.toFun (some ⟨i.down.succAbove a.down⟩)) h
    change f.toFun ((dropPoint i).toFun (some ⟨i.down.succAbove a.down⟩)) =
      g.toFun ((dropPoint i).toFun (some ⟨i.down.succAbove a.down⟩)) at e
    rwa [(dropPoint_preimage i a _).2 rfl] at e

private def cylinderLeftLift {X : I₀.{u}} {Y : Cylinder.{u}} (f : X ⟶ retract.obj Y) :
    includeLeft.obj X ⟶ Y :=
  match Y with
  | .inl _ => f
  | .inr _ => f

private theorem retract_cylinderLeftLift {X : I₀.{u}} {Y : Cylinder.{u}} (f : X ⟶ retract.obj Y) :
    retract.map (cylinderLeftLift f) = f := by cases Y <;> rfl

private theorem retract_left_hom_ext {X : I₀.{u}} {Y : Cylinder.{u}}
    (f g : includeLeft.obj X ⟶ Y) (h : retract.map f = retract.map g) : f = g := by
  cases Y <;> exact h

private theorem retract_null {Y : Cylinder.{u}} (h : inNullBlock Y) :
    isNullFinStar (retract.obj Y).hom := by
  cases Y with
  | inl Y => exact h
  | inr Y => exact retract_phi_isNull h

private theorem markedNull_kills {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : MarkedComma i) (hY : inNullBlock Y.right.obj) :
    (retract.map Y.hom).right.toFun (some i) = none := by
  have h := congrArg (fun f : FinitePointed.obj.{u} 1 ⟶ (retract.obj Y.right.obj).right ↦
    f.toFun (some ⟨Fin.last 0⟩)) (Under.w (retract.map Y.hom))
  exact h.trans (retract_null hY _)

private noncomputable def jTwoLeftUnderFactor {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : MarkedComma i) (hY : inNullBlock Y.right.obj) :
    (nullUnderOneSection.obj (FinitePointed.obj n)).obj ⟶ retract.obj Y.right.obj :=
  Under.homMk (nullDropFactor i (retract.map Y.hom).right) (by
    apply Pointed.Hom.ext
    funext j
    exact ((nullDropFactor i (retract.map Y.hom).right).map_point).trans (retract_null hY j).symm)

private theorem jTwoLeft_retract {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (retract.map (j2Left i)).right = dropPoint i := rfl

private noncomputable def jTwoFromLeft {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : JOne i) (hY : inNullBlock Y.obj.obj.obj.right.obj) : jTwoLeft i ⟶ Y :=
  jOneHom (StructuredArrow.homMk
    (ObjectProperty.homMk (cylinderLeftLift (jTwoLeftUnderFactor i Y.obj.obj.obj hY))) (by
      apply retract_left_hom_ext
      rw [retract.map_comp]
      apply Under.UnderMorphism.ext
      change dropPoint i ≫ (retract.map (cylinderLeftLift
        (jTwoLeftUnderFactor i Y.obj.obj.obj hY))).right = (retract.map Y.obj.obj.obj.hom).right
      rw [retract_cylinderLeftLift]
      exact nullDropFactor_comp i _ (markedNull_kills i _ hY)))

private theorem jTwoFromLeft_unique {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : JOne i) (hY : inNullBlock Y.obj.obj.obj.right.obj) (f : jTwoLeft i ⟶ Y) :
    f = jTwoFromLeft i Y hY := by
  apply jOneHom_ext
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  apply retract_left_hom_ext
  apply Under.UnderMorphism.ext
  apply dropPoint_hom_ext i
  have w := congrArg (fun k : includeLeft.obj (marked i) ⟶ Y.obj.obj.obj.right.obj ↦
    (retract.map k).right) (StructuredArrow.w f.hom.hom.hom)
  change (retract.map (j2Left i ≫ f.hom.hom.hom.right.hom)).right =
    (retract.map Y.obj.obj.obj.hom).right at w
  have w' : dropPoint i ≫ (retract.map f.hom.hom.hom.right.hom).right =
      (retract.map Y.obj.obj.obj.hom).right :=
    (congrArg Under.Hom.right (retract.map_comp _ _)).symm.trans w
  change _ = dropPoint i ≫ (retract.map (cylinderLeftLift
    (jTwoLeftUnderFactor i Y.obj.obj.obj hY))).right
  rw [retract_cylinderLeftLift]
  exact w'.trans (nullDropFactor_comp i _ (markedNull_kills i _ hY)).symm

private theorem rightZero_hom_ext {a : Fin 2} {Y : Cylinder.{u}}
    (f g : includeRight.obj (degreeAt 0 a) ⟶ Y) : f = g := by
  cases Y with
  | inl Y => exact PEmpty.elim f
  | inr Y =>
    change degreeAt 0 a ⟶ Y at f g
    apply Prod.ext
    · have e : AsSmall.down.map f.1 = AsSmall.down.map g.1 :=
        congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext
          (AsSmall.down.map f.1).unop (AsSmall.down.map g.1).unop)
      exact congrArg AsSmall.up.map e
    · exact Subsingleton.elim _ _

private theorem jTwoFromRightStart_ext {n : ℕ} (i : ULift.{u} (Fin (n + 1))) (Y : JOne i)
    (f g : jTwoRightStart i ⟶ Y) : f = g :=
  jOneHom_ext _ _ (StructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (rightZero_hom_ext (a := 0) _ _)))

private theorem jTwoFromCorner_ext {n : ℕ} (i : ULift.{u} (Fin (n + 1))) (Y : JOne i)
    (f g : jTwoCorner i ⟶ Y) : f = g :=
  jOneHom_ext _ _ (StructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (rightZero_hom_ext (a := 1) _ _)))

private theorem zeroVertical_factor {Y : KanDomain.{u}} (hY : inNullBlock Y.obj)
    (f : kanRight.obj (zeroAt 0) ⟶ Y) :
    ∃ g : kanRight.obj (zeroAt 1) ⟶ Y, zeroVertical ≫ g = f := by
  obtain ⟨Y, h⟩ := Y
  cases Y with
  | inl Y => exact PEmpty.elim f.hom
  | inr Y =>
    let g : degreeAt.{u} 0 1 ⟶ Y :=
      (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj Y.1).unop).op,
        homOfLE (show (1 : Fin 2) ≤ Y.2.down from le_of_eq hY.symm))
    refine ⟨ObjectProperty.homMk g, ?_⟩
    exact ObjectProperty.hom_ext _ (rightZero_hom_ext (a := 0) _ _)

private theorem jTwoFromRightStart_factors {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (Y : JOne i) (hY : inNullBlock Y.obj.obj.obj.right.obj) (f : jTwoRightStart i ⟶ Y) :
    Nonempty (jTwoCorner i ⟶ Y) := by
  let Y' := Y.obj.obj.obj
  let f' : (jOneS i).obj.obj ⟶ Y' := f.hom.hom.hom
  obtain ⟨g, hg⟩ := zeroVertical_factor hY f'.right
  refine ⟨jOneHom (StructuredArrow.homMk g ?_)⟩
  change ((jOneS i).obj.obj.hom ≫ inRightKanDomain.ι.map zeroVertical) ≫ inRightKanDomain.ι.map g = Y'.hom
  exact (((Category.assoc _ _ _).trans
    (congrArg ((jOneS i).obj.obj.hom ≫ ·) (inRightKanDomain.ι.map_comp _ _).symm)).trans
    (congrArg (fun z ↦ (jOneS i).obj.obj.hom ≫ inRightKanDomain.ι.map z) hg)).trans
    (StructuredArrow.w f')

private theorem jTwoCorner_noStart {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (f : jTwoCorner i ⟶ jTwoRightStart i) : False :=
  zeroCrossing_noNull (zeroSingleton i.down) (jTwoRightMark i) rfl f.hom.hom.hom

private theorem jTwoLeft_noStart {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (f : jTwoLeft i ⟶ jTwoRightStart i) : False :=
  zeroCrossing_noNull (zeroSingleton i.down) (jTwoLeftMark i) (by intro _; rfl) f.hom.hom.hom

private theorem jTwoCospan_overStart {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    IsWeaklyContractible (nerve (CostructuredArrow (jTwoCospan i) (jTwoRightStart i))) := by
  refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.left) (𝟙 _) ?_ ?_
  · rintro ⟨_ | (_ | _)⟩ f
    · exact (jTwoCorner_noStart i f).elim
    · exact 𝟙 _
    · exact (jTwoLeft_noStart i f).elim
  · rintro ⟨_ | (_ | _)⟩
    · exact ⟨fun f _ ↦ (jTwoCorner_noStart i f).elim⟩
    · exact ⟨jTwoFromRightStart_ext i _⟩
    · exact ⟨fun f _ ↦ (jTwoLeft_noStart i f).elim⟩

private theorem jTwoCospan_overNull {n : ℕ} (i : ULift.{u} (Fin (n + 1))) (Y : JOne i)
    (hY : inNullBlock Y.obj.obj.obj.right.obj) :
    IsWeaklyContractible (nerve (CostructuredArrow (jTwoCospan i) Y)) := by
  have hu : ∀ a : AsSmall.{u} WalkingCospan, Subsingleton ((jTwoCospan i).obj a ⟶ Y) := by
    rintro ⟨_ | (_ | _)⟩
    · exact ⟨jTwoFromCorner_ext i _⟩
    · exact ⟨jTwoFromRightStart_ext i _⟩
    · exact ⟨fun f g ↦ (jTwoFromLeft_unique i Y hY f).trans (jTwoFromLeft_unique i Y hY g).symm⟩
  by_cases hc : Nonempty (jTwoCorner i ⟶ Y)
  · obtain ⟨g⟩ := hc
    refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.one) g ?_ hu
    rintro ⟨_ | (_ | _)⟩ _
    · exact 𝟙 _
    · exact AsSmall.up.map WalkingCospan.Hom.inl
    · exact AsSmall.up.map WalkingCospan.Hom.inr
  · refine jOneCospan_terminal _ _ (AsSmall.up.obj WalkingCospan.right) (jTwoFromLeft i Y hY) ?_ hu
    rintro ⟨_ | (_ | _)⟩ f
    · exact (hc ⟨f⟩).elim
    · exact (hc (jTwoFromRightStart_factors i Y hY f)).elim
    · exact 𝟙 _

private theorem jTwoCospan_cofinal {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    LeanFormalizations.Quasicategories.IsLeftCofinal (nerveMap (jTwoCospan i)) := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  let F := jTwoCospan i
  have ho : IsCofinal (nerveMap F.op) := by
    refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
    apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (costructuredArrowOpEquivalence F d.unop).functor)).1
    apply (isWeaklyContractible_nerve_op_iff _).2
    obtain ⟨⟨Y, hY⟩⟩ := d
    rcases hY with hY | rfl
    · exact jTwoCospan_overNull i _ hY
    · exact jTwoCospan_overStart i
  change IsCofinal (opFunctor.map (nerveMap F))
  have e : opFunctor.map (nerveMap F) =
      (nerveOpIso _).inv ≫ nerveMap F.op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (ho.comp (isCofinal_of_isIso _))

section

set_option backward.isDefEq.respectTransparency false

private theorem jTwoCospan_obj_injective {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    Function.Injective (jTwoCospan i).obj := by
  let tag : Cylinder.{u} → Option (Fin 2) := fun y ↦ match y with
    | .inl _ => none
    | .inr y => some y.2.down
  rintro ⟨_ | (_ | _)⟩ ⟨_ | (_ | _)⟩ e
  all_goals try rfl
  all_goals
    have h := congrArg (fun y : JOne i ↦ tag y.obj.obj.obj.right.obj) e
    exfalso
    first
    | exact (show (some 1 : Option (Fin 2)) ≠ some 0 by decide) h
    | exact (show (some 1 : Option (Fin 2)) ≠ none by decide) h
    | exact (show (some 0 : Option (Fin 2)) ≠ some 1 by decide) h
    | exact (show (some 0 : Option (Fin 2)) ≠ none by decide) h
    | exact (show (none : Option (Fin 2)) ≠ some 1 by decide) h
    | exact (show (none : Option (Fin 2)) ≠ some 0 by decide) h

private instance jTwoCospan_faithful {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (jTwoCospan i).Faithful where
  map_injective {_ _} := fun {_ _} _ ↦ Subsingleton.elim _ _

private noncomputable def jTwoHornMap {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (Λ[2, 2] : SSet.{u}) ⟶ nerve (JOne i) :=
  nerveFaceCospanIsoHorn.inv ≫ nerveMap (jTwoCospan i)

private instance jTwoHornMap_mono {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    Mono (jTwoHornMap i) := by
  have : Mono (nerveMap (jTwoCospan i)) := ReedyStage.mono_nerveMap_of_obj_injective _
    (jTwoCospan_obj_injective i)
  unfold jTwoHornMap
  infer_instance

private theorem jTwoHornMap_cofinal {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    IsCofinal (opFunctor.map (jTwoHornMap i)) := by
  rw [jTwoHornMap, CategoryTheory.Functor.map_comp]
  exact (isCofinal_of_isIso _).comp ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (jTwoCospan_cofinal i))

private abbrev jOneToMarked {n : ℕ} (i : ULift.{u} (Fin (n + 1))) : JOne i ⥤ MarkedComma i :=
  (jOneProperty i).ι ⋙ jZeroPrimeInclusion i ⋙ (jZeroProperty i).ι

private noncomputable def jTwoSquareFunctor {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    SquarePoset.{u} ⥤ Cylinder.{u} :=
  commSquareDiagram (jOneS i).obj.obj.hom (j2Left i)
    (inRightKanDomain.ι.map zeroVertical) (inRightKanDomain.ι.map (zeroBottom n))
    ((congrArg (· ≫ inRightKanDomain.ι.map zeroVertical) (jOneS_hom i)).trans (j2_comm i))

private theorem jTwoSquareFunctor_property {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    (a : FaceCospan.{u}) :
    inRightKanDomain ((jTwoSquareFunctor i).obj (squareCospanInclusion.obj a)) := by
  obtain ⟨_ | (_ | _)⟩ := a
  · trivial
  · trivial
  · intro _
    rfl

private theorem jTwoSquareFunctor_cospan {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    toComma (jTwoSquareFunctor i) squareCospanLeg (jTwoSquareFunctor_property i) =
      jTwoCospan i ⋙ jOneToMarked i := by
  let L := toComma (jTwoSquareFunctor i) squareCospanLeg (jTwoSquareFunctor_property i)
  let R := jTwoCospan i ⋙ jOneToMarked i
  have ho (a : FaceCospan.{u}) : L.obj a = R.obj a := by
    obtain ⟨_ | (_ | _)⟩ := a
    · rfl
    · change StructuredArrow.mk (T := inRightKanDomain.ι) (Y := kanRight.obj (zeroAt 0))
        ((jTwoSquareFunctor i).map (squareCospanLeg (AsSmall.up.obj WalkingCospan.left))) =
          (jOneS i).obj.obj
      unfold jTwoSquareFunctor
      rw [commSquareDiagram_map₁]
      rfl
    · rfl
  refine CategoryTheory.Functor.ext ho (fun a b f ↦ ?_)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨f⟩ := f
  change WidePullbackShape.Hom a b at f
  cases f with
  | id a =>
    change L.map (𝟙 (AsSmall.up.obj a)) =
      eqToHom (ho (AsSmall.up.obj a)) ≫ R.map (𝟙 (AsSmall.up.obj a)) ≫
        eqToHom (ho (AsSmall.up.obj a)).symm
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  | term a =>
    cases a
    · apply StructuredArrow.hom_ext
      simp only [StructuredArrow.comp_right, StructuredArrow.eqToHom_right, eqToHom_refl,
        Category.comp_id, Category.id_comp]
      apply ObjectProperty.hom_ext
      change (jTwoSquareFunctor i).map (squareCospanInclusion.map
          (AsSmall.up.map WalkingCospan.Hom.inl)) = _
      unfold jTwoSquareFunctor
      rw [commSquareDiagram_map₃]
      rfl
    · rfl

private noncomputable def jTwoIndexSquare {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Cylinder.{u} :=
  squareIsoNerve.hom ≫ nerveMap (jTwoSquareFunctor i)

private theorem jTwoIndexSquare_edges {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    squareTopEdge (jTwoIndexSquare i) = nerveEdge (j2Top i) ∧
    squareLeftEdge (jTwoIndexSquare i) = nerveEdge (j2Left i) ∧
    squareRightEdge (jTwoIndexSquare i) = nerveEdge (inRightKanDomain.ι.map zeroVertical) ∧
    squareBottomEdge (jTwoIndexSquare i) = nerveEdge (inRightKanDomain.ι.map (zeroBottom n)) := by
  rw [← jOneS_hom]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> rfl
    · have e : j = 0 := Nat.lt_one_iff.1 hj
      subst j
      first | rfl | exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem jTwoIndexSquare_base {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    jTwoIndexSquare i ≫ cylinderBase = j2BaseSquare i := by
  obtain ⟨ht, hl, hr, hb⟩ := jTwoIndexSquare_edges i
  have edgeOver {X Y : Cylinder.{u}} (f : X ⟶ Y) :
      nerveEdge f ≫ cylinderBase = nerveEdge ((retract ⋙ Under.forget _).map f) :=
    nerveEdge_comp_nerveMap _ _
  apply HigherAlgebra.Operad.IsSquareOf.eq _ (j2_sides i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change squareTopEdge (jTwoIndexSquare i) ≫ cylinderBase = _
    rw [ht, edgeOver]
    rfl
  · change squareLeftEdge (jTwoIndexSquare i) ≫ cylinderBase = _
    rw [hl, edgeOver]
    rfl
  · change squareRightEdge (jTwoIndexSquare i) ≫ cylinderBase = _
    rw [hr, edgeOver]
    exact congrArg nerveEdge (Pointed.Hom.ext (funext fun _ ↦ zero_unique _))
  · change squareBottomEdge (jTwoIndexSquare i) ≫ cylinderBase = _
    rw [hb, edgeOver]
    exact congrArg nerveEdge (Pointed.Hom.ext (funext fun _ ↦ zero_unique _))

private theorem jTwoHornMap_target {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    jTwoHornMap i ≫ nerveMap ((jOneProperty i).ι ⋙ jZeroToKan i) = j2Horn n := by
  apply horn₂₂.isPushout.hom_ext
  · have e : horn₂₂.ι₀₂ ≫ nerveFaceCospanIsoHorn.{u}.inv =
        nerveEdge (AsSmall.up.map WalkingCospan.Hom.inl) := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases j <;> rfl
      · obtain rfl := Nat.lt_one_iff.1 hj
        rfl
    rw [jTwoHornMap, ← Category.assoc, ← Category.assoc, e,
      nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]
    exact (horn₂₂.isPushout.inl_desc _ _ _).symm
  · have e : horn₂₂.ι₁₂ ≫ nerveFaceCospanIsoHorn.{u}.inv =
        nerveEdge (AsSmall.up.map WalkingCospan.Hom.inr) := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases j <;> rfl
      · obtain rfl := Nat.lt_one_iff.1 hj
        rfl
    rw [jTwoHornMap, ← Category.assoc, ← Category.assoc, e,
      nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]
    exact (horn₂₂.isPushout.inr_desc _ _ _).symm

private noncomputable def markedRelativeCoLinkChart {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    nerve (MarkedComma i) ⟶ relativeCoLink kanCylinder.ι
      (SSet.const (nerveVertex (includeLeft.obj (marked i))) : Δ[0] ⟶ nerve Cylinder.{u}) :=
  nerveStructuredArrowToPullback inRightKanDomain.ι (includeLeft.obj (marked i)) ≫
    (pullbackSymmetry _ _).hom ≫
      pullback.map _ _ _ _ (𝟙 _) domainChart (𝟙 _)
        (by simp) (by rw [Category.comp_id, domainChart_comp])

private instance markedRelativeCoLinkChart_isIso {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    IsIso (markedRelativeCoLinkChart i) := by
  have : IsIso domainChart.{u} := by dsimp only [domainChart]; infer_instance
  dsimp only [markedRelativeCoLinkChart]
  infer_instance

private theorem markedRelativeCoLinkChart_target {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    markedRelativeCoLinkChart i ≫ coLinkProjection kanCylinder.ι
        (SSet.const (nerveVertex (includeLeft.obj (marked i))) : Δ[0] ⟶ nerve Cylinder.{u}) =
      nerveMap (StructuredArrow.proj _ _) ≫ domainChart := by
  dsimp only [markedRelativeCoLinkChart, coLinkProjection]
  simp only [Category.assoc, pullback.map, pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc,
    nerveStructuredArrowToPullback_fst_assoc]

private noncomputable abbrev markedCommaCone {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    simplicialLeftCone (nerve (MarkedComma i)) ⟶ nerve Cylinder.{u} :=
  simplicialLeftConeFunctor.map (markedRelativeCoLinkChart i) ≫
    coLinkEvaluation kanCylinder.ι (SSet.const (nerveVertex (includeLeft.obj (marked i))) : Δ[0] ⟶ nerve Cylinder.{u})

private theorem markedCommaCone_diagram {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    simplicialLeftConeDiagram.app (nerve (MarkedComma i)) ≫ markedCommaCone i =
      nerveMap (StructuredArrow.proj _ inRightKanDomain.ι) ≫ nerveMap inRightKanDomain.ι := by
  rw [markedCommaCone, ← simplicialLeftConeDiagram.naturality_assoc]
  change markedRelativeCoLinkChart i ≫ simplicialJoinInr Δ[0] _ ≫ coLinkEvaluation kanCylinder.ι _ = _
  rw [coLinkEvaluation_inr, ← Category.assoc, markedRelativeCoLinkChart_target, Category.assoc,
    domainChart_comp]

private theorem jTwoMarkedCospan_cone {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    simplicialLeftConeFunctor.map (nerveMap (jTwoCospan i ⋙ jOneToMarked i)) ≫ markedCommaCone i =
      squareCospanCone ≫ nerveMap (jTwoSquareFunctor i) := by
  let L := jTwoCospan i ⋙ jOneToMarked i
  let d := includeLeft.obj (marked i)
  let s : (Δ[0] : SSet.{u}) ⟶ nerve Cylinder.{u} := SSet.const (nerveVertex d)
  let m := nerveMap L ≫ markedRelativeCoLinkChart i
  have hfst : m ≫ pullback.fst _ _ = nerveMap L ≫
      nerveStructuredArrowToPullback inRightKanDomain.ι d ≫ pullback.snd _ _ := by
    dsimp only [m, markedRelativeCoLinkChart]
    simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
      pullbackSymmetry_hom_comp_fst]
    rfl
  have h : simplicialLeftConeFunctor.map m ≫ coLinkEvaluation kanCylinder.ι s =
      squareCospanCone ≫ nerveMap (jTwoSquareFunctor i) := by
    change simplicialJoinBifunctor.map (𝟙 _ ×ₘ m) ≫ _ = _
    rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, hfst]
    have q := HigherAlgebra.Limits.homEquiv_toComma (jTwoSquareFunctor i) squareCospanLeg
      (jTwoSquareFunctor_property i) squareCospanCone_point squareCospanCone_prefix
    rw [jTwoSquareFunctor_cospan] at q
    exact q
  simpa only [m, markedCommaCone, CategoryTheory.Functor.map_comp, Category.assoc] using h

private theorem jTwoHornMap_cone {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    simplicialLeftConeFunctor.map (jTwoHornMap i ≫ nerveMap (jOneToMarked i)) ≫ markedCommaCone i =
      horn22LeftConeIsoSquare.hom ≫ jTwoIndexSquare i := by
  let e := nerveFaceCospanIsoHorn.{u}
  have h : jTwoHornMap i ≫ nerveMap (jOneToMarked i) =
      e.inv ≫ nerveMap (jTwoCospan i ⋙ jOneToMarked i) := by rw [jTwoHornMap, Category.assoc]; rfl
  rw [h, CategoryTheory.Functor.map_comp, Category.assoc, jTwoMarkedCospan_cone]
  change _ = _
  simp only [squareCospanCone, faceSquareShapeIso, jTwoIndexSquare, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  have he : simplicialLeftConeFunctor.map e.inv ≫
      simplicialJoinBifunctor.map ((Iso.refl (Δ[0] : SSet.{u})).prod e).hom = 𝟙 _ := by
    change simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map e.hom = _
    rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% he]

private def HasFixedRelativeLimit {K C E : SSet.{u}} (p : C ⟶ E) (F : K ⟶ C)
    (b : simplicialLeftCone K ⟶ E) : Prop :=
  ∃ c : simplicialLeftCone K ⟶ C,
    simplicialLeftConeDiagram.app _ ≫ c = F ∧ c ≫ p = b ∧ IsRelativeLimitDiagram p c

private theorem HasFixedRelativeLimit.of_cofinal {A B C E : SSet.{u}} [C.Quasicategory]
    [E.Quasicategory] {p : C ⟶ E} [InnerFibration p] {j : A ⟶ B} [Mono j]
    (hj : IsCofinal (opFunctor.map j)) {F : B ⟶ C} {b : simplicialLeftCone B ⟶ E}
    (hb : simplicialLeftConeDiagram.app _ ≫ b = F ≫ p)
    (h : HasFixedRelativeLimit p (j ≫ F) (simplicialLeftConeFunctor.map j ≫ b)) :
    HasFixedRelativeLimit p F b := by
  have : Mono (opFunctor.map j) := inferInstanceAs (Mono (opEquivalence.functor.map j))
  have ha : LeanFormalizations.Quasicategories.leftAnodyneExtensions j :=
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions j).2
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 ((isCofinal_iff_isRightAnodyne_of_mono _).1 hj))
  obtain ⟨a, hF, hp, hlim⟩ := h
  obtain ⟨c, hca, hc, hcb⟩ := exists_leftCone_extension p ha a F b hF hp hb.symm
  exact ⟨c, hc, hcb, (relativeLimit_restrict_iff p hj c).2 (hca.symm ▸ hlim)⟩

private theorem HasFixedRelativeLimit.of_rightKan {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F : B ⟶ D} {p : D ⟶ E} [InnerFibration p]
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {G : B ⟶ E}
    (hF : IsPointwiseRelativeRightKanExtension P F₀ p G F)
    {b : simplicialLeftCone B ⟶ E}
    (hb : simplicialLeftConeDiagram.app _ ≫ b = F ≫ p)
    (h : HasFixedRelativeLimit p ((fullSubcategory B P).ι ≫ F)
      (simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ b)) : HasFixedRelativeLimit p F b := by
  obtain ⟨c, hc, hcb, hl⟩ := h
  obtain ⟨a, ha, hap, _, hal⟩ := extendRelativeLimitCone hF hc hb hcb hl
  exact ⟨a, ha, hap, hal⟩

private theorem leftCone_base_restrict {X Y C E : SSet.{u}} (j : X ⟶ Y) {p : C ⟶ E}
    {G : Y ⟶ C} {b : simplicialLeftCone Y ⟶ E}
    (h : simplicialLeftConeDiagram.app _ ≫ b = G ≫ p) :
    simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map j ≫ b = (j ≫ G) ≫ p := by
  rw [← simplicialLeftConeDiagram.naturality_assoc, h, Category.assoc]
  rfl

private theorem markedComma_hasLimit {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F : nerve KanDomain.{u} ⟶ C) (hF : F ≫ p = kanBase)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ F =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (nerveEdge zeroCounit ≫ F)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ F = overVertexMap γProj p M.val)
    {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    HasFixedRelativeLimit p (nerveMap (StructuredArrow.proj (includeLeft.obj (marked i))
      inRightKanDomain.ι) ≫ F) (markedCommaCone i ≫ cylinderBase) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let j0 := nerveMap (jZeroProperty i).ι
  let jprime := nerveMap (jZeroPrimeInclusion i)
  let j1 := (fullSubcategory (nerve (JZeroPrime i)) (jOneVertices i)).ι
  let e : nerve (JOne i) ⟶ (fullSubcategory (nerve (JZeroPrime i)) (jOneVertices i) : SSet.{u}) :=
    nerveToFullSubcategory (jOneVertices i)
  let j2 := jTwoHornMap i ≫ e
  let G := nerveMap (StructuredArrow.proj (includeLeft.obj (marked i)) inRightKanDomain.ι) ≫ F
  let G0 := j0 ≫ G
  let Gprime := jprime ≫ G0
  let G1 := j1 ≫ Gprime
  let b := markedCommaCone i ≫ cylinderBase
  let b0 := simplicialLeftConeFunctor.map j0 ≫ b
  let bprime := simplicialLeftConeFunctor.map jprime ≫ b0
  let b1 := simplicialLeftConeFunctor.map j1 ≫ bprime
  have hb : simplicialLeftConeDiagram.app _ ≫ b = G ≫ p := by
    dsimp only [b, G]
    rw [← Category.assoc, markedCommaCone_diagram, Category.assoc, Category.assoc, hF]
    rfl
  have hb0 : simplicialLeftConeDiagram.app _ ≫ b0 = G0 ≫ p := leftCone_base_restrict j0 hb
  have hbprime : simplicialLeftConeDiagram.app _ ≫ bprime = Gprime ≫ p := leftCone_base_restrict jprime hb0
  have hb1 : simplicialLeftConeDiagram.app _ ≫ b1 = G1 ≫ p := leftCone_base_restrict j1 hbprime
  have hej1 : e ≫ j1 = nerveMap (jOneProperty i).ι := nerveToFullSubcategory_ι (P := jOneVertices i)
  have hj2 : j2 ≫ G1 = j2Horn n ≫ F := by
    dsimp only [j2, G1, Gprime, G0, G]
    rw [Category.assoc, ← Category.assoc e, hej1]
    change jTwoHornMap i ≫
      (nerveMap (jOneProperty i).ι ≫ nerveMap (jZeroToKan i) ≫ F) = _
    rw [← Category.assoc (nerveMap (jOneProperty i).ι)]
    change jTwoHornMap i ≫ (nerveMap ((jOneProperty i).ι ⋙ jZeroToKan i) ≫ F) = _
    rw [← Category.assoc, jTwoHornMap_target]
  have hsmallBase : simplicialLeftConeFunctor.map j2 ≫ b1 =
      horn22LeftConeIsoSquare.hom ≫ j2BaseSquare i := by
    have hj : j2 ≫ j1 ≫ jprime ≫ j0 = jTwoHornMap i ≫ nerveMap (jOneToMarked i) := by
      dsimp only [j2]
      rw [Category.assoc, ← Category.assoc e, hej1]
      rfl
    calc
      _ = simplicialLeftConeFunctor.map (j2 ≫ j1 ≫ jprime ≫ j0) ≫ markedCommaCone i ≫ cylinderBase := by
        simp only [b1, bprime, b0, b, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = _ := by rw [hj, ← Category.assoc, jTwoHornMap_cone, Category.assoc, jTwoIndexSquare_base]
  obtain ⟨σ, hσ, ht, -, hl⟩ := j2_restriction F hp hF A hA hε M hM i
  have hsmall : HasFixedRelativeLimit p (j2 ≫ G1) (simplicialLeftConeFunctor.map j2 ≫ b1) := by
    refine ⟨horn22LeftConeIsoSquare.hom ≫ σ, ?_, ?_, hl⟩
    · change simplicialJoinInr Δ[0] Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ = _
      rw [← Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare_hom, ht, hj2]
    · rw [Category.assoc, hσ, hsmallBase]
  have : IsIso e := by dsimp only [e]; infer_instance
  have : Mono j2 := by dsimp only [j2]; infer_instance
  have hcof2 : IsCofinal (opFunctor.map j2) := by
    change IsCofinal (opFunctor.map (jTwoHornMap i ≫ e))
    rw [CategoryTheory.Functor.map_comp]
    exact (jTwoHornMap_cofinal i).comp (isCofinal_of_isIso _)
  have h1 := HasFixedRelativeLimit.of_cofinal hcof2 hb1 hsmall
  have hprime : HasFixedRelativeLimit p Gprime bprime :=
    HasFixedRelativeLimit.of_rightKan (jOneRightKan hp F hF M hM i) hbprime h1
  have : Mono jprime := by
    apply ReedyStage.mono_nerveMap_of_obj_injective
    intro X Y e
    exact WideSubcategory.ext e
  have h0 := HasFixedRelativeLimit.of_cofinal ((isLeftCofinal_iff_isCofinal_opFunctor _).1
    (jZeroPrime_cofinal i)) hb0 hprime
  have : Mono j0 := by
    apply ReedyStage.mono_nerveMap_of_obj_injective
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ e
    cases e
    rfl
  exact HasFixedRelativeLimit.of_cofinal ((isLeftCofinal_iff_isCofinal_opFunctor _).1
    (jZero_cofinal i)) hb h0

private theorem markedRelativeComma_limit {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C)
    (hF₀ : F₀ ≫ p = kanCylinder.ι ≫ cylinderBase)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F₀ =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (nerveEdge zeroCounit ≫ domainChart ≫ F₀)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ F₀ = overVertexMap γProj p M.val)
    {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    ∃ c, IsRelativeCommaLimit kanCylinderObjects F₀ p cylinderBase
      (x := nerveVertex (includeLeft.obj (marked i))) c := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let F := domainChart ≫ F₀
  have hF : F ≫ p = kanBase := by
    dsimp only [F]
    rw [Category.assoc, hF₀, ← Category.assoc, domainChart_comp]
    rfl
  obtain ⟨q, hq, hb, hl⟩ := markedComma_hasLimit hp F hF A hA hε M hM i
  let e := asIso (markedRelativeCoLinkChart i)
  let d := nerveVertex (includeLeft.obj (marked i))
  have key : ∀ s : (Δ[0] : SSet.{u}) ⟶ nerve Cylinder.{u}, s = SSet.const d →
      ∃ c : simplicialLeftCone (relativeCoLink kanCylinder.ι s) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ c = coLinkProjection kanCylinder.ι s ≫ F₀ ∧
        c ≫ p = coLinkEvaluation kanCylinder.ι s ≫ cylinderBase ∧
        IsRelativeLimitDiagram p c := by
    rintro _ rfl
    refine ⟨simplicialLeftConeFunctor.map e.inv ≫ q, ?_, ?_,
      (relativeLimit_restrict_iff p (isCofinal_of_isIso (opFunctor.map e.inv)) q).1 hl⟩
    · rw [← simplicialLeftConeDiagram.naturality_assoc, hq]
      change e.inv ≫ nerveMap (StructuredArrow.proj _ inRightKanDomain.ι) ≫ F =
        coLinkProjection kanCylinder.ι (SSet.const d) ≫ F₀
      rw [show F = domainChart ≫ F₀ from rfl, ← Category.assoc (nerveMap _), ←
        markedRelativeCoLinkChart_target i, Category.assoc]
      exact e.inv_hom_id_assoc _
    · rw [Category.assoc, hb]
      let ev : simplicialLeftCone (relativeCoLink kanCylinder.ι
          (SSet.const d : Δ[0] ⟶ nerve Cylinder.{u})) ⟶ nerve Cylinder.{u} :=
        coLinkEvaluation kanCylinder.ι (SSet.const d)
      change simplicialLeftConeFunctor.map e.inv ≫ (simplicialLeftConeFunctor.map e.hom ≫ ev) ≫
        cylinderBase = ev ≫ cylinderBase
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
  obtain ⟨c, hc, hb, hl⟩ := key _ (SSet.yonedaEquiv_symm_zero d)
  exact ⟨c, hc, hb, hl⟩

/-- Part (a) on pp. 595–597, using the candidate repair of the J₁ comma step. -/
private theorem cylinderRightKan_exists {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C)
    (hF₀ : F₀ ≫ p = kanCylinder.ι ≫ cylinderBase)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F₀ =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (nerveEdge zeroCounit ≫ domainChart ≫ F₀)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ F₀ = overVertexMap γProj p M.val) :
    ∃ F, IsPointwiseRelativeRightKanExtension kanCylinderObjects F₀ p cylinderBase F := by
  have hcat : categoricalFibrations p := Operad.HasInertLifts.categoricalFibrations hp.1
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hOutside (x : OutsideVertex kanCylinderObjects.{u}) :
      ∃ c, IsRelativeCommaLimit kanCylinderObjects F₀ p cylinderBase (x := x.val) c := by
    obtain ⟨n, i, hi⟩ := outside_marked x
    rw [hi]
    exact markedRelativeComma_limit hp F₀ hF₀ A hA hε M hM i
  choose c hc using hOutside
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_strictExtension_of_outsideRelativeCommaLimits
    kanCylinderObjects F₀ p cylinderBase hcat hF₀ c hc
  refine ⟨F, hF₁, hF₂, fun x ↦ ?_⟩
  by_cases hx : kanCylinderObjects (vertexAt x 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included _ p F x hx
  · exact (hF₃ ⟨x, hx⟩).symm ▸ (hc ⟨x, hx⟩).isLimit

end

section
set_option backward.isDefEq.respectTransparency false

private theorem relativeLimit_restrict_iff_of_rightKan {B D E : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {F : B ⟶ D} {p : D ⟶ E} [InnerFibration p]
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {G : B ⟶ E}
    (hF : IsPointwiseRelativeRightKanExtension P F₀ p G F)
    (c : simplicialLeftCone B ⟶ D) (hc : simplicialLeftConeDiagram.app _ ≫ c = F) :
    IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ c) := by
  let : B.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : E.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  let e := fullSubcategoryOppositeIso P
  have hF' := (isPointwiseRelativeRightKanExtension_iff_opposite P F₀ p G F).1 hF
  have hc' : simplicialRightConeDiagram.app B.op ≫ oppositeLimitConeDiagram c = opFunctor.map F := by
    rw [oppositeLimitConeDiagram_diagram, hc]
  have hcres :
      oppositeLimitConeDiagram (simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ c) =
        simplicialRightConeFunctor.map e.hom ≫
          simplicialRightConeFunctor.map (fullSubcategory B.op (oppositeObjectProperty P)).ι ≫
          oppositeLimitConeDiagram c := by
    rw [oppositeLimitConeDiagram_map_comp, ← fullSubcategoryOppositeIso_hom_ι,
      CategoryTheory.Functor.map_comp, Category.assoc]
  change PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map p) (oppositeLimitConeDiagram c) ↔
    PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map p)
      (oppositeLimitConeDiagram (simplicialLeftConeFunctor.map (fullSubcategory B P).ι ≫ c))
  rw [hcres]
  refine (isRelativeColimitDiagram_iff_relativeColimits _ _).trans ?_
  refine (isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hF' _ hc').trans ?_
  refine Iff.trans ?_ (isRelativeColimitDiagram_iff_relativeColimits _ _).symm
  exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal _
    (isCofinal_of_isIso e.hom) _

private theorem markedComma_limit_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C)
    (hF₀ : F₀ ≫ p = kanCylinder.ι ≫ cylinderBase)
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ F₀ = overVertexMap γProj p M.val)
    (F : nerve Cylinder.{u} ⟶ C) (hF : kanCylinder.ι ≫ F = F₀)
    {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
    IsRelativeLimitDiagram p (inducedRightCommaCone kanCylinderObjects F
      (nerveVertex (includeLeft.obj (marked i)))) ↔
      IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ jTwoIndexSquare i ≫ F) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let k0 := nerveMap (jZeroProperty i).ι
  let kprime := nerveMap (jZeroPrimeInclusion i)
  let k1 := (fullSubcategory (nerve (JZeroPrime i)) (jOneVertices i)).ι
  let e := nerveToFullSubcategory (jOneVertices i)
  let k2 := jTwoHornMap i ≫ e
  let F' := domainChart ≫ F₀
  have hF' : F' ≫ p = kanBase := by
    dsimp only [F']
    rw [Category.assoc, hF₀, ← Category.assoc, domainChart_comp]
    rfl
  let c := markedCommaCone i ≫ F
  let c0 := simplicialLeftConeFunctor.map k0 ≫ c
  let cprime := simplicialLeftConeFunctor.map kprime ≫ c0
  let c1 := simplicialLeftConeFunctor.map k1 ≫ cprime
  let c2 := simplicialLeftConeFunctor.map k2 ≫ c1
  have hprime : simplicialLeftConeDiagram.app _ ≫ cprime = nerveMap (jZeroToKan i) ≫ F' := by
    have e' : nerveMap inRightKanDomain.ι ≫ F = F' := by
      rw [← domainChart_comp, Category.assoc, hF]
    dsimp only [cprime, c0, c]
    rw [← simplicialLeftConeDiagram.naturality_assoc, ← simplicialLeftConeDiagram.naturality_assoc,
      ← Category.assoc (simplicialLeftConeDiagram.app _), markedCommaCone_diagram, Category.assoc,
      e']
    rfl
  have : IsIso e := by dsimp only [e]; infer_instance
  have hcof2 : IsCofinal (opFunctor.map k2) := by
    change IsCofinal (opFunctor.map (jTwoHornMap i ≫ e))
    rw [CategoryTheory.Functor.map_comp]
    exact (jTwoHornMap_cofinal i).comp (isCofinal_of_isIso _)
  have hlift : IsRelativeLimitDiagram p c ↔ IsRelativeLimitDiagram p c2 :=
    (relativeLimit_restrict_iff p ((isLeftCofinal_iff_isCofinal_opFunctor _).1
      (jZero_cofinal i)) c).trans
    ((relativeLimit_restrict_iff p ((isLeftCofinal_iff_isCofinal_opFunctor _).1
      (jZeroPrime_cofinal i)) c0).trans
    ((relativeLimit_restrict_iff_of_rightKan (jOneRightKan hp F' hF' M hM i) cprime hprime).trans
      (relativeLimit_restrict_iff p hcof2 c1)))
  have hk : k2 ≫ k1 ≫ kprime ≫ k0 = jTwoHornMap i ≫ nerveMap (jOneToMarked i) := by
    have hk1 : e ≫ k1 = nerveMap (jOneProperty i).ι := nerveToFullSubcategory_ι (P := jOneVertices i)
    dsimp only [k2]
    rw [Category.assoc, ← Category.assoc e, hk1]
    rfl
  have hc2 : c2 = horn22LeftConeIsoSquare.hom ≫ jTwoIndexSquare i ≫ F := by
    calc
      _ = simplicialLeftConeFunctor.map (k2 ≫ k1 ≫ kprime ≫ k0) ≫ markedCommaCone i ≫ F := by
        simp only [c2, c1, cprime, c0, c, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = _ := by rw [hk, ← Category.assoc, jTwoHornMap_cone, Category.assoc]
  let d := nerveVertex (includeLeft.obj (marked i))
  have hlift' : IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ jTwoIndexSquare i ≫ F) :=
    hlift.trans (iff_of_eq (congrArg (IsRelativeLimitDiagram p) hc2))
  have he : ∀ s : (Δ[0] : SSet.{u}) ⟶ nerve Cylinder.{u}, s = SSet.const d →
      (IsRelativeLimitDiagram p (coLinkEvaluation kanCylinder.ι s ≫ F) ↔
        IsRelativeLimitDiagram p c) := by
    rintro _ rfl
    exact (relativeLimit_restrict_iff p (isCofinal_of_isIso _) _).trans
      (iff_of_eq (congrArg (IsRelativeLimitDiagram p) (Category.assoc _ _ _).symm))
  exact (he _ (SSet.yonedaEquiv_symm_zero d)).trans hlift'

/-- The two marked inert edges in condition (∗′), with their original domains. -/
private def markedInertEdges {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (F : nerve Cylinder.{u} ⟶ C) : Prop :=
  ∀ (n : ℕ) (i : ULift.{u} (Fin (n + 1))),
    IsCocartesianEdge p (nerveEdge (j2Top i) ≫ F) ∧
      IsCocartesianEdge p (nerveEdge (j2Left i) ≫ F)

/-- Condition (b′) and its inert-edge form on pp. 597–598. -/
private theorem cylinderRightKan_iff_markedInertEdges {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F₀ =
      overVertexMap (𝟙 _) p A.val)
    (hε : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (nerveEdge zeroCounit ≫ domainChart ≫ F₀)))))
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ F₀ = overVertexMap γProj p M.val)
    (F : nerve Cylinder.{u} ⟶ C) (hF₁ : kanCylinder.ι ≫ F = F₀) (hF₂ : F ≫ p = cylinderBase) :
    IsPointwiseRelativeRightKanExtension kanCylinderObjects F₀ p cylinderBase F ↔ markedInertEdges p F := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hF₀ : F₀ ≫ p = kanCylinder.ι ≫ cylinderBase := by rw [← hF₁, Category.assoc, hF₂]
  have h {n : ℕ} (i : ULift.{u} (Fin (n + 1))) :
      IsRelativeLimitDiagram p (inducedRightCommaCone kanCylinderObjects F
        (nerveVertex (includeLeft.obj (marked i)))) ↔
      IsCocartesianEdge p (nerveEdge (j2Top i) ≫ F) ∧
      IsCocartesianEdge p (nerveEdge (j2Left i) ≫ F) := by
    let d := jTwoIndexSquare i ≫ F
    have hbase : d ≫ p = j2BaseSquare i := by rw [show d = jTwoIndexSquare i ≫ F from rfl,
      Category.assoc, hF₂, jTwoIndexSquare_base]
    obtain ⟨ht, hl, hr, hb⟩ := jTwoIndexSquare_edges i
    have transEdge {x y : KanDomain.{u}} (f : x ⟶ y) :
        nerveEdge (inRightKanDomain.ι.map f) ≫ F = nerveEdge f ≫ domainChart ≫ F₀ := by
      rw [← nerveEdge_comp_nerveMap, Category.assoc, ← domainChart_comp, Category.assoc, hF₁]
    have hw : IsCocartesianEdge p (squareRightEdge d) := by
      change IsCocartesianEdge p (squareRightEdge (jTwoIndexSquare i) ≫ F)
      rw [hr, transEdge, ← zeroVertical_chart, Category.assoc, hM]
      exact ((prop_fullSubcategory M).2.2 0).2
    have hz : IsCocartesianEdge p (squareBottomEdge d) := by
      change IsCocartesianEdge p (squareBottomEdge (jTwoIndexSquare i) ≫ F)
      rw [hb, transEdge]
      exact zeroBottom_cocartesian (domainChart ≫ F₀) A hA hε n
    refine (markedComma_limit_iff hp F₀ hF₀ M hM F hF₁ i).trans
      ((j2_relativeLimit_iff hp i d hbase hw hz).trans ?_)
    change (IsCocartesianEdge p (squareTopEdge (jTwoIndexSquare i) ≫ F) ∧
      IsCocartesianEdge p (squareLeftEdge (jTwoIndexSquare i) ≫ F)) ↔ _
    rw [ht, hl]
  refine ⟨fun K _ i ↦ (h i).1 (K.pointwise _), fun K ↦ ⟨hF₁, hF₂, fun x ↦ ?_⟩⟩
  by_cases hx : kanCylinderObjects (vertexAt x 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included _ p F x hx
  · obtain ⟨n, i, hi⟩ := outside_marked ⟨x, hx⟩
    change x = _ at hi
    rw [hi]
    exact (h i).2 (K n i)
end

section

set_option backward.isDefEq.respectTransparency false

/-- The inert edge condition on the left block, with the null-source clause (i′). -/
private def cylinderLeftInert {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (F : nerve Cylinder.{u} ⟶ C) (P : ObjectProperty I₀.{u}) : Prop :=
  ∀ ⦃x y : I₀.{u}⦄ (f : x ⟶ y), P x → FinitePointed.IsInert f.right →
    IsCocartesianEdge p (nerveEdge (includeLeft.map f) ≫ F)

private theorem left_null_or_marked (x : I₀.{u}) :
    isNullFinStar x.hom ∨ ∃ (n : ℕ) (i : ULift.{u} (Fin (n + 1))), x = marked i := by
  by_cases hx : isNullFinStar x.hom
  · exact Or.inl hx
  · obtain ⟨n, i, h⟩ := outside_marked
      (⟨nerveVertex (includeLeft.obj x), hx⟩ : OutsideVertex kanCylinderObjects.{u})
    have e := congrArg (fun a : (nerve Cylinder.{u} : SSet.{u}) _⦋0⦌ ↦ a.obj 0) h
    exact Or.inr ⟨n, i, Sum.inl.inj e⟩

private theorem left_null_target {x y : I₀.{u}} (f : x ⟶ y) (hx : isNullFinStar x.hom) :
    isNullFinStar y.hom := by
  intro a
  have e := congrArg (fun k : FinitePointed.obj 1 ⟶ y.right ↦ k.toFun a) (Under.w f)
  change f.right.toFun (x.hom.toFun a) = _ at e
  rw [hx a, f.right.map_point] at e
  exact e.symm

private theorem isInert_nullDropFactor {n : ℕ} (i : ULift.{u} (Fin (n + 1)))
    {Q : FinitePointed.{u}} (f : FinitePointed.obj.{u} (n + 1) ⟶ Q)
    (hk : f.toFun (some i) = none) (hf : FinitePointed.IsInert f) :
    FinitePointed.IsInert (nullDropFactor i f) := by
  intro j
  obtain ⟨a, ha, hu⟩ := hf j
  have hw (b : Option (ULift.{u} (Fin (n+1)))) :
      (nullDropFactor i f).toFun ((dropPoint i).toFun b) = f.toFun b :=
    congrArg (fun k : FinitePointed.obj (n+1) ⟶ Q ↦ k.toFun b) (nullDropFactor_comp i f hk)
  refine ⟨(dropPoint i).toFun a, (hw a).trans ha, ?_⟩
  intro b hb
  cases b with
  | none => exact (Option.some_ne_none _ (hb.symm.trans (nullDropFactor i f).map_point)).elim
  | some b =>
    let v : ULift.{u} (Fin (n+1)) := ⟨i.down.succAbove b.down⟩
    have e : (dropPoint i).toFun (some v) = some b := (dropPoint_preimage i b _).2 rfl
    have he : f.toFun (some v) = some j := (hw _).symm.trans (e ▸ hb)
    exact e.symm.trans (congrArg (dropPoint i).toFun (hu (some v) he))

private theorem marked_to_null_cocartesian {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    [InnerFibration p] (F : nerve Cylinder.{u} ⟶ C)
    (hn : cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom))
    (hm : markedInertEdges p F)
    {n : ℕ} (i : ULift.{u} (Fin (n + 1))) {y : I₀.{u}}
    (f : marked i ⟶ y) (hy : isNullFinStar y.hom) (hf : FinitePointed.IsInert f.right) :
    IsCocartesianEdge p (nerveEdge (includeLeft.map f) ≫ F) := by
  let x' := (nullUnderOneSection.obj (FinitePointed.obj n)).obj
  let a : includeLeft.obj (marked i) ⟶ includeLeft.obj x' := j2Left i
  have hk : f.right.toFun (some i) = none := by
    exact (congrArg (fun k : FinitePointed.obj 1 ⟶ y.right ↦ k.toFun (some ⟨0⟩)) (Under.w f)).trans (hy _)
  let b : x' ⟶ y := Under.homMk (nullDropFactor i f.right) (by
    apply Pointed.Hom.ext
    funext j
    exact (nullDropFactor i f.right).map_point.trans (hy j).symm)
  have e : a ≫ includeLeft.map b = includeLeft.map f := by
    change retract.map (a ≫ includeLeft.map b) = f
    rw [retract.map_comp]
    apply Under.UnderMorphism.ext
    exact nullDropFactor_comp i f.right hk
  exact e ▸ kanComposite F a (includeLeft.map b) (hm n i).2
    (hn b (nullUnderOneSection.obj (FinitePointed.obj n)).property (isInert_nullDropFactor i f.right hk hf))

private def projectLeft {y : I₀.{u}} (j : ULift.{u} (Fin y.right.arity)) :
    y ⟶ Under.mk (y.hom ≫ FinitePointed.ρ y.right j) :=
  Under.homMk (FinitePointed.ρ y.right j) rfl

private theorem isInert_comp_rho {X Y : FinitePointed.{u}} {f : X ⟶ Y}
    (hf : FinitePointed.IsInert f) (j : ULift.{u} (Fin Y.arity)) :
    FinitePointed.IsInert (f ≫ FinitePointed.ρ Y j) := by
  intro k
  obtain ⟨a, ha, hu⟩ := hf j
  exact ⟨a, (FinitePointed.comp_ρ_toFun_eq_some_iff f j k a).2 ha,
    fun b hb ↦ hu b ((FinitePointed.comp_ρ_toFun_eq_some_iff f j k b).1 hb)⟩

/-- Apply the operadic mapping-space criterion to specified arrows of the ordinary cylinder. -/
private theorem cylinderCocartesian_of_projections {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) (F : nerve Cylinder.{u} ⟶ C)
    (hF : F ≫ p = cylinderBase) {x y : Cylinder.{u}} (f : x ⟶ y)
    (hf : FinitePointed.IsInert (retract.map f).right)
    (h : ∀ j : ULift.{u} (Fin (retract.obj y).right.arity), ∃ (z : Cylinder.{u}) (g : y ⟶ z),
      nerveEdge (retract.map g).right = nerveEdge (FinitePointed.ρ (retract.obj y).right j) ∧
        IsCocartesianEdge p (nerveEdge g ≫ F) ∧ IsCocartesianEdge p (nerveEdge (f ≫ g) ≫ F)) :
    IsCocartesianEdge p (nerveEdge f ≫ F) := by
  classical
  choose z g hbase hg hfg using h
  let e := (nerve.edgeMk f).map F
  let c := fun j ↦ (nerve.edgeMk (g j)).map F
  let d := fun j ↦ (nerve.edgeMk (f ≫ g j)).map F
  have mapEdge {s t : Cylinder.{u}} (k : s ⟶ t) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map F).edge = nerveEdge k ≫ F :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have baseEdge {s t : Cylinder.{u}} (k : s ⟶ t) :
      (nerveEdge k ≫ F) ≫ p = nerveEdge (retract.map k).right := by
    rw [Category.assoc, hF]
    exact nerveEdge_comp_nerveMap (retract ⋙ Under.forget _) k
  have he : EdgeOver p e (retract.map f).right := by
    apply (Operad.symm_edge_comp_eq_nerveEdge_iff e _).1
    rw [mapEdge, baseEdge]
  have hc (j) : IsCocartesianLift p (c j) (FinitePointed.ρ (retract.obj y).right j) := by
    refine ⟨(Operad.symm_edge_comp_eq_nerveEdge_iff (c j) _).1 ?_, ?_⟩
    · rw [mapEdge, baseEdge, hbase]
    · rw [mapEdge]
      exact hg j
  have τ (j) : Edge.CompStruct e (c j) (d j) :=
    ((nerve.nonempty_compStruct_iff f (g j) (f ≫ g j)).2 rfl).some.map F
  rw [← mapEdge]
  exact (Operad.isCocartesianEdge_iff_forall_ρ hp.1 hp.2.1 hf he hc τ).2
    (fun j ↦ (mapEdge _).symm ▸ hfg j)

/-- The marked inert edges force (i), by testing each projection of a marked target. -/
private theorem leftInert_of_markedInert {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) (F : nerve Cylinder.{u} ⟶ C)
    (hF : F ≫ p = cylinderBase)
    (hn : cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom)) (hm : markedInertEdges p F) :
    cylinderLeftInert p F (fun _ ↦ True) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  intro x y f _ hf
  have nullTo {x y : I₀.{u}} (f : x ⟶ y) (hy : isNullFinStar y.hom)
      (hf : FinitePointed.IsInert f.right) :
      IsCocartesianEdge p (nerveEdge (includeLeft.map f) ≫ F) := by
    rcases left_null_or_marked x with hx | ⟨n, i, rfl⟩
    · exact hn f hx hf
    · exact marked_to_null_cocartesian F hn hm i f hy hf
  rcases left_null_or_marked x with hx | ⟨n, i, rfl⟩
  · exact hn f hx hf
  rcases left_null_or_marked y with hy | ⟨m, j, rfl⟩
  · exact nullTo f hy hf
  refine cylinderCocartesian_of_projections hp F hF (includeLeft.map f) hf fun k ↦ ?_
  by_cases e : k = j
  · subst k
    refine ⟨includeRight.obj (zeroAt 0), j2Top j, rfl, (hm m j).1, ?_⟩
    have hfi : f.right.toFun (some i) = some j :=
      congrArg (fun k : FinitePointed.obj 1 ⟶ FinitePointed.obj (m+1) ↦ k.toFun (some ⟨0⟩)) (Under.w f)
    have hc : includeLeft.map f ≫ j2Top j = j2Top i := by
      apply retract_left_hom_ext
      rw [retract.map_comp]
      apply Under.UnderMorphism.ext
      apply Pointed.Hom.ext
      funext a
      change (f.right ≫ FinitePointed.ρ _ j).toFun a = (FinitePointed.ρ _ i).toFun a
      rw [FinitePointed.ρ_toFun]
      have he : f.right.toFun a = some j ↔ a = some i := by
        obtain ⟨b, hb, hu⟩ := hf j
        exact ⟨fun ha ↦ (hu a ha).trans (hu (some i) hfi).symm, fun e ↦ e.symm ▸ hfi⟩
      change (if f.right.toFun a = some j then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) =
        (if a = some i then some (⟨0⟩ : ULift.{u} (Fin 1)) else none)
      simp only [he]
    exact hc.symm ▸ (hm n i).1
  · let b := projectLeft (y := marked j) k
    have hn' : isNullFinStar ((marked j).hom ≫ FinitePointed.ρ _ k) := by
      intro a
      cases a with
      | none => rfl
      | some a =>
        change (FinitePointed.ρ _ k).toFun (some j) = none
        rw [FinitePointed.ρ_toFun, ite_eq_right (fun h ↦ e (Option.some.inj h).symm)]
    refine ⟨includeLeft.obj (Under.mk ((marked j).hom ≫ FinitePointed.ρ _ k)),
      includeLeft.map b, rfl, ?_, ?_⟩
    · exact nullTo b hn' (FinitePointed.isInert_ρ _ _)
    · rw [← includeLeft.map_comp]
      exact nullTo (f ≫ b) hn' (isInert_comp_rho hf k)

end

section

set_option backward.isDefEq.respectTransparency false

private abbrev cylinderCounit (x : PhiDomain.{u}) :
    includeLeft.obj (phi.obj x) ⟶ includeRight.obj x :=
  includeLeftAdjunction.counit.app (includeRight.obj x)

private theorem cylinderCounit_retract (x : PhiDomain.{u}) :
    retract.map (cylinderCounit x) = 𝟙 (phi.obj x) := rfl

private theorem degreeZero_phi (n : ℕ) :
    phi.{u}.obj (degreeAt n 0) = marked (⟨Fin.last n⟩ : ULift.{u} (Fin (n + 1))) := by
  apply congrArg Under.mk
  apply Pointed.Hom.ext
  funext a
  cases a with
  | none => rfl
  | some j =>
    have hj : j = ⟨Fin.last 0⟩ := Subsingleton.elim _ _
    subst j
    change (cutFun (lastJump n) (Fin.last 0)).map ULift.up = _
    rw [cutFun_lastJump]
    rfl

private theorem degreeOne_phi_null (n : ℕ) : isNullFinStar (phi.{u}.obj (degreeAt n 1)).hom :=
  retract_phi_isNull (show inNullBlock (includeRight.{u}.obj (degreeAt n 1)) from rfl)

private theorem degreeLast_counit_comp (n : ℕ) :
    includeLeft.map (eqToHom (degreeZero_phi n).symm) ≫ cylinderCounit (degreeAt n 0) ≫
      includeRight.map (degreeZeroMap (lastVertexMap n)) = j2Top (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) := by
  apply retract_left_hom_ext
  rw [retract.map_comp, retract.map_comp]
  change eqToHom (degreeZero_phi n).symm ≫ retract.map (cylinderCounit (degreeAt n 0)) ≫
      phi.map (degreeZeroMap (lastVertexMap n)) = _
  rw [cylinderCounit_retract, Category.id_comp]
  apply Under.UnderMorphism.ext
  have e : (Under.forget _).map (eqToHom (degreeZero_phi n).symm) =
      𝟙 (FinitePointed.obj.{u} (n+1)) := by
    rw [eqToHom_map]
    rfl
  change (Under.forget _).map (eqToHom (degreeZero_phi n).symm) ≫
    (phi ⋙ Under.forget _).map (degreeZeroMap (lastVertexMap n)) = _
  exact (congrArg (· ≫ _) e).trans ((Category.id_comp _).trans (degreeZero_last_base n))

private theorem adjacent_inert_for_counit {n : ℕ} (j : Fin n) :
    isInertSimplexHom (adjacent j) := by
  intro r
  have e : r = 0 := Subsingleton.elim _ _
  subst r
  rfl

private theorem degreeOne_adjacent_base {n : ℕ} (j : Fin n) :
    (phi.{u} ⋙ Under.forget _).map (degreeOneMap (adjacent j)) =
      FinitePointed.ρ (FinitePointed.obj.{u} n) ⟨j⟩ := by
  apply Pointed.Hom.ext
  funext a
  cases a with
  | none => rfl
  | some a =>
    change (cutFun (adjacent j) a.down).map ULift.up =
      (if some a = some (⟨j⟩ : ULift.{u} (Fin n)) then some ⟨0⟩ else none)
    have he (k : Fin 1) : cutFun (adjacent j) a.down = some k ↔ a = ⟨j⟩ := by
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      rw [GammaProof.cutGap]
      change (j.val ≤ a.down.val ∧ a.down.val < j.val + 1) ↔ a = ⟨j⟩
      exact ⟨fun h ↦ ULift.ext (Fin.ext (by change a.down.val = j.val; omega)), fun h ↦ by rw [h]; exact ⟨le_rfl, Nat.lt_succ_self j.val⟩⟩
    by_cases e : a = ⟨j⟩
    · rw [(he 0).2 e, ite_eq_left (congrArg some e)]
      rfl
    · rw [ite_eq_right (fun w ↦ e (Option.some.inj w))]
      cases h : cutFun (adjacent j) a.down with
      | none => rfl
      | some k => exact (e ((he k).1 h)).elim

private theorem degreeOld_rise {n : ℕ} (j : Fin n) :
    degreeRise.{u} (adjacent j) =
      degreeRise (𝟙 ⦋n⦌) ≫ degreeOneMap (adjacent j) := by
  apply Prod.ext
  · symm
    change AsSmall.up.map (𝟙 ⦋n⦌).op ≫ AsSmall.up.map (adjacent j).op = _
    rw [← AsSmall.up.map_comp]
    apply congrArg AsSmall.up.map
    exact Category.id_comp _
  · exact Subsingleton.elim _ _

private theorem degreeOld_rise_base {n : ℕ} (j : Fin n) :
    (phi.{u} ⋙ Under.forget _).map (degreeRise (adjacent j)) =
      FinitePointed.ρ (FinitePointed.obj.{u} (n + 1)) ⟨j.castSucc⟩ := by
  rw [degreeOld_rise, CategoryTheory.Functor.map_comp, degreeRise_last_base, degreeOne_adjacent_base]
  apply Pointed.Hom.ext
  funext a
  have h : (dropPoint (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1)))).toFun a = some ⟨j⟩ ↔
      a = some ⟨j.castSucc⟩ := by rw [dropPoint_preimage, Fin.succAbove_last]
  change (if (dropPoint (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1)))).toFun a =
      some (⟨j⟩ : ULift.{u} (Fin n)) then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) =
      (if a = some (⟨j.castSucc⟩ : ULift.{u} (Fin (n+1))) then some ⟨0⟩ else none)
  simp only [h]

private def cylinderCounitCondition {C : SSet.{u}} [C.Quasicategory] (F : nerve Cylinder.{u} ⟶ C)
    (j : Fin 2) : Prop :=
  ∀ n : ℕ, IsIso (HomotopyCategory.homMk (Edge.mk'
    (SSet.yonedaEquiv (nerveEdge (cylinderCounit (degreeAt n j)) ≫ F))))

private theorem ordinaryCocartesian_of_equivalence {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} {K : Type u} [SmallCategory K] (F : nerve K ⟶ C)
    {x y : K} (f : x ⟶ y) (h : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (nerveEdge f ≫ F))))) :
    IsCocartesianEdge p (nerveEdge f ≫ F) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hc := isCocartesianEdge_of_isIso_homMk p (Edge.mk' (SSet.yonedaEquiv (nerveEdge f ≫ F)))
  change IsCocartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (nerveEdge f ≫ F))) at hc
  rwa [Equiv.symm_apply_apply] at hc

private theorem ordinaryCocartesian_of_iso {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} {K : Type u} [SmallCategory K] (F : nerve K ⟶ C)
    {x y : K} (f : x ⟶ y) [IsIso f] : IsCocartesianEdge p (nerveEdge f ≫ F) := by
  apply ordinaryCocartesian_of_equivalence
  let e := (nerve.edgeMk f).map F
  have h := HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map F f
  have he : SSet.yonedaEquiv (nerveEdge f ≫ F) = e.edge :=
    SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  rw [he]
  exact (HigherAlgebra.Nerve.isIso_homMk_mk'_iff e).2 h

private theorem ordinaryCocartesian_cancel {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} [InnerFibration p] {K : Type u} [SmallCategory K]
    (F : nerve K ⟶ C) {x y z : K} (f : x ⟶ y) (g : y ⟶ z)
    (hf : IsCocartesianEdge p (nerveEdge f ≫ F))
    (h : IsCocartesianEdge p (nerveEdge (f ≫ g) ≫ F)) :
    IsCocartesianEdge p (nerveEdge g ≫ F) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  have rep {a b : K} (k : a ⟶ b) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map F).edge = nerveEdge k ≫ F :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [← rep] at hf h ⊢
  exact (isCocartesianEdge_iff_of_compStruct (τ.map F) hf).2 h

private theorem cylinderCounit_equivalence {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} [InnerFibration p] {F : nerve Cylinder.{u} ⟶ C}
    (hF : F ≫ p = cylinderBase) (x : PhiDomain.{u})
    (h : IsCocartesianEdge p (nerveEdge (cylinderCounit x) ≫ F)) :
    IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (nerveEdge (cylinderCounit x) ≫ F)))) := by
  let e := (nerve.edgeMk (cylinderCounit x)).map F
  have he : SSet.yonedaEquiv.symm e.edge = nerveEdge (cylinderCounit x) ≫ F :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  apply (HigherAlgebra.Nerve.isIso_homMk_mk'_iff e).2
  apply (isIso_homMk_iff_nonempty_invStruct e).2
  refine nonempty_invStruct_of_isCocartesianEdge (p := p) e (he.symm ▸ h) ?_
  apply (isIso_homMk_iff_nonempty_invStruct (e.map p)).1
  have hbase : SSet.yonedaEquiv.symm (e.map p).edge =
      nerveEdge (𝟙 (phi.obj x).right) := by
    change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) e.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, he, Category.assoc, hF,
      show (nerveEdge (cylinderCounit x)) ≫ cylinderBase =
        nerveEdge ((retract ⋙ Under.forget _).map (cylinderCounit x)) from nerveEdge_comp_nerveMap _ _]
    apply congrArg nerveEdge
    change (retract.map (cylinderCounit x)).right = _
    rw [cylinderCounit_retract]
    rfl
  let idEdge := nerve.edgeMk (𝟙 (phi.obj x).right)
  apply isIso_homMk_of_edge_eq idEdge (e.map p) ?_ (HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map (𝟙 _) _)
  exact SSet.yonedaEquiv.symm.injective hbase.symm

private def cylinderRightInert {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (F : nerve Cylinder.{u} ⟶ C) : Prop :=
  (∀ (m n : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌), isInertSimplexHom a →
    IsCocartesianEdge p (nerveEdge (includeRight.map (degreeOneMap a)) ≫ F)) ∧
  (∀ (m n : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌), isInertSimplexHom a →
    a.toOrderHom (Fin.last m) = Fin.last n →
    IsCocartesianEdge p (nerveEdge (includeRight.map (degreeZeroMap a)) ≫ F)) ∧
  (∀ n : ℕ, IsCocartesianEdge p (nerveEdge (includeRight.map (degreeRise (𝟙 ⦋n⦌))) ≫ F))

/-- The level-zero counit of the cylinder is an equivalence by the projection test. -/
private theorem zeroCounitCondition_of_markedInert {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) (F : nerve Cylinder.{u} ⟶ C)
    (hF : F ≫ p = cylinderBase)
    (hn : cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom))
    (h₁ : cylinderCounitCondition F 1)
    (hr : cylinderRightInert p F) (hm : markedInertEdges p F) :
    cylinderCounitCondition F 0 := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  intro n
  apply cylinderCounit_equivalence hF
  let i : ULift.{u} (Fin (n+1)) := ⟨Fin.last n⟩
  let a := includeLeft.map (eqToHom (degreeZero_phi n).symm)
  let c := cylinderCounit.{u} (degreeAt n 0)
  have ha : IsCocartesianEdge p (nerveEdge a ≫ F) := ordinaryCocartesian_of_iso F _
  apply ordinaryCocartesian_cancel F a c ha
  have ha' : (retract.map a).right = 𝟙 (FinitePointed.obj (n+1)) := by
    change (Under.forget _).map (eqToHom (degreeZero_phi n).symm) = _
    rw [eqToHom_map]
    rfl
  have hi : FinitePointed.IsInert (retract.map (a ≫ c)).right := by
    rw [retract.map_comp, show retract.map c = _ from cylinderCounit_retract (degreeAt n 0)]
    change FinitePointed.IsInert ((retract.map a).right ≫ 𝟙 _)
    rw [Category.comp_id, ha']
    exact FinitePointed.isInert_of_isIso (𝟙 (FinitePointed.obj.{u} (n+1)))
  refine cylinderCocartesian_of_projections hp F hF (a ≫ c) hi fun ⟨j⟩ ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · let g := includeRight.map (degreeZeroMap (lastVertexMap n))
    refine ⟨includeRight.obj (zeroAt 0), g, ?_, hr.2.1 0 n _ (fun j ↦ Fin.elim0 j) rfl, ?_⟩
    · exact congrArg nerveEdge (degreeZero_last_base n)
    · rw [Category.assoc, degreeLast_counit_comp]
      exact (hm n i).1
  · let g := includeRight.map (degreeRise (adjacent k))
    let z := degreeAt.{u} 1 1
    have hbase : (retract.map g).right = FinitePointed.ρ _ (⟨k.castSucc⟩ : ULift.{u} (Fin (n+1))) :=
      degreeOld_rise_base k
    have hg : IsCocartesianEdge p (nerveEdge g ≫ F) := by
      dsimp only [g]
      rw [degreeOld_rise, includeRight.map_comp]
      exact kanComposite F _ _ (hr.2.2 n) (hr.1 1 n _ (adjacent_inert_for_counit k))
    let bc := retract.map ((a ≫ c) ≫ g)
    have hbc : FinitePointed.IsInert bc.right := by
      dsimp only [bc]
      rw [retract.map_comp, retract.map_comp]
      change FinitePointed.IsInert (((retract.map a).right ≫
        (𝟙 (FinitePointed.obj.{u} (n+1)))) ≫ (retract.map g).right)
      rw [ha', hbase]
      change FinitePointed.IsInert (((𝟙 (FinitePointed.obj.{u} (n+1))) ≫
        (𝟙 (FinitePointed.obj (n+1)))) ≫ FinitePointed.ρ _ (⟨k.castSucc⟩ : ULift.{u} (Fin (n+1))))
      rw [Category.id_comp, Category.id_comp]
      exact FinitePointed.isInert_ρ _ _
    have hb : IsCocartesianEdge p (nerveEdge (includeLeft.map bc) ≫ F) :=
      marked_to_null_cocartesian F hn hm i bc (degreeOne_phi_null 1) hbc
    have hcomp : (a ≫ c) ≫ g = includeLeft.map bc ≫ cylinderCounit z := by
      apply retract_left_hom_ext
      have w := retract.map_comp (includeLeft.map bc) (cylinderCounit z)
      change retract.map (includeLeft.map bc ≫ cylinderCounit z) = bc ≫ 𝟙 (phi.obj z) at w
      exact ((Category.comp_id bc).symm.trans w.symm)
    refine ⟨includeRight.obj z, g, congrArg nerveEdge hbase, hg, ?_⟩
    rw [hcomp]
    exact kanComposite F _ _ hb (ordinaryCocartesian_of_equivalence F _ (h₁ 1))

private noncomputable def markedSwap {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    marked i ⟶ marked (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) :=
  Under.homMk ⟨Option.map (Equiv.swap i ⟨Fin.last n⟩), rfl⟩ (by
    apply Pointed.Hom.ext
    funext a
    cases a with
    | none => rfl
    | some a =>
      change some (Equiv.swap i ⟨Fin.last n⟩ i) = some ⟨Fin.last n⟩
      rw [Equiv.swap_apply_left])

private theorem markedSwap_inert {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    FinitePointed.IsInert (markedSwap i).right := by
  intro j
  let e := Equiv.swap i (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1)))
  let e' : Option (ULift.{u} (Fin (n+1))) ≃ Option (ULift.{u} (Fin (n+1))) :=
    Equiv.optionCongr e
  change ∃! a, e' a = some j
  exact ⟨e'.symm (some j), e'.apply_symm_apply _, fun a ha ↦ e'.injective (ha.trans (e'.apply_symm_apply _).symm)⟩

private theorem markedSwap_top {n : ℕ} (i : ULift.{u} (Fin (n+1))) :
    includeLeft.map (markedSwap i) ≫ j2Top (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) = j2Top i := by
  apply retract_left_hom_ext
  rw [retract.map_comp]
  apply Under.UnderMorphism.ext
  apply Pointed.Hom.ext
  funext a
  let e := Equiv.swap i (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1)))
  let e' := Equiv.optionCongr e
  have h : e' a = some (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) ↔ a = some i := by
    rw [← show e' (some i) = some (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) by
      change some (e i) = _
      rw [Equiv.swap_apply_left]]
    exact e'.injective.eq_iff
  change (if e' a = some (⟨Fin.last n⟩ : ULift.{u} (Fin (n+1))) then some (⟨0⟩ : ULift.{u} (Fin 1))
      else none) = (if a = some i then some ⟨0⟩ else none)
  simp only [h]

private theorem markedInert_of_cylinderConditions {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C)
    (hl : cylinderLeftInert p F (fun _ ↦ True)) (hc : cylinderCounitCondition F 0)
    (hr : cylinderRightInert p F) : markedInertEdges p F := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  intro n i
  refine ⟨?_, hl _ trivial (j2_decomposition i).2.2.1⟩
  rw [← markedSwap_top i, ← degreeLast_counit_comp n]
  refine kanComposite F _ _ (hl (markedSwap i) trivial (markedSwap_inert i)) ?_
  refine kanComposite F _ _ (ordinaryCocartesian_of_iso F _) ?_
  exact kanComposite F _ _ (ordinaryCocartesian_of_equivalence F _ (hc n))
    (hr.2.1 0 n (lastVertexMap n) (fun j ↦ Fin.elim0 j) rfl)

/-- Naturality of the counit transfers inertness on the left block to the product block. -/
private theorem cylinderRightInert_of_left {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C)
    (hl : cylinderLeftInert p F (fun _ ↦ True))
    (h₀ : cylinderCounitCondition F 0) (h₁ : cylinderCounitCondition F 1) :
    cylinderRightInert p F := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have step {x y : PhiDomain.{u}} (f : x ⟶ y) (hf : FinitePointed.IsInert (phi.map f).right)
      (hc₀ : IsCocartesianEdge p (nerveEdge (cylinderCounit x) ≫ F))
      (hc₁ : IsCocartesianEdge p (nerveEdge (cylinderCounit y) ≫ F)) :
      IsCocartesianEdge p (nerveEdge (includeRight.map f) ≫ F) := by
    apply ordinaryCocartesian_cancel F (cylinderCounit x) (includeRight.map f) hc₀
    have e : includeLeft.map (phi.map f) ≫ cylinderCounit y =
        cylinderCounit x ≫ includeRight.map f :=
      includeLeftAdjunction.counit.naturality (includeRight.map f)
    rw [← e]
    exact kanComposite F _ _ (hl (phi.map f) trivial hf) hc₁
  refine ⟨fun m n a ha ↦ ?_, fun m n a ha hlast ↦ ?_, fun n ↦ ?_⟩
  · exact step (degreeOneMap a) (isInertFinStar_cutHom a ha)
      (ordinaryCocartesian_of_equivalence F _ (h₁ n)) (ordinaryCocartesian_of_equivalence F _ (h₁ m))
  · exact step (degreeZeroMap a) (isInertFinStar_cutHom _ (isInertSimplexHom_joinLast _ ha hlast))
      (ordinaryCocartesian_of_equivalence F _ (h₀ n)) (ordinaryCocartesian_of_equivalence F _ (h₀ m))
  · have hi : FinitePointed.IsInert (phi.map (degreeRise (𝟙 ⦋n⦌))).right := by
      change isInertFinStar (HASpec.Ch04S05S01.cutHom ((𝟙 ⦋n⦌) ≫ castSuccHom n)).toFinStar
      rw [Category.id_comp]
      exact isInertFinStar_cutHom _ (isInertSimplexHom_castSuccHom n)
    exact step (degreeRise (𝟙 ⦋n⦌)) hi
      (ordinaryCocartesian_of_equivalence F _ (h₀ n)) (ordinaryCocartesian_of_equivalence F _ (h₁ n))

end

section

open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv_comp_parameter)

set_option backward.isDefEq.respectTransparency false

private def onePoint : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))

private def overOne (T : SSet.{u}) : T ⟶ FinitePointed.nerve.{u} :=
  stdSimplex.isTerminalObj₀.from T ≫ onePoint

private theorem overOne_natural {T T' : SSet.{u}} (f : T ⟶ T') : f ≫ overOne T' = overOne T :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ onePoint) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def oneSourceMap : nerve I₀.{u} ⟶ kComm.{u} :=
  nerveMap underOneToSemiInert.{u}

private theorem oneSourceMap_eq : oneSourceMap.{u} ≫ kCommE0 = overOne (nerve I₀.{u}) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  rfl

private def commModuleIndex (T : SSet.{u}) :
    nerve I₀.{u} ⊗ T ⟶ strictPullback (overOne T) kCommE0.{u} :=
  strictPullbackLift (snd _ _) (fst _ _ ≫ oneSourceMap) (by
    rw [Category.assoc, oneSourceMap_eq, overOne_natural, overOne_natural])

private theorem commModuleIndex_fst (T : SSet.{u}) :
    commModuleIndex T ≫ strictPullbackFst (overOne T) kCommE0 = snd _ _ := rfl

private theorem commModuleIndex_snd (T : SSet.{u}) :
    commModuleIndex T ≫ strictPullbackSnd (overOne T) kCommE0 = fst _ _ ≫ oneSourceMap := rfl

private instance commModuleIndex_isIso (T : SSet.{u}) : IsIso (commModuleIndex T) := by
  obtain ⟨e, he⟩ : ∃ e : nerve I₀.{u} ≅ strictPullback onePoint.{u} kCommE0.{u},
      e.hom ≫ strictPullbackSnd onePoint kCommE0 = oneSourceMap :=
    exists_nerveUnderOneStrictFiber.{u}
  let D := strictPullback (overOne T) kCommE0.{u}
  let A := strictPullback onePoint.{u} kCommE0.{u}
  let a := strictPullbackFst (overOne T) kCommE0.{u}
  let b := strictPullbackSnd (overOne T) kCommE0.{u}
  have ha := (strictPullback_isPullback (overOne T) kCommE0.{u}).w
  let v : D ⟶ A := strictPullbackLift (stdSimplex.isTerminalObj₀.from D) b (by
    change _ = strictPullbackSnd (overOne T) kCommE0 ≫ kCommE0
    rw [← ha]
    change _ = _ ≫ stdSimplex.isTerminalObj₀.from T ≫ onePoint
    rw [← Category.assoc]
    exact congrArg (· ≫ onePoint) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hv : v ≫ strictPullbackSnd onePoint kCommE0 = b := rfl
  let g := lift (v ≫ e.inv) a
  refine ⟨g, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← cancel_mono e.hom, Category.id_comp, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hb : Mono (strictPullbackSnd onePoint.{u} kCommE0.{u}) :=
        ⟨fun _ _ h ↦ (strictPullback_isPullback onePoint.{u} kCommE0.{u}).hom_ext
          (stdSimplex.isTerminalObj₀.hom_ext _ _) h⟩
      rw [← cancel_mono (strictPullbackSnd onePoint.{u} kCommE0.{u}), Category.assoc, hv,
        commModuleIndex_snd, Category.assoc]
      exact (congrArg (fst _ _ ≫ ·) he).symm
    · rw [Category.assoc, lift_snd, commModuleIndex_fst, Category.id_comp]
  · apply (strictPullback_isPullback (overOne T) kCommE0.{u}).hom_ext
    · rw [Category.assoc, commModuleIndex_fst, lift_snd, Category.id_comp]
    · rw [Category.assoc, commModuleIndex_snd, ← Category.assoc, lift_fst, Category.assoc,
        ← he, Iso.inv_hom_id_assoc, hv, Category.id_comp]

private abbrev commModuleSimplex {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    PushforwardSimplex kCommE0 kCommE1 p n := x.1.1.1.1.1

private theorem commModuleSimplex_base {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    (commModuleSimplex x).base = overOne (stdSimplex.obj n.unop) := by
  have h₁ : (commModuleSimplex x).base =
      SSet.yonedaEquiv.symm ((fst FinitePointed.nerve.{u} _).app n x.1.1.1.2) :=
    congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
  have h₂ : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 = onePoint.app n x.1.2 := x.2
  rw [h₁, h₂, ← SSet.yonedaEquiv_symm_comp]
  exact congrArg (· ≫ onePoint) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def commModuleEvalIndex {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    nerve I₀.{u} ⊗ stdSimplex.obj n.unop ⟶ strictPullback (commModuleSimplex x).base kCommE0 :=
  commModuleIndex _ ≫ eqToHom (congrArg (strictPullback · kCommE0) (commModuleSimplex_base x).symm)

private def commModuleEvaluation {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    nerve I₀.{u} ⊗ stdSimplex.obj n.unop ⟶ C :=
  commModuleEvalIndex x ≫ (commModuleSimplex x).fiber

private def leftBase : nerve I₀.{u} ⟶ FinitePointed.nerve.{u} := nerveMap (Under.forget _)

private theorem oneSourceMap_target : oneSourceMap.{u} ≫ kCommE1 = leftBase.{u} := rfl

private theorem strictPullback_eqToHom_fst {T : SSet.{u}}
    {b b' : T ⟶ FinitePointed.nerve.{u}} (h : b = b') :
    eqToHom (congrArg (strictPullback · kCommE0.{u}) h) ≫ strictPullbackFst b' kCommE0 =
      strictPullbackFst b kCommE0 := by subst b'; exact Category.id_comp _

private theorem strictPullback_eqToHom_snd {T : SSet.{u}}
    {b b' : T ⟶ FinitePointed.nerve.{u}} (h : b = b') :
    eqToHom (congrArg (strictPullback · kCommE0.{u}) h) ≫ strictPullbackSnd b' kCommE0 =
      strictPullbackSnd b kCommE0 := by subst b'; exact Category.id_comp _

private theorem commModuleEvalIndex_fst {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    commModuleEvalIndex x ≫ strictPullbackFst (commModuleSimplex x).base kCommE0 = snd _ _ := by
  rw [commModuleEvalIndex, Category.assoc, strictPullback_eqToHom_fst (commModuleSimplex_base x).symm,
    commModuleIndex_fst]

private theorem commModuleEvalIndex_snd {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    commModuleEvalIndex x ≫ strictPullbackSnd (commModuleSimplex x).base kCommE0 = fst _ _ ≫ oneSourceMap := by
  rw [commModuleEvalIndex, Category.assoc, strictPullback_eqToHom_snd (commModuleSimplex_base x).symm,
    commModuleIndex_snd]

private theorem commModuleEvaluation_base {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (commModules p).obj n) :
    commModuleEvaluation x ≫ p = fst _ _ ≫ leftBase.{u} := by
  rw [commModuleEvaluation, Category.assoc, (commModuleSimplex x).comm,
    ← Category.assoc, commModuleEvalIndex_snd, Category.assoc, oneSourceMap_target]

private theorem commModuleEvaluation_natural {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : (commModules p).obj m) :
    commModuleEvaluation ((commModules p).map f x) =
      ((nerve I₀.{u}) ◁ stdSimplex.map f.unop) ≫ commModuleEvaluation x := by
  let M := commModuleSimplex x
  let u := stdSimplex.map f.unop
  have e₁ : (commModuleSimplex ((commModules p).map f x)).fiber =
      strictPullbackMapLeft u M.base kCommE0 ≫ M.fiber := rfl
  dsimp only [commModuleEvaluation]
  rw [e₁]
  simp only [← Category.assoc]
  apply congrArg (· ≫ M.fiber)
  have hfst : strictPullbackMapLeft u M.base kCommE0 ≫ strictPullbackFst M.base kCommE0 =
      strictPullbackFst (u ≫ M.base) kCommE0 ≫ u := rfl
  have hsnd : strictPullbackMapLeft u M.base kCommE0 ≫ strictPullbackSnd M.base kCommE0 =
      strictPullbackSnd (u ≫ M.base) kCommE0 := rfl
  apply (strictPullback_isPullback M.base kCommE0).hom_ext
  · rw [Category.assoc, hfst, ← Category.assoc]
    change (commModuleEvalIndex ((commModules p).map f x) ≫ strictPullbackFst _ _) ≫ u =
      ((_ ◁ u) ≫ commModuleEvalIndex x) ≫ strictPullbackFst _ _
    rw [commModuleEvalIndex_fst, Category.assoc, commModuleEvalIndex_fst]
    exact (whiskerLeft_snd _ u).symm
  · rw [Category.assoc, hsnd, Category.assoc]
    change commModuleEvalIndex ((commModules p).map f x) ≫ strictPullbackSnd _ _ =
      (_ ◁ u) ≫ commModuleEvalIndex x ≫ strictPullbackSnd _ _
    rw [commModuleEvalIndex_snd, commModuleEvalIndex_snd, whiskerLeft_fst_assoc]

private noncomputable def commModuleToSection {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModules p ⟶ sectionSpace p leftBase.{u} where
  app n := TypeCat.ofHom fun x ↦ SSet.yonedaEquiv
    ((sectionSpaceHomEquiv p leftBase (stdSimplex.obj n.unop)).symm
      ⟨commModuleEvaluation x, commModuleEvaluation_base x⟩)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.yonedaEquiv.symm.injective
    apply (sectionSpaceHomEquiv p leftBase _).injective
    apply Subtype.ext
    let g := (sectionSpaceHomEquiv p leftBase (stdSimplex.obj m.unop)).symm
      ⟨commModuleEvaluation x, commModuleEvaluation_base x⟩
    have h : SSet.yonedaEquiv.symm ((sectionSpace p leftBase).map f (SSet.yonedaEquiv g)) =
        stdSimplex.map f.unop ≫ g :=
      (congrArg SSet.yonedaEquiv.symm
        (HASpec.Ch04S05S01.yonedaEquiv_stdSimplex_map_comp f g).symm).trans
          (Equiv.symm_apply_apply _ _)
    change (sectionSpaceHomEquiv p leftBase _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val =
      (sectionSpaceHomEquiv p leftBase _ (SSet.yonedaEquiv.symm
        ((sectionSpace p leftBase).map f (SSet.yonedaEquiv g)))).val
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, h, sectionSpaceHomEquiv_comp_parameter]
    change commModuleEvaluation ((commModules p).map f x) =
      _ ≫ (sectionSpaceHomEquiv p leftBase _ g).val
    rw [commModuleEvaluation_natural]
    congr 1
    exact (congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p leftBase _)
      ⟨commModuleEvaluation x, commModuleEvaluation_base x⟩)).symm

end

section

set_option backward.isDefEq.respectTransparency false

private def cylinderRightChart : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve Cylinder.{u} :=
  (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso _ _).inv ≫ nerveMap includeRight.{u}

private theorem cylinderRightChart_base : cylinderRightChart.{u} ≫ cylinderBase = γProj.{u} := by
  change (_ ◁ _) ≫ _ ≫ nerveMap includeRight ≫ nerveMap (retract ⋙ Under.forget _) = _
  have e : (includeRight.{u} ⋙ retract ⋙ Under.forget _) = phi.{u} ⋙ Under.forget _ :=
    congrArg (· ⋙ Under.forget _) includeRight_retract
  change (_ ◁ _) ≫ _ ≫ nerveMap (includeRight ⋙ retract ⋙ Under.forget _) = _
  rw [e]
  exact phi_nerve_base

private theorem kanRightChart_inclusion :
    kanRightChart.{u} ≫ domainChart ≫ kanCylinder.ι = cylinderRightChart.{u} := by
  rw [domainChart_comp]
  dsimp only [kanRightChart, cylinderRightChart]
  rfl

private theorem cylRightLevelOne_chart {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveEdge (AsSmall.up.map a.op) ≫ deltaOpInclOne ≫ cylinderRightChart.{u} =
      nerveEdge (includeRight.map (degreeOneMap a)) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    apply Prod.ext
    · change AsSmall.up.map a.op = 𝟙 _ ≫ AsSmall.up.map a.op ≫ 𝟙 _
      simp only [Category.comp_id, Category.id_comp]
    · exact Subsingleton.elim _ _

private theorem cylRightLevelZero_chart {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    lift (nerveEdge (AsSmall.up.map a.op) : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u})
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const delta1VertexZero.{u}) ≫
        cylinderRightChart = nerveEdge (includeRight.map (degreeZeroMap a)) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    apply Prod.ext
    · change AsSmall.up.map a.op = 𝟙 _ ≫ AsSmall.up.map a.op ≫ 𝟙 _
      simp only [Category.comp_id, Category.id_comp]
    · exact Subsingleton.elim _ _

private theorem cylRightVertical_chart (n : ℕ) :
    lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
      SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) : deltaOpNerve.{u} _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ cylinderRightChart =
        nerveEdge (includeRight.map (degreeRise (𝟙 ⦋n⦌))) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun j ↦ ?_) (fun j hj ↦ ?_)
  · fin_cases j <;> rfl
  · have e : j = 0 := Nat.lt_one_iff.1 hj
    subst j
    rfl

private theorem cylinderRightInert_iff_aInfLeftModules {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase) :
    cylinderRightInert p F ↔ ∃ M : (aInfLeftModules p : SSet.{u}) _⦋0⦌,
      cylinderRightChart ≫ F = overVertexMap γProj p M.val := by
  let r := cylinderRightChart.{u}
  let G := r ≫ F
  have hG : G ≫ p = γProj.{u} := by dsimp only [G, r]; rw [Category.assoc, hF, cylinderRightChart_base]
  let v := SSet.yonedaEquiv ((sectionSpaceHomEquiv p γProj Δ[0]).symm
    ⟨fst _ _ ≫ G, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG)⟩)
  have hV : overVertexMap γProj p v = G := by
    dsimp only [v, overVertexMap]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
      lift_fst, Category.id_comp]
  have h₁ {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (ha : isInertSimplexHom a)
      (H : IsCocartesianEdge p (nerveEdge (includeRight.map (degreeOneMap a)) ≫ F)) :
      isInertEdge p (nerveEdge (AsSmall.up.map a.op) ≫ deltaOpInclOne ≫ G) := by
    have e : nerveEdge (AsSmall.up.map a.op) ≫ deltaOpInclOne ≫ G =
        nerveEdge (includeRight.map (degreeOneMap a)) ≫ F := by
      dsimp only [G, r]
      calc
        _ = (nerveEdge (AsSmall.up.map a.op) ≫ deltaOpInclOne ≫ cylinderRightChart) ≫ F := by
          simp only [Category.assoc]
        _ = _ := congrArg (· ≫ F) (cylRightLevelOne_chart a)
    rw [e]
    exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF) |>.trans
      (nerveEdge_comp_nerveMap _ _), isInertFinStar_cutHom a ha⟩, H⟩
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨⟨v, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩, hV.symm⟩
    change (∀ e, isInertDeltaOpEdge e → isInertEdge p (e ≫ deltaOpInclOne ≫ overVertexMap γProj p v)) ∧ _ ∧ _
    rw [hV]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨m, n, a, rfl, ha⟩
      exact h₁ a ha (hA m n a ha)
    · intro m n a ha he
      change isInertEdge p (_ ≫ overVertexMap γProj p v)
      rw [hV]
      change isInertEdge p (_ ≫ cylinderRightChart ≫ F)
      rw [← Category.assoc _ cylinderRightChart F, cylRightLevelZero_chart]
      exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF) |>.trans
        (nerveEdge_comp_nerveMap _ _), isInertFinStar_cutHom _ (isInertSimplexHom_joinLast a ha he)⟩, hB m n a ha he⟩
    · intro n
      change isInertEdge p (_ ≫ overVertexMap γProj p v)
      rw [hV]
      change isInertEdge p (_ ≫ cylinderRightChart ≫ F)
      rw [← Category.assoc _ cylinderRightChart F, cylRightVertical_chart]
      have hb : ((retract ⋙ Under.forget _).map (includeRight.map (degreeRise (𝟙 ⦋n⦌)))) =
          (HASpec.Ch04S05S01.cutHom (castSuccHom n)).toFinStar := by
        change (HASpec.Ch04S05S01.cutHom ((𝟙 ⦋n⦌) ≫ castSuccHom n)).toFinStar = _
        rw [Category.id_comp]
      exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF) |>.trans
        ((nerveEdge_comp_nerveMap _ _).trans (congrArg nerveEdge hb)),
        isInertFinStar_cutHom _ (isInertSimplexHom_castSuccHom n)⟩, hC n⟩
  · rintro ⟨M, hM⟩
    have h := prop_fullSubcategory M
    refine ⟨fun m n a ha ↦ ?_, fun m n a ha he ↦ ?_, fun n ↦ ?_⟩
    · have H := (h.1 (nerveEdge (AsSmall.up.map a.op)) ⟨m, n, a, rfl, ha⟩).2
      change IsCocartesianEdge p (nerveEdge (AsSmall.up.map a.op) ≫ deltaOpInclOne ≫
        overVertexMap γProj p M.val) at H
      rw [← hM] at H
      have e := congrArg (· ≫ F) (cylRightLevelOne_chart.{u} a)
      rw [Category.assoc, Category.assoc] at e
      exact e ▸ H
    · have H := (h.2.1 m n a ha he).2
      change IsCocartesianEdge p (_ ≫ overVertexMap γProj p M.val) at H
      rw [← hM] at H
      have e := congrArg (· ≫ F) (cylRightLevelZero_chart.{u} a)
      rw [Category.assoc] at e
      exact e ▸ H
    · have H := (h.2.2 n).2
      change IsCocartesianEdge p (_ ≫ overVertexMap γProj p M.val) at H
      rw [← hM] at H
      have e := congrArg (· ≫ F) (cylRightVertical_chart.{u} n)
      rw [Category.assoc] at e
      exact e ▸ H

private theorem cylinder_vertex_recognition {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase)
    (hn : cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom))
    (h₁ : cylinderCounitCondition F 1)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌)
    (hA : nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ (kanCylinder.ι ≫ F) =
      overVertexMap (𝟙 _) p A.val)
    (M : (aInfLeftModules p : SSet.{u}) _⦋0⦌)
    (hM : kanRightChart ≫ domainChart ≫ (kanCylinder.ι ≫ F) = overVertexMap γProj p M.val) :
    (cylinderLeftInert p F (fun _ ↦ True) ∧ cylinderCounitCondition F 0) ↔
      IsPointwiseRelativeRightKanExtension kanCylinderObjects (kanCylinder.ι ≫ F) p cylinderBase F := by
  have hr : cylinderRightInert p F := (cylinderRightInert_iff_aInfLeftModules F hF).2
    ⟨M, by rw [← kanRightChart_inclusion]; simpa only [Category.assoc] using hM⟩
  have he : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (nerveEdge zeroCounit ≫ domainChart ≫ kanCylinder.ι ≫ F)))) := by
    rw [← Category.assoc domainChart kanCylinder.ι F, domainChart_comp,
      ← Category.assoc, nerveEdge_comp_nerveMap]
    exact h₁ 0
  refine Iff.trans ?_ (cylinderRightKan_iff_markedInertEdges hp _ A hA he M hM F rfl hF).symm
  exact ⟨fun h ↦ markedInert_of_cylinderConditions F h.1 h.2 hr,
    fun h ↦ ⟨leftInert_of_markedInert hp F hF hn h, zeroCounitCondition_of_markedInert hp F hF hn h₁ hr h⟩⟩

private def cylinderNullLeftChart : FinitePointed.nerve.{u} ⟶ nerve Cylinder.{u} :=
  nerveNullUnderOneIso.inv ≫ nerveMap (nullUnderOne.ι ⋙ includeLeft)

private theorem cylinderNullLeftChart_base : cylinderNullLeftChart.{u} ≫ cylinderBase = 𝟙 _ := by
  change nerveNullUnderOneIso.inv ≫ (nerveNullUnderOneIso.hom) = _
  exact nerveNullUnderOneIso.inv_hom_id

private theorem kanNullLeftChart_inclusion :
    nerveNullUnderOneIso.{u}.inv ≫ nerveMap kanLeft ≫ domainChart ≫ kanCylinder.ι =
      cylinderNullLeftChart.{u} := by rw [domainChart_comp]; rfl

private theorem cylinderNullLeftChart_edge {M N : FinitePointed.{u}} (f : M ⟶ N) :
    nerveEdge f ≫ cylinderNullLeftChart =
      nerveEdge (includeLeft.map (nullUnderOneSection.map f).hom) := by
  change nerveEdge f ≫ nerveMap (nullUnderOneSection ⋙ nullUnderOne.ι ⋙ includeLeft) = _
  exact nerveEdge_comp_nerveMap _ _

private theorem cylinderLeftNullInert_iff_commAlgebra {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase) :
    cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom) ↔
      ∃ A : (commAlgebras p : SSet.{u}) _⦋0⦌,
        cylinderNullLeftChart ≫ F = overVertexMap (𝟙 _) p A.val := by
  let G := cylinderNullLeftChart.{u} ≫ F
  have hG : G ≫ p = 𝟙 _ := by dsimp only [G]; rw [Category.assoc, hF, cylinderNullLeftChart_base]
  let v := SSet.yonedaEquiv ((sectionSpaceHomEquiv p (𝟙 _) Δ[0]).symm
    ⟨fst _ _ ≫ G, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG)⟩)
  have hV : overVertexMap (𝟙 _) p v = G := by
    dsimp only [v, overVertexMap]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc, lift_fst, Category.id_comp]
  constructor
  · intro H
    refine ⟨⟨v, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩, hV.symm⟩
    change isOperadMap (𝟙 _) p (overVertexMap (𝟙 _) p v)
    rw [hV]
    refine ⟨hG, ?_⟩
    rintro e ⟨⟨M, N, f, h, hf⟩, _⟩
    rw [Category.comp_id] at h
    have b : e ≫ G = nerveEdge (includeLeft.map (nullUnderOneSection.map f).hom) ≫ F := by
      rw [h, show G = cylinderNullLeftChart ≫ F from rfl, ← Category.assoc, cylinderNullLeftChart_edge]
    refine ⟨⟨M, N, f, ?_, hf⟩, b.symm ▸ ?_⟩
    · rw [Category.assoc, hG, h, Category.comp_id]
    · exact H (nullUnderOneSection.map f).hom (nullUnderOneSection.obj M).property hf
  · rintro ⟨A, hA⟩ x y f hx hf
    have hy := left_null_target f hx
    let e : (⟨x, hx⟩ : nullUnderOne.{u}.FullSubcategory) ⟶ ⟨y, hy⟩ := ObjectProperty.homMk f
    have hi : IsCocartesianEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge f.right) :=
      (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
        (fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩)
    have h : IsCocartesianEdge p (nerveEdge f.right ≫ overVertexMap (𝟙 _) p A.val) :=
      ((prop_fullSubcategory A).2 _ ⟨⟨_, _, f.right, Category.comp_id _, hf⟩, hi⟩).2
    have he : nerveEdge f.right = nerveEdge e ≫ nerveNullUnderOneIso.hom :=
      (nerveEdge_comp_nerveMap nullUnderOneForget e).symm
    have eq : nerveEdge f.right ≫ (cylinderNullLeftChart ≫ F) =
        nerveEdge (includeLeft.map f) ≫ F := by
      simp only [he, cylinderNullLeftChart, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, nerveEdge_comp_nerveMap]
      rfl
    exact eq ▸ hA.symm ▸ h

private def kanOneCounit (n : ℕ) :
    kanLeft.{u}.obj ⟨phi.obj (degreeAt n 1), degreeOne_phi_null n⟩ ⟶
      kanRight.obj (degreeAt n 1) :=
  ObjectProperty.homMk (cylinderCounit (degreeAt n 1))

private def extensionVertex {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (F : nerve Cylinder.{u} ⟶ C) : Prop :=
  cylinderLeftInert p F (fun _ ↦ True) ∧ cylinderCounitCondition F 0 ∧ cylinderCounitCondition F 1

private def restrictionVertex {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C) : Prop :=
  (∃ A : (commAlgebras p : SSet.{u}) _⦋0⦌,
    nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F₀ = overVertexMap (𝟙 _) p A.val) ∧
  (∀ n, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
    (nerveEdge (kanOneCounit n) ≫ domainChart ≫ F₀))))) ∧
  (∃ M : (aInfLeftModules p : SSet.{u}) _⦋0⦌,
    kanRightChart ≫ domainChart ≫ F₀ = overVertexMap γProj p M.val)

private theorem restrictionVertex_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase) :
    restrictionVertex p (kanCylinder.ι ≫ F) ↔
      cylinderLeftInert p F (fun x ↦ isNullFinStar x.hom) ∧
        cylinderCounitCondition F 1 ∧ cylinderRightInert p F := by
  have ha : nerveNullUnderOneIso.{u}.inv ≫ nerveMap kanLeft ≫ domainChart ≫ kanCylinder.ι ≫ F =
      cylinderNullLeftChart ≫ F := by rw [← kanNullLeftChart_inclusion]; simp only [Category.assoc]
  have hm : kanRightChart.{u} ≫ domainChart ≫ kanCylinder.ι ≫ F = cylinderRightChart ≫ F := by
    rw [← kanRightChart_inclusion]
    simp only [Category.assoc]
  have hc (n) : nerveEdge (kanOneCounit.{u} n) ≫ domainChart ≫ kanCylinder.ι ≫ F =
      nerveEdge (cylinderCounit (degreeAt n 1)) ≫ F := by
    rw [← Category.assoc domainChart kanCylinder.ι F, domainChart_comp, ← Category.assoc,
      nerveEdge_comp_nerveMap]
    rfl
  dsimp only [restrictionVertex, cylinderCounitCondition]
  simp only [ha, hm, cylinderLeftNullInert_iff_commAlgebra F hF, cylinderRightInert_iff_aInfLeftModules F hF]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun n ↦
    iff_of_eq (congrArg (fun e : (Δ[1] : SSet.{u}) ⟶ C ↦
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) (hc n))

private theorem extensionVertex_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase) :
    extensionVertex p F ↔
      restrictionVertex p (kanCylinder.ι ≫ F) ∧
        IsPointwiseRelativeRightKanExtension kanCylinderObjects (kanCylinder.ι ≫ F) p cylinderBase F := by
  have test (h : restrictionVertex p (kanCylinder.ι ≫ F)) :
      (cylinderLeftInert p F (fun _ ↦ True) ∧ cylinderCounitCondition F 0) ↔
        IsPointwiseRelativeRightKanExtension kanCylinderObjects (kanCylinder.ι ≫ F) p cylinderBase F := by
    obtain ⟨A, hA⟩ := h.1
    obtain ⟨M, hM⟩ := h.2.2
    have h' := (restrictionVertex_iff F hF).1 h
    exact cylinder_vertex_recognition hp F hF h'.1 h'.2.1 A hA M hM
  constructor
  · rintro ⟨hl, h₀, h₁⟩
    have h := (restrictionVertex_iff F hF).2
      ⟨fun {_ _} f _ ↦ hl f trivial, h₁, cylinderRightInert_of_left F hl h₀ h₁⟩
    exact ⟨h, (test h).1 ⟨hl, h₀⟩⟩
  · rintro ⟨h, hKan⟩
    exact ⟨((test h).2 hKan).1, ((test h).2 hKan).2, ((restrictionVertex_iff F hF).1 h).2.1⟩

private theorem restrictionVertex_hasLimits {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C) (hF₀ : F₀ ≫ p = kanCylinder.ι ≫ cylinderBase)
    (h : restrictionVertex p F₀) : HasRelativeCommaLimits kanCylinderObjects F₀ p cylinderBase := by
  obtain ⟨A, hA⟩ := h.1
  obtain ⟨M, hM⟩ := h.2.2
  obtain ⟨F, hF⟩ := cylinderRightKan_exists hp F₀ hF₀ A hA (h.2.1 0) M hM
  exact (cylinderRelativeRightKanExtension_iff hp F₀ hF₀).1 ⟨F, hF⟩

end

section

set_option backward.isDefEq.respectTransparency false


section

open HomotopicalAlgebra MonoidalClosed
open HigherToposTheory.FiniteLimitCompletion (functionSpaceOpIso functionSpaceOpIso_pre)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

variable {B D E : SSet.{u}}

/-- Apply the mounted relative Kan restriction to the full target of diagrams with the
required relative comma limits. -/
private theorem trivialKanFibrations_rightKanRestrictionToCommaLimits [B.Quasicategory]
    [D.Quasicategory] [E.Quasicategory] {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E}
    (hp : categoricalFibrations p) {G : B ⟶ E}
    {Q : (B ⟶ D) → Prop} (hQ : ∀ F, F ≫ p = G →
      (Q F ↔ IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F))
    {R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p
        (fun F₀ ↦ HasRelativeCommaLimits T F₀ p G) : SSet.{u})}
    (hR : R ≫ mapsOverInclusion _ _ _ =
      mapsOverInclusion G p Q ≫ (pre (fullSubcategory B T).ι).app D) :
    trivialKanFibrations R := by
  let : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have hp' := (categoricalFibrations_op_iff p).2 hp
  let T' := oppositeObjectProperty T
  let i := (fullSubcategory B T).ι
  let i' := (fullSubcategory B.op T').ι
  let e := fullSubcategoryOppositeIso T
  have he : e.inv ≫ opFunctor.map i = i' := by
    rw [← fullSubcategoryOppositeIso_hom_ι T, Iso.inv_hom_id_assoc]
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_leftKanExtension T' (opFunctor.map p)
    (opFunctor.map G) hp'
  obtain ⟨l, m, hlm, hl, hm⟩ := exists_op_mapsOverSubcomplex (a := G) (p := p) (Q := Q)
    (Q' := fun F ↦ IsPointwiseRelativeLeftKanExtension T' (i' ≫ F) (opFunctor.map p)
      (opFunctor.map G) F) fun F hF ↦ by
    rw [hQ F hF, isPointwiseRelativeRightKanExtension_iff_opposite,
      oppositeFullSubcategoryDiagram_eq, Functor.map_comp, ← Category.assoc, he]
  let f := mapsOverInclusion (i ≫ G) p (fun F₀ ↦ HasRelativeCommaLimits T F₀ p G)
  have hf := mapsOverInclusion_comp_map (i ≫ G) p (fun F₀ ↦ HasRelativeCommaLimits T F₀ p G)
  let I := functionSpaceOpIso (fullSubcategory B T : SSet.{u}) D
  let c := (pre e.inv).app D.op
  obtain ⟨b, hb⟩ := exists_comp_mapsOverInclusion (a := i' ≫ opFunctor.map G)
    (p := opFunctor.map p) (Q := fun F ↦ HasRelativeCommaColimits T' F (opFunctor.map p)
      (opFunctor.map G)) (opFunctor.map f ≫ I.hom ≫ c) (by
    have h : c ≫ (ihom _).map (opFunctor.map p) = _ :=
      ((pre e.inv).naturality (opFunctor.map p)).symm
    rw [Category.assoc, Category.assoc, h, ← reassoc_of% (functionSpaceOpIso_post _ p),
      ← Functor.map_comp_assoc, hf, reassoc_of% (opFunctor_map_diagramPoint (i ≫ G)),
      functionSpaceDiagramPoint_comp_pre, Functor.map_comp, reassoc_of% he]) (fun t ↦ by
    obtain ⟨t, rfl⟩ := opObjEquiv.symm.surjective t
    have h := (hasRelativeCommaLimits_iff_opposite T _ p G).1 (prop_of_mapsOverSubcomplex t)
    rw [oppositeFullSubcategoryDiagram_eq, ← symm_functionSpaceOpIso_app] at h
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ _).surjective
      (I.hom.app (op ⦋0⦌) (opObjEquiv.symm (f.app (op ⦋0⦌) t)))
    refine (congrArg (fun F ↦ HasRelativeCommaColimits T' F _ _) ?_).mpr h
    rw [← hF, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, hF]
    rfl)
  have : Mono b := by
    have : Mono (opFunctor.map f) := inferInstanceAs (Mono (opEquivalence.functor.map f))
    have : IsIso c := ⟨(pre e.hom).app D.op, by
      rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl, by
      rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl⟩
    have : Mono (b ≫ mapsOverInclusion _ _ _) := hb ▸ mono_comp _ _
    exact mono_of_mono b (mapsOverInclusion _ _ _)
  have hml : m ≫ l = 𝟙 _ := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hl, hm, Category.id_comp]
  replace hR : R ≫ f = _ := hR
  have sq : l ≫ r = opFunctor.map R ≫ b := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, Category.assoc, hb, hr',
      reassoc_of% hl, ← Functor.map_comp_assoc, hR, Functor.map_comp, Category.assoc,
      reassoc_of% (functionSpaceOpIso_pre (D := D) i), ← NatTrans.comp_app, ← pre_map, he]
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hr ⊢
  rw [← LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff]
  intro K K' k hk
  have := hr k hk
  refine ⟨fun {x y} s ↦ ?_⟩
  have s' : CommSq (x ≫ l) k r (y ≫ b) := ⟨by rw [Category.assoc, sq, reassoc_of% s.w]⟩
  refine CommSq.HasLift.mk' ⟨s'.lift ≫ m, ?_, ?_⟩
  · rw [reassoc_of% s'.fac_left, hlm, Category.comp_id]
  · rw [← cancel_mono b, Category.assoc, Category.assoc, ← sq, reassoc_of% hml, s'.fac_right]

end

section

open HomotopicalAlgebra MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

private noncomputable abbrev cylinderExtensions {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}) :=
  mapsOverSubcomplex cylinderBase.{u} p (extensionVertex p)

private noncomputable abbrev cylinderRestrictions {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}) :=
  mapsOverSubcomplex (kanCylinder.{u}.ι ≫ cylinderBase) p (restrictionVertex p)

private theorem functionSpaceVertex_precomp_eval {S T X Y : SSet.{u}} (i : S ⟶ T)
    (a : Y ⟶ (ihom T).obj X) (t : Y _⦋0⦌) :
    i ≫ (functionSpaceVertexEquiv T X).symm (a.app (op ⦋0⦌) t) =
      (functionSpaceVertexEquiv S X).symm ((a ≫ (pre i).app X).app (op ⦋0⦌) t) := by
  apply (functionSpaceVertexEquiv S X).injective
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 600000 in
/-- The actual restriction from (D) to (D'') is a trivial Kan fibration by HTT 4.3.2.15. -/
private theorem cylinderRestriction_trivial {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    ∃ R : (cylinderExtensions p : SSet.{u}) ⟶ (cylinderRestrictions p : SSet.{u}),
      trivialKanFibrations R ∧
      R ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre kanCylinder.ι).app C := by
  let i := kanCylinder.{u}.ι
  let G := cylinderBase.{u}
  let Q := extensionVertex p
  let Q₀ := restrictionVertex p
  let Kan (F : nerve Cylinder.{u} ⟶ C) :=
    IsPointwiseRelativeRightKanExtension kanCylinderObjects (i ≫ F) p G F
  let Lim (F₀ : (kanCylinder.{u} : SSet.{u}) ⟶ C) :=
    HasRelativeCommaLimits kanCylinderObjects F₀ p G
  let E := mapsOverInclusion G p Q
  let B := mapsOverInclusion (i ≫ G) p Q₀
  let L := mapsOverInclusion G p Kan
  let A := mapsOverInclusion (i ≫ G) p Lim
  let v := (pre i).app C
  have w (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = G) :
      Q F ↔ Q₀ (i ≫ F) ∧ Kan F := extensionVertex_iff hp F hF
  obtain ⟨R, hR⟩ := exists_mapsOverSubcomplex_precomp (p := p) (b := G) i rfl
    (Q := Q) (Q' := Q₀) fun F hF h ↦ ((w F hF).1 h).1
  obtain ⟨r, hr⟩ := exists_mapsOverSubcomplex_precomp (p := p) (b := G) i rfl
    (Q := Kan) (Q' := Lim) fun _ _ h ↦ h.hasRelativeCommaLimits
  obtain ⟨a, ha⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 _) (Category.id_comp G)
    (Q := Q) (Q' := Kan) fun F hF h ↦ by simpa only [Category.id_comp] using ((w F hF).1 h).2
  obtain ⟨b, hb⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 _) (Category.id_comp (i ≫ G))
    (Q := Q₀) (Q' := Lim) fun F₀ hF₀ h ↦
    by simpa only [Category.id_comp] using restrictionVertex_hasLimits hp F₀ hF₀ h
  have ha' : a ≫ L = E := by
    rw [ha, pre_id]
    exact Category.comp_id E
  have hb' : b ≫ A = B := by
    rw [hb, pre_id]
    exact Category.comp_id B
  change R ≫ B = E ≫ v at hR
  change r ≫ A = L ≫ v at hr
  have hs : a ≫ r = R ≫ b := by
    rw [← cancel_mono A, Category.assoc, hr, ← Category.assoc, ha', Category.assoc, hb', hR]
  have hTK := trivialKanFibrations_rightKanRestrictionToCommaLimits
    (T := kanCylinderObjects) (G := G) (Operad.HasInertLifts.categoricalFibrations hp.1)
    (Q := Kan) (fun _ _ ↦ Iff.rfl) hr
  refine ⟨R, ?_, hR⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTK ⊢
  intro X Y k hk
  have := hTK k hk
  refine ⟨fun {x y} sq ↦ ?_⟩
  have sq' : CommSq (x ≫ a) k r (y ≫ b) := ⟨by rw [Category.assoc, hs, reassoc_of% sq.w]⟩
  let g := sq'.lift
  have hg : g ≫ L ≫ v = y ≫ B := by rw [← hr, ← Category.assoc, sq'.fac_right, Category.assoc, hb']
  let g₀ : Y ⟶ (ihom (nerve Cylinder.{u})).obj C := g ≫ L
  have hv : g₀ ≫ v = y ≫ B := (Category.assoc g L v).trans hg
  have hf : g₀ ≫ (ihom (nerve Cylinder.{u})).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
    dsimp only [g₀]
    rw [Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (p := p) (a := G) (Q := Q) g₀ hf fun t ↦ by
    let F := (functionSpaceVertexEquiv _ _).symm (g₀.app (op ⦋0⦌) t)
    have hF := symm_app_comp hf t
    have hKan : Kan F := prop_comp_mapsOverInclusion g t
    have hEq : i ≫ F = (functionSpaceVertexEquiv _ _).symm ((y ≫ B).app (op ⦋0⦌) t) := by
      exact (functionSpaceVertex_precomp_eval i g₀ t).trans
        (congrArg (fun k : Y ⟶ (ihom (kanCylinder : SSet.{u})).obj C ↦
          (functionSpaceVertexEquiv _ _).symm (k.app (op ⦋0⦌) t)) hv)
    exact (w F hF).2 ⟨hEq.symm ▸ prop_comp_mapsOverInclusion y t, hKan⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · rw [← cancel_mono E, Category.assoc, hl, show g₀ = g ≫ L from rfl, ← Category.assoc, sq'.fac_left, Category.assoc, ha']
  · rw [← cancel_mono B, Category.assoc, hR, ← Category.assoc, hl, hv]

end

end

section

set_option backward.isDefEq.respectTransparency false

private def nullCylinderObjects : ObjectProperty (nerve Cylinder.{u}).HomotopyCategory :=
  fun x ↦ inNullBlock.{u} ((HomotopyCategory.objEquiv x).obj 0)

private abbrev NullDomain := inNullBlock.{u}.FullSubcategory

private noncomputable def nullDomainChart : nerve NullDomain.{u} ⟶ (nullCylinder.{u} : SSet.{u}) :=
  nerveToFullSubcategory nullCylinderObjects

private instance : IsIso nullDomainChart.{u} := by
  dsimp only [nullDomainChart]
  infer_instance

private theorem nullDomainChart_inclusion :
    nullDomainChart.{u} ≫ nullCylinder.ι = nerveMap inNullBlock.ι :=
  nerveToFullSubcategory_ι (P := nullCylinderObjects)

private def nullToKan : NullDomain.{u} ⥤ KanDomain.{u} :=
  (inRightKanDomain.{u}).lift inNullBlock.ι fun x ↦ inNullBlock_le_inRightKanDomain x.obj x.property

private def nullLeftInclusion : nullUnderOne.{u}.FullSubcategory ⥤ NullDomain.{u} :=
  inNullBlock.lift (nullUnderOne.ι ⋙ includeLeft) fun x ↦ x.property

private def nullRightInclusion : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ NullDomain.{u} :=
  inNullBlock.lift (rightAtOne ⋙ includeRight) fun _ ↦ rfl

private def nullRetract : NullDomain.{u} ⥤ nullUnderOne.{u}.FullSubcategory :=
  nullUnderOne.lift (inNullBlock.ι ⋙ retract) fun x ↦ retract_null x.property

private theorem nullLeftInclusion_retract : nullLeftInclusion.{u} ⋙ nullRetract.{u} = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)

private def nullCounitNat : nullRetract.{u} ⋙ nullLeftInclusion ⟶ 𝟭 NullDomain.{u} where
  app x := ObjectProperty.homMk (includeLeftAdjunction.counit.app x.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (includeLeftAdjunction.counit.naturality f.hom)

private noncomputable def nullLeftChart : FinitePointed.nerve.{u} ⟶ (nullCylinder.{u} : SSet.{u}) :=
  nerveNullUnderOneIso.inv ≫ nerveMap nullLeftInclusion ≫ nullDomainChart

private noncomputable def nullRightChart : deltaOpNerve.{u} ⟶ (nullCylinder.{u} : SSet.{u}) :=
  nerveMap nullRightInclusion ≫ nullDomainChart

private theorem nullLeftChart_inclusion :
    nullLeftChart.{u} ≫ nullCylinder.ι = cylinderNullLeftChart.{u} := by
  rw [nullLeftChart, Category.assoc, Category.assoc, nullDomainChart_inclusion]
  rfl

private theorem nullRightChart_inclusion :
    nullRightChart.{u} ≫ nullCylinder.ι = deltaOpInclOne.{u} ≫ cylinderRightChart := by
  rw [nullRightChart, Category.assoc, nullDomainChart_inclusion]
  have e : nerveMap nullRightInclusion.{u} ≫ nerveMap inNullBlock.ι =
      nerveMap rightAtOne.{u} ≫ nerveMap includeRight := rfl
  rw [e, ← rightAtOne_nerve]
  simp only [cylinderRightChart, Category.assoc]

private theorem nullLeftChart_base :
    nullLeftChart.{u} ≫ nullCylinder.ι ≫ cylinderBase = 𝟙 _ := by
  rw [← Category.assoc, nullLeftChart_inclusion, cylinderNullLeftChart_base]

private theorem nullRightChart_base :
    nullRightChart.{u} ≫ nullCylinder.ι ≫ cylinderBase = cutProj.{u} := by
  rw [← Category.assoc, nullRightChart_inclusion, Category.assoc, cylinderRightChart_base]
  exact deltaOpInclOne_comp_γProj

private noncomputable def nullRetractionMap : (nullCylinder.{u} : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  inv nullDomainChart ≫ nerveMap nullRetract ≫ nerveNullUnderOneIso.hom

private theorem nullRetractionMap_base :
    nullRetractionMap.{u} = nullCylinder.ι ≫ cylinderBase := by
  rw [← cancel_epi nullDomainChart.{u}, nullRetractionMap]
  rw [IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, nullDomainChart_inclusion]
  rfl

private instance : includeRight.{u}.Faithful := ⟨fun h ↦ h⟩

private instance : rightAtOne.{u}.Faithful := ⟨fun h ↦ congrArg Prod.fst h⟩

private noncomputable def cylinderRightIso :
    deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ≅ (rightCylinder.{u} : SSet.{u}) := by
  have : Mono (nerveMap includeRight.{u}) :=
    ReedyStage.mono_nerveMap_of_obj_injective _ fun _ _ h ↦ Sum.inr.inj h
  exact (whiskerLeftIso deltaOpNerve (stdSimplex.isoNerve 1)) ≪≫
    (nerveProdIso _ _).symm ≪≫ asIso (Subcomplex.toRange (nerveMap includeRight))

private theorem cylinderRightIso_inclusion :
    cylinderRightIso.{u}.hom ≫ rightCylinder.ι = cylinderRightChart.{u} := rfl

private noncomputable def cylinderOverlapIso :
    deltaOpNerve.{u} ≅ (((nullCylinder.{u} ⊓ rightCylinder.{u}) : (nerve Cylinder.{u}).Subcomplex) : SSet.{u}) := by
  let f := nerveMap (rightAtOne.{u} ⋙ includeRight.{u})
  have : Mono f := ReedyStage.mono_nerveMap_of_obj_injective _ fun X Y h ↦
    congrArg Prod.fst (Sum.inr.inj h)
  exact asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso cylinderBlockIntersection.symm

private theorem cylinderOverlapIso_inclusion :
    cylinderOverlapIso.{u}.hom ≫ (nullCylinder ⊓ rightCylinder).ι =
      deltaOpInclOne.{u} ≫ cylinderRightChart.{u} := by
  change nerveMap (rightAtOne ⋙ includeRight) = _
  rw [cylinderRightChart]
  exact (congrArg (· ≫ nerveMap includeRight.{u}) rightAtOne_nerve.symm).trans
    (by simp only [Category.assoc])

private abbrev nullToKanChart : (nullCylinder.{u} : SSet.{u}) ⟶ (kanCylinder.{u} : SSet.{u}) :=
  Subcomplex.homOfLE cylinderGluing.{u}.le₂₄

private noncomputable abbrev productToKanChart :
    deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ (kanCylinder.{u} : SSet.{u}) :=
  kanRightChart.{u} ≫ domainChart.{u}

private theorem productToKanChart_base :
    productToKanChart.{u} ≫ kanCylinder.ι ≫ cylinderBase = γProj.{u} := by
  rw [← Category.assoc productToKanChart, show productToKanChart ≫ kanCylinder.ι = _ from kanRightChart_inclusion, cylinderRightChart_base]

private theorem cylinderPushoutCharts :
    IsPushout nullRightChart.{u} deltaOpInclOne.{u} nullToKanChart.{u} productToKanChart.{u} := by
  let S := cylinderGluing.{u}
  refine S.isPushout.of_iso cylinderOverlapIso.symm (Iso.refl _) cylinderRightIso.symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · change Subcomplex.homOfLE S.le₁₂ ≫ 𝟙 _ = cylinderOverlapIso.inv ≫ nullRightChart
    rw [Category.comp_id, ← cancel_mono nullCylinder.{u}.ι, Category.assoc, nullRightChart_inclusion]
    change (nullCylinder ⊓ rightCylinder).ι = _
    rw [← cylinderOverlapIso_inclusion, Iso.inv_hom_id_assoc]
  · change Subcomplex.homOfLE S.le₁₃ ≫ cylinderRightIso.inv =
      cylinderOverlapIso.inv ≫ deltaOpInclOne
    rw [← cancel_epi cylinderOverlapIso.{u}.hom, Iso.hom_inv_id_assoc, ← Category.assoc]
    have w : cylinderOverlapIso.{u}.hom ≫ Subcomplex.homOfLE S.le₁₃ =
        deltaOpInclOne.{u} ≫ cylinderRightIso.hom := by
      rw [← cancel_mono rightCylinder.{u}.ι, Category.assoc, Category.assoc, cylinderRightIso_inclusion]
      exact cylinderOverlapIso_inclusion
    rw [w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp
  · change Subcomplex.homOfLE S.le₃₄ ≫ 𝟙 _ = cylinderRightIso.inv ≫ productToKanChart
    rw [Category.comp_id, ← cancel_epi cylinderRightIso.{u}.hom, Iso.hom_inv_id_assoc,
      ← cancel_mono kanCylinder.{u}.ι, Category.assoc]
    change cylinderRightIso.hom ≫ rightCylinder.ι = _
    exact cylinderRightIso_inclusion.trans kanRightChart_inclusion.symm

private abbrev nullOneCounit (n : ℕ) :=
  nullCounitNat.{u}.app (nullRightInclusion.obj (AsSmall.up.obj (op ⦋n⦌)))

private def nullExtensionVertex {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (F' : (nullCylinder.{u} : SSet.{u}) ⟶ C) : Prop :=
  (∃ A : (commAlgebras p : SSet.{u}) _⦋0⦌,
    nullLeftChart ≫ F' = overVertexMap (𝟙 _) p A.val) ∧
  (∀ n, IsEquivalenceEdge (nerveEdge (nullOneCounit.{u} n) ≫ nullDomainChart ≫ F'))

private noncomputable abbrev nullExtensions {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :=
  mapsOverSubcomplex (nullCylinder.{u}.ι ≫ cylinderBase) p (nullExtensionVertex p)

private theorem nullCounitNat_retract (x : NullDomain.{u}) :
    nullRetract.map (nullCounitNat.app x) = 𝟙 (nullRetract.obj x) := by
  apply ObjectProperty.hom_ext
  rcases x with ⟨x, hx⟩
  cases x with
  | inl x => rfl
  | inr x => exact cylinderCounit_retract x

private theorem nullLeft_precomp_retraction :
    nullLeftChart.{u} ≫ nullRetractionMap = 𝟙 _ := by
  rw [nullRetractionMap_base, nullLeftChart_base]

private theorem nullRetractionMap_property {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    nullExtensionVertex p (nullRetractionMap ≫ overVertexMap (𝟙 _) p A.val) := by
  refine ⟨⟨A, by rw [← Category.assoc, nullLeft_precomp_retraction, Category.id_comp]⟩, ?_⟩
  intro n
  let x := nullRightInclusion.{u}.obj (AsSmall.up.obj (op ⦋n⦌))
  let f := nullCounitNat.app x
  let d := nullRetract.obj x
  have h : nerveEdge f ≫ nullDomainChart ≫ nullRetractionMap =
      nerveEdge (𝟙 (nullUnderOneForget.obj d)) := by
    dsimp only [nullRetractionMap]
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, nerveEdge_comp_nerveMap,
      nullCounitNat_retract]
    change nerveEdge (𝟙 d) ≫ nerveMap nullUnderOneForget = _
    rw [nerveEdge_comp_nerveMap, CategoryTheory.Functor.map_id]
  change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
    (nerveEdge f ≫ nullDomainChart ≫ nullRetractionMap ≫ overVertexMap (𝟙 _) p A.val))))
  have e : nerveEdge f ≫ nullDomainChart ≫ nullRetractionMap ≫ overVertexMap (𝟙 _) p A.val =
      nerveEdge (𝟙 (nullUnderOneForget.obj d)) ≫ overVertexMap (𝟙 _) p A.val := by
    calc
      _ = (nerveEdge f ≫ nullDomainChart ≫ nullRetractionMap) ≫ overVertexMap (𝟙 _) p A.val := by
        simp only [Category.assoc]
      _ = _ := congrArg (· ≫ overVertexMap (𝟙 _) p A.val) h
  rw [e]
  let k := 𝟙 (nullUnderOneForget.obj d)
  let F := overVertexMap (𝟙 _) p A.val
  have he : SSet.yonedaEquiv (nerveEdge k ≫ F) = ((nerve.edgeMk k).map F).edge :=
    SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (SSet.yonedaEquiv_symm_comp _ _))
  rw [he]
  exact (HigherAlgebra.Nerve.isIso_homMk_mk'_iff _).2
    (HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map F k)

end

section

open CartesianMonoidalCategory HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

private theorem phiStep_chart :
    (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
      (nerveProdIso _ _).inv ≫ nerveMap phiStep.{u} = γStepMap.{u} := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun k hk ↦ ?_)
  change (γStepMap.app n x).map' k (k + 1) (Nat.le_succ _) hk = 𝟙 _ ≫ _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

private def phiChart : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve I₀.{u} :=
  (deltaOpNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso _ _).inv ≫ nerveMap phi.{u}

private theorem phiChart_step : phiChart.{u} = γStepMap.{u} ≫ nerveMap stepToUnderOne.{u} := by
  rw [← phiStep_chart]
  simp only [Category.assoc]
  rfl

private theorem phiChart_semiInert :
    phiChart.{u} ≫ oneSourceMap = γStepMap.{u} ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocToKComm := by
  rw [phiChart_step, Category.assoc]
  change γStepMap ≫ nerveMap (stepToUnderOne ⋙ underOneToSemiInert) = _
  rw [stepToUnderOne_comp_underOneToSemiInert]
  rfl

private theorem step1_source_assoc :
    γStepMap.{u} ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
      stdSimplex.isTerminalObj₀.from _ ≫
        SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :=
  nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
    (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

set_option maxHeartbeats 1200000 in
/-- The exact reviewed three-step comparison precomposes the module family with Φ. -/
private theorem theta_evaluation {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (n : SimplexCategoryᵒᵖ) (x : (commModules p).obj n) :
    (sectionSpaceHomEquiv p γProj.{u} (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((aInfLeftModules p).ι.app n ((commModToLModAInf p).app n x)))).val =
      (phiChart.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvaluation x := by
  let z := (commModToAssocMod p).app n x
  let y := (assocModToBimPrimeOne p).app n z
  have h : (sectionSpaceHomEquiv p γProj.{u} (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((aInfLeftModules p).ι.app n ((bimPrimeOneToLModAInf p).app n y)))).val =
      (γStepMap.{u} ▷ stdSimplex.obj n.unop) ≫
        (sectionSpaceHomEquiv p step1Proj.{u} (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm ((bimPrimeOne p).ι.app n y))).val :=
    overMappingSpacePrecompLift_eval γProj.{u} step1Proj.{u} γStepMap.{u}
      γStepMap_comp_step1Proj p _ _ _ n y
  change (sectionSpaceHomEquiv p γProj.{u} _ (SSet.yonedaEquiv.symm
    ((aInfLeftModules p).ι.app n ((bimPrimeOneToLModAInf p).app n y)))).val = _
  rw [h]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro a
  let a₁ := (fst (deltaOpNerve.{u} ⊗ Δ[1]) (stdSimplex.obj n.unop)).app k a
  let a₂ := (snd (deltaOpNerve.{u} ⊗ Δ[1]) (stdSimplex.obj n.unop)).app k a
  let q := γStepMap.{u}.app k a₁
  have hbase : z.1.1.1.1.1.base.app k a₂ =
      kAssocE0.{u}.app k ((nerveMap step1ToSemiInertAssoc.{u}).app k q) := by
    have hk := ConcreteCategory.congr_hom (congr_app step1_source_assoc.{u} k) a₁
    exact (congrArg ((SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
      (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app k)
      (delta0_obj_eq ((stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop)).app k a₂)
        ((stdSimplex.isTerminalObj₀.from (deltaOpNerve.{u} ⊗ Δ[1])).app k a₁))).trans hk.symm
  change (sectionSpaceHomEquiv p step1Proj _ (SSet.yonedaEquiv.symm
    ((bimPrimeOne p).ι.app n y))).val.app k (a |> (γStepMap ▷ _).app k) = _
  have e := assocModToBimPrimeOne_eval p n k z q a₂ hbase
  have hpairs : (γStepMap.{u} ▷ stdSimplex.obj n.unop).app k a = (q, a₂) := rfl
  rw [hpairs, e]
  change (commModuleSimplex x).fiber.app k _ = (commModuleSimplex x).fiber.app k _
  apply congrArg ((commModuleSimplex x).fiber.app k)
  apply Subtype.ext
  apply Prod.ext
  · let b := (phiChart.{u} ▷ stdSimplex.obj n.unop).app k a
    change a₂ = ((commModuleEvalIndex x).app k b).val.1
    have eq := ConcreteCategory.congr_hom (congr_app (commModuleEvalIndex_fst x) k) b
    exact eq.symm
  · have hsnd :
        ((phiChart.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvalIndex x) ≫
          strictPullbackSnd (commModuleSimplex x).base kCommE0 =
        fst _ _ ≫ γStepMap.{u} ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocToKComm := by
      rw [Category.assoc, commModuleEvalIndex_snd, whiskerRight_fst_assoc, phiChart_semiInert]
    have eq := ConcreteCategory.congr_hom (congr_app hsnd k) a
    simp only [NatTrans.comp_app_apply] at eq
    exact eq.symm


/-- Compare the exact reviewed gap map with the gap map for the cylinder sections,
using the reviewed A∞ restriction as the fibrant leg in both cospans. -/
private theorem commModSquare_cartesian_of_cylinderGap {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p)
    {D D' : SSet.{u}} [D'.Quasicategory]
    (s : commModules p ⟶ D) (s' : (commAlgebras p : SSet.{u}) ⟶ D')
    (h : D ⟶ (aInfLeftModules p : SSet.{u})) (v : D ⟶ D')
    (h' : D' ⟶ (aInfAlgebras p : SSet.{u}))
    (sq : CommSq h v (lmodAInfToAlgAInf p) h')
    (hs : categoricalEquivalences s) (hs' : categoricalEquivalences s')
    (w₁ : s ≫ h = commModToLModAInf p) (w₂ : s ≫ v = commModulesToCAlg p ≫ s')
    (w₃ : s' ≫ h' = calgToAlgAInf p)
    (hgap : categoricalEquivalences (joyalPullbackGap sq (𝟙 _) (𝟙 _)
      (Category.id_comp (lmodAInfToAlgAInf p)) (Category.id_comp h'))) :
    IsJoyalHomotopyCartesian (commModToLModAInf p) (commModulesToCAlg p)
      (lmodAInfToAlgAInf p) (calgToAlgAInf p) := by
  have hc := Operad.HasInertLifts.categoricalFibrations hp.1
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (commAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (aInfAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hf := categoricalFibrations_le_quasicategoryIsofibrations _
    (lmodAInfToAlgAInf_fibration p hc)
  let f := lmodAInfToAlgAInf p
  let g := calgToAlgAInf p
  let a := joyalPullbackGap (commModSquare p) (𝟙 _) (𝟙 _)
    (Category.id_comp f) (Category.id_comp g)
  let b := joyalPullbackGap sq (𝟙 _) (𝟙 _) (Category.id_comp f) (Category.id_comp h')
  let c : pullback f g ⟶ pullback f h' :=
    pullback.map f g f h' (𝟙 _) s' (𝟙 _) (by simp) (by simpa using w₃.symm)
  have hc₁ : c ≫ pullback.fst _ _ = pullback.fst _ _ := by simp [c, pullback.map]
  have hc₂ : c ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s' := by simp [c, pullback.map]
  have hc' : categoricalEquivalences c := by
    refine categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback f g).flip
      (IsPullback.of_hasPullback f h').flip hf hf (r := s') (p := 𝟙 _) (q := 𝟙 _) ?_ ?_
      hs' (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _) hc₂ ?_
    · simpa only [Category.comp_id] using w₃.symm
    · simp
    · simpa only [Category.comp_id] using hc₁
  have eq : a ≫ c = s ≫ b := by
    apply pullback.hom_ext
    · rw [Category.assoc, hc₁, Category.assoc, show b ≫ pullback.fst _ _ = h from by
        simpa only [Category.comp_id] using joyalPullbackGap_fst sq (𝟙 _) (𝟙 _)
          (Category.id_comp f) (Category.id_comp h')]
      have e : a ≫ pullback.fst _ _ = commModToLModAInf p := by
        simpa only [Category.comp_id] using joyalPullbackGap_fst (commModSquare p)
          (𝟙 _) (𝟙 _) (Category.id_comp f) (Category.id_comp g)
      exact e.trans w₁.symm
    · rw [Category.assoc, hc₂, ← Category.assoc, Category.assoc s,
        show b ≫ pullback.snd _ _ = v from by
          simpa only [Category.comp_id] using joyalPullbackGap_snd sq (𝟙 _) (𝟙 _)
            (Category.id_comp f) (Category.id_comp h')]
      have e : a ≫ pullback.snd _ _ = commModulesToCAlg p := by
        simpa only [Category.comp_id] using joyalPullbackGap_snd (commModSquare p)
          (𝟙 _) (𝟙 _) (Category.id_comp f) (Category.id_comp g)
      rw [e, w₂]
  apply (commModSquare_cartesian_iff_gap p hp).2
  have hs'': categoricalEquivalences (a ≫ c) :=
    eq.symm ▸ categoricalEquivalences.comp_mem _ _ hs hgap
  exact categoricalEquivalences.of_postcomp _ _ hc' hs''

end

section

open CartesianMonoidalCategory HigherAlgebra.Quasicategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


private theorem nullToKan_left :
    nullLeftChart.{u} ≫ nullToKanChart =
      nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart := by
  apply (cancel_mono kanCylinder.{u}.ι).1
  calc
    (nullLeftChart ≫ nullToKanChart) ≫ kanCylinder.ι =
        cylinderNullLeftChart := (Category.assoc _ _ _).trans nullLeftChart_inclusion
    _ = (nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart) ≫ kanCylinder.ι := by
      simpa only [Category.assoc] using kanNullLeftChart_inclusion.symm

private theorem nullToKan_counit (n : ℕ) :
    nerveEdge (nullOneCounit.{u} n) ≫ nullDomainChart ≫ nullToKanChart =
      nerveEdge (kanOneCounit.{u} n) ≫ domainChart := by
  apply (cancel_mono kanCylinder.{u}.ι).1
  have h : nullDomainChart.{u} ≫ nullToKanChart ≫ kanCylinder.ι = nerveMap inNullBlock.ι :=
    nullDomainChart_inclusion
  simp only [Category.assoc]
  rw [h, domainChart_comp,
    HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap,
    HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
  rfl

private noncomputable def toNullSections {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    sectionSpace p (kanCylinder.{u}.ι ≫ cylinderBase) ⟶ sectionSpace p (nullCylinder.{u}.ι ≫ cylinderBase) :=
  overMappingSpacePrecomp _ _ nullToKanChart rfl p

private noncomputable def toProductSections {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    sectionSpace p (kanCylinder.{u}.ι ≫ cylinderBase) ⟶ sectionSpace p γProj.{u} :=
  overMappingSpacePrecomp _ _ productToKanChart productToKanChart_base p

private noncomputable def nullToOneSections {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    sectionSpace p (nullCylinder.{u}.ι ≫ cylinderBase) ⟶ sectionSpace p cutProj.{u} :=
  overMappingSpacePrecomp _ _ nullRightChart nullRightChart_base p

private noncomputable def productToOneSections {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    sectionSpace p γProj.{u} ⟶ sectionSpace p cutProj.{u} :=
  overMappingSpacePrecomp _ _ deltaOpInclOne deltaOpInclOne_comp_γProj p

private theorem cylinderSectionPullback_chart {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    IsPullback (toNullSections p) (toProductSections p) (nullToOneSections p) (productToOneSections p) := by
  rw [toNullSections, toProductSections, nullToOneSections, productToOneSections]
  rw [precomp_eq_sectionSpaceRestrictTo, precomp_eq_sectionSpaceRestrictTo,
    precomp_eq_sectionSpaceRestrictTo, precomp_eq_sectionSpaceRestrictTo]
  exact isPullback_sectionSpaceRestrictTo_of_isPushout cylinderPushoutCharts p rfl
    productToKanChart_base nullRightChart_base deltaOpInclOne_comp_γProj

private theorem overVertexMap_injective {K C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (g : K ⟶ FinitePointed.nerve.{u}) : Function.Injective (overVertexMap g p) := by
  intro x y h
  rw [overVertexMap_eq, overVertexMap_eq] at h
  exact (overMappingSpaceVertexEquiv (Over.mk g) (Over.mk p)).injective (Over.OverMorphism.ext h)

private theorem restrictedVertex_iff_blocks {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u})
    (z : (sectionSpace p (kanCylinder.{u}.ι ≫ cylinderBase)) _⦋0⦌) :
    restrictionVertex p (overVertexMap _ p z) ↔
      nullExtensionVertex p (overVertexMap _ p ((toNullSections p).app (op ⦋0⦌) z)) ∧
      (toProductSections p).app (op ⦋0⦌) z ∈ (aInfLeftModules p).obj (op ⦋0⦌) := by
  let F := overVertexMap (kanCylinder.ι ≫ cylinderBase) p z
  have h : overVertexMap _ p ((toNullSections p).app (op ⦋0⦌) z) = nullToKanChart ≫ F :=
    overVertexMap_precomp nullToKanChart rfl p z
  have h' : overVertexMap _ p ((toProductSections p).app (op ⦋0⦌) z) = productToKanChart ≫ F :=
    overVertexMap_precomp productToKanChart productToKanChart_base p z
  rw [h]
  have e₁ : nullLeftChart ≫ nullToKanChart ≫ F =
      nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F := by
    rw [← Category.assoc, nullToKan_left]
    simp only [Category.assoc]
  have e₂ (n : ℕ) : nerveEdge (nullOneCounit.{u} n) ≫ nullDomainChart ≫ nullToKanChart ≫ F =
      nerveEdge (kanOneCounit.{u} n) ≫ domainChart ≫ F := by
    simpa only [Category.assoc] using congrArg (· ≫ F) (nullToKan_counit n)
  have eu : nullExtensionVertex p (nullToKanChart ≫ F) ↔
      ((∃ A : (commAlgebras p : SSet.{u}) _⦋0⦌,
        nerveNullUnderOneIso.inv ≫ nerveMap kanLeft ≫ domainChart ≫ F = overVertexMap (𝟙 _) p A.val) ∧
      ∀ n, IsEquivalenceEdge (nerveEdge (kanOneCounit.{u} n) ≫ domainChart ≫ F)) := by
    unfold nullExtensionVertex
    rw [e₁]
    simp only [e₂]
  rw [eu]
  constructor
  · rintro ⟨ha, hc, m, hm⟩
    refine ⟨⟨ha, hc⟩, ?_⟩
    have he : (toProductSections p).app (op ⦋0⦌) z = m.val :=
      overVertexMap_injective p γProj (h'.trans hm)
    exact he.symm ▸ m.property
  · rintro ⟨⟨ha, hc⟩, hm⟩
    exact ⟨ha, hc, ⟨_, hm⟩, h'.symm⟩

private theorem restrictionSubcomplex_eq {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    cylinderRestrictions p =
      (nullExtensions p).preimage (toNullSections p) ⊓
      (aInfLeftModules p).preimage (toProductSections p) := by
  apply le_antisymm
  · apply le_inf
    · intro n z hz
      change (toNullSections p).app n z ∈ (nullExtensions p).obj n
      refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
      have h := (mem_fullSubcategory_obj _ _).1 hz v
      let z₀ := (sectionSpace p (kanCylinder.ι ≫ cylinderBase)).map v.op z
      change restrictionVertex p (overVertexMap _ p z₀) at h
      have e := (NatTrans.naturality_apply (toNullSections p) v.op z).symm
      change nullExtensionVertex p (overVertexMap _ p
        ((sectionSpace p (nullCylinder.ι ≫ cylinderBase)).map v.op ((toNullSections p).app n z)))
      rw [e]
      exact ((restrictedVertex_iff_blocks p z₀).1 h).1
    · intro n z hz
      change (toProductSections p).app n z ∈ (aInfLeftModules p).obj n
      unfold aInfLeftModules
      refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
      have h := (mem_fullSubcategory_obj _ _).1 hz v
      let z₀ := (sectionSpace p (kanCylinder.ι ≫ cylinderBase)).map v.op z
      change restrictionVertex p (overVertexMap _ p z₀) at h
      have h' := ((restrictedVertex_iff_blocks p z₀).1 h).2
      rw [NatTrans.naturality_apply (toProductSections p) v.op z] at h'
      exact (mem_fullSubcategory_obj_zero _ _).1 h'
  · intro n z hz
    refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
    let z₀ := (sectionSpace p (kanCylinder.ι ≫ cylinderBase)).map v.op z
    change restrictionVertex p (overVertexMap _ p z₀)
    apply (restrictedVertex_iff_blocks p z₀).2
    have h₀ : (toNullSections p).app n z ∈ (nullExtensions p).obj n := hz.1
    have h₁ : (toProductSections p).app n z ∈ (aInfLeftModules p).obj n := hz.2
    constructor
    · have h := (mem_fullSubcategory_obj _ _).1 h₀ v
      change nullExtensionVertex p (overVertexMap _ p
        ((sectionSpace p (nullCylinder.ι ≫ cylinderBase)).map v.op ((toNullSections p).app n z))) at h
      dsimp only [z₀]
      rw [NatTrans.naturality_apply (toNullSections p) v.op z]
      exact h
    · dsimp only [z₀]
      rw [NatTrans.naturality_apply (toProductSections p) v.op z]
      exact (aInfLeftModules p).map v.op h₁


private theorem nullLeft_cocartesian_of_algebra {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : (nullCylinder.{u} : SSet.{u}) ⟶ C)
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) (hA : nullLeftChart ≫ F = overVertexMap (𝟙 _) p A.val)
    {x y : nullUnderOne.{u}.FullSubcategory} (f : x ⟶ y) (hf : FinitePointed.IsInert f.hom.right) :
    IsCocartesianEdge p (nerveEdge (nullLeftInclusion.map f) ≫ nullDomainChart ≫ F) := by
  have hi : IsCocartesianEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge f.hom.right) :=
      (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
        (fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩)
  have h := ((prop_fullSubcategory A).2 _ ⟨⟨_, _, f.hom.right, Category.comp_id _, hf⟩, hi⟩).2
  change IsCocartesianEdge p (nerveEdge f.hom.right ≫ overVertexMap (𝟙 _) p A.val) at h
  rw [← hA] at h
  have e : nerveEdge f.hom.right = nerveEdge f ≫ nerveNullUnderOneIso.hom :=
    (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap nullUnderOneForget f).symm
  simp only [e, nullLeftChart, Category.assoc, Iso.hom_inv_id_assoc] at h
  rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap] at h
  exact h

private theorem nullExtension_rightInert {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : (nullCylinder.{u} : SSet.{u}) ⟶ C)
    (h : nullExtensionVertex p F) :
    ∀ {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌), isInertSimplexHom a →
      IsCocartesianEdge p (nerveEdge (AsSmall.up.map a.op) ≫ nullRightChart ≫ F) := by
  intro m n a ha
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨A, hA⟩ := h.1
  let f := nullRightInclusion.{u}.map (AsSmall.up.map a.op)
  let c := nullOneCounit.{u} n
  let c' := nullOneCounit.{u} m
  let M := nullDomainChart.{u} ≫ F
  have hc : IsCocartesianEdge p (nerveEdge c ≫ M) :=
    ordinaryCocartesian_of_equivalence M c (h.2 n)
  have hc' : IsCocartesianEdge p (nerveEdge c' ≫ M) :=
    ordinaryCocartesian_of_equivalence M c' (h.2 m)
  have hi : FinitePointed.IsInert (nullRetract.map f).hom.right := isInertFinStar_cutHom a ha
  have hl : IsCocartesianEdge p (nerveEdge (nullLeftInclusion.map (nullRetract.map f)) ≫ M) :=
    nullLeft_cocartesian_of_algebra F A hA _ hi
  have e : nullLeftInclusion.map (nullRetract.map f) ≫ c' = c ≫ f :=
    nullCounitNat.naturality f
  have hlast : IsCocartesianEdge p (nerveEdge f ≫ M) :=
    ordinaryCocartesian_cancel M c f hc (e ▸ kanComposite M _ _ hl hc')
  have eq : nerveEdge (AsSmall.up.map a.op) ≫ nullRightChart ≫ F = nerveEdge f ≫ M := by
    rw [nullRightChart]
    simp only [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
    rfl
  exact eq.symm ▸ hlast

private theorem nullToOneSections_property {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (x : (nullExtensions p : SSet.{u}) _⦋0⦌) :
    ∀ e, isInertDeltaOpEdge e → isInertEdge p
      (e ≫ overVertexMap cutProj p ((nullToOneSections p).app (op ⦋0⦌) x.val)) := by
  have hx := overVertexMap_precomp nullRightChart nullRightChart_base p x.val
  change overVertexMap cutProj p ((nullToOneSections p).app (op ⦋0⦌) x.val) =
    nullRightChart ≫ overVertexMap _ p x.val at hx
  have h := prop_fullSubcategory x
  change nullExtensionVertex p (overVertexMap _ p x.val) at h
  rw [hx]
  rintro _ ⟨m, n, a, rfl, ha⟩
  refine ⟨⟨_, _, (HASpec.Ch04S05S01.cutHom a).toFinStar, ?_, isInertFinStar_cutHom _ ha⟩,
    nullExtension_rightInert _ h a ha⟩
  rw [Category.assoc _ _ p, Category.assoc _ _ p, overVertexMap_comp, nullRightChart_base]
  change nerveEdge (AsSmall.up.map a.op) ≫ nerveMap (cutFunctor ⋙ assocForget) = _
  exact HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _

private noncomputable def nullToAInf {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}) :
    (nullExtensions p : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u}) :=
  Subcomplex.lift ((nullExtensions p).ι ≫ nullToOneSections p)
    (range_le_fullSubcategory_of_vertices _ _ (nullToOneSections_property (p := p)))

/-- The full subcategory (D'') is the strict pullback of the reviewed A∞
module restriction and the null-cylinder restriction to level one. -/
private theorem cylinderRestrictedPullback {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    ∃ (a : (cylinderRestrictions p : SSet.{u}) ⟶ (nullExtensions p : SSet.{u}))
      (b : (cylinderRestrictions p : SSet.{u}) ⟶ (aInfLeftModules p : SSet.{u})),
      IsPullback a b (nullToAInf p) (lmodAInfToAlgAInf p) ∧
      a ≫ (nullExtensions p).ι = (cylinderRestrictions p).ι ≫ toNullSections p ∧
      b ≫ (aInfLeftModules p).ι = (cylinderRestrictions p).ι ≫ toProductSections p := by
  let U := nullExtensions p
  let V := aInfLeftModules p
  let P := U.preimage (toNullSections p) ⊓ V.preimage (toProductSections p)
  let i := Subcomplex.eqToIso (restrictionSubcomplex_eq p)
  have hi : i.hom ≫ P.ι = (cylinderRestrictions p).ι := rfl
  have hn : nullToAInf p ≫ (aInfAlgebras p).ι = U.ι ≫ nullToOneSections p :=
    Subcomplex.lift_ι _ _
  have hm : lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι = V.ι ≫ productToOneSections p := rfl
  have hU : Subcomplex.range (U.ι ≫ nullToOneSections p) ≤ aInfAlgebras p := by
    rw [← hn]
    rintro n _ ⟨x, rfl⟩
    exact ((nullToAInf p).app n x).property
  have hV : Subcomplex.range (V.ι ≫ productToOneSections p) ≤ aInfAlgebras p := by
    rw [← hm]
    rintro n _ ⟨x, rfl⟩
    exact ((lmodAInfToAlgAInf p).app n x).property
  let a : (P : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (P.ι ≫ toNullSections p)
      (range_preimage_inf_ι_comp_le_left (toNullSections p) (toProductSections p) U V)
  let b : (P : SSet.{u}) ⟶ (V : SSet.{u}) :=
    Subcomplex.lift (P.ι ≫ toProductSections p)
      (range_preimage_inf_ι_comp_le_right (toNullSections p) (toProductSections p) U V)
  have ha : a ≫ U.ι = P.ι ≫ toNullSections p := Subcomplex.lift_ι _ _
  have hb : b ≫ V.ι = P.ι ≫ toProductSections p := Subcomplex.lift_ι _ _
  have sq : IsPullback a b (nullToAInf p) (lmodAInfToAlgAInf p) :=
    isPullback_restrict (cylinderSectionPullback_chart p) U V (aInfAlgebras p) hU hV
  refine ⟨i.hom ≫ a, i.hom ≫ b, ?_, ?_, ?_⟩
  · exact sq.of_iso' i (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  · rw [Category.assoc, ha, ← Category.assoc, hi]
  · rw [Category.assoc, hb, ← Category.assoc, hi]

end

section

open CartesianMonoidalCategory HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherAlgebra.Quasicategory HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

private def moduleSectionVertex {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (F : nerve I₀.{u} ⟶ C) : Prop :=
  ∀ ⦃x y : I₀.{u}⦄ (f : x ⟶ y), FinitePointed.IsInert f.right →
    IsCocartesianEdge p (nerveEdge f ≫ F)

private noncomputable abbrev moduleSections {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :=
  mapsOverSubcomplex leftBase.{u} p (moduleSectionVertex p)


section

open HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod

private abbrev CounitPt := Discrete PUnit.{u + 1}

private abbrev counitPt : CounitPt.{u} := ⟨PUnit.unit⟩

private theorem pointCostructuredCone {A B : Type u} [SmallCategory A] [SmallCategory B]
    {j : A ⥤ B} {d : B} (X : CostructuredArrow j d) :
    simplicialJoinBifunctor.map
      ((SSet.const (nerveVertex counitPt) : (Δ[0] : SSet.{u}) ⟶ nerve CounitPt.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      HigherAlgebra.Nerve.costructuredCone ((CategoryTheory.Functor.const CounitPt.{u}).obj X) =
        (simplicialJoinStdIso 0 0).hom ≫ nerveEdge X.hom := by
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  let u0 : (Δ[1] : SSet.{u}) ⟶ nerve (Join CounitPt.{u} HigherAlgebra.Nerve.Pt.{u}) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const (nerveVertex counitPt) :
        (Δ[0] : SSet.{u}) ⟶ nerve CounitPt.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      HigherAlgebra.Nerve.joinPt CounitPt.{u}
  have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inl]
    exact congrArg SSet.stdSimplex.map (by decide)
  have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inr]
    exact congrArg SSet.stdSimplex.map (by decide)
  have hu0_0 : (SSet.yonedaEquiv u0).obj 0 = Join.left counitPt := by
    have h : SSet.stdSimplex.δ (1 : Fin 2) ≫ u0 = SSet.const (nerveVertex (Join.left counitPt)) := by
      dsimp only [u0]
      rw [← Category.assoc, ← Category.assoc, hδ1, simplicialJoinInl_naturality,
        Category.assoc, HigherAlgebra.Nerve.inl_joinPt, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    have h' := congrArg
      (fun (m : (Δ[0] : SSet.{u}) ⟶ nerve (Join CounitPt.{u} HigherAlgebra.Nerve.Pt.{u})) ↦
        (SSet.yonedaEquiv m).obj 0) h
    rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
  have hu0_1 : (SSet.yonedaEquiv u0).obj 1 = Join.right HigherAlgebra.Nerve.pt := by
    have h : SSet.stdSimplex.δ (0 : Fin 2) ≫ u0 =
        SSet.const (nerveVertex (Join.right HigherAlgebra.Nerve.pt)) := by
      dsimp only [u0]
      rw [← Category.assoc, ← Category.assoc, hδ0, simplicialJoinInr_naturality, Category.assoc,
        Category.id_comp, HigherAlgebra.Nerve.inr_joinPt]
    have h' := congrArg
      (fun (m : (Δ[0] : SSet.{u}) ⟶ nerve (Join CounitPt.{u} HigherAlgebra.Nerve.Pt.{u})) ↦
        (SSet.yonedaEquiv m).obj 0) h
    rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
  let eJoin : (Join.left counitPt : Join CounitPt.{u} HigherAlgebra.Nerve.Pt.{u}) ⟶
      Join.right HigherAlgebra.Nerve.pt := PUnit.unit
  have hu0 : u0 = nerveEdge eJoin := by
    apply SSet.yonedaEquiv.injective
    rw [HigherToposTheory.yonedaEquiv_nerveEdge]
    refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact hu0_0; exact hu0_1) (fun i hi ↦ ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.1 hi
    subst hi0
    have hsub : Subsingleton ((SSet.yonedaEquiv u0).obj 0 ⟶ (SSet.yonedaEquiv u0).obj 1) := by
      rw [hu0_0, hu0_1]
      exact inferInstanceAs (Subsingleton PUnit.{u + 1})
    exact hsub.elim _ _
  rw [HigherAlgebra.Nerve.costructuredCone, ← Category.assoc
    (simplicialJoinBifunctor.map _), ← Category.assoc (simplicialJoinStdIso 0 0).inv]
  change u0 ≫ nerveMap (HigherAlgebra.Nerve.joinFunctor ((CategoryTheory.Functor.const _).obj X)) = _
  rw [hu0, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
  rfl

private theorem relativeCocone_iff_counit {A B : Type u} [SmallCategory A] [SmallCategory B]
    {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory] (p : C ⟶ E) [InnerFibration p]
    {L : A ⥤ B} {R : B ⥤ A} [L.Full] [L.Faithful] (adj : L ⊣ R)
    (P : ObjectProperty (nerve B).HomotopyCategory)
    (hp : ∀ x : A, HigherAlgebra.Nerve.objectsOf P (L.obj x))
    (hcover : ∀ y : B, HigherAlgebra.Nerve.objectsOf P y → ∃ x : A, L.obj x = y)
    (F : nerve B ⟶ C) (y : B) :
    HigherToposTheory.IsRelativeColimitDiagram p (inducedCommaCone P F (nerveVertex y)) ↔
      IsCocartesianEdge p (nerveEdge (adj.counit.app y) ≫ F) := by
  let X : CostructuredArrow L y := CostructuredArrow.mk (adj.counit.app y)
  let J := (CategoryTheory.Functor.const CounitPt.{u}).obj X
  have hJ : HigherAlgebra.Nerve.HasInitialFactorizations P J := by
    apply HigherAlgebra.Limits.hasInitialFactorizations_const
    intro z hz f
    obtain ⟨x, rfl⟩ := hcover z hz
    let g := adj.homEquiv x y f
    have hg : L.map g ≫ adj.counit.app y = f := by
      change (adj.homEquiv x y).symm g = f
      exact Equiv.symm_apply_apply _ _
    refine ⟨L.map g, hg, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := L.map_surjective t
    have e' : k = g := by
      apply (adj.homEquiv x y).symm.injective
      change L.map k ≫ adj.counit.app y = L.map g ≫ adj.counit.app y
      exact ht.trans hg.symm
    exact congrArg L.map e'
  let s := HigherAlgebra.Nerve.toLink (J ⋙ HigherAlgebra.Nerve.liftArrow hp)
  let w : (Δ[0] : SSet.{u}) ⟶ nerve CounitPt.{u} := SSet.const (nerveVertex counitPt)
  have hw : IsIso w := inferInstanceAs (IsIso (SSet.const (nerveVertex HigherAlgebra.Nerve.pt) :
    (Δ[0] : SSet.{u}) ⟶ nerve HigherAlgebra.Nerve.Pt.{u}))
  have hs : IsCofinal s :=
    HigherAlgebra.Nerve.isCofinal_toLink (HigherAlgebra.Nerve.isCofinal_of_hasInitialFactorizations hp hJ)
  have hws := (isCofinal_of_isIso w).comp hs
  let c := inducedCommaCone P F (nerveVertex y)
  have hc : simplicialJoinBifunctor.map ((w ≫ s) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c =
      (simplicialJoinStdIso 0 0).hom ≫ nerveEdge (adj.counit.app y) ≫ F := by
    have hprod : (w ≫ s) ×ₘ 𝟙 (Δ[0] : SSet.{u}) = (w ×ₘ 𝟙 _) ≫ (s ×ₘ 𝟙 _) := by ext <;> simp
    dsimp only [c, inducedCommaCone]
    rw [hprod, CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc
      (simplicialJoinBifunctor.map (s ×ₘ 𝟙 _)), HigherAlgebra.Nerve.toLink_evaluation,
      HigherAlgebra.Nerve.costructuredCone_liftArrow, ← Category.assoc, pointCostructuredCone, Category.assoc]
    rfl
  change HigherToposTheory.IsRelativeColimitDiagram p c ↔ _
  rw [HigherToposTheory.IsRelativeColimitDiagram,
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p hws c]
  change HigherToposTheory.IsRelativeColimitDiagram p _ ↔ _
  rw [hc, ← Category.assoc, Category.assoc]
  exact isRelativeColimitDiagram_iff_isCocartesianEdge _ _

end


private def inCylinderLeft : ObjectProperty Cylinder.{u} :=
  fun x ↦ match x with
  | Sum.inl _ => True
  | Sum.inr _ => False

private def cylinderLeftObjects : ObjectProperty (nerve Cylinder.{u}).HomotopyCategory :=
  fun x ↦ inCylinderLeft.{u} ((HomotopyCategory.objEquiv x).obj 0)

private theorem phiDomain_degree_surjective (x : PhiDomain.{u}) :
    ∃ (n : ℕ) (j : Fin 2), x = degreeAt n j := by
  obtain ⟨⟨x⟩, ⟨j⟩⟩ := x
  obtain ⟨n, hx⟩ : ∃ n : ℕ, x = op ⦋n⦌ := ⟨x.unop.len, by simp⟩
  subst x
  exact ⟨n, j, rfl⟩

private theorem cylinderLeftKan_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = cylinderBase) :
    IsPointwiseRelativeLeftKanExtension cylinderLeftObjects
      ((fullSubcategory (nerve Cylinder) cylinderLeftObjects).ι ≫ F) p cylinderBase F ↔
      cylinderCounitCondition F 0 ∧ cylinderCounitCondition F 1 := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hFull : includeLeft.{u}.Full := ⟨fun _ ↦ ⟨_, rfl⟩⟩
  have hFaithful : includeLeft.{u}.Faithful := ⟨fun h ↦ h⟩
  have key (x : PhiDomain.{u}) :
      HigherToposTheory.PointwiseKanExtension.IsRelativeColimitDiagram p
        (inducedCommaCone cylinderLeftObjects F (nerveVertex (includeRight.obj x))) ↔
        IsIso (HomotopyCategory.homMk (Edge.mk'
          (SSet.yonedaEquiv (nerveEdge (cylinderCounit x) ≫ F)))) := by
    rw [isRelativeColimitDiagram_iff_relativeColimits]
    refine (relativeCocone_iff_counit p includeLeftAdjunction cylinderLeftObjects (fun a ↦ by
        change inCylinderLeft (includeLeft.obj a)
        exact trivial)
      (fun y h ↦ ?_) F _).trans ?_
    · cases y with
      | inl x => exact ⟨x, rfl⟩
      | inr x =>
        change inCylinderLeft (Sum.inr x) at h
        exact False.elim h
    · exact ⟨cylinderCounit_equivalence hF x, ordinaryCocartesian_of_equivalence F _⟩
  constructor
  · intro h
    exact ⟨fun n ↦ (key (degreeAt n 0)).1 (h.pointwise _), fun n ↦ (key (degreeAt n 1)).1 (h.pointwise _)⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨rfl, hF, fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := nerveVertex_surjective x
    cases y with
    | inl a =>
      exact isRelativeColimitDiagram_inducedCommaCone_of_included (p := p) F _ (by change inCylinderLeft (Sum.inl a); exact trivial)
    | inr x =>
      obtain ⟨n, j, rfl⟩ := phiDomain_degree_surjective x
      apply (key (degreeAt n j)).2
      fin_cases j
      · exact h₀ n
      · exact h₁ n


private noncomputable def nullLeftAdjunction : nullLeftInclusion.{u} ⊣ nullRetract.{u} :=
  includeLeftAdjunction.restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι nullUnderOne) (ObjectProperty.fullyFaithfulι inNullBlock)
    (Iso.refl _) (Iso.refl _)

private theorem nullLeftAdjunction_counit (x : NullDomain.{u}) :
    nullLeftAdjunction.counit.app x = nullCounitNat.app x := by
  apply ObjectProperty.hom_ext
  change inNullBlock.ι.map (nullLeftAdjunction.counit.app x) = includeLeftAdjunction.counit.app x.obj
  rw [nullLeftAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  change 𝟙 _ ≫ includeLeft.map (𝟙 (retract.obj x.obj)) ≫ includeLeftAdjunction.counit.app x.obj =
    includeLeftAdjunction.counit.app x.obj
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

private def nullCylinderLeftObjects : ObjectProperty (nerve NullDomain.{u}).HomotopyCategory :=
  fun x ↦ inCylinderLeft.{u} ((HomotopyCategory.objEquiv x).obj 0).obj

private def nullDomainBase : nerve NullDomain.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (inNullBlock.ι ⋙ retract ⋙ Under.forget _)

private theorem nullDomainBase_chart :
    nullDomainChart.{u} ≫ nullCylinder.ι ≫ cylinderBase = nullDomainBase.{u} := by
  rw [← Category.assoc, nullDomainChart_inclusion]
  rfl

private theorem nullLeftKan_iff {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : (nullCylinder.{u} : SSet.{u}) ⟶ C)
    (hF : F ≫ p = nullCylinder.ι ≫ cylinderBase) :
    IsPointwiseRelativeLeftKanExtension nullCylinderLeftObjects
      ((fullSubcategory (nerve NullDomain) nullCylinderLeftObjects).ι ≫ nullDomainChart ≫ F)
      p nullDomainBase (nullDomainChart ≫ F) ↔
    (∀ n, IsEquivalenceEdge (nerveEdge (nullOneCounit.{u} n) ≫ nullDomainChart ≫ F)) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let f := nullDomainChart.{u} ≫ F
  have hfb : f ≫ p = nullDomainBase := by dsimp only [f]; rw [Category.assoc, hF, nullDomainBase_chart]
  let L := nullLeftInclusion.{u}
  have : L.Full := ⟨fun h ↦ ⟨ObjectProperty.homMk h.hom, rfl⟩⟩
  have : L.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ (congrArg (fun k ↦ k.hom) h)⟩
  have hp' (a : nullUnderOne.{u}.FullSubcategory) : HigherAlgebra.Nerve.objectsOf nullCylinderLeftObjects (L.obj a) :=
    by change inCylinderLeft (L.obj a).obj; exact trivial
  have hs (a : NullDomain.{u}) (ha : HigherAlgebra.Nerve.objectsOf nullCylinderLeftObjects a) :
      ∃ b : nullUnderOne.{u}.FullSubcategory, L.obj b = a := by
    obtain ⟨y, hy⟩ := a
    cases y with
    | inl y => exact ⟨⟨y, hy⟩, rfl⟩
    | inr y =>
      change inCylinderLeft (Sum.inr y) at ha
      exact False.elim ha
  have hc (n : ℕ) :
      HigherToposTheory.PointwiseKanExtension.IsRelativeColimitDiagram p
        (inducedCommaCone nullCylinderLeftObjects f
          (nerveVertex (nullRightInclusion.obj (AsSmall.up.obj (op ⦋n⦌))))) ↔
        IsEquivalenceEdge (nerveEdge (nullOneCounit.{u} n) ≫ f) := by
    rw [isRelativeColimitDiagram_iff_relativeColimits]
    refine (relativeCocone_iff_counit p nullLeftAdjunction _ hp' hs f _).trans ?_
    rw [nullLeftAdjunction_counit]
    constructor
    · intro h
      let e := Edge.mk' (SSet.yonedaEquiv (nerveEdge (nullOneCounit n) ≫ f))
      change IsIso (HomotopyCategory.homMk e)
      apply (isIso_homMk_iff_nonempty_invStruct e).2
      have hco : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
        change IsCocartesianEdge p (SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (nerveEdge (nullOneCounit n) ≫ f)))
        rwa [Equiv.symm_apply_apply]
      refine nonempty_invStruct_of_isCocartesianEdge (p := p) e hco ?_
      apply (isIso_homMk_iff_nonempty_invStruct (e.map p)).1
      let z := nullRetract.obj (nullRightInclusion.{u}.obj (AsSmall.up.obj (op ⦋n⦌)))
      let k := 𝟙 (nullUnderOneForget.obj z)
      have eq : SSet.yonedaEquiv.symm (e.map p).edge = nerveEdge k := by
        change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge (nullOneCounit n) ≫ f))) = _
        rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Category.assoc, hfb, nullDomainBase,
          HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
        apply congrArg nerveEdge
        change (Under.forget _).map (nullRetract.map (nullOneCounit n)).hom = _
        rw [show nullOneCounit n = nullCounitNat.app (nullRightInclusion.obj (AsSmall.up.obj (op ⦋n⦌))) from rfl,
          nullCounitNat_retract]
        rfl
      exact isIso_homMk_of_edge_eq (nerve.edgeMk k) (e.map p) (SSet.yonedaEquiv.symm.injective eq.symm)
        (HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map (𝟙 _) k)
    · exact ordinaryCocartesian_of_equivalence f _
  refine ⟨fun h n ↦ (hc n).1 (h.pointwise _), fun h ↦ ⟨rfl, hfb, fun x ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := nerveVertex_surjective x
  obtain ⟨y, hy⟩ := a
  cases y with
  | inl y =>
    exact isRelativeColimitDiagram_inducedCommaCone_of_included (p := p) f _ (by change inCylinderLeft (Sum.inl y); exact trivial)
  | inr y =>
    obtain ⟨n, j, rfl⟩ := phiDomain_degree_surjective y
    have hj : j = 1 := hy
    subst j
    exact (hc n).2 (h n)



section

open HomotopicalAlgebra MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

set_option maxHeartbeats 600000 in
/-- Restrict a trivial section-space restriction to selected full vertex classes. -/
private theorem trivialRestriction_of_vertexClasses {A B C S : SSet.{u}}
    {p : C ⟶ S} {G : B ⟶ S} (i : A ⟶ B)
    {Q P : (B ⟶ C) → Prop} {Q₀ P₀ : (A ⟶ C) → Prop}
    (w : ∀ F, F ≫ p = G → (Q F ↔ Q₀ (i ≫ F) ∧ P F))
    (w₀ : ∀ F, F ≫ p = i ≫ G → Q₀ F → P₀ F)
    (r : (mapsOverSubcomplex G p P : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ G) p P₀ : SSet.{u}))
    (hTK : trivialKanFibrations r)
    (hr : r ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app C) :
    ∃ R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ G) p Q₀ : SSet.{u}),
      trivialKanFibrations R ∧
      R ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app C := by
  let E := mapsOverInclusion G p Q
  let J := mapsOverInclusion (i ≫ G) p Q₀
  let L := mapsOverInclusion G p P
  let M := mapsOverInclusion (i ≫ G) p P₀
  let v := (pre i).app C
  obtain ⟨R, hR⟩ := exists_mapsOverSubcomplex_precomp (p := p) (b := G) i rfl
    (Q := Q) (Q' := Q₀) fun F hF h ↦ ((w F hF).1 h).1
  obtain ⟨a, ha⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 _) (Category.id_comp G)
    (Q := Q) (Q' := P) fun F hF h ↦ by simpa only [Category.id_comp] using ((w F hF).1 h).2
  obtain ⟨b, hb⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 _) (Category.id_comp (i ≫ G))
    (Q := Q₀) (Q' := P₀) fun F₀ hF₀ h ↦
    by simpa only [Category.id_comp] using w₀ F₀ hF₀ h
  have ha' : a ≫ L = E := by
    rw [ha, pre_id]
    exact Category.comp_id E
  have hb' : b ≫ M = J := by
    rw [hb, pre_id]
    exact Category.comp_id J
  change R ≫ J = E ≫ v at hR
  change r ≫ M = L ≫ v at hr
  have hs : a ≫ r = R ≫ b := by
    rw [← cancel_mono M, Category.assoc, hr, ← Category.assoc, ha', Category.assoc, hb', hR]
  refine ⟨R, ?_, hR⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTK ⊢
  intro X Y k hk
  have := hTK k hk
  refine ⟨fun {x y} sq ↦ ?_⟩
  have sq' : CommSq (x ≫ a) k r (y ≫ b) := ⟨by rw [Category.assoc, hs, reassoc_of% sq.w]⟩
  let g := sq'.lift
  have hg : g ≫ L ≫ v = y ≫ J := by rw [← hr, ← Category.assoc, sq'.fac_right, Category.assoc, hb']
  let g₀ : Y ⟶ (ihom B).obj C := g ≫ L
  have hv : g₀ ≫ v = y ≫ J := (Category.assoc g L v).trans hg
  have hf : g₀ ≫ (ihom B).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
    dsimp only [g₀]
    rw [Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (p := p) (a := G) (Q := Q) g₀ hf fun t ↦ by
    let F := (functionSpaceVertexEquiv _ _).symm (g₀.app (op ⦋0⦌) t)
    have hF := symm_app_comp hf t
    have hKan : P F := prop_comp_mapsOverInclusion g t
    have hEq : i ≫ F = (functionSpaceVertexEquiv _ _).symm ((y ≫ J).app (op ⦋0⦌) t) := by
      exact (functionSpaceVertex_precomp_eval i g₀ t).trans
        (congrArg (fun k : Y ⟶ (ihom A).obj C ↦
          (functionSpaceVertexEquiv _ _).symm (k.app (op ⦋0⦌) t)) hv)
    exact (w F hF).2 ⟨hEq.symm ▸ prop_comp_mapsOverInclusion y t, hKan⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · rw [← cancel_mono E, Category.assoc, hl, show g₀ = g ≫ L from rfl, ← Category.assoc, sq'.fac_left, Category.assoc, ha']
  · rw [← cancel_mono J, Category.assoc, hR, ← Category.assoc, hl, hv]

end


section

open HomotopicalAlgebra MonoidalClosed

private theorem exists_mapsOverChartIso {K K' C S : SSet.{u}} {p : C ⟶ S}
    {G : K' ⟶ S} {G' : K ⟶ S} (e : K ≅ K') (h : e.hom ≫ G = G')
    (Q : (K ⟶ C) → Prop) :
    ∃ k : (mapsOverSubcomplex G p (fun F ↦ Q (e.hom ≫ F)) : SSet.{u}) ≅
        (mapsOverSubcomplex G' p Q : SSet.{u}),
      k.hom ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre e.hom).app C := by
  obtain ⟨u, hu⟩ := exists_mapsOverSubcomplex_precomp (p := p) e.hom h
    (Q := fun F ↦ Q (e.hom ≫ F)) (Q' := Q) fun _ _ hQ ↦ hQ
  have h' : e.inv ≫ G' = G := (Iso.inv_comp_eq e).2 h.symm
  obtain ⟨v, hv⟩ := exists_mapsOverSubcomplex_precomp (p := p) e.inv h'
    (Q := Q) (Q' := fun F ↦ Q (e.hom ≫ F)) fun F _ hQ ↦ by
      simpa only [Iso.hom_inv_id_assoc] using hQ
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hv, ← Category.assoc, hu,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id,
      NatTrans.id_app, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hu, ← Category.assoc, hv,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id,
      NatTrans.id_app, Category.comp_id, Category.id_comp]

end


section

open HomotopicalAlgebra MonoidalClosed

private def cylinderLeftFullInclusion :
    I₀.{u} ⥤ (HigherAlgebra.Nerve.objectsOf cylinderLeftObjects).FullSubcategory :=
  (HigherAlgebra.Nerve.objectsOf cylinderLeftObjects).lift includeLeft fun _ ↦ trivial

private noncomputable def cylinderLeftIso :
    nerve I₀.{u} ≅ (fullSubcategory (nerve Cylinder.{u}) cylinderLeftObjects : SSet.{u}) := by
  let L := cylinderLeftFullInclusion.{u}
  have : L.Full := ⟨fun f ↦ ⟨f.hom, rfl⟩⟩
  have : L.Faithful := ⟨fun h ↦ congrArg (fun f ↦ f.hom) h⟩
  have hL : Function.Bijective L.obj := by
    refine ⟨fun x y h ↦ ?_, ?_⟩
    · have he : (Sum.inl x : Cylinder.{u}) = Sum.inl y := congrArg (fun z ↦ z.obj) h
      exact Sum.inl.inj he
    · rintro ⟨x, hx⟩
      cases x with
      | inl x => exact ⟨x, rfl⟩
      | inr x => exact (show False from hx).elim
  have : IsIso (nerveMap L) := HigherAlgebra.Nerve.isIso_nerveMap L hL
  exact asIso (nerveMap L) ≪≫ asIso (nerveToFullSubcategory cylinderLeftObjects)

private theorem cylinderLeftIso_inclusion :
    cylinderLeftIso.{u}.hom ≫ (fullSubcategory (nerve Cylinder) cylinderLeftObjects).ι =
      nerveMap includeLeft.{u} := by
  change (nerveMap cylinderLeftFullInclusion ≫ nerveToFullSubcategory cylinderLeftObjects) ≫
    (fullSubcategory (nerve Cylinder) cylinderLeftObjects).ι = _
  rw [Category.assoc, nerveToFullSubcategory_ι]
  rfl

private theorem cylinderLeftRestriction_trivial {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    ∃ r : (cylinderExtensions p : SSet.{u}) ⟶ (moduleSections p : SSet.{u}),
      trivialKanFibrations r ∧
      r ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre (nerveMap includeLeft.{u})).app C := by
  let e := cylinderLeftIso.{u}
  let i := (fullSubcategory (nerve Cylinder.{u}) cylinderLeftObjects).ι
  let G := cylinderBase.{u}
  let Q := extensionVertex p
  let Q₀ (F₀) := moduleSectionVertex p (e.hom ≫ F₀)
  let L (F : nerve Cylinder.{u} ⟶ C) := IsPointwiseRelativeLeftKanExtension cylinderLeftObjects (i ≫ F) p G F
  let Co (F₀ : (fullSubcategory (nerve Cylinder.{u}) cylinderLeftObjects : SSet.{u}) ⟶ C) :=
    HasRelativeCommaColimits cylinderLeftObjects F₀ p G
  have hei : e.hom ≫ i = nerveMap includeLeft.{u} := cylinderLeftIso_inclusion
  have heG : e.hom ≫ i ≫ G = leftBase.{u} := by
    rw [← Category.assoc, hei]
    change nerveMap ((includeLeft ⋙ retract) ⋙ Under.forget _) = _
    rw [includeLeft_retract, CategoryTheory.Functor.id_comp]
    rfl
  have her : e.hom ≫ i ≫ nerveMap retract.{u} = 𝟙 _ := by
    rw [← Category.assoc, hei]
    change nerveMap (includeLeft ⋙ retract) = _
    rw [includeLeft_retract]
    rfl
  have w (F : nerve Cylinder.{u} ⟶ C) (hF : F ≫ p = G) :
      Q F ↔ Q₀ (i ≫ F) ∧ L F := by
    dsimp only [Q, Q₀, L, extensionVertex]
    rw [cylinderLeftKan_iff F hF, ← Category.assoc e.hom, hei]
    exact and_congr_left fun _ ↦ ⟨fun h {_ _} f hf ↦ by
      rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
      exact h f trivial hf, fun h {_ _} f _ hf ↦ by
      have he := h f hf
      rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap] at he
      exact he⟩
  have w₀ (F₀ : (fullSubcategory (nerve Cylinder.{u}) cylinderLeftObjects : SSet.{u}) ⟶ C)
      (hF₀ : F₀ ≫ p = i ≫ G) (_ : Q₀ F₀) : Co F₀ := by
    let F := nerveMap retract.{u} ≫ e.hom ≫ F₀
    have hF : F ≫ p = G := by
      dsimp only [F]
      rw [Category.assoc, Category.assoc, hF₀, heG]
      rfl
    have hpref : i ≫ F = F₀ := by
      rw [← cancel_epi e.hom]
      dsimp only [F]
      simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ e.hom ≫ F₀) her
    have hc (j : Fin 2) : cylinderCounitCondition F j := by
      intro n
      have eF : nerveEdge (cylinderCounit (degreeAt n j)) ≫ F =
          nerveEdge (𝟙 (phi.obj (degreeAt n j))) ≫ (e.hom ≫ F₀) := by
        dsimp only [F]
        rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap, cylinderCounit_retract]
      rw [eF]
      have he : SSet.yonedaEquiv (nerveEdge (𝟙 (phi.obj (degreeAt n j))) ≫ (e.hom ≫ F₀)) =
          ((nerve.edgeMk (𝟙 (phi.obj (degreeAt n j)))).map (e.hom ≫ F₀)).edge :=
        SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (SSet.yonedaEquiv_symm_comp _ _))
      rw [he]
      exact (HigherAlgebra.Nerve.isIso_homMk_mk'_iff _).2
        (HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map (e.hom ≫ F₀) _)
    have hL := (cylinderLeftKan_iff F hF).2 ⟨hc 0, hc 1⟩
    exact hpref ▸ hL.hasRelativeCommaColimits
  obtain ⟨r, hTK, hr⟩ := exists_trivialKanFibrations_leftKanExtension cylinderLeftObjects p G
    (Operad.HasInertLifts.categoricalFibrations hp.1)
  obtain ⟨R, hR, hR'⟩ := trivialRestriction_of_vertexClasses i w w₀ r hTK hr
  obtain ⟨k, hk⟩ := exists_mapsOverChartIso (p := p) e heG (moduleSectionVertex p)
  refine ⟨R ≫ k.hom, trivialKanFibrations.comp_mem _ _ hR (MorphismProperty.of_isIso _ _), ?_⟩
  rw [Category.assoc, hk, ← Category.assoc, hR', Category.assoc, ← NatTrans.comp_app,
    ← pre_map, hei]

end


section

open HomotopicalAlgebra MonoidalClosed

private theorem commAlgebraSubcomplex_eq {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commAlgebras p = mapsOverSubcomplex (𝟙 _) p (isOperadMap (𝟙 _) p) := by
  refine congrArg (fullSubcategory _) (funext fun x ↦ ?_)
  rw [overVertexMap_eq]

private def nullLeftFullInclusion :
    nullUnderOne.{u}.FullSubcategory ⥤ (HigherAlgebra.Nerve.objectsOf nullCylinderLeftObjects).FullSubcategory :=
  (HigherAlgebra.Nerve.objectsOf nullCylinderLeftObjects).lift nullLeftInclusion fun _ ↦ trivial

private noncomputable def nullCylinderLeftIso :
    FinitePointed.nerve.{u} ≅ (fullSubcategory (nerve NullDomain.{u}) nullCylinderLeftObjects : SSet.{u}) := by
  let L := nullLeftFullInclusion.{u}
  have : L.Full := ⟨fun f ↦ ⟨ObjectProperty.homMk f.hom.hom, rfl⟩⟩
  have : L.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ (congrArg (fun g ↦ g.hom.hom) h)⟩
  have hL : Function.Bijective L.obj := by
    refine ⟨fun _ _ h ↦ ObjectProperty.FullSubcategory.ext
      (Sum.inl.inj (congrArg (fun x ↦ x.obj.obj) h)), ?_⟩
    rintro ⟨⟨x, hx⟩, h⟩
    cases x with
    | inl x => exact ⟨⟨x, hx⟩, rfl⟩
    | inr x => exact (show False from h).elim
  have : IsIso (nerveMap L) := HigherAlgebra.Nerve.isIso_nerveMap L hL
  exact nerveNullUnderOneIso.symm ≪≫ asIso (nerveMap L) ≪≫
    asIso (nerveToFullSubcategory nullCylinderLeftObjects)

private theorem nullCylinderLeftIso_inclusion :
    nullCylinderLeftIso.{u}.hom ≫ (fullSubcategory (nerve NullDomain) nullCylinderLeftObjects).ι ≫
      nullDomainChart = nullLeftChart.{u} := by
  change (nerveNullUnderOneIso.inv ≫ (nerveMap nullLeftFullInclusion ≫
    nerveToFullSubcategory nullCylinderLeftObjects)) ≫
      (fullSubcategory (nerve NullDomain) nullCylinderLeftObjects).ι ≫ nullDomainChart = _
  simp only [Category.assoc, reassoc_of% (nerveToFullSubcategory_ι (P := nullCylinderLeftObjects))]
  rfl

private theorem nullLeftRestriction_trivial {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    ∃ r : (nullExtensions p : SSet.{u}) ⟶ (commAlgebras p : SSet.{u}),
      trivialKanFibrations r ∧
      r ≫ (commAlgebras p).ι = (nullExtensions p).ι ≫
        overMappingSpacePrecomp _ _ nullLeftChart.{u} nullLeftChart_base p := by
  let e := nullCylinderLeftIso.{u}
  let i := (fullSubcategory (nerve NullDomain.{u}) nullCylinderLeftObjects).ι
  let k := asIso nullDomainChart.{u}
  let G := nullDomainBase.{u}
  let G' := nullCylinder.ι ≫ cylinderBase.{u}
  let Q' := nullExtensionVertex p
  let Q (F : nerve NullDomain.{u} ⟶ C) := Q' (k.inv ≫ F)
  let Q₀ (F₀) := isOperadMap (𝟙 FinitePointed.nerve.{u}) p (e.hom ≫ F₀)
  let L (F : nerve NullDomain.{u} ⟶ C) :=
    IsPointwiseRelativeLeftKanExtension nullCylinderLeftObjects (i ≫ F) p G F
  let Co (F₀ : (fullSubcategory (nerve NullDomain.{u}) nullCylinderLeftObjects : SSet.{u}) ⟶ C) :=
    HasRelativeCommaColimits nullCylinderLeftObjects F₀ p G
  have hei : e.hom ≫ i ≫ k.hom = nullLeftChart.{u} := nullCylinderLeftIso_inclusion
  have hk : k.hom ≫ G' = G := nullDomainBase_chart
  have heG : e.hom ≫ i ≫ G = 𝟙 _ := by
    rw [← hk, ← Category.assoc i, ← Category.assoc e.hom, hei, nullLeftChart_base]
  have hAlgebra_iff (F : nerve NullDomain.{u} ⟶ C) :
      Q₀ (i ≫ F) ↔ ∃ A : (commAlgebras p : SSet.{u}) _⦋0⦌,
        nullLeftChart ≫ k.inv ≫ F = overVertexMap (𝟙 _) p A.val := by
    change isOperadMap (𝟙 _) p (e.hom ≫ i ≫ F) ↔ _
    rw [← hei, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    constructor
    · intro h
      obtain ⟨v, -, hv⟩ := exists_mapsOverInclusion_app_eq (a := 𝟙 _) (p := p)
        (Q := isOperadMap (𝟙 _) p) (e.hom ≫ i ≫ F) h.1 h
      have e' : v.val ∈ (commAlgebras p).obj (op ⦋0⦌) := by
        rw [commAlgebraSubcomplex_eq p]
        exact v.property
      exact ⟨⟨v.val, e'⟩, hv.symm.trans (overVertexMap_eq p _ _).symm⟩
    · rintro ⟨A, hA⟩
      rw [hA]
      exact prop_fullSubcategory A
  have w (F : nerve NullDomain.{u} ⟶ C) (hF : F ≫ p = G) :
      Q F ↔ Q₀ (i ≫ F) ∧ L F := by
    have hf : (k.inv ≫ F) ≫ p = G' := by rw [Category.assoc, hF, ← hk, Iso.inv_hom_id_assoc]
    have hw := nullLeftKan_iff (k.inv ≫ F) hf
    change IsPointwiseRelativeLeftKanExtension _ (i ≫ k.hom ≫ k.inv ≫ F) p G
      (k.hom ≫ k.inv ≫ F) ↔ _ at hw
    simp only [Iso.hom_inv_id_assoc] at hw
    exact and_congr (hAlgebra_iff F).symm hw.symm
  have w₀ (F₀ : (fullSubcategory (nerve NullDomain.{u}) nullCylinderLeftObjects : SSet.{u}) ⟶ C)
      (hF₀ : F₀ ≫ p = i ≫ G) (hQ₀ : Q₀ F₀) : Co F₀ := by
    let f := e.hom ≫ F₀
    obtain ⟨v, -, hv⟩ := exists_mapsOverInclusion_app_eq (a := 𝟙 _) (p := p)
      (Q := isOperadMap (𝟙 _) p) f hQ₀.1 hQ₀
    have e' : v.val ∈ (commAlgebras p).obj (op ⦋0⦌) := by
      rw [commAlgebraSubcomplex_eq p]
      exact v.property
    let A : (commAlgebras p : SSet.{u}) _⦋0⦌ := ⟨v.val, e'⟩
    let F' := nullRetractionMap.{u} ≫ overVertexMap (𝟙 _) p A.val
    have heA : overVertexMap (𝟙 _) p A.val = f := (overVertexMap_eq p _ _).trans hv
    have hF' : F' ≫ p = G' := by
      dsimp only [F', G']
      rw [Category.assoc, overVertexMap_comp, Category.comp_id, nullRetractionMap_base]
    have ha : i ≫ k.hom ≫ F' = F₀ := by
      apply (cancel_epi e.hom).1
      dsimp only [F']
      calc
        _ = (e.hom ≫ i ≫ k.hom) ≫ nullRetractionMap ≫ overVertexMap (𝟙 _) p A.val := by
          simp only [Category.assoc]
        _ = e.hom ≫ F₀ := by
          rw [hei, ← Category.assoc, nullLeft_precomp_retraction, Category.id_comp, heA]
    exact ha ▸ ((nullLeftKan_iff F' hF').2 (nullRetractionMap_property A).2).hasRelativeCommaColimits
  obtain ⟨r, hTK, hr⟩ := exists_trivialKanFibrations_leftKanExtension nullCylinderLeftObjects p G
    (Operad.HasInertLifts.categoricalFibrations hp.1)
  obtain ⟨R, hR, hR'⟩ := trivialRestriction_of_vertexClasses i w w₀ r hTK hr
  obtain ⟨l, hl⟩ := exists_mapsOverChartIso (p := p) e heG (isOperadMap (𝟙 _) p)
  have hQ : (fun F ↦ Q (k.hom ≫ F)) = Q' := by
    funext F
    dsimp only [Q]
    rw [Iso.inv_hom_id_assoc]
  obtain ⟨j, hj⟩ := exists_mapsOverChartIso (p := p) k hk Q
  let j' : (nullExtensions p : SSet.{u}) ⟶ _ := (Subcomplex.eqToIso
    (congrArg (mapsOverSubcomplex G' p) hQ.symm)).hom ≫ j.hom
  let l' : (mapsOverSubcomplex (i ≫ G) p Q₀ : SSet.{u}) ⟶ (commAlgebras p : SSet.{u}) :=
    l.hom ≫ (Subcomplex.eqToIso (commAlgebraSubcomplex_eq p).symm).hom
  let m := pullback.fst ((ihom FinitePointed.nerve.{u}).map p)
    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint (𝟙 FinitePointed.nerve.{u}))
  have h_j : j' ≫ mapsOverInclusion G p Q = mapsOverInclusion G' p Q' ≫ (pre k.hom).app C := by
    rw [Category.assoc, hj]
    rfl
  have h_l : l' ≫ (commAlgebras p).ι ≫ m =
      mapsOverInclusion (i ≫ G) p Q₀ ≫ (pre e.hom).app C := hl
  have h_j_iso : IsIso j' := inferInstanceAs (IsIso (_ ≫ _))
  have h_l_iso : IsIso l' := inferInstanceAs (IsIso (_ ≫ _))
  refine ⟨j' ≫ R ≫ l', trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (trivialKanFibrations.comp_mem _ _ hR (MorphismProperty.of_isIso _ _)), ?_⟩
  have : Mono m := mono_overMappingSpace_fst (𝟙 _) p
  apply (cancel_mono m).1
  rw [Category.assoc, Category.assoc j' (R ≫ l'), Category.assoc R l', Category.assoc (nullExtensions p).ι]
  rw [h_l, reassoc_of% hR', reassoc_of% h_j]
  rw [← NatTrans.comp_app, ← pre_map, ← NatTrans.comp_app, ← pre_map,
    Category.assoc e.hom, hei, precomp_eq_sectionSpaceRestrictTo, sectionSpaceRestrictTo_fst]
  rfl

end


section

open HomotopicalAlgebra MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

private theorem cylinderRetraction_vertex {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve I₀.{u} ⟶ C)
    (h : moduleSectionVertex p F) : extensionVertex p (nerveMap retract.{u} ≫ F) := by
  refine ⟨fun {_ _} f _ hf ↦ ?_, ?_⟩
  · rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
    exact h f hf
  · have he (j : Fin 2) : cylinderCounitCondition (nerveMap retract.{u} ≫ F) j := by
      intro n
      have eq : nerveEdge (cylinderCounit (degreeAt n j)) ≫ nerveMap retract ≫ F =
          nerveEdge (𝟙 (phi.obj (degreeAt n j))) ≫ F := by
        rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap, cylinderCounit_retract]
      rw [eq]
      let z := 𝟙 (phi.obj (degreeAt n j))
      have e : SSet.yonedaEquiv (nerveEdge z ≫ F) = ((nerve.edgeMk z).map F).edge :=
        SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (SSet.yonedaEquiv_symm_comp _ _))
      rw [e]
      exact (HigherAlgebra.Nerve.isIso_homMk_mk'_iff _).2
        (HigherAlgebra.Quasicategory.isIso_homMk_edgeMk_map F z)
    exact ⟨he 0, he 1⟩

private theorem cylinderRetraction_section {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    ∃ s : (moduleSections p : SSet.{u}) ⟶ (cylinderExtensions p : SSet.{u}),
      categoricalEquivalences s ∧
      s ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre (nerveMap retract.{u})).app C := by
  obtain ⟨r, hr, hr'⟩ := cylinderLeftRestriction_trivial hp
  obtain ⟨s, hs⟩ := exists_mapsOverSubcomplex_precomp (p := p) (nerveMap retract.{u})
    (a := cylinderBase) (b := leftBase) rfl
    (Q := moduleSectionVertex p) (Q' := extensionVertex p) fun F _ h ↦ cylinderRetraction_vertex F h
  have e : s ≫ r = 𝟙 _ := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hr', ← Category.assoc, hs,
      Category.assoc, ← NatTrans.comp_app, ← pre_map]
    change mapsOverInclusion _ _ _ ≫ (pre (nerveMap (includeLeft ⋙ retract))).app C = _
    rw [includeLeft_retract]
    change mapsOverInclusion _ _ _ ≫ (pre (𝟙 _)).app C = _
    rw [pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hr'' : categoricalEquivalences r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
    exact categoricalEquivalence_of_rlp_monomorphisms hr
  exact ⟨s, categoricalEquivalences.of_postcomp s r hr'' (e.symm ▸ MorphismProperty.id_mem _ _), hs⟩

private theorem nullRetractionMap_over :
    nullRetractionMap.{u} ≫ 𝟙 _ = nullCylinder.ι ≫ cylinderBase :=
  (Category.comp_id _).trans nullRetractionMap_base

private noncomputable def nullRetraction_section {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) : (commAlgebras p : SSet.{u}) ⟶ (nullExtensions p : SSet.{u}) :=
  Subcomplex.lift ((commAlgebras p).ι ≫ overMappingSpacePrecomp
    (nullCylinder.ι ≫ cylinderBase) (𝟙 _) nullRetractionMap nullRetractionMap_over p)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      change nullExtensionVertex p (overVertexMap _ p
        ((overMappingSpacePrecomp _ _ nullRetractionMap nullRetractionMap_over p).app (op ⦋0⦌) x.val))
      rw [overVertexMap_precomp nullRetractionMap nullRetractionMap_over p x.val]
      exact nullRetractionMap_property x)

private theorem nullRetraction_section_equiv {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad C p) :
    categoricalEquivalences (nullRetraction_section p) := by
  obtain ⟨r, hr, hr'⟩ := nullLeftRestriction_trivial hp
  let s := nullRetraction_section p
  have e : s ≫ r = 𝟙 _ := by
    apply (cancel_mono (commAlgebras p).ι).1
    rw [Category.assoc, hr', ← Category.assoc]
    have hs : s ≫ (nullExtensions p).ι = (commAlgebras p).ι ≫ overMappingSpacePrecomp _ _
        nullRetractionMap (by rw [Category.comp_id, nullRetractionMap_base]) p := Subcomplex.lift_ι _ _
    rw [hs, Category.assoc, overMappingSpacePrecomp_comp, precomp_eq_sectionSpaceRestrictTo,
      sectionSpaceRestrictTo_congr p nullLeft_precomp_retraction _ (Category.id_comp _),
      sectionSpaceRestrictTo_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hr'' : categoricalEquivalences r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
    exact categoricalEquivalence_of_rlp_monomorphisms hr
  exact categoricalEquivalences.of_postcomp s r hr'' (e.symm ▸ MorphismProperty.id_mem _ _)

end

end

section

open CartesianMonoidalCategory HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv_comp_parameter)

set_option backward.isDefEq.respectTransparency false


private def nullUnderOneToNull : nullUnderOne.{u}.FullSubcategory ⥤ NullFinStar.{u} where
  obj f := ⟨Arrow.mk f.obj.hom, f.property⟩
  map f := Arrow.homMk (𝟙 _) f.hom.right (by simp)
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl

private def nullFromFinPointed : FinitePointed.{u} ⥤ NullFinStar.{u} :=
  nullUnderOneSection ⋙ nullUnderOneToNull

private abbrev commNullSourceMap : FinitePointed.nerve.{u} ⟶ k0Comm.{u} :=
  nerveMap nullFromFinPointed.{u}

private theorem commNullSourceMap_source :
    commNullSourceMap.{u} ≫ k0CommE0 = overOne FinitePointed.nerve.{u} := rfl

private theorem commNullSourceMap_target :
    commNullSourceMap.{u} ≫ k0CommE1 = 𝟙 _ := rfl

private theorem commNullSourceMap_inclusion :
    commNullSourceMap.{u} ≫ k0CommIncl = nerveNullUnderOneIso.inv ≫ nerveMap nullUnderOne.ι ≫ oneSourceMap := rfl

private def commNullIndex (T : SSet.{u}) :
    FinitePointed.nerve.{u} ⊗ T ⟶ strictPullback (overOne T) k0CommE0.{u} :=
  strictPullbackLift (snd _ _) (fst _ _ ≫ commNullSourceMap) (by
    rw [Category.assoc, commNullSourceMap_source, overOne_natural, overOne_natural])

private theorem commNullIndex_fst (T : SSet.{u}) :
    commNullIndex T ≫ strictPullbackFst (overOne T) k0CommE0 = snd _ _ := rfl

private theorem commNullIndex_snd (T : SSet.{u}) :
    commNullIndex T ≫ strictPullbackSnd (overOne T) k0CommE0 = fst _ _ ≫ commNullSourceMap := rfl

private theorem commNullSnd_eq {T : SSet.{u}} :
    strictPullbackSnd (overOne T) k0CommE0 ≫ k0CommE1 ≫ commNullSourceMap.{u} =
      strictPullbackSnd (overOne T) k0CommE0 := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨a, b⟩, h⟩
  have h₀ : b ⋙ nullToSemiInertFinStar ⋙ semiInertFinStarE0 =
      (Functor.const _).obj (FinitePointed.obj.{u} 1) := h.symm
  change (b ⋙ nullToSemiInertFinStar ⋙ semiInertFinStarE1) ⋙ nullFromFinPointed = b
  have ho (k) : (b.obj k).arrow.left = FinitePointed.obj.{u} 1 :=
    Functor.congr_obj h₀ k
  have he (k) : nullFromFinPointed.obj (b.obj k).arrow.right = b.obj k := by
    cases h : b.obj k with
    | mk arrow hn =>
      obtain ⟨X, Y, f, rfl⟩ := Arrow.mk_surjective arrow
      have hh := ho k
      rw [h] at hh
      change X = FinitePointed.obj.{u} 1 at hh
      subst X
      have eq : f = ⟨fun _ ↦ none, rfl⟩ := Pointed.Hom.ext (funext hn)
      subst f
      rfl
  refine ComposableArrows.ext he fun k hk ↦ ?_
  apply Arrow.hom_ext
  · let x : Fin (q.unop.len + 1) := ⟨k, by omega⟩
    let y : Fin (q.unop.len + 1) := ⟨k + 1, by omega⟩
    have hmap := CategoryTheory.Functor.congr_hom h₀ (homOfLE (show x ≤ y from Nat.le_succ _))
    change (b ⋙ nullToSemiInertFinStar ⋙ semiInertFinStarE0).map (homOfLE (show x ≤ y from Nat.le_succ _)) =
      eqToHom (CategoryTheory.Functor.congr_obj h₀ x) ≫ 𝟙 (FinitePointed.obj.{u} 1) ≫
        eqToHom (CategoryTheory.Functor.congr_obj h₀ y).symm at hmap
    have e : 𝟙 (FinitePointed.obj.{u} 1) ≫ eqToHom (CategoryTheory.Functor.congr_obj h₀ y).symm =
        eqToHom (CategoryTheory.Functor.congr_obj h₀ y).symm := Category.id_comp _
    rw [e, eqToHom_trans] at hmap
    change (b.map' k (k + 1) (Nat.le_succ _) hk).left = _ at hmap
    have ex : (eqToHom (he x)).left =
        eqToHom (CategoryTheory.Functor.congr_obj h₀ x).symm := by
      change (nullToSemiInertFinStar ⋙ semiInertFinStarE0).map (eqToHom (he x)) = _
      rw [eqToHom_map]
    have ey : (eqToHom (he y).symm).left =
        eqToHom (CategoryTheory.Functor.congr_obj h₀ y) := by
      change (nullToSemiInertFinStar ⋙ semiInertFinStarE0).map (eqToHom (he y).symm) = _
      rw [eqToHom_map]
    change 𝟙 (FinitePointed.obj.{u} 1) =
      (eqToHom (he x)).left ≫ (b.map' k (k + 1) (Nat.le_succ _) hk).left ≫ (eqToHom (he y).symm).left
    rw [ex, ey, hmap, eqToHom_trans, eqToHom_trans]
    rfl
  · have e (k) : (eqToHom (he k) : nullFromFinPointed.obj (b.obj k).arrow.right ⟶ b.obj k).right = 𝟙 _ := by
      change (nullToSemiInertFinStar ⋙ semiInertFinStarE1).map (eqToHom (he k)) = _
      rw [eqToHom_map]
      rfl
    change (b.map' k (k+1) (Nat.le_succ _) hk).right =
      (eqToHom (he ⟨k, by omega⟩)).right ≫ (b.map' k (k+1) (Nat.le_succ _) hk).right ≫
        (eqToHom (he ⟨k+1, by omega⟩).symm).right
    rw [show (eqToHom (he ⟨k+1, by omega⟩).symm).right = 𝟙 _ by
      change (nullToSemiInertFinStar ⋙ semiInertFinStarE1).map
        (eqToHom (he ⟨k+1, by omega⟩).symm) = _
      rw [eqToHom_map]
      rfl, e, Category.comp_id, Category.id_comp]

private instance commNullIndex_isIso (T : SSet.{u}) : IsIso (commNullIndex T) := by
  let a := strictPullbackFst (overOne T) k0CommE0.{u}
  let b := strictPullbackSnd (overOne T) k0CommE0.{u}
  let g := lift (b ≫ k0CommE1) a
  refine ⟨g, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, commNullIndex_snd, Category.assoc,
        commNullSourceMap_target, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, commNullIndex_fst, Category.id_comp]
  · apply (strictPullback_isPullback (overOne T) k0CommE0.{u}).hom_ext
    · rw [Category.assoc, commNullIndex_fst, lift_snd, Category.id_comp]
    · rw [Category.assoc, commNullIndex_snd, ← Category.assoc, lift_fst, Category.assoc, commNullSnd_eq,
        Category.id_comp]


private def moduleNullInclusion : FinitePointed.nerve.{u} ⟶ nerve I₀.{u} :=
  nerveNullUnderOneIso.inv ≫ nerveMap nullUnderOne.ι

private theorem moduleNullInclusion_base : moduleNullInclusion.{u} ≫ leftBase = 𝟙 _ :=
  nerveNullUnderOneIso.inv_hom_id

/-- The null restriction of the reviewed module family is exactly its reviewed algebra component. -/
private theorem commModuleEval_null {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (n : SimplexCategoryᵒᵖ) (x : (commModules p).obj n) :
    (moduleNullInclusion.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvaluation x =
      (sectionSpaceHomEquiv p (𝟙 _) (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n ((commModulesToCAlg p).app n x)))).val := by
  let m := commModuleSimplex x
  let z := (finStarProdCAlgToPAlg p).app n x.1.1.1.2
  have hbase : m.base = z.1.base :=
    congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
  have he : ((modTildeToPAlg p).app n x.1.1.1.1).1 = z.1 :=
    congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1) x.1.1.2
  have h₁ {k : SimplexCategoryᵒᵖ} (a : (FinitePointed.nerve.{u} ⊗ stdSimplex.obj n.unop).obj k) :
      (((moduleNullInclusion.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvalIndex x) ≫
        strictPullbackFst m.base kCommE0).app k a = (snd FinitePointed.nerve.{u} (stdSimplex.obj n.unop)).app k a := by
    rw [Category.assoc, commModuleEvalIndex_fst, whiskerRight_snd]
  have h₂ {k : SimplexCategoryᵒᵖ} (a : (FinitePointed.nerve.{u} ⊗ stdSimplex.obj n.unop).obj k) :
      (((moduleNullInclusion.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvalIndex x) ≫
        strictPullbackSnd m.base kCommE0).app k a = (fst _ _ ≫ commNullSourceMap ≫ k0CommIncl).app k a := by
    have e : moduleNullInclusion.{u} ≫ oneSourceMap = commNullSourceMap ≫ k0CommIncl :=
      commNullSourceMap_inclusion.symm
    rw [Category.assoc, commModuleEvalIndex_snd, whiskerRight_fst_assoc, e]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro a
  let u := (snd FinitePointed.nerve.{u} (stdSimplex.obj n.unop)).app k a
  let v := (fst FinitePointed.nerve.{u} (stdSimplex.obj n.unop)).app k a
  let z₀ := commNullSourceMap.{u}.app k v
  have e₀ : (overOne (stdSimplex.obj n.unop)).app k u = k0CommE0.app k z₀ :=
    ((commNullIndex (stdSimplex.obj n.unop)).app k a).2
  have e₁ : m.base.app k u = k0CommE0.app k z₀ := commModuleSimplex_base x ▸ e₀
  have e₂ : z.1.base.app k u = k0CommE0.app k z₀ := hbase ▸ e₁
  have hval := pushforwardSimplex_fiber_app_eq he u z₀ e₁ e₂
  have heval : (((moduleNullInclusion.{u} ▷ stdSimplex.obj n.unop) ≫ commModuleEvalIndex x).app k a) =
      ⟨(u, k0CommIncl.app k z₀), by exact e₁⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact h₁ a
    · exact h₂ a
  change m.fiber.app k (((moduleNullInclusion ▷ _) ≫ commModuleEvalIndex x).app k a) = _
  rw [heval]
  change ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k ⟨(u, z₀), e₁⟩ = _
  rw [hval]
  have hz : k0CommE1.{u}.app k z₀ = v := by
    exact (ConcreteCategory.congr_hom (congr_app commNullSourceMap_target.{u} k) v)
  change _ = _
  have hp : (lift (strictPullbackSnd z.1.base k0CommE0 ≫ k0CommE1)
      (strictPullbackFst z.1.base k0CommE0)).app k ⟨(u, z₀), e₂⟩ = a := by
    change (k0CommE1.app k z₀, u) = a
    exact Prod.ext hz rfl
  change (sectionSpaceHomEquiv p (𝟙 _) _ _).val.app k
    ((lift (strictPullbackSnd z.1.base k0CommE0 ≫ k0CommE1)
      (strictPullbackFst z.1.base k0CommE0)).app k ⟨(u, z₀), e₂⟩) = _
  rw [hp]
  rfl


private theorem strictPullback_eqToHom_app_module {T : SSet.{u}} {b b' : T ⟶ FinitePointed.nerve.{u}}
    (w : b = b') {k : SimplexCategoryᵒᵖ} (v : (strictPullback b kCommE0.{u}).obj k) :
    (eqToHom (congrArg (strictPullback · kCommE0.{u}) w)).app k v =
      ⟨v.1, by rw [← w]; exact v.2⟩ := by subst b'; rfl

private theorem moduleEvaluation_raw_injective {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} {x y : (commModules p).obj n} (h : commModuleEvaluation x = commModuleEvaluation y) :
    commModuleSimplex x = commModuleSimplex y := by
  let hx := commModuleSimplex_base x
  let hy := commModuleSimplex_base y
  let w := hx.trans hy.symm
  have h' : eqToHom (congrArg (strictPullback · kCommE0.{u}) hx.symm) ≫ (commModuleSimplex x).fiber =
      eqToHom (congrArg (strictPullback · kCommE0.{u}) hy.symm) ≫ (commModuleSimplex y).fiber := by
    apply (cancel_epi (commModuleIndex (stdSimplex.obj n.unop))).1
    simpa only [commModuleEvaluation, commModuleEvalIndex, Category.assoc] using h
  have hw : (commModuleSimplex x).fiber =
      eqToHom (congrArg (strictPullback · kCommE0.{u}) w) ≫ (commModuleSimplex y).fiber := by
    have e := congrArg (eqToHom (congrArg (strictPullback · kCommE0.{u}) hx) ≫ ·) h'
    simp only [← Category.assoc, eqToHom_trans] at e
    change eqToHom rfl ≫ (commModuleSimplex x).fiber =
      eqToHom (congrArg (strictPullback · kCommE0.{u}) w) ≫ (commModuleSimplex y).fiber at e
    simpa only [eqToHom_refl, Category.id_comp] using e
  refine PushforwardSimplex.ext w ?_
  intro k v
  have e := ConcreteCategory.congr_hom (congr_app hw k) v
  exact e.trans (congrArg ((commModuleSimplex y).fiber.app k) (strictPullback_eqToHom_app_module w v))

private theorem moduleEvaluation_algebra_injective {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} {x y : (commModules p).obj n} (h : commModuleEvaluation x = commModuleEvaluation y) :
    (commModulesToCAlg p).app n x = (commModulesToCAlg p).app n y := by
  apply Subtype.ext
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv p (𝟙 _) (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv p (𝟙 _) _ (SSet.yonedaEquiv.symm
    ((commAlgebras p).ι.app n ((commModulesToCAlg p).app n x)))).val =
      (sectionSpaceHomEquiv p (𝟙 _) _ (SSet.yonedaEquiv.symm
        ((commAlgebras p).ι.app n ((commModulesToCAlg p).app n y)))).val
  rw [← commModuleEval_null p n x, ← commModuleEval_null p n y, h]

private theorem moduleEvaluation_injective {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} : Function.Injective (@commModuleEvaluation.{u} C p n) := by
  intro x y h
  have hraw := moduleEvaluation_raw_injective h
  have hA := moduleEvaluation_algebra_injective h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hraw
    · apply Prod.ext
      · have hx : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 = onePoint.app n x.1.2 := x.2
        have hy : (fst FinitePointed.nerve.{u} _).app n y.1.1.1.2 = onePoint.app n y.1.2 := y.2
        exact hx.trans ((congrArg (onePoint.app n) (delta0_obj_eq x.1.2 y.1.2)).trans hy.symm)
      · exact hA
  · exact delta0_obj_eq _ _

private instance commModuleToSection_mono {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    Mono (commModuleToSection p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (mono_iff_injective _).2
  intro x y e
  apply moduleEvaluation_injective
  have he : (⟨commModuleEvaluation x, commModuleEvaluation_base x⟩ :
      {F : nerve I₀.{u} ⊗ stdSimplex.obj n.unop ⟶ C // F ≫ p = fst _ _ ≫ leftBase}) =
    ⟨commModuleEvaluation y, commModuleEvaluation_base y⟩ :=
    (sectionSpaceHomEquiv p leftBase _).symm.injective (SSet.yonedaEquiv.injective e)
  exact congrArg Subtype.val he


private noncomputable def commModuleRawOfFamily {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (F : nerve I₀.{u} ⊗ stdSimplex.obj n.unop ⟶ C)
    (hF : F ≫ p = fst _ _ ≫ leftBase.{u}) : PushforwardSimplex kCommE0 kCommE1 p n where
  base := overOne _
  fiber := inv (commModuleIndex _) ≫ F
  comm := by
    rw [Category.assoc, hF, ← oneSourceMap_target, ← Category.assoc (fst _ _),
      ← commModuleIndex_snd, Category.assoc (commModuleIndex _), IsIso.inv_hom_id_assoc]

private theorem commModuleRawOfFamily_eval {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (F : nerve I₀.{u} ⊗ stdSimplex.obj n.unop ⟶ C)
    (hF : F ≫ p = fst _ _ ≫ leftBase.{u}) :
    commModuleIndex _ ≫ (commModuleRawOfFamily F hF).fiber = F := by
  change commModuleIndex _ ≫ inv (commModuleIndex _) ≫ F = _
  rw [IsIso.hom_inv_id_assoc]

private theorem commModuleRawOfFamily_natural {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (F : nerve I₀.{u} ⊗ stdSimplex.obj m.unop ⟶ C)
    (hF : F ≫ p = fst _ _ ≫ leftBase.{u}) :
    (strictPushforward kCommE0 kCommE1 p).map a (commModuleRawOfFamily F hF) =
      commModuleRawOfFamily ((nerve I₀ ◁ stdSimplex.map a.unop) ≫ F) (by
        rw [Category.assoc, hF, whiskerLeft_fst_assoc]) := by
  have w := overOne_natural (stdSimplex.map a.unop) (T' := stdSimplex.obj m.unop)
  refine PushforwardSimplex.ext w ?_
  let T := stdSimplex.obj m.unop
  let U := stdSimplex.obj n.unop
  let u := stdSimplex.map a.unop
  let D := strictPullback (u ≫ overOne T) kCommE0.{u}
  let W : D ⟶ strictPullback (overOne U) kCommE0 := eqToHom (congrArg (strictPullback · kCommE0) w)
  have eq : strictPullbackMapLeft u (overOne T) kCommE0 ≫ inv (commModuleIndex T) =
      W ≫ inv (commModuleIndex U) ≫ (nerve I₀ ◁ u) := by
    have uf : strictPullbackMapLeft u (overOne T) kCommE0 ≫ strictPullbackFst (overOne T) kCommE0 =
        strictPullbackFst (u ≫ overOne T) kCommE0 ≫ u := rfl
    have us : strictPullbackMapLeft u (overOne T) kCommE0 ≫ strictPullbackSnd (overOne T) kCommE0 =
        strictPullbackSnd (u ≫ overOne T) kCommE0 := rfl
    have ef (S : SSet.{u}) : inv (commModuleIndex S) ≫ snd (nerve I₀) S =
        strictPullbackFst (overOne S) kCommE0 := by
      rw [← commModuleIndex_fst, IsIso.inv_hom_id_assoc]
    have es (S : SSet.{u}) :
        inv (commModuleIndex S) ≫ fst (nerve I₀) S ≫ oneSourceMap =
          strictPullbackSnd (overOne S) kCommE0 := by
      rw [← commModuleIndex_snd, IsIso.inv_hom_id_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · have monoJ : Mono oneSourceMap.{u} := by
        obtain ⟨e, he⟩ : ∃ e : nerve I₀.{u} ≅ strictPullback onePoint kCommE0,
            e.hom ≫ strictPullbackSnd onePoint kCommE0 = oneSourceMap :=
          exists_nerveUnderOneStrictFiber.{u}
        have : Mono (strictPullbackSnd onePoint.{u} kCommE0) :=
          ⟨fun _ _ h ↦ (strictPullback_isPullback onePoint.{u} kCommE0).hom_ext
            (stdSimplex.isTerminalObj₀.hom_ext _ _) h⟩
        exact he ▸ mono_comp _ _
      rw [← cancel_mono oneSourceMap, Category.assoc, Category.assoc, es, us, Category.assoc,
        Category.assoc, Category.assoc, whiskerLeft_fst_assoc, es, strictPullback_eqToHom_snd w]
    · rw [Category.assoc, ef, uf, Category.assoc, Category.assoc, whiskerLeft_snd,
        ← Category.assoc (inv (commModuleIndex U)), ef, ← Category.assoc, strictPullback_eqToHom_fst w]
  intro k x
  have ht : W.app k x = ⟨x.1, by rw [← w]; exact x.2⟩ := by
    dsimp only [W]
    cases w
    rfl
  change (strictPullbackMapLeft u (overOne T) kCommE0 ≫ inv (commModuleIndex T) ≫ F).app k x =
    (inv (commModuleIndex U) ≫ (nerve I₀ ◁ u) ≫ F).app k _
  rw [← ht, ← Category.assoc, eq, Category.assoc, Category.assoc]
  rfl

private theorem ordinaryEdge_exists {T : Type u} [SmallCategory T]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve T) : ∃ (x y : T) (f : x ⟶ y), e = nerveEdge f := by
  obtain ⟨x, y, f, w⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨x, y, f, SSet.yonedaEquiv.injective (w.trans (yonedaEquiv_nerveEdge f).symm)⟩

private theorem isInert_of_nerveEdge_eq {X Y U V : FinitePointed.{u}}
    {f : X ⟶ Y} {g : U ⟶ V} (e : nerveEdge f = nerveEdge g) (hg : FinitePointed.IsInert g) :
    FinitePointed.IsInert f := by
  have w := congrArg SSet.yonedaEquiv e
  rw [yonedaEquiv_nerveEdge, yonedaEquiv_nerveEdge] at w
  have h₀ := congrArg (fun z : ComposableArrows FinitePointed 1 ↦ z.obj 0) w
  have h₁ := congrArg (fun z : ComposableArrows FinitePointed 1 ↦ z.obj 1) w
  change X = U at h₀
  change Y = V at h₁
  subst U V
  have hfg : f = g := by
    exact Arrow.mk_injective _ _ (congrArg ComposableArrows.arrowEquiv w)
  exact hfg.symm ▸ hg

private theorem inertKCommEdge_left {x y : I₀.{u}} (f : x ⟶ y) :
    isInertKCommEdge (nerveEdge f ≫ oneSourceMap) ↔ FinitePointed.IsInert f.right := by
  have ht : (nerveEdge f ≫ oneSourceMap) ≫ kCommE1 = nerveEdge f.right := by
    rw [Category.assoc, oneSourceMap_target]
    exact HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _
  constructor
  · rintro ⟨_, ⟨U, V, g, hg, hi⟩⟩
    exact isInert_of_nerveEdge_eq (ht.symm.trans hg) hi
  · intro hf
    have hs : (nerveEdge f ≫ oneSourceMap) ≫ kCommE0 = nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) :=
      (Category.assoc _ _ _).trans (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap (underOneToSemiInert ⋙ semiInertFinStarE0) f)
    exact ⟨⟨_, _, _, hs, FinitePointed.isInert_of_isIso _⟩, ⟨_, _, _, ht, hf⟩⟩

private theorem modTilde_vertex_raw_iff {C : SSet.{u}}
    {p : C ⟶ FinitePointed.nerve.{u}} (s : PushforwardSimplex kCommE0 kCommE1 p (op ⦋0⦌))
    (hs : s.base = overOne (Δ[0] : SSet.{u})) (F : nerve I₀.{u} ⟶ C)
    (hBase : F ≫ p = leftBase)
    (hF : fst _ _ ≫ F =
      commModuleIndex _ ≫ eqToHom (congrArg (strictPullback · kCommE0) hs.symm) ≫ s.fiber) :
    s ∈ (modTildeOperad p).obj (op ⦋0⦌) ↔ moduleSectionVertex p F := by
  let J := commModuleIndex _ ≫ eqToHom (congrArg (strictPullback · kCommE0) hs.symm)
  have hJ₁ : J ≫ strictPullbackSnd s.base kCommE0 = fst _ _ ≫ oneSourceMap := by
    rw [show J = _ from rfl, Category.assoc, strictPullback_eqToHom_snd hs.symm, commModuleIndex_snd]
  let K := HigherToposTheory.PointwiseKanExtension.pointProdSection (nerve I₀.{u}) ≫ J
  have hK : IsIso K := by
    have : IsIso (HigherToposTheory.PointwiseKanExtension.pointProdSection (nerve I₀.{u})) := by
      refine ⟨fst _ _, lift_fst _ _, HigherToposTheory.PointwiseKanExtension.fst_pointProdSection _⟩
    dsimp only [K, J]
    infer_instance
  have hKs : K ≫ strictPullbackSnd s.base kCommE0 = oneSourceMap := by
    rw [Category.assoc, hJ₁, ← Category.assoc, HigherToposTheory.PointwiseKanExtension.pointProdSection,
      lift_fst, Category.id_comp]
  have hKe : K ≫ s.fiber = F := by
    dsimp only [K, J]
    rw [Category.assoc, Category.assoc, ← hF, ← Category.assoc,
      HigherToposTheory.PointwiseKanExtension.pointProdSection, lift_fst, Category.id_comp]
  dsimp only [modTildeOperad]
  rw [mem_fullSubcategory_obj_zero]
  change (∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback s.base kCommE0,
    isInertKCommEdge (e ≫ strictPullbackSnd _ _) → isInertEdge p (e ≫ s.fiber)) ↔ _
  constructor
  · intro h x y f hf
    have H := (h (nerveEdge f ≫ K) (by
      rw [Category.assoc, hKs]
      exact (inertKCommEdge_left f).2 hf)).2
    rw [Category.assoc, hKe] at H
    exact H
  · intro h e he
    obtain ⟨x, y, f, eq⟩ := ordinaryEdge_exists (e ≫ inv K)
    have ee : e = nerveEdge f ≫ K := by
      rw [← eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [ee, Category.assoc, hKs] at he
    have hi := (inertKCommEdge_left f).1 he
    rw [ee, Category.assoc, hKe]
    refine ⟨⟨_, _, f.right, ?_, hi⟩, h f hi⟩
    rw [Category.assoc, hBase]
    exact HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap _ _


private theorem moduleNull_restriction_isAlgebra {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (F : nerve I₀.{u} ⟶ C)
    (hF : F ≫ p = leftBase) (h : moduleSectionVertex p F) :
    isOperadMap (𝟙 FinitePointed.nerve.{u}) p (moduleNullInclusion ≫ F) := by
  refine ⟨by rw [Category.assoc, hF, moduleNullInclusion_base], ?_⟩
  rintro e ⟨⟨M, N, f, hf, hi⟩, _⟩
  rw [Category.comp_id] at hf
  have e' : e ≫ moduleNullInclusion ≫ F =
      nerveEdge ((nullUnderOneSection.map f).hom) ≫ F := by
    rw [hf, ← Category.assoc, moduleNullInclusion]
    rw [← Category.assoc]
    change nerveEdge f ≫ nerveMap (nullUnderOneSection ⋙ nullUnderOne.ι) ≫ F = _
    rw [← Category.assoc, HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
    rfl
  refine ⟨⟨M, N, f, ?_, hi⟩, e'.symm ▸ h (nullUnderOneSection.map f).hom hi⟩
  simp only [Category.assoc, hF, moduleNullInclusion_base, Category.comp_id, hf]

private noncomputable def moduleSectionToAlgebra {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    (moduleSections p : SSet.{u}) ⟶ (commAlgebras p : SSet.{u}) :=
  Subcomplex.lift ((moduleSections p).ι ≫
    overMappingSpacePrecomp (𝟙 _) leftBase moduleNullInclusion moduleNullInclusion_base p)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      change isOperadMap (𝟙 FinitePointed.nerve.{u}) p
        (overVertexMap (𝟙 _) p ((overMappingSpacePrecomp (𝟙 _) leftBase moduleNullInclusion
          moduleNullInclusion_base p).app (op ⦋0⦌) x.val))
      rw [overVertexMap_precomp]
      apply moduleNull_restriction_isAlgebra
      · exact overVertexMap_comp _ _ _
      · rw [overVertexMap_eq]
        exact prop_fullSubcategory x)

private theorem moduleSectionToAlgebra_eval {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) {n : SimplexCategoryᵒᵖ}
    (x : (moduleSections p : SSet.{u}).obj n) :
    (sectionSpaceHomEquiv p (𝟙 _) (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm
      ((commAlgebras p).ι.app n ((moduleSectionToAlgebra p).app n x)))).val =
        (moduleNullInclusion ▷ stdSimplex.obj n.unop) ≫
          (sectionSpaceHomEquiv p leftBase (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x.val)).val := by
  change (sectionSpaceHomEquiv p (𝟙 _) _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    ((sectionSpaceHomEquiv p (𝟙 _) _).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl


private noncomputable def moduleSectionFamily {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (moduleSections p : SSet.{u}).obj n) :=
  sectionSpaceHomEquiv p leftBase (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x.val)

private theorem moduleSectionFamily_atVertex {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (moduleSections p : SSet.{u}).obj n) (a : ⦋0⦌ ⟶ n.unop) :
    nerve I₀.{u} ◁ stdSimplex.map a ≫ (moduleSectionFamily x).val =
      fst _ _ ≫ overVertexMap leftBase p ((sectionSpace p leftBase).map a.op x.val) := by
  rw [fst_comp_overVertexMap, moduleSectionFamily]
  have h : SSet.yonedaEquiv.symm ((sectionSpace p leftBase).map a.op x.val) =
      stdSimplex.map a ≫ SSet.yonedaEquiv.symm x.val := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have he := HASpec.Ch04S05S01.yonedaEquiv_stdSimplex_map_comp a.op
      (SSet.yonedaEquiv.symm x.val)
    change SSet.yonedaEquiv (stdSimplex.map a ≫ SSet.yonedaEquiv.symm x.val) =
      (sectionSpace p leftBase).map a.op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x.val)) at he
    rw [Equiv.apply_symm_apply] at he
    exact he.symm
  rw [h, sectionSpaceHomEquiv_comp_parameter]
  rfl

private theorem moduleSectionRaw_mem {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (x : (moduleSections p : SSet.{u}).obj n) :
    commModuleRawOfFamily (moduleSectionFamily x).val (moduleSectionFamily x).property ∈
      (modTildeOperad p).obj n := by
  dsimp only [modTildeOperad]
  rw [mem_fullSubcategory_obj]
  intro a
  let s := (strictPushforward kCommE0 kCommE1 p).map a.op
    (commModuleRawOfFamily (moduleSectionFamily x).val (moduleSectionFamily x).property)
  have hs : s ∈ (modTildeOperad p).obj (op ⦋0⦌) := by
    dsimp only [s]
    rw [commModuleRawOfFamily_natural]
    let F := overVertexMap leftBase p ((sectionSpace p leftBase).map a.op x.val)
    apply (modTilde_vertex_raw_iff _ rfl F (overVertexMap_comp _ _ _) ?_).2
    · have h := (mem_fullSubcategory_obj _ _).1 x.property a
      change moduleSectionVertex p F at h
      exact h
    · simp only [eqToHom_refl, Category.id_comp]
      let F₀ := (nerve I₀.{u} ◁ stdSimplex.map a) ≫ (moduleSectionFamily x).val
      have hF₀ : F₀ ≫ p = fst _ _ ≫ leftBase := by
        dsimp only [F₀]
        rw [Category.assoc, (moduleSectionFamily x).property, whiskerLeft_fst_assoc]
      change _ = commModuleIndex _ ≫ (commModuleRawOfFamily F₀ hF₀).fiber
      rw [commModuleRawOfFamily_eval F₀ hF₀]
      exact (moduleSectionFamily_atVertex x a).symm
  exact (mem_fullSubcategory_obj_zero _ s).1 hs

private theorem moduleIndex_null_compare (T : SSet.{u}) :
    commNullIndex T ≫ strictPullbackMapRight (overOne T) k0CommIncl kCommE0 =
      (moduleNullInclusion ▷ T) ≫ commModuleIndex T := by
  apply (strictPullback_isPullback (overOne T) kCommE0).hom_ext
  · have eq : strictPullbackMapRight (overOne T) k0CommIncl kCommE0 ≫
        strictPullbackFst (overOne T) kCommE0 = strictPullbackFst (overOne T) k0CommE0 := rfl
    rw [Category.assoc, eq, commNullIndex_fst, Category.assoc, commModuleIndex_fst, whiskerRight_snd]
  · have eq : strictPullbackMapRight (overOne T) k0CommIncl kCommE0 ≫
        strictPullbackSnd (overOne T) kCommE0 = strictPullbackSnd (overOne T) k0CommE0 ≫ k0CommIncl := rfl
    rw [Category.assoc, eq, ← Category.assoc, commNullIndex_snd, Category.assoc,
      Category.assoc, commModuleIndex_snd, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) commNullSourceMap_inclusion

private theorem nullFiber_projection_eval (T : SSet.{u}) :
    commNullIndex T ≫ lift (strictPullbackSnd (overOne T) k0CommE0 ≫ k0CommE1)
      (strictPullbackFst (overOne T) k0CommE0) = 𝟙 (FinitePointed.nerve.{u} ⊗ T) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.id_comp, Category.assoc, lift_fst, ← Category.assoc, commNullIndex_snd,
      Category.assoc, commNullSourceMap_target, Category.comp_id]
  · rw [Category.id_comp, Category.assoc, lift_snd, commNullIndex_fst]

private noncomputable def commModuleOfSection {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} {n : SimplexCategoryᵒᵖ} (x : (moduleSections p : SSet.{u}).obj n) :
    (commModules p).obj n := by
  let T := stdSimplex.obj n.unop
  let F := (moduleSectionFamily x).val
  let m := commModuleRawOfFamily F (moduleSectionFamily x).property
  let z : (modTildeOperad p : SSet.{u}).obj n := ⟨m, moduleSectionRaw_mem x⟩
  let A := (moduleSectionToAlgebra p).app n x
  let w : (FinitePointed.nerve.{u} ⊗ (commAlgebras p : SSet.{u})).obj n :=
    (SSet.yonedaEquiv (overOne T), A)
  have h : (modTildeToPAlg p).app n z = (finStarProdCAlgToPAlg p).app n w := by
    apply Subtype.ext
    let y := ((finStarProdCAlgToPAlg p).app n w).val
    have hb : overOne T = y.base := (Equiv.symm_apply_apply _ _).symm
    refine PushforwardSimplex.ext hb ?_
    have eq :
        ((modTildeToPAlg p).app n z).val.fiber =
          eqToHom (congrArg (strictPullback · k0CommE0.{u}) hb) ≫ y.fiber := by
      apply (cancel_epi (commNullIndex T)).1
      have hleft : commNullIndex T ≫ ((modTildeToPAlg p).app n z).val.fiber =
          (moduleNullInclusion ▷ T) ≫ F := by
        change commNullIndex T ≫ strictPullbackMapRight (overOne T) k0CommIncl kCommE0 ≫ m.fiber = _
        rw [← Category.assoc, moduleIndex_null_compare, Category.assoc, commModuleRawOfFamily_eval]
      rw [hleft]
      have hcast : eqToHom (congrArg (strictPullback · k0CommE0.{u}) hb) ≫
          lift (strictPullbackSnd y.base k0CommE0 ≫ k0CommE1)
            (strictPullbackFst y.base k0CommE0) =
          lift (strictPullbackSnd (overOne T) k0CommE0 ≫ k0CommE1)
            (strictPullbackFst (overOne T) k0CommE0) := by
        generalize y.base = b at hb ⊢
        subst b
        exact Category.id_comp _
      change _ = commNullIndex T ≫ eqToHom (congrArg (strictPullback · k0CommE0.{u}) hb) ≫
        lift (strictPullbackSnd y.base k0CommE0 ≫ k0CommE1) (strictPullbackFst y.base k0CommE0) ≫
        (sectionSpaceHomEquiv p (𝟙 _) T (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n A))).val
      rw [← Category.assoc (eqToHom _), hcast, ← Category.assoc, nullFiber_projection_eval,
        Category.id_comp]
      exact (moduleSectionToAlgebra_eval p x).symm
    intro k a
    have he := ConcreteCategory.congr_hom (congr_app eq k) a
    have hcast {b b' : T ⟶ FinitePointed.nerve.{u}} (h : b = b')
        (a' : (strictPullback b k0CommE0.{u}).obj k) :
        (eqToHom (congrArg (strictPullback · k0CommE0.{u}) h)).app k a' = ⟨a'.1, by rw [← h]; exact a'.2⟩ := by
      subst b'
      rfl
    exact he.trans (congrArg (y.fiber.app k) (hcast hb a))
  refine ⟨(⟨(z, w), h⟩, SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from T)), ?_⟩
  change SSet.yonedaEquiv (overOne T) = onePoint.app n (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from T))
  exact SSet.yonedaEquiv_comp _ _

private theorem commModuleOfSection_eval {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} {n : SimplexCategoryᵒᵖ} (x : (moduleSections p : SSet.{u}).obj n) :
    commModuleEvaluation (commModuleOfSection x) = (moduleSectionFamily x).val := by
  have hIndex : commModuleEvalIndex (commModuleOfSection x) = commModuleIndex _ := by
    rw [commModuleEvalIndex]
    change _ ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
  change commModuleEvalIndex _ ≫ (commModuleSimplex (commModuleOfSection x)).fiber = _
  rw [hIndex]
  change commModuleIndex _ ≫ (commModuleRawOfFamily (moduleSectionFamily x).val
    (moduleSectionFamily x).property).fiber = _
  exact commModuleRawOfFamily_eval _ _

private theorem commModuleToSection_range {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    Subcomplex.range (commModuleToSection p) = moduleSections p := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    let F := overVertexMap leftBase p ((commModuleToSection p).app (op ⦋0⦌) x)
    change moduleSectionVertex p ((overMappingSpaceVertexEquiv (Over.mk leftBase) (Over.mk p)
      ((commModuleToSection p).app (op ⦋0⦌) x)).left)
    rw [← overVertexMap_eq]
    have eq : fst _ _ ≫ F = commModuleEvaluation x := by
      dsimp only [F]
      rw [fst_comp_overVertexMap]
      change (sectionSpaceHomEquiv p leftBase _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((sectionSpaceHomEquiv p leftBase _).symm _)))).val = _
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    apply (modTilde_vertex_raw_iff (commModuleSimplex x) (commModuleSimplex_base x) F
      (overVertexMap_comp _ _ _) (eq.trans (Category.assoc _ _ _))).1
    exact x.1.1.1.1.property
  · intro n z hz
    let x : (moduleSections p : SSet.{u}).obj n := ⟨z, hz⟩
    refine ⟨commModuleOfSection x, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply (sectionSpaceHomEquiv p leftBase _).injective
    apply Subtype.ext
    change (sectionSpaceHomEquiv p leftBase _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((sectionSpaceHomEquiv p leftBase _).symm _)))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact commModuleOfSection_eval x

private noncomputable def commModuleSectionIso {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    commModules p ≅ (moduleSections p : SSet.{u}) :=
  asIso (Subcomplex.toRange (commModuleToSection p)) ≪≫ Subcomplex.eqToIso (commModuleToSection_range p)

end

section

open CartesianMonoidalCategory HigherAlgebra.Quasicategory

set_option backward.isDefEq.respectTransparency false

section

open HomotopicalAlgebra MonoidalClosed
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

private theorem precomp_fst_section {A B C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    {a : A ⟶ FinitePointed.nerve.{u}} {b : B ⟶ FinitePointed.nerve.{u}} (f : A ⟶ B) (w : f ≫ b = a) :
    overMappingSpacePrecomp a b f w p ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre f).app C := by
  rw [precomp_eq_sectionSpaceRestrictTo, sectionSpaceRestrictTo_fst]

private theorem nullRetract_index :
    nullRetractionMap.{u} ≫ moduleNullInclusion = nullCylinder.ι ≫ nerveMap retract := by
  apply (cancel_epi nullDomainChart.{u}).1
  simp only [nullRetractionMap, moduleNullInclusion, Category.assoc, IsIso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc nullDomainChart, nullDomainChart_inclusion]
  rfl

private theorem cylinderRight_retract :
    cylinderRightChart.{u} ≫ nerveMap retract = phiChart := by
  rw [cylinderRightChart, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ nerveMap (includeRight ⋙ retract) = _
  rw [includeRight_retract]
  rfl

private theorem commModuleSectionIso_comp_ι {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    (commModuleSectionIso p).hom ≫ (moduleSections p).ι = commModuleToSection p := by
  change (Subcomplex.toRange (commModuleToSection p) ≫
    (Subcomplex.eqToIso (commModuleToSection_range p)).hom) ≫ (moduleSections p).ι = _
  have h : (Subcomplex.eqToIso (commModuleToSection_range p)).hom ≫ (moduleSections p).ι =
      (Subcomplex.range (commModuleToSection p)).ι := rfl
  rw [Category.assoc, h, Subcomplex.toRange_ι]

private theorem phiChart_base : phiChart.{u} ≫ leftBase = γProj.{u} := by
  rw [← cylinderRight_retract, Category.assoc]
  exact cylinderRightChart_base

private theorem sectionSpace_precomp_app_eval {A B C : SSet.{u}}
    (p : C ⟶ FinitePointed.nerve.{u}) {a : A ⟶ FinitePointed.nerve.{u}}
    {b : B ⟶ FinitePointed.nerve.{u}} (f : A ⟶ B) (hf : f ≫ b = a)
    (n : SimplexCategoryᵒᵖ) (x : (sectionSpace p b).obj n) :
    (sectionSpaceHomEquiv p a (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp a b f hf p).app n x))).val =
      (f ▷ stdSimplex.obj n.unop) ≫
        (sectionSpaceHomEquiv p b (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x)).val := by
  change (sectionSpaceHomEquiv p a _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    ((sectionSpaceHomEquiv p a _).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem commModuleToSection_eval {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (n : SimplexCategoryᵒᵖ) (x : (commModules p).obj n) :
    (sectionSpaceHomEquiv p leftBase (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((commModuleToSection p).app n x))).val =
      commModuleEvaluation x := by
  change (sectionSpaceHomEquiv p leftBase _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    ((sectionSpaceHomEquiv p leftBase _).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem commModulesToProduct_restrict {C : SSet.{u}}
    (p : C ⟶ FinitePointed.nerve.{u}) :
    commModuleToSection p ≫ overMappingSpacePrecomp γProj leftBase phiChart phiChart_base p =
      commModToLModAInf p ≫ (aInfLeftModules p).ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv p γProj (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  exact (sectionSpace_precomp_app_eval p phiChart phiChart_base n ((commModuleToSection p).app n x)).trans
    ((congrArg ((phiChart ▷ stdSimplex.obj n.unop) ≫ ·) (commModuleToSection_eval p n x)).trans
      (theta_evaluation p n x).symm)

private theorem commModulesToNull_restrict {C : SSet.{u}}
    (p : C ⟶ FinitePointed.nerve.{u}) :
    commModuleToSection p ≫ overMappingSpacePrecomp (𝟙 _) leftBase moduleNullInclusion
      moduleNullInclusion_base p =
    commModulesToCAlg p ≫ (commAlgebras p).ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv p (𝟙 _) (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  exact (sectionSpace_precomp_app_eval p moduleNullInclusion moduleNullInclusion_base n
    ((commModuleToSection p).app n x)).trans
    ((congrArg ((moduleNullInclusion ▷ stdSimplex.obj n.unop) ≫ ·) (commModuleToSection_eval p n x)).trans
      (commModuleEval_null p n x))

private theorem nullRetraction_section_comp_ι {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    nullRetraction_section p ≫ (nullExtensions p).ι =
      (commAlgebras p).ι ≫ overMappingSpacePrecomp (nullCylinder.ι ≫ cylinderBase) (𝟙 _) nullRetractionMap
      nullRetractionMap_over p := Subcomplex.lift_ι _ _

private theorem nullRetraction_toAInf {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) :
    nullRetraction_section p ≫ nullToAInf p = calgToAlgAInf p := by
  apply (cancel_mono (aInfAlgebras p).ι).1
  rw [Category.assoc, show nullToAInf p ≫ (aInfAlgebras p).ι =
    (nullExtensions p).ι ≫ nullToOneSections p from Subcomplex.lift_ι _ _,
    ← Category.assoc, nullRetraction_section_comp_ι, Category.assoc, nullToOneSections,
    overMappingSpacePrecomp_comp]
  have h₁ : calgToAlg p ≫ (assocAlgebras p).ι = (commAlgebras p).ι ≫
      overMappingSpacePrecomp assocProj (𝟙 _) assocProj (Category.comp_id _) p := rfl
  have h₂ : algToAlgAInf p ≫ (aInfAlgebras p).ι = (assocAlgebras p).ι ≫
      overMappingSpacePrecomp cutProj assocProj cutMap cutMap_comp_assocProj p := rfl
  dsimp only [calgToAlgAInf]
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc,
    overMappingSpacePrecomp_comp]
  apply congrArg ((commAlgebras p).ι ≫ ·)
  have e : nullRightChart.{u} ≫ nullRetractionMap = cutMap.{u} ≫ assocProj := by
    rw [nullRetractionMap_base, nullRightChart_base]
    exact cutMap_comp_assocProj.symm
  rw [precomp_eq_sectionSpaceRestrictTo, precomp_eq_sectionSpaceRestrictTo]
  exact sectionSpaceRestrictTo_congr p e _ _

private theorem cylinderGap_equivalence {D P X Y Z : SSet.{u}}
    {a : P ⟶ Y} {b : P ⟶ X} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b g f) (R : D ⟶ P) (hR : trivialKanFibrations R) :
    ∃ sq : CommSq (R ≫ b) (R ≫ a) f g,
      categoricalEquivalences (joyalPullbackGap sq (𝟙 _) (𝟙 _) (Category.id_comp f) (Category.id_comp g)) := by
  have w : CommSq (R ≫ b) (R ≫ a) f g := ⟨by rw [Category.assoc, Category.assoc, h.flip.w]⟩
  refine ⟨w, ?_⟩
  let e := h.flip.isoPullback
  have e₁ : e.hom ≫ pullback.fst f g = b := h.flip.isoPullback_hom_fst
  have e₂ : e.hom ≫ pullback.snd f g = a := h.flip.isoPullback_hom_snd
  have he : joyalPullbackGap w (𝟙 _) (𝟙 _) (Category.id_comp f) (Category.id_comp g) =
      R ≫ e.hom := by
    apply pullback.hom_ext
    · simp only [joyalPullbackGap_fst, Category.assoc, e₁, Category.comp_id]
    · simp only [joyalPullbackGap_snd, Category.assoc, e₂, Category.comp_id]
  rw [he]
  apply categoricalEquivalences.comp_mem
  · rw [trivialKanFibrations_eq_rlp_monomorphisms] at hR
    exact categoricalEquivalence_of_rlp_monomorphisms hR
  · exact categoricalEquivalences.of_isIso _

end


section

open HomotopicalAlgebra MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

private theorem cylinderComparison_fits {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}}
    {t : (moduleSections p : SSet.{u}) ⟶ (cylinderExtensions p : SSet.{u})}
    (ht : t ≫ mapsOverInclusion _ _ _ =
      mapsOverInclusion _ _ _ ≫ (pre (nerveMap retract.{u})).app C)
    {R : (cylinderExtensions p : SSet.{u}) ⟶ (cylinderRestrictions p : SSet.{u})}
    (hR : R ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre kanCylinder.ι).app C)
    {a : (cylinderRestrictions p : SSet.{u}) ⟶ (nullExtensions p : SSet.{u})}
    {b : (cylinderRestrictions p : SSet.{u}) ⟶ (aInfLeftModules p : SSet.{u})}
    (ha : a ≫ (nullExtensions p).ι = (cylinderRestrictions p).ι ≫ toNullSections p)
    (hb : b ≫ (aInfLeftModules p).ι = (cylinderRestrictions p).ι ≫ toProductSections p) :
    ((commModuleSectionIso p).hom ≫ t) ≫ (R ≫ b) = commModToLModAInf p ∧
    ((commModuleSectionIso p).hom ≫ t) ≫ (R ≫ a) = commModulesToCAlg p ≫ nullRetraction_section p := by
  let m₁ := pullback.fst ((ihom (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))).map p)
    (functionSpaceDiagramPoint γProj)
  let ml := pullback.fst ((ihom (nerve I₀.{u})).map p) (functionSpaceDiagramPoint leftBase)
  let mc := pullback.fst ((ihom FinitePointed.nerve.{u}).map p)
    (functionSpaceDiagramPoint (𝟙 FinitePointed.nerve.{u}))
  have w₁ : b ≫ (aInfLeftModules p).ι ≫ m₁ =
      mapsOverInclusion _ _ _ ≫ (pre productToKanChart).app C := by
    rw [← Category.assoc, hb, Category.assoc, toProductSections, precomp_fst_section]
    rfl
  let m := pullback.fst ((ihom (nullCylinder.{u} : SSet.{u})).map p)
    (functionSpaceDiagramPoint (nullCylinder.ι ≫ cylinderBase))
  have w₂ : a ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre nullToKanChart).app C := by
    change a ≫ (nullExtensions p).ι ≫ m = _
    rw [← Category.assoc, ha, Category.assoc]
    have h : toNullSections p ≫ m = pullback.fst ((ihom (kanCylinder.{u} : SSet.{u})).map p)
        (functionSpaceDiagramPoint (kanCylinder.ι ≫ cylinderBase)) ≫ (pre nullToKanChart).app C :=
      precomp_fst_section p nullToKanChart (rfl : nullToKanChart ≫ (kanCylinder.ι ≫ cylinderBase) =
        nullCylinder.ι ≫ cylinderBase)
    rw [h]
    rfl
  have wt : (commModuleSectionIso p).hom ≫ mapsOverInclusion leftBase p (moduleSectionVertex p) =
      commModuleToSection p ≫ ml := by
    change (commModuleSectionIso p).hom ≫ (moduleSections p).ι ≫ ml = _
    rw [← Category.assoc]
    exact congrArg (· ≫ ml) (commModuleSectionIso_comp_ι p)
  have w₃ : nullRetraction_section p ≫ mapsOverInclusion _ _ _ =
      (commAlgebras p).ι ≫ mc ≫ (pre nullRetractionMap).app C := by
    change nullRetraction_section p ≫ (nullExtensions p).ι ≫ m = _
    rw [← Category.assoc, nullRetraction_section_comp_ι, Category.assoc]
    exact congrArg ((commAlgebras p).ι ≫ ·) (precomp_fst_section p nullRetractionMap nullRetractionMap_over)
  have pre_comp {X Y Z : SSet.{u}} (i : X ⟶ Y) (j : Y ⟶ Z) :
      (pre j).app C ≫ (pre i).app C = (pre (i ≫ j)).app C :=
    (congrArg (fun f ↦ f.app C) (pre_map i j)).symm
  have productShape :
      productToKanChart.{u} ≫ kanCylinder.ι ≫ nerveMap retract = phiChart := by
    rw [← Category.assoc, show productToKanChart ≫ kanCylinder.ι = cylinderRightChart from
      kanRightChart_inclusion, cylinderRight_retract]
  have nullShape : nullToKanChart.{u} ≫ kanCylinder.ι ≫ nerveMap retract =
      nullRetractionMap ≫ moduleNullInclusion := nullRetract_index.symm
  have cp : overMappingSpacePrecomp γProj leftBase phiChart phiChart_base p ≫ m₁ =
      ml ≫ (pre phiChart).app C := precomp_fst_section p phiChart phiChart_base
  have cn : overMappingSpacePrecomp (𝟙 _) leftBase moduleNullInclusion moduleNullInclusion_base p ≫ mc =
      ml ≫ (pre moduleNullInclusion).app C := precomp_fst_section p moduleNullInclusion moduleNullInclusion_base
  constructor
  · have : Mono m₁ := mono_overMappingSpace_fst γProj p
    apply (cancel_mono ((aInfLeftModules p).ι ≫ m₁)).1
    simp only [Category.assoc, w₁, reassoc_of% hR, reassoc_of% ht, reassoc_of% wt]
    rw [reassoc_of% (pre_comp kanCylinder.ι (nerveMap retract)), pre_comp productToKanChart,
      productShape, ← cp, ← Category.assoc (commModuleToSection p),
      commModulesToProduct_restrict, Category.assoc]
  · apply (cancel_mono (mapsOverInclusion _ _ _)).1
    simp only [Category.assoc, w₂, reassoc_of% hR, reassoc_of% ht, reassoc_of% wt, w₃]
    rw [reassoc_of% (pre_comp kanCylinder.ι (nerveMap retract)), pre_comp nullToKanChart,
      nullShape, ← pre_comp nullRetractionMap moduleNullInclusion, ← Category.assoc ml, ← cn,
      Category.assoc _ mc, ← Category.assoc (commModuleToSection p),
      commModulesToNull_restrict, Category.assoc]

/-- Higher Algebra, Proposition 4.5.1.4, with the approved correction to the
cofinality argument for the cylinder comparison. -/
public theorem commModulesHomotopyPullback : HASpec.commModulesHomotopyPullback.{u} := by
  intro C _ p hp
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (nullExtensions p : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex _ _ _
  obtain ⟨R, hR, hR'⟩ := cylinderRestriction_trivial hp
  obtain ⟨a, b, hab, ha, hb⟩ := cylinderRestrictedPullback p
  obtain ⟨t, ht, ht'⟩ := cylinderRetraction_section hp
  obtain ⟨sq, hsq⟩ := cylinderGap_equivalence hab R hR
  obtain ⟨w₁, w₂⟩ := cylinderComparison_fits ht' hR' ha hb
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  have : (commAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (aInfAlgebras p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  apply (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback (commModSquare p)).1
  exact commModSquare_cartesian_of_cylinderGap hp ((commModuleSectionIso p).hom ≫ t)
    (nullRetraction_section p) _ _ _ sq
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ht)
    (nullRetraction_section_equiv hp) w₁ w₂ (nullRetraction_toAInf p) hsq

end

end

end HABook
