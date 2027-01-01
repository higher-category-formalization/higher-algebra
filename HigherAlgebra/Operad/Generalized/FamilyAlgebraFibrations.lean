module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.Generalized.FamilyAlgebras
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
-- Access `exists_fiber_lift`, `exists_fiber_vertex`, `exists_fiber_edge`, `isCocartesianLift_fiber`.
import all HigherAlgebra.Operad.Generalized.FamilyFibers
-- Access `exists_triangle_of_isCocartesianEdge`.
import all HigherAlgebra.Quasicategory.CocartesianLifts
-- Identify `overMappingSpaceHomEquiv` with `sectionSpaceHomEquiv`.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Operad.OperadMapLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.SourceTransport
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.RelativeSliceExponentials
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Fibrations of algebras and underlying functors over a family of ∞-operads

For an `S`-family of ∞-operads `p : O ⟶ S ⊗ N(Fin∗)` over a Kan complex `S` and a symmetric
monoidal ∞-category `q : C ⟶ N(Fin∗)`, we construct two categorical fibrations over `S`:

* `familyFunProj p q : (familyFunObj p q).left ⟶ S`, whose sections over `𝟙 S` are
  `Fun(O₁, C₁)` and whose fiber over `s ∈ S` is `Fun((O_s)₁, C₁)`;
* `familyAlgProj p q : (familyAlg p q : SSet) ⟶ S`, whose sections over `𝟙 S` are
  `Alg_O(C)` and whose fiber over `s ∈ S` is `Alg_{O_s}(C)`.

We also construct the forgetful functor `familyForgetOne p q` over `S` between them and identify
its induced maps on global sections, vertex fibers, and restriction to vertices with the forgetful
functors `forgetOne` of [HA Proposition 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration fullSubcategory mem_fullSubcategory_obj_zero overMappingSpace
  overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open HigherToposTheory.CocartesianSliceExponentials (exponential postcompose postcomposeOver
  postcompose_hom transposeEquiv transposeEquiv_postcompose transposeEquiv_precompose)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration
  isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace
  sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction
  sectionSpacePostcompose sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.FamilyAlgebraFibrations

open FinitePointed (IsInert)

attribute [local instance] Over.cartesianMonoidalCategory

/-! ### General fiber/section comparison over a point -/

section PointSection

variable {X Y S K : SSet.{u}}

@[reassoc]
private theorem sectionSpacePostcompose_fst {p : X ⟶ S} {q : Y ⟶ S} (G : X ⟶ Y)
    (w : G ≫ q = p) (b : K ⟶ S) :
    sectionSpacePostcompose p q G w b ≫ pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint b) ≫ (ihom K).map G :=
  pullback.lift_fst _ _ _

private theorem sectionSpaceHomEquiv_postcompose {p : X ⟶ S} {q : Y ⟶ S} (G : X ⟶ Y)
    (w : G ≫ q = p) (b : K ⟶ S) {A : SSet.{u}} (f : A ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv q b A (f ≫ sectionSpacePostcompose p q G w b)).val =
      (sectionSpaceHomEquiv p b A f).val ≫ G := by
  change uncurry ((f ≫ sectionSpacePostcompose p q G w b) ≫ pullback.fst _ _) =
    uncurry (f ≫ pullback.fst _ _) ≫ G
  rw [Category.assoc, sectionSpacePostcompose_fst, ← Category.assoc, uncurry_natural_right]

/-- Sections over a constant map `SSet.const s : Δ[0] ⟶ S` are canonically isomorphic to the
strict fiber `pullback r (SSet.const s)`. -/
noncomputable def sectionSpaceConstIsoFiber (r : X ⟶ S) (s : S _⦋0⦌) :
    sectionSpace r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅
      pullback r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) where
  hom := pullback.lift
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (sectionSpaceHomEquiv r _ _ (𝟙 _)).val)
    (stdSimplex.isTerminalObj₀.from _)
    (by
      rw [Category.assoc, (sectionSpaceHomEquiv r _ _ (𝟙 _)).property, lift_fst_assoc,
        SSet.comp_const])
  inv := (sectionSpaceHomEquiv r _ _).symm
    ⟨snd Δ[0] _ ≫ pullback.fst r (SSet.const s), by
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv r _ _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc,
      whiskerLeft_snd, Category.assoc, pullback.lift_fst, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (sectionSpaceHomEquiv r _ _ (𝟙 _)).val]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, Category.id_comp]
      have h : (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (Δ[0] ◁ (sectionSpaceHomEquiv r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
              (pullback r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).symm
            ⟨snd Δ[0] _ ≫ pullback.fst r (SSet.const s), by
              rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
                SSet.comp_const]⟩)) ≫
            (sectionSpaceHomEquiv r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) _ (𝟙 _)).val =
          pullback.fst r (SSet.const s) := by
        rw [Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id,
          Equiv.apply_symm_apply, lift_snd_assoc, Category.id_comp]
      have hlift : ((sectionSpaceHomEquiv r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
              (pullback r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).symm
            ⟨snd Δ[0] _ ≫ pullback.fst r (SSet.const s), by
              rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
                SSet.comp_const]⟩) ≫
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (Δ[0] ◁ (sectionSpaceHomEquiv r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
              (pullback r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).symm
            ⟨snd Δ[0] _ ≫ pullback.fst r (SSet.const s), by
              rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
                SSet.comp_const]⟩) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      change _ ≫ (sectionSpaceHomEquiv r (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) _ (𝟙 _)).val = _
      rw [hlift]
      exact h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The isomorphism `sectionSpaceConstIsoFiber` is natural with respect to postcomposition over `S`. -/
@[reassoc]
theorem sectionSpaceConstIsoFiber_naturality {p : X ⟶ S} {q : Y ⟶ S} (G : X ⟶ Y)
    (w : G ≫ q = p) (s : S _⦋0⦌) :
    sectionSpacePostcompose p q G w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫
      (sectionSpaceConstIsoFiber q s).hom =
    (sectionSpaceConstIsoFiber p s).hom ≫
      pullback.lift (pullback.fst p (SSet.const s) ≫ G) (pullback.snd p (SSet.const s))
        (by rw [Category.assoc, w, pullback.condition]) := by
  apply pullback.hom_ext
  · dsimp only [sectionSpaceConstIsoFiber]
    rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      pullback.lift_fst_assoc, ← Category.assoc]
    have hcomp := sectionSpaceHomEquiv_postcompose G w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      (𝟙 (sectionSpace p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
    rw [Category.id_comp] at hcomp
    have hcomp2 : Δ[0] ◁ sectionSpacePostcompose p q G w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫
        (sectionSpaceHomEquiv q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) _ (𝟙 _)).val ≫ G := by
      rw [← sectionSpaceHomEquiv_comp_parameter, Category.comp_id, hcomp]
    have hlift : sectionSpacePostcompose p q G w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫
        lift (stdSimplex.isTerminalObj₀.from (sectionSpace q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
          (𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from (sectionSpace p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)))
          (𝟙 _) ≫
          Δ[0] ◁ sectionSpacePostcompose p q G w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hlift, Category.assoc, hcomp2, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end PointSection

/-! ### Basic projections, fibers over `⟨1⟩`, and the forgetful functor -/

/-- The object `⟨1⟩` of `N(Fin∗)`. -/
noncomputable abbrev oneObj : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj 1)

/-- The fiber over `⟨1⟩` of a simplicial set over `N(Fin∗)`. -/
noncomputable abbrev fiberOne {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  pullback r (SSet.const oneObj : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})

/-- The forgetful functor from algebras to functors on the fiber over `⟨1⟩`, matching `HASpec`. -/
@[expose] noncomputable def forgetOne {X C : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : C ⟶ FinitePointed.nerve.{u}) :
    (algebraSubcomplex p q : SSet.{u}) ⟶ (ihom (fiberOne p)).obj (fiberOne q) :=
  curry (pullback.lift
    ((pullback.fst p (SSet.const oneObj)) ▷ (algebraSubcomplex p q : SSet.{u}) ≫
      (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (algebraSubcomplex p q : SSet.{u})
        (algebraSubcomplex p q).ι).val)
    (fst (fiberOne p) (algebraSubcomplex p q : SSet.{u}) ≫ pullback.snd p (SSet.const oneObj))
    (by
      have h := (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q)
        (algebraSubcomplex p q : SSet.{u}) (algebraSubcomplex p q).ι).property
      change _ ≫ q = fst _ _ ≫ p at h
      rw [Category.assoc, h, ← Category.assoc, whiskerRight_fst, Category.assoc,
        pullback.condition, Category.assoc]))

section Setup

variable {S O C : SSet.{u}} (p : O ⟶ S ⊗ FinitePointed.nerve.{u}) (q : C ⟶ FinitePointed.nerve.{u})

/-- The projection of `O` to the base `S`. -/
noncomputable abbrev pBase : O ⟶ S := p ≫ fst S FinitePointed.nerve.{u}

/-- The projection of `O` to `N(Fin∗)`. -/
noncomputable abbrev pOperad : O ⟶ FinitePointed.nerve.{u} := p ≫ snd S FinitePointed.nerve.{u}

/-- The projection of `O₁` to `S`. -/
noncomputable abbrev pOne : fiberOne (pOperad p) ⟶ S :=
  pullback.fst (pOperad p) (SSet.const oneObj) ≫ pBase p

/-- The inclusion of a fiber `O_s` into `O`. -/
noncomputable abbrev incFiber (s : S _⦋0⦌) : familyFiber p s ⟶ O :=
  pullback.fst (pBase p) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)

/-- The inclusion `(O_s)₁ ⟶ O₁`. -/
@[expose] noncomputable def incFiberOne (s : S _⦋0⦌) :
    fiberOne (familyFiberMap p s) ⟶ fiberOne (pOperad p) :=
  pullback.lift (pullback.fst _ _ ≫ incFiber p s) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

/-- The canonical isomorphism `(O_s)₁ ≅ pullback (pOne p) (SSet.const s)`. -/
noncomputable def fiberOnePullbackIso (s : S _⦋0⦌) :
    fiberOne (familyFiberMap p s) ≅ pullback (pOne p) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) where
  hom := pullback.lift (incFiberOne p s) (stdSimplex.isTerminalObj₀.from _) (by
    rw [pOne, ← Category.assoc, incFiberOne, pullback.lift_fst, Category.assoc,
      pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  inv := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition]))
    (pullback.fst _ _ ≫ pullback.snd _ _)
    (by rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [incFiberOne]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [incFiberOne]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `O₁` is the pullback of `p : O ⟶ S ⊗ N(Fin∗)` along `S ⟶ S ⊗ N(Fin∗)` at `⟨1⟩`. -/
theorem isPullback_pOne : IsPullback (pullback.fst (pOperad p) (SSet.const oneObj)) (pOne p) p
    (lift (𝟙 S) (SSet.const oneObj)) := by
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift s.fst (stdSimplex.isTerminalObj₀.from _) ?_)
    (fun s ↦ pullback.lift_fst _ _ _) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, lift_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, lift_snd, SSet.comp_const, pullback.condition,
      SSet.comp_const]
  · have h := congrArg (· ≫ snd S FinitePointed.nerve.{u}) s.condition
    simpa only [Category.assoc, lift_snd, SSet.comp_const] using h
  · have h := congrArg (· ≫ fst S FinitePointed.nerve.{u}) s.condition
    simpa only [pOne, pullback.lift_fst_assoc, Category.assoc, lift_fst, Category.comp_id] using h
  · exact pullback.hom_ext (hm.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The canonical pullback identifying `pullback r (fst S A)` with `X ⊗ A`. -/
theorem isPullback_prod_fst {X : SSet.{u}} (r : X ⟶ S) (A : SSet.{u}) :
    IsPullback (fst X A) (r ▷ A) r (fst S A) := by
  refine ⟨⟨(whiskerRight_fst r A).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ lift c.fst (c.snd ≫ snd S A)) (fun c ↦ lift_fst _ _) (fun c ↦ ?_)
    fun c m hm hm' ↦ ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, c.condition]
    · simp
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]; exact hm
    · rw [lift_snd, ← hm', Category.assoc, whiskerRight_snd]

/-- The projection `pBase p : O ⟶ S` is a categorical fibration. -/
theorem isCategoricalFibration_pBase (hp : IsCategoricalFibration p) :
    IsCategoricalFibration (pBase p) := by
  rw [isCategoricalFibration_iff_categoricalFibrations] at hp ⊢
  refine SSet.categoricalFibrations.comp_mem _ _ hp ?_
  have hterm : IsCocartesianFibration (terminalIsTerminal.from FinitePointed.nerve.{u}) :=
    (HigherToposTheory.isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  have hpb : IsPullback (snd S FinitePointed.nerve.{u}) (fst S FinitePointed.nerve.{u})
      (terminalIsTerminal.from FinitePointed.nerve.{u}) (terminalIsTerminal.from S) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct S FinitePointed.nerve.{u})
      terminalIsTerminal).flip
  exact (isCategoricalFibration_iff_categoricalFibrations _).1
    (HigherToposTheory.isCocartesianFibration_of_isPullback hpb hterm).isCategoricalFibration

/-- Over a Kan complex `S`, `pBase p : O ⟶ S` is a Cartesian fibration. -/
theorem isCartesianFibration_pBase [S.KanComplex] (hp : IsCategoricalFibration p) :
    IsCartesianFibration (pBase p) :=
  HigherToposTheory.isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2
    ((isCategoricalFibration_iff_categoricalFibrations _).1 (isCategoricalFibration_pBase p hp))

/-- The projection `pOne p : O₁ ⟶ S` is a categorical fibration. -/
theorem isCategoricalFibration_pOne (hp : IsCategoricalFibration p) :
    IsCategoricalFibration (pOne p) := by
  rw [isCategoricalFibration_iff_categoricalFibrations] at hp ⊢
  exact SSet.categoricalFibrations.of_isPullback (isPullback_pOne p) hp

/-- Over a Kan complex `S`, `pOne p : O₁ ⟶ S` is a Cartesian fibration. -/
theorem isCartesianFibration_pOne [S.KanComplex] (hp : IsCategoricalFibration p) :
    IsCartesianFibration (pOne p) :=
  HigherToposTheory.isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2
    ((isCategoricalFibration_iff_categoricalFibrations _).1 (isCategoricalFibration_pOne p hp))

/-- The fiber `C₁` of a coCartesian fibration `q : C ⟶ N(Fin∗)` is a quasicategory. -/
theorem quasicategory_fiberOne (hq : IsCocartesianFibration q) :
    (fiberOne q).Quasicategory := by
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.isCategoricalFibration
  have : InnerFibration (pullback.snd q (SSet.const oneObj : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) :=
    (innerFibration_iff _).2
      (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback q (SSet.const oneObj : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))
        (mem_innerFibrations q))
  exact quasicategory_of_innerFibration
    (pullback.snd q (SSet.const oneObj : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))

/-! ### The fibration `Fun_S(O₁, C₁) ⟶ S` -/

/-- The slice exponential object `Fun_S(O₁, C₁)` over `S`. -/
noncomputable abbrev familyFunObj : Over S :=
  exponential (pOne p) (fiberOne q)

/-- The projection `Fun_S(O₁, C₁) ⟶ S`. -/
noncomputable abbrev familyFunProj : (familyFunObj p q).left ⟶ S :=
  (familyFunObj p q).hom

/-- `familyFunProj p q` is a coCartesian fibration. -/
theorem isCocartesianFibration_familyFunProj [S.KanComplex]
    (hp : IsCategoricalFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (familyFunProj p q) := by
  have : (fiberOne q).Quasicategory := quasicategory_fiberOne q hq
  have hterm : IsCocartesianFibration (terminal.from (fiberOne q)) :=
    (HigherToposTheory.isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  have hprod : IsCocartesianFibration (prod.fst : S ⨯ fiberOne q ⟶ S) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback
      (IsPullback.of_hasBinaryProduct' S (fiberOne q)).flip hterm
  have hstar : IsCocartesianFibration ((Over.star S).obj (fiberOne q)).hom := by
    have ht : ((Over.star S).obj (fiberOne q)).hom = (prod.fst : S ⨯ fiberOne q ⟶ S) :=
      Over.star_obj_hom S (fiberOne q)
    rw [ht]
    exact hprod
  exact HigherToposTheory.RelativeSliceExponentials.isCocartesianFibration_exponential
    (isCartesianFibration_pOne p hp) hstar

/-- `familyFunProj p q` is a categorical fibration. -/
theorem isCategoricalFibration_familyFunProj [S.KanComplex]
    (hp : IsCategoricalFibration p) (hq : IsCocartesianFibration q) :
    IsCategoricalFibration (familyFunProj p q) :=
  (isCocartesianFibration_familyFunProj p q hp hq).isCategoricalFibration

/-- Helper: given any `A`, a map `A ⟶ sectionSpace (familyFunProj p q) (𝟙 S)` corresponds to a
map `fiberOne (pOperad p) ⊗ A ⟶ fiberOne q`. -/
noncomputable def familyFunGlobalSectionsHomEquiv (A : SSet.{u}) :
    (A ⟶ sectionSpace (familyFunProj p q) (𝟙 S)) ≃
      (A ⟶ (ihom (fiberOne (pOperad p))).obj (fiberOne q)) :=
  { toFun := fun f ↦
      let g := sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A f
      let gOver : Over.mk (fst S A) ⟶ familyFunObj p q :=
        Over.homMk g.val (by simpa using g.property)
      let pbIso := (isPullback_prod_fst (pOne p) A).isoPullback
      curry (pbIso.hom ≫ transposeEquiv (pOne p) (fst S A) (fiberOne q) gOver)
    invFun := fun h ↦
      let pbIso := (isPullback_prod_fst (pOne p) A).isoPullback
      let gOver := (transposeEquiv (pOne p) (fst S A) (fiberOne q)).symm (pbIso.inv ≫ uncurry h)
      (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A).symm
        ⟨gOver.left, by simp⟩
    left_inv := fun f ↦ by
      apply (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A).injective
      apply Subtype.ext
      simp only [Equiv.apply_symm_apply, uncurry_curry, Iso.inv_hom_id_assoc]
      exact congrArg CommaMorphism.left
        ((transposeEquiv (pOne p) (fst S A) (fiberOne q)).symm_apply_apply _)
    right_inv := fun h ↦ by
      apply uncurry_injective
      rw [uncurry_curry]
      let pbIso := (isPullback_prod_fst (pOne p) A).isoPullback
      let gOver := (transposeEquiv (pOne p) (fst S A) (fiberOne q)).symm (pbIso.inv ≫ uncurry h)
      let hsec : A ⟶ sectionSpace (familyFunProj p q) (𝟙 S) :=
        (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A).symm ⟨gOver.left, by simp⟩
      have h1 : Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A hsec).val
          (by simpa using (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A hsec).property) =
          gOver := by
        apply Over.OverMorphism.ext
        change (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A hsec).val = gOver.left
        simp only [hsec, Equiv.apply_symm_apply]
      change pbIso.hom ≫ transposeEquiv (pOne p) (fst S A) (fiberOne q)
        (Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A hsec).val _) = uncurry h
      rw [h1]
      simp only [gOver, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc] }

/-- Naturality of `familyFunGlobalSectionsHomEquiv` in `A`. -/
theorem familyFunGlobalSectionsHomEquiv_natural {A B : SSet.{u}} (k : A ⟶ B)
    (f : B ⟶ sectionSpace (familyFunProj p q) (𝟙 S)) :
    familyFunGlobalSectionsHomEquiv p q A (k ≫ f) =
      k ≫ familyFunGlobalSectionsHomEquiv p q B f := by
  apply uncurry_injective
  rw [uncurry_natural_left]
  simp only [familyFunGlobalSectionsHomEquiv, Equiv.coe_fn_mk, uncurry_curry]
  let i : Over.mk (fst S A) ⟶ Over.mk (fst S B) := Over.homMk (S ◁ k) (whiskerLeft_fst S k)
  have hfg : Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A (k ≫ f)).val
      (by simpa using (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A (k ≫ f)).property) =
      i ≫ Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) B f).val
        (by simpa using (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) B f).property) := by
    apply Over.OverMorphism.ext
    simpa [i] using sectionSpaceHomEquiv_comp_parameter (familyFunProj p q) (𝟙 S) f k
  rw [hfg, transposeEquiv_precompose, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Over.whiskerLeft_left_fst]
    dsimp only [Over.mk_hom]
    rw [IsPullback.isoPullback_hom_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
    exact (whiskerLeft_fst _ _).symm
  · rw [Category.assoc, Over.whiskerLeft_left_snd]
    dsimp only [Over.mk_hom, i, Over.homMk_left]
    rw [IsPullback.isoPullback_hom_snd_assoc, Category.assoc, IsPullback.isoPullback_hom_snd]
    exact whisker_exchange (pOne p) k

/-- Global sections of `familyFunProj p q` are canonically isomorphic to `Fun(O₁, C₁)`. -/
noncomputable def familyFunGlobalSectionsIso :
    sectionSpace (familyFunProj p q) (𝟙 S) ≅ (ihom (fiberOne (pOperad p))).obj (fiberOne q) where
  hom := familyFunGlobalSectionsHomEquiv p q _ (𝟙 _)
  inv := (familyFunGlobalSectionsHomEquiv p q _).symm (𝟙 _)
  hom_inv_id := by
    apply (familyFunGlobalSectionsHomEquiv p q _).injective
    rw [familyFunGlobalSectionsHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← familyFunGlobalSectionsHomEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Pullback identifying `pullback (pOne p) (fst Δ[0] A ≫ b)` with `(O_s)₁ ⊗ A` when
`b = SSet.const s`. -/
theorem isPullback_fiberOne_const {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) (A : SSet.{u}) :
    IsPullback (fst (fiberOne (familyFiberMap p s)) A ≫ incFiberOne p s)
      (stdSimplex.isTerminalObj₀.from (fiberOne (familyFiberMap p s)) ▷ A)
      (pOne p) (fst Δ[0] A ≫ b) := by
  subst hb
  refine ⟨⟨by
    simp only [Category.assoc, pOne, incFiberOne, pullback.lift_fst_assoc, pullback.condition,
      SSet.comp_const]⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ lift (pullback.lift c.fst (stdSimplex.isTerminalObj₀.from _)
          (calc c.fst ≫ pOne p = c.snd ≫ fst Δ[0] A ≫ SSet.const s := c.condition
            _ = stdSimplex.isTerminalObj₀.from c.pt ≫ SSet.const s := by
              simp only [SSet.comp_const]) ≫
          (fiberOnePullbackIso p s).inv)
        (c.snd ≫ snd Δ[0] A))
      (fun c ↦ ?_) (fun c ↦ ?_) fun c m hm hm' ↦ ?_⟩⟩
  · rw [← Category.assoc, lift_fst, Category.assoc]
    have hinv : (fiberOnePullbackIso p s).inv ≫ incFiberOne p s =
        pullback.fst (pOne p) (SSet.const s) := by
      have hhom : (fiberOnePullbackIso p s).hom ≫ pullback.fst (pOne p) (SSet.const s) =
          incFiberOne p s := pullback.lift_fst _ _ _
      rw [← hhom, Iso.inv_hom_id_assoc]
    rw [hinv, pullback.lift_fst]
  · apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have := congrArg (· ≫ pullback.fst (pOperad p) (SSet.const oneObj)) hm
          simpa [fiberOnePullbackIso, incFiberOne] using this
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [lift_snd, ← hm', Category.assoc, whiskerRight_snd]

/-- Sections of `familyFunProj p q` over `b = SSet.const s` correspond to `Fun((O_s)₁, C₁)`. -/
noncomputable def familyFunPointSectionsHomEquiv {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) (A : SSet.{u}) :
    (A ⟶ sectionSpace (familyFunProj p q) b) ≃
      (A ⟶ (ihom (fiberOne (familyFiberMap p s))).obj (fiberOne q)) :=
  { toFun := fun f ↦
      let g := sectionSpaceHomEquiv (familyFunProj p q) b A f
      let gOver : Over.mk (fst Δ[0] A ≫ b) ⟶ familyFunObj p q :=
        Over.homMk g.val g.property
      let pbIso := (isPullback_fiberOne_const p hb A).isoPullback
      curry (pbIso.hom ≫ transposeEquiv (pOne p) (fst Δ[0] A ≫ b) (fiberOne q) gOver)
    invFun := fun h ↦
      let pbIso := (isPullback_fiberOne_const p hb A).isoPullback
      let gOver := (transposeEquiv (pOne p) (fst Δ[0] A ≫ b) (fiberOne q)).symm
        (pbIso.inv ≫ uncurry h)
      (sectionSpaceHomEquiv (familyFunProj p q) b A).symm ⟨gOver.left, Over.w gOver⟩
    left_inv := fun f ↦ by
      apply (sectionSpaceHomEquiv (familyFunProj p q) b A).injective
      apply Subtype.ext
      simp only [Equiv.apply_symm_apply, uncurry_curry, Iso.inv_hom_id_assoc]
      exact congrArg CommaMorphism.left
        ((transposeEquiv (pOne p) (fst Δ[0] A ≫ b) (fiberOne q)).symm_apply_apply _)
    right_inv := fun h ↦ by
      apply uncurry_injective
      rw [uncurry_curry]
      let pbIso := (isPullback_fiberOne_const p hb A).isoPullback
      let gOver := (transposeEquiv (pOne p) (fst Δ[0] A ≫ b) (fiberOne q)).symm
        (pbIso.inv ≫ uncurry h)
      let hsec : A ⟶ sectionSpace (familyFunProj p q) b :=
        (sectionSpaceHomEquiv (familyFunProj p q) b A).symm ⟨gOver.left, Over.w gOver⟩
      have h1 : Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) b A hsec).val
          (sectionSpaceHomEquiv (familyFunProj p q) b A hsec).property = gOver := by
        apply Over.OverMorphism.ext
        change (sectionSpaceHomEquiv (familyFunProj p q) b A hsec).val = gOver.left
        simp only [hsec, Equiv.apply_symm_apply]
      change pbIso.hom ≫ transposeEquiv (pOne p) (fst Δ[0] A ≫ b) (fiberOne q)
        (Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) b A hsec).val _) = uncurry h
      rw [h1]
      simp only [gOver, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc] }

/-- Naturality of `familyFunPointSectionsHomEquiv` in `A`. -/
theorem familyFunPointSectionsHomEquiv_natural {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) {A B : SSet.{u}} (k : A ⟶ B)
    (f : B ⟶ sectionSpace (familyFunProj p q) b) :
    familyFunPointSectionsHomEquiv p q hb A (k ≫ f) =
      k ≫ familyFunPointSectionsHomEquiv p q hb B f := by
  apply uncurry_injective
  rw [uncurry_natural_left]
  simp only [familyFunPointSectionsHomEquiv, Equiv.coe_fn_mk, uncurry_curry]
  let i : Over.mk (fst Δ[0] A ≫ b) ⟶ Over.mk (fst Δ[0] B ≫ b) :=
    Over.homMk (Δ[0] ◁ k) (by dsimp only [Over.mk_hom]; rw [whiskerLeft_fst_assoc])
  have hfg : Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) b A (k ≫ f)).val
      (sectionSpaceHomEquiv (familyFunProj p q) b A (k ≫ f)).property =
      i ≫ Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) b B f).val
        (sectionSpaceHomEquiv (familyFunProj p q) b B f).property := by
    apply Over.OverMorphism.ext
    simpa [i] using sectionSpaceHomEquiv_comp_parameter (familyFunProj p q) b f k
  rw [hfg, transposeEquiv_precompose, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Over.whiskerLeft_left_fst]
    dsimp only [Over.mk_hom]
    rw [IsPullback.isoPullback_hom_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
      whiskerLeft_fst_assoc]
  · rw [Category.assoc, Over.whiskerLeft_left_snd]
    dsimp only [Over.mk_hom, i, Over.homMk_left]
    rw [IsPullback.isoPullback_hom_snd_assoc, Category.assoc, IsPullback.isoPullback_hom_snd]
    exact whisker_exchange (stdSimplex.isTerminalObj₀.from _) k

/-- Sections of `familyFunProj p q` over `b = SSet.const s` are canonically isomorphic to
`Fun((O_s)₁, C₁)`. -/
noncomputable def familyFunPointSectionsIso {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) :
    sectionSpace (familyFunProj p q) b ≅
      (ihom (fiberOne (familyFiberMap p s))).obj (fiberOne q) where
  hom := familyFunPointSectionsHomEquiv p q hb _ (𝟙 _)
  inv := (familyFunPointSectionsHomEquiv p q hb _).symm (𝟙 _)
  hom_inv_id := by
    apply (familyFunPointSectionsHomEquiv p q hb _).injective
    rw [familyFunPointSectionsHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← familyFunPointSectionsHomEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Restriction of global sections of `familyFunProj p q` to a vertex `s` agrees with
precomposition by `incFiberOne p s`. -/
theorem familyFunRestriction_comp_iso (s : S _⦋0⦌) :
    sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyFunProj p q) (𝟙 S) ≫
      (familyFunPointSectionsIso p q (Category.comp_id (SSet.const s))).hom =
    (familyFunGlobalSectionsIso p q).hom ≫ (pre (incFiberOne p s)).app (fiberOne q) := by
  let X := sectionSpace (familyFunProj p q) (𝟙 S)
  let r := sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyFunProj p q) (𝟙 S)
  rw [show r ≫ (familyFunPointSectionsIso p q (Category.comp_id (SSet.const s))).hom =
      familyFunPointSectionsHomEquiv p q (Category.comp_id (SSet.const s)) X r by
    simpa [familyFunPointSectionsIso] using
      (familyFunPointSectionsHomEquiv_natural p q (Category.comp_id (SSet.const s)) r (𝟙 _)).symm]
  apply uncurry_injective
  simp only [familyFunPointSectionsHomEquiv, familyFunGlobalSectionsIso,
    familyFunGlobalSectionsHomEquiv, Equiv.coe_fn_mk, uncurry_curry, uncurry_pre_app]
  let i : Over.mk (fst Δ[0] X ≫ (SSet.const s ≫ 𝟙 S)) ⟶ Over.mk (fst S X) :=
    Over.homMk ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ X)
      (by dsimp only [Over.mk_hom]; rw [whiskerRight_fst, Category.comp_id])
  have hr : Over.homMk
      (sectionSpaceHomEquiv (familyFunProj p q) (SSet.const s ≫ 𝟙 S) X r).val
      (sectionSpaceHomEquiv (familyFunProj p q) (SSet.const s ≫ 𝟙 S) X r).property =
      i ≫ Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) X (𝟙 X)).val
        (by simpa using (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) X (𝟙 X)).property) := by
    apply Over.OverMorphism.ext
    simpa [i, r] using sectionSpaceHomEquiv_comp_restriction (familyFunProj p q) (𝟙 S)
      (SSet.const s) (𝟙 X)
  rw [hr, transposeEquiv_precompose]
  have hmid : (isPullback_fiberOne_const p (Category.comp_id (SSet.const s)) X).isoPullback.hom ≫
      (Over.mk (pOne p) ◁ i).left =
      incFiberOne p s ▷ X ≫ (isPullback_prod_fst (pOne p) X).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Over.whiskerLeft_left_fst]
      dsimp only [Over.mk_hom]
      rw [IsPullback.isoPullback_hom_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (whiskerRight_fst _ _).symm
    · rw [Category.assoc, Over.whiskerLeft_left_snd]
      dsimp only [Over.mk_hom, i, Over.homMk_left]
      rw [IsPullback.isoPullback_hom_snd_assoc, Category.assoc, IsPullback.isoPullback_hom_snd]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, Over.homMk_left, whiskerRight_fst, pOne, incFiberOne,
          pullback.lift_fst_assoc, pullback.condition, SSet.comp_const, whiskerRight_fst_assoc]
      · simp
  calc (isPullback_fiberOne_const p (Category.comp_id (SSet.const s)) X).isoPullback.hom ≫
      (Over.mk (pOne p) ◁ i).left ≫
        transposeEquiv (pOne p) (fst S X) (fiberOne q)
          (Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) X (𝟙 X)).val _)
      = ((isPullback_fiberOne_const p (Category.comp_id (SSet.const s)) X).isoPullback.hom ≫
          (Over.mk (pOne p) ◁ i).left) ≫
        transposeEquiv (pOne p) (fst S X) (fiberOne q)
          (Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) X (𝟙 X)).val _) :=
        (Category.assoc _ _ _).symm
    _ = (incFiberOne p s ▷ X ≫ (isPullback_prod_fst (pOne p) X).isoPullback.hom) ≫
        transposeEquiv (pOne p) (fst S X) (fiberOne q)
          (Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) X (𝟙 X)).val _) :=
        congrArg (· ≫ _) hmid
    _ = _ := Category.assoc _ _ _

/-! ### The fibration `Maps_S(O, C) ⟶ S` -/

/-- The canonical section of `exponential (pBase p) N(Fin∗) ⟶ S` determined by `pOperad p`. -/
noncomputable def operadBaseSectionOver :
    Over.mk (𝟙 S) ⟶ exponential (pBase p) FinitePointed.nerve.{u} :=
  (transposeEquiv (pBase p) (𝟙 S) FinitePointed.nerve.{u}).symm
    (pullback.fst (pBase p) (𝟙 S) ≫ pOperad p)

/-- The underlying simplicial map of `operadBaseSectionOver`. -/
noncomputable abbrev operadBaseSection :
    S ⟶ (exponential (pBase p) FinitePointed.nerve.{u}).left :=
  (operadBaseSectionOver p).left

theorem operadBaseSection_hom :
    operadBaseSection p ≫ (exponential (pBase p) FinitePointed.nerve.{u}).hom = 𝟙 S :=
  Over.w (operadBaseSectionOver p)

/-- The total space of the fibration of maps `O_s ⟶ C` over `N(Fin∗)`. -/
noncomputable abbrev familyMaps : SSet.{u} :=
  pullback (postcompose (pBase p) q) (operadBaseSection p)

/-- The projection `familyMaps p q ⟶ S`. -/
noncomputable abbrev familyMapsProj : familyMaps p q ⟶ S :=
  pullback.snd (postcompose (pBase p) q) (operadBaseSection p)

/-- `familyMapsProj p q` is a coCartesian fibration. -/
theorem isCocartesianFibration_familyMapsProj [S.KanComplex]
    (hp : IsCategoricalFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (familyMapsProj p q) :=
  HigherToposTheory.isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (postcompose (pBase p) q) (operadBaseSection p))
    (HigherToposTheory.CocartesianSliceExponentials.isCocartesianFibration_postcompose
      (pBase p) q (isCartesianFibration_pBase p hp) hq)

/-- `familyMapsProj p q` is a categorical fibration. -/
theorem isCategoricalFibration_familyMapsProj [S.KanComplex]
    (hp : IsCategoricalFibration p) (hq : IsCocartesianFibration q) :
    IsCategoricalFibration (familyMapsProj p q) :=
  (isCocartesianFibration_familyMapsProj p q hp hq).isCategoricalFibration

private theorem familyMapsLift_cond {K : SSet.{u}} (b : K ⟶ S) (F : pullback (pBase p) b ⟶ C)
    (hF : F ≫ q = pullback.fst (pBase p) b ≫ pOperad p) :
    ((transposeEquiv (pBase p) b C).symm F).left ≫ postcompose (pBase p) q =
      b ≫ operadBaseSection p := by
  let fOver : Over.mk b ⟶ exponential (pBase p) C := (transposeEquiv (pBase p) b C).symm F
  let bOver : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (Category.comp_id b)
  have hcomp : fOver ≫ postcomposeOver (pBase p) q = bOver ≫ operadBaseSectionOver p := by
    apply (transposeEquiv (pBase p) b FinitePointed.nerve.{u}).injective
    rw [transposeEquiv_postcompose, transposeEquiv_precompose, operadBaseSectionOver,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
    have hfst : (Over.mk (pBase p) ◁ bOver).left ≫ pullback.fst (pBase p) (𝟙 S) =
        pullback.fst (pBase p) b := Over.whiskerLeft_left_fst bOver
    rw [← Category.assoc _ (pullback.fst (pBase p) (𝟙 S)), hfst]
  exact congrArg CommaMorphism.left hcomp

/-- Universal property of `familyMaps p q`: maps `K ⟶ familyMaps p q` over `b : K ⟶ S`
correspond to maps `pullback (pBase p) b ⟶ C` over `N(Fin∗)`. -/
noncomputable def familyMapsHomEquiv {K : SSet.{u}} (b : K ⟶ S) :
    {f : K ⟶ familyMaps p q // f ≫ familyMapsProj p q = b} ≃
      {F : pullback (pBase p) b ⟶ C // F ≫ q = pullback.fst (pBase p) b ≫ pOperad p} where
  toFun := fun ⟨f, hf⟩ ↦
    let fOver : Over.mk b ⟶ exponential (pBase p) C :=
      Over.homMk (f ≫ pullback.fst _ _) (by
        rw [Category.assoc, ← postcompose_hom (pBase p) q, pullback.condition_assoc,
          operadBaseSection_hom, Category.comp_id, hf]
        rfl)
    ⟨transposeEquiv (pBase p) b C fOver, by
      rw [← transposeEquiv_postcompose]
      let bOver : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (Category.comp_id b)
      have heq : fOver ≫ postcomposeOver (pBase p) q = bOver ≫ operadBaseSectionOver p := by
        apply Over.OverMorphism.ext
        simpa [fOver, bOver, postcompose] using
          (Category.assoc f (pullback.fst _ _) (postcompose (pBase p) q)).trans
            (by rw [pullback.condition, ← Category.assoc, hf])
      rw [heq, transposeEquiv_precompose, operadBaseSectionOver, Equiv.apply_symm_apply,
        ← Category.assoc]
      have hfst : (Over.mk (pBase p) ◁ bOver).left ≫ pullback.fst (pBase p) (𝟙 S) =
          pullback.fst (pBase p) b := Over.whiskerLeft_left_fst bOver
      rw [hfst]⟩
  invFun := fun ⟨F, hF⟩ ↦
    ⟨pullback.lift ((transposeEquiv (pBase p) b C).symm F).left b
        (familyMapsLift_cond p q b F hF),
      pullback.lift_snd _ _ _⟩
  left_inv := fun ⟨f, hf⟩ ↦ by
    apply Subtype.ext
    dsimp only
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact congrArg CommaMorphism.left ((transposeEquiv (pBase p) b C).symm_apply_apply _)
    · rw [pullback.lift_snd, hf]
  right_inv := fun ⟨F, hF⟩ ↦ by
    apply Subtype.ext
    dsimp only
    let fOver : Over.mk b ⟶ exponential (pBase p) C := (transposeEquiv (pBase p) b C).symm F
    let g := pullback.lift fOver.left b (familyMapsLift_cond p q b F hF)
    have heq : (Over.homMk (g ≫ pullback.fst _ _) (by
        have h1 : g ≫ pullback.fst (postcompose (pBase p) q) (operadBaseSection p) = fOver.left :=
          pullback.lift_fst _ _ _
        change (g ≫ pullback.fst (postcompose (pBase p) q) (operadBaseSection p)) ≫
          (exponential (pBase p) C).hom = b
        rw [h1]
        exact Over.w fOver) :
        Over.mk b ⟶ exponential (pBase p) C) = fOver := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    exact (congrArg (transposeEquiv (pBase p) b C) heq).trans (Equiv.apply_symm_apply _ F)

/-- Naturality of `familyMapsHomEquiv` with respect to precomposition in the base. -/
theorem familyMapsHomEquiv_precomp {K L : SSet.{u}} {b : K ⟶ S} {c : L ⟶ S}
    (i : K ⟶ L) (hi : i ≫ c = b) (f : L ⟶ familyMaps p q) (hf : f ≫ familyMapsProj p q = c) :
    (familyMapsHomEquiv p q b ⟨i ≫ f, by rw [Category.assoc, hf, hi]⟩).val =
      pullback.map (pBase p) b (pBase p) c (𝟙 O) i (𝟙 S) (by simp) (by simpa using hi.symm) ≫
        (familyMapsHomEquiv p q c ⟨f, hf⟩).val := by
  let iOver : Over.mk b ⟶ Over.mk c := Over.homMk i hi
  let fOver : Over.mk c ⟶ exponential (pBase p) C :=
    Over.homMk (f ≫ pullback.fst _ _) (by
      rw [Category.assoc, ← postcompose_hom (pBase p) q, pullback.condition_assoc,
        operadBaseSection_hom, Category.comp_id, hf]; rfl)
  let ifOver : Over.mk b ⟶ exponential (pBase p) C :=
    Over.homMk ((i ≫ f) ≫ pullback.fst _ _) (by
      rw [Category.assoc, ← postcompose_hom (pBase p) q, pullback.condition_assoc,
        operadBaseSection_hom, Category.comp_id, Category.assoc, hf, hi]; rfl)
  have h1 : ifOver = iOver ≫ fOver := by
    apply Over.OverMorphism.ext
    simp [ifOver, iOver, fOver]
  change transposeEquiv (pBase p) b C ifOver = _ ≫ transposeEquiv (pBase p) c C fOver
  rw [h1, transposeEquiv_precompose]
  congr 1

/-- Global sections of `familyMapsProj p q` correspond to `overMappingSpace (Over.mk pN) (Over.mk q)`. -/
noncomputable def familyMapsGlobalSectionsHomEquiv (A : SSet.{u}) :
    (A ⟶ sectionSpace (familyMapsProj p q) (𝟙 S)) ≃
      (A ⟶ overMappingSpace (Over.mk (pOperad p)) (Over.mk q)) :=
  { toFun := fun f ↦
      let g := sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A f
      let F := familyMapsHomEquiv p q (fst S A) ⟨g.val, by simpa using g.property⟩
      let pbIso := (isPullback_prod_fst (pBase p) A).isoPullback
      (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A).symm
        ⟨pbIso.hom ≫ F.val, by
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [Category.assoc, F.property, ← Category.assoc]
          have : pbIso.hom ≫ pullback.fst (pBase p) (fst S A) = fst O A :=
            (isPullback_prod_fst (pBase p) A).isoPullback_hom_fst
          rw [this]⟩
    invFun := fun h ↦
      let H := overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A h
      let pbIso := (isPullback_prod_fst (pBase p) A).isoPullback
      let g := (familyMapsHomEquiv p q (fst S A)).symm ⟨pbIso.inv ≫ H.val, by
        rw [Category.assoc]
        have hH : H.val ≫ q = fst O A ≫ pOperad p := H.property
        rw [hH, ← Category.assoc]
        have : pbIso.inv ≫ fst O A = pullback.fst (pBase p) (fst S A) := by
          rw [← (isPullback_prod_fst (pBase p) A).isoPullback_hom_fst, Iso.inv_hom_id_assoc]
        rw [this]⟩
      (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A).symm ⟨g.val, by simpa using g.property⟩
    left_inv := fun f ↦ by
      apply (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A).injective
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      let g := sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A f
      let F := familyMapsHomEquiv p q (fst S A) ⟨g.val, by simpa using g.property⟩
      let pbIso := (isPullback_prod_fst (pBase p) A).isoPullback
      have hsub : (⟨pbIso.inv ≫ (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A
          ((overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A).symm
            ⟨pbIso.hom ≫ F.val, by
              dsimp only [Over.mk_left, Over.mk_hom]
              rw [Category.assoc, F.property, ← Category.assoc,
                (isPullback_prod_fst (pBase p) A).isoPullback_hom_fst]⟩)).val, by
            rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]; exact F.property⟩ :
          {K : pullback (pBase p) (fst S A) ⟶ C // K ≫ q = pullback.fst _ _ ≫ pOperad p}) = F := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      exact (congrArg (fun u ↦ ((familyMapsHomEquiv p q (fst S A)).symm u).val) hsub).trans
        (congrArg Subtype.val ((familyMapsHomEquiv p q (fst S A)).symm_apply_apply _))
    right_inv := fun h ↦ by
      apply (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A).injective
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      let H := overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A h
      let pbIso := (isPullback_prod_fst (pBase p) A).isoPullback
      let u : {K : pullback (pBase p) (fst S A) ⟶ C // K ≫ q = pullback.fst _ _ ≫ pOperad p} :=
        ⟨pbIso.inv ≫ H.val, by
          rw [Category.assoc]
          have hH : H.val ≫ q = fst O A ≫ pOperad p := H.property
          rw [hH, ← Category.assoc]
          have : pbIso.inv ≫ fst O A = pullback.fst (pBase p) (fst S A) := by
            rw [← (isPullback_prod_fst (pBase p) A).isoPullback_hom_fst, Iso.inv_hom_id_assoc]
          rw [this]⟩
      let g := (familyMapsHomEquiv p q (fst S A)).symm u
      have hsub : (⟨(sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A
          ((sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A).symm
            ⟨g.val, by simpa using g.property⟩)).val, by
            rw [Equiv.apply_symm_apply]; exact g.property⟩ :
          {k : S ⊗ A ⟶ familyMaps p q // k ≫ familyMapsProj p q = fst S A}) = g := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
      change pbIso.hom ≫ (familyMapsHomEquiv p q (fst S A) _).val = H.val
      rw [hsub]
      simp only [g, Equiv.apply_symm_apply, u, Iso.hom_inv_id_assoc] }

theorem familyMapsGlobalSectionsHomEquiv_natural {A B : SSet.{u}} (k : A ⟶ B)
    (f : B ⟶ sectionSpace (familyMapsProj p q) (𝟙 S)) :
    familyMapsGlobalSectionsHomEquiv p q A (k ≫ f) =
      k ≫ familyMapsGlobalSectionsHomEquiv p q B f := by
  apply (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A).injective
  apply Subtype.ext
  have h1 : (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A
      (k ≫ familyMapsGlobalSectionsHomEquiv p q B f)).val =
      O ◁ k ≫ (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) B
        (familyMapsGlobalSectionsHomEquiv p q B f)).val :=
    sectionSpaceHomEquiv_comp_parameter q (pOperad p) (familyMapsGlobalSectionsHomEquiv p q B f) k
  rw [h1]
  simp only [familyMapsGlobalSectionsHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have h2 : (⟨(sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A (k ≫ f)).val,
        by simpa using (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A (k ≫ f)).property⟩ :
      {g : S ⊗ A ⟶ familyMaps p q // g ≫ familyMapsProj p q = fst S A}) =
      ⟨S ◁ k ≫ (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) B f).val, by
        rw [Category.assoc, (sectionSpaceHomEquiv _ _ _ _).property, Category.comp_id,
          whiskerLeft_fst]⟩ := by
    apply Subtype.ext
    exact sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) (𝟙 S) f k
  have h2' := congrArg (fun u ↦ (familyMapsHomEquiv p q (fst S A) u).val) h2
  rw [h2', familyMapsHomEquiv_precomp p q (S ◁ k) (whiskerLeft_fst S k)
    (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) B f).val
    (by simpa using (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) B f).property)]
  have hmid : (isPullback_prod_fst (pBase p) A).isoPullback.hom ≫
      pullback.map (pBase p) (fst S A) (pBase p) (fst S B) (𝟙 O) (S ◁ k) (𝟙 S)
        (by simp) (by simp) =
      O ◁ k ≫ (isPullback_prod_fst (pBase p) B).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst,
        Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (whiskerLeft_fst _ _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd_assoc]
      exact whisker_exchange (pBase p) k
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans (Category.assoc _ _ _))

/-- Global sections of `familyMapsProj p q` are isomorphic to
`overMappingSpace (Over.mk (pOperad p)) (Over.mk q)`. -/
noncomputable def familyMapsGlobalSectionsIso :
    sectionSpace (familyMapsProj p q) (𝟙 S) ≅
      overMappingSpace (Over.mk (pOperad p)) (Over.mk q) where
  hom := familyMapsGlobalSectionsHomEquiv p q _ (𝟙 _)
  inv := (familyMapsGlobalSectionsHomEquiv p q _).symm (𝟙 _)
  hom_inv_id := by
    apply (familyMapsGlobalSectionsHomEquiv p q _).injective
    rw [familyMapsGlobalSectionsHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← familyMapsGlobalSectionsHomEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Pullback identifying `pullback (pBase p) (fst Δ[0] A ≫ b)` with `O_s ⊗ A` when
`b = SSet.const s`. -/
theorem isPullback_familyFiber_const {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) (A : SSet.{u}) :
    IsPullback (fst (familyFiber p s) A ≫ incFiber p s)
      (stdSimplex.isTerminalObj₀.from (familyFiber p s) ▷ A)
      (pBase p) (fst Δ[0] A ≫ b) := by
  subst hb
  refine ⟨⟨by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ lift (pullback.lift c.fst (stdSimplex.isTerminalObj₀.from _)
          (calc c.fst ≫ pBase p = c.snd ≫ fst Δ[0] A ≫ SSet.const s := c.condition
            _ = stdSimplex.isTerminalObj₀.from c.pt ≫ SSet.const s := by
              simp only [SSet.comp_const]))
        (c.snd ≫ snd Δ[0] A))
      (fun c ↦ by simp) (fun c ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp)
      fun c m hm hm' ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]
          apply pullback.hom_ext
          · simpa using hm
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [lift_snd, ← hm', Category.assoc, whiskerRight_snd]⟩⟩

/-- Sections of `familyMapsProj p q` over `b = SSet.const s` correspond to
`overMappingSpace (Over.mk (familyFiberMap p s)) (Over.mk q)`. -/
noncomputable def familyMapsPointSectionsHomEquiv {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) (A : SSet.{u}) :
    (A ⟶ sectionSpace (familyMapsProj p q) b) ≃
      (A ⟶ overMappingSpace (Over.mk (familyFiberMap p s)) (Over.mk q)) :=
  { toFun := fun f ↦
      let g := sectionSpaceHomEquiv (familyMapsProj p q) b A f
      let F := familyMapsHomEquiv p q (fst Δ[0] A ≫ b) ⟨g.val, g.property⟩
      let pbIso := (isPullback_familyFiber_const p hb A).isoPullback
      (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A).symm
        ⟨pbIso.hom ≫ F.val, by
          dsimp only [Over.mk_left, Over.mk_hom]
          rw [Category.assoc, F.property, ← Category.assoc]
          have : pbIso.hom ≫ pullback.fst (pBase p) (fst Δ[0] A ≫ b) =
              fst (familyFiber p s) A ≫ incFiber p s :=
            (isPullback_familyFiber_const p hb A).isoPullback_hom_fst
          rw [this, Category.assoc]⟩
    invFun := fun h ↦
      let H := overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A h
      let pbIso := (isPullback_familyFiber_const p hb A).isoPullback
      let g := (familyMapsHomEquiv p q (fst Δ[0] A ≫ b)).symm ⟨pbIso.inv ≫ H.val, by
        rw [Category.assoc]
        have hH : H.val ≫ q = fst (familyFiber p s) A ≫ familyFiberMap p s := H.property
        rw [hH, ← Category.assoc]
        have : pbIso.inv ≫ fst (familyFiber p s) A ≫ incFiber p s =
            pullback.fst (pBase p) (fst Δ[0] A ≫ b) := by
          rw [← (isPullback_familyFiber_const p hb A).isoPullback_hom_fst, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, Category.assoc pbIso.inv, this]⟩
      (sectionSpaceHomEquiv (familyMapsProj p q) b A).symm ⟨g.val, g.property⟩
    left_inv := fun f ↦ by
      apply (sectionSpaceHomEquiv (familyMapsProj p q) b A).injective
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      let g := sectionSpaceHomEquiv (familyMapsProj p q) b A f
      let F := familyMapsHomEquiv p q (fst Δ[0] A ≫ b) ⟨g.val, g.property⟩
      let pbIso := (isPullback_familyFiber_const p hb A).isoPullback
      have hsub : (⟨pbIso.inv ≫ (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A
          ((overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A).symm
            ⟨pbIso.hom ≫ F.val, by
              dsimp only [Over.mk_left, Over.mk_hom]
              rw [Category.assoc, F.property, ← Category.assoc,
                (isPullback_familyFiber_const p hb A).isoPullback_hom_fst, Category.assoc]⟩)).val, by
            rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]; exact F.property⟩ :
          {K : pullback (pBase p) (fst Δ[0] A ≫ b) ⟶ C // K ≫ q = pullback.fst _ _ ≫ pOperad p}) = F := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      exact (congrArg (fun u ↦ ((familyMapsHomEquiv p q (fst Δ[0] A ≫ b)).symm u).val) hsub).trans
        (congrArg Subtype.val ((familyMapsHomEquiv p q (fst Δ[0] A ≫ b)).symm_apply_apply _))
    right_inv := fun h ↦ by
      apply (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A).injective
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      let H := overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A h
      let pbIso := (isPullback_familyFiber_const p hb A).isoPullback
      let u : {K : pullback (pBase p) (fst Δ[0] A ≫ b) ⟶ C //
          K ≫ q = pullback.fst _ _ ≫ pOperad p} :=
        ⟨pbIso.inv ≫ H.val, by
          rw [Category.assoc]
          have hH : H.val ≫ q = fst (familyFiber p s) A ≫ familyFiberMap p s := H.property
          rw [hH, ← Category.assoc]
          have : pbIso.inv ≫ fst (familyFiber p s) A ≫ incFiber p s =
              pullback.fst (pBase p) (fst Δ[0] A ≫ b) := by
            rw [← (isPullback_familyFiber_const p hb A).isoPullback_hom_fst, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, Category.assoc pbIso.inv, this]⟩
      let g := (familyMapsHomEquiv p q (fst Δ[0] A ≫ b)).symm u
      have hsub : (⟨(sectionSpaceHomEquiv (familyMapsProj p q) b A
          ((sectionSpaceHomEquiv (familyMapsProj p q) b A).symm ⟨g.val, g.property⟩)).val, by
            rw [Equiv.apply_symm_apply]; exact g.property⟩ :
          {k : Δ[0] ⊗ A ⟶ familyMaps p q // k ≫ familyMapsProj p q = fst Δ[0] A ≫ b}) = g := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
      change pbIso.hom ≫ (familyMapsHomEquiv p q (fst Δ[0] A ≫ b) _).val = H.val
      rw [hsub]
      simp only [g, Equiv.apply_symm_apply, u, Iso.hom_inv_id_assoc] }

theorem familyMapsPointSectionsHomEquiv_natural {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) {A B : SSet.{u}} (k : A ⟶ B)
    (f : B ⟶ sectionSpace (familyMapsProj p q) b) :
    familyMapsPointSectionsHomEquiv p q hb A (k ≫ f) =
      k ≫ familyMapsPointSectionsHomEquiv p q hb B f := by
  apply (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A).injective
  apply Subtype.ext
  have h1 : (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A
      (k ≫ familyMapsPointSectionsHomEquiv p q hb B f)).val =
      familyFiber p s ◁ k ≫ (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) B
        (familyMapsPointSectionsHomEquiv p q hb B f)).val :=
    sectionSpaceHomEquiv_comp_parameter q (familyFiberMap p s)
      (familyMapsPointSectionsHomEquiv p q hb B f) k
  rw [h1]
  simp only [familyMapsPointSectionsHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have h2 : (⟨(sectionSpaceHomEquiv (familyMapsProj p q) b A (k ≫ f)).val,
        (sectionSpaceHomEquiv (familyMapsProj p q) b A (k ≫ f)).property⟩ :
      {g : Δ[0] ⊗ A ⟶ familyMaps p q // g ≫ familyMapsProj p q = fst Δ[0] A ≫ b}) =
      ⟨Δ[0] ◁ k ≫ (sectionSpaceHomEquiv (familyMapsProj p q) b B f).val, by
        rw [Category.assoc, (sectionSpaceHomEquiv _ _ _ _).property, whiskerLeft_fst_assoc]⟩ := by
    apply Subtype.ext
    exact sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) b f k
  have h2' := congrArg (fun u ↦ (familyMapsHomEquiv p q (fst Δ[0] A ≫ b) u).val) h2
  rw [h2', familyMapsHomEquiv_precomp p q (Δ[0] ◁ k) (whiskerLeft_fst_assoc Δ[0] k b)
    (sectionSpaceHomEquiv (familyMapsProj p q) b B f).val
    (sectionSpaceHomEquiv (familyMapsProj p q) b B f).property]
  have hmid : (isPullback_familyFiber_const p hb A).isoPullback.hom ≫
      pullback.map (pBase p) (fst Δ[0] A ≫ b) (pBase p) (fst Δ[0] B ≫ b) (𝟙 O) (Δ[0] ◁ k) (𝟙 S)
        (by simp) (by simp) =
      familyFiber p s ◁ k ≫ (isPullback_familyFiber_const p hb B).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst,
        Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd_assoc]
      exact whisker_exchange (stdSimplex.isTerminalObj₀.from _) k
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans (Category.assoc _ _ _))

/-- Sections of `familyMapsProj p q` over `b = SSet.const s` are isomorphic to
`overMappingSpace (Over.mk (familyFiberMap p s)) (Over.mk q)`. -/
noncomputable def familyMapsPointSectionsIso {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) :
    sectionSpace (familyMapsProj p q) b ≅
      overMappingSpace (Over.mk (familyFiberMap p s)) (Over.mk q) where
  hom := familyMapsPointSectionsHomEquiv p q hb _ (𝟙 _)
  inv := (familyMapsPointSectionsHomEquiv p q hb _).symm (𝟙 _)
  hom_inv_id := by
    apply (familyMapsPointSectionsHomEquiv p q hb _).injective
    rw [familyMapsPointSectionsHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← familyMapsPointSectionsHomEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Restriction of `overMappingSpace` from `O` to `O_s`. -/
@[expose] noncomputable def resAll (s : S _⦋0⦌) :
    overMappingSpace (Over.mk (pOperad p)) (Over.mk q) ⟶
      overMappingSpace (Over.mk (familyFiberMap p s)) (Over.mk q) :=
  (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) _).symm
    ⟨incFiber p s ▷ _ ≫
        (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) _ (𝟙 _)).val, by
      rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc,
        whiskerRight_fst, Category.assoc]
      rfl⟩

/-- Restriction of global sections of `familyMapsProj p q` to a vertex `s` agrees with `resAll s`. -/
theorem familyMapsRestriction_comp_iso (s : S _⦋0⦌) :
    sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyMapsProj p q) (𝟙 S) ≫
      (familyMapsPointSectionsIso p q (Category.comp_id (SSet.const s))).hom =
    (familyMapsGlobalSectionsIso p q).hom ≫ resAll p q s := by
  let X := sectionSpace (familyMapsProj p q) (𝟙 S)
  let r := sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyMapsProj p q) (𝟙 S)
  rw [show r ≫ (familyMapsPointSectionsIso p q (Category.comp_id (SSet.const s))).hom =
      familyMapsPointSectionsHomEquiv p q (Category.comp_id (SSet.const s)) X r by
    simpa [familyMapsPointSectionsIso] using
      (familyMapsPointSectionsHomEquiv_natural p q (Category.comp_id (SSet.const s)) r (𝟙 _)).symm]
  apply (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) X).injective
  apply Subtype.ext
  have hRhs : (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) X
      ((familyMapsGlobalSectionsIso p q).hom ≫ resAll p q s)).val =
      incFiber p s ▷ X ≫
        (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) X
          (familyMapsGlobalSectionsIso p q).hom).val := by
    change (sectionSpaceHomEquiv q (familyFiberMap p s) X
      ((familyMapsGlobalSectionsIso p q).hom ≫ resAll p q s)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter q (familyFiberMap p s) (resAll p q s)
      (familyMapsGlobalSectionsIso p q).hom]
    have hres_val : (sectionSpaceHomEquiv q (familyFiberMap p s)
        (overMappingSpace (Over.mk (pOperad p)) (Over.mk q)) (resAll p q s)).val =
        incFiber p s ▷ overMappingSpace (Over.mk (pOperad p)) (Over.mk q) ≫
          (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) _ (𝟙 _)).val := by
      change (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) _ (resAll p q s)).val = _
      simp only [resAll, Equiv.apply_symm_apply]
    rw [hres_val]
    have hpar := sectionSpaceHomEquiv_comp_parameter q (pOperad p) (𝟙 _)
      (familyMapsGlobalSectionsIso p q).hom
    rw [Category.comp_id] at hpar
    have hwe : familyFiber p s ◁ (familyMapsGlobalSectionsIso p q).hom ≫
        incFiber p s ▷ overMappingSpace (Over.mk (pOperad p)) (Over.mk q) =
        incFiber p s ▷ X ≫ O ◁ (familyMapsGlobalSectionsIso p q).hom :=
      (whisker_exchange (incFiber p s) (familyMapsGlobalSectionsIso p q).hom).symm
    calc familyFiber p s ◁ (familyMapsGlobalSectionsIso p q).hom ≫
        incFiber p s ▷ overMappingSpace (Over.mk (pOperad p)) (Over.mk q) ≫
          (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) _ (𝟙 _)).val
        = (familyFiber p s ◁ (familyMapsGlobalSectionsIso p q).hom ≫
            incFiber p s ▷ overMappingSpace (Over.mk (pOperad p)) (Over.mk q)) ≫
          (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) _ (𝟙 _)).val :=
          (Category.assoc _ _ _).symm
      _ = (incFiber p s ▷ X ≫ O ◁ (familyMapsGlobalSectionsIso p q).hom) ≫
          (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) _ (𝟙 _)).val :=
          congrArg (· ≫ _) hwe
      _ = incFiber p s ▷ X ≫
          (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) X
            (familyMapsGlobalSectionsIso p q).hom).val := by
          rw [Category.assoc]
          exact congrArg (incFiber p s ▷ X ≫ ·) hpar.symm
  rw [hRhs]
  simp only [familyMapsPointSectionsHomEquiv, familyMapsGlobalSectionsIso,
    familyMapsGlobalSectionsHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have hr : (⟨(sectionSpaceHomEquiv (familyMapsProj p q) (SSet.const s ≫ 𝟙 S) X r).val,
        (sectionSpaceHomEquiv (familyMapsProj p q) (SSet.const s ≫ 𝟙 S) X r).property⟩ :
      {g : Δ[0] ⊗ X ⟶ familyMaps p q //
        g ≫ familyMapsProj p q = fst Δ[0] X ≫ (SSet.const s ≫ 𝟙 S)}) =
      ⟨(SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ X ≫
          (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) X (𝟙 X)).val, by
        rw [Category.assoc, (sectionSpaceHomEquiv _ _ _ _).property, Category.comp_id,
          whiskerRight_fst, Category.comp_id]⟩ := by
    apply Subtype.ext
    simpa [r] using sectionSpaceHomEquiv_comp_restriction (familyMapsProj p q) (𝟙 S)
      (SSet.const s) (𝟙 X)
  have hr' := congrArg (fun u ↦ (familyMapsHomEquiv p q (fst Δ[0] X ≫ (SSet.const s ≫ 𝟙 S)) u).val) hr
  rw [hr', familyMapsHomEquiv_precomp p q ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ X)
      (by rw [whiskerRight_fst, Category.comp_id])
      (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) X (𝟙 X)).val
      (by simpa using (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) X (𝟙 X)).property)]
  have hmid : (isPullback_familyFiber_const p (Category.comp_id (SSet.const s)) X).isoPullback.hom ≫
      pullback.map (pBase p) (fst Δ[0] X ≫ (SSet.const s ≫ 𝟙 S)) (pBase p) (fst S X) (𝟙 O)
        ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ X) (𝟙 S) (by simp)
        (by simp) =
      incFiber p s ▷ X ≫ (isPullback_prod_fst (pBase p) X).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id (pullback.fst (pBase p) _),
        IsPullback.isoPullback_hom_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (whiskerRight_fst _ _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd_assoc]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, pullback.condition, SSet.comp_const,
          whiskerRight_fst_assoc]
      · simp
  dsimp only [X]
  rw [Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans (Category.assoc _ _ _))

/-! ### The algebra subcomplex `Alg_S(O, C) ⊆ Maps_S(O, C)` -/

/-- The map `O_s ⟶ C` over `N(Fin∗)` represented by a vertex `x` of `familyMaps p q`. -/
noncomputable def familyMapsVertexMap (x : (familyMaps p q) _⦋0⦌) :
    familyFiber p ((familyMapsProj p q).app (op ⦋0⦌) x) ⟶ C :=
  (familyMapsHomEquiv p q (SSet.const ((familyMapsProj p q).app (op ⦋0⦌) x))
    ⟨SSet.yonedaEquiv.symm x, by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]⟩).val

theorem familyMapsVertexMap_comp (x : (familyMaps p q) _⦋0⦌) :
    familyMapsVertexMap p q x ≫ q = familyFiberMap p ((familyMapsProj p q).app (op ⦋0⦌) x) :=
  (familyMapsHomEquiv p q _ _).property

/-- The property on vertices of `familyMaps p q` that the represented map `O_s ⟶ C` is a map
of ∞-operads. -/
noncomputable def familyAlgProperty :
    ObjectProperty (familyMaps p q).HomotopyCategory := fun X ↦
  IsOperadMap (familyFiberMap p _) q (familyMapsVertexMap p q (HomotopyCategory.objEquiv X))

/-- The full subcomplex of algebras in `familyMaps p q`. -/
@[expose] noncomputable def familyAlg : (familyMaps p q).Subcomplex :=
  fullSubcategory (familyMaps p q) (familyAlgProperty p q)

/-- The projection `familyAlg p q ⟶ S`. -/
noncomputable abbrev familyAlgProj : (familyAlg p q : SSet.{u}) ⟶ S :=
  (familyAlg p q).ι ≫ familyMapsProj p q

/-- The algebra property is invariant under equivalences in `familyMaps p q`. -/
theorem isClosedUnderIsomorphisms_familyAlgProperty [S.KanComplex] [O.Quasicategory]
    [C.Quasicategory] (hp : IsCategoricalFibration p) (hLifts : HasFiberwiseInertLifts p)
    (hq : IsCocartesianFibration q) :
    (familyAlgProperty p q).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := by
    have hproj : IsCocartesianFibration (familyMapsProj p q) :=
      isCocartesianFibration_familyMapsProj p q hp hq
    have : InnerFibration (familyMapsProj p q) :=
      IsCategoricalFibration.innerFibration hproj.isCategoricalFibration
    have : (familyMaps p q).Quasicategory := quasicategory_of_innerFibration (familyMapsProj p q)
    have : InnerFibration p := hp.innerFibration
    have : InnerFibration q := IsCategoricalFibration.innerFibration hq.isCategoricalFibration
    have : (S ⊗ FinitePointed.nerve.{u}).Quasicategory :=
      quasicategory_of_innerFibration (snd S FinitePointed.nerve.{u})
    let x := HomotopyCategory.objEquiv X
    let y := HomotopyCategory.objEquiv Y
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    have : IsIso (HomotopyCategory.homMk e) := he ▸ i.isIso_hom
    let s := (familyMapsProj p q).app (op ⦋0⦌) x
    let t := (familyMapsProj p q).app (op ⦋0⦌) y
    have : (familyFiber p s).Quasicategory := quasicategory_familyFiber p s
    have : (familyFiber p t).Quasicategory := quasicategory_familyFiber p t
    let gEdge : Edge s t := e.map (familyMapsProj p q)
    let g : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm gEdge.edge
    have heg : SSet.yonedaEquiv.symm e.edge ≫ familyMapsProj p q = g :=
      SSet.yonedaEquiv_symm_comp _ _
    have hcocart : IsCocartesianEdge (familyMapsProj p q) (SSet.yonedaEquiv.symm e.edge) :=
      isCocartesianEdge_of_isIso_homMk (familyMapsProj p q) e
    have hcocart' : IsCocartesianEdge (postcompose (pBase p) q)
        (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) :=
      (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
        (HigherToposTheory.CocartesianSliceExponentials.isCocartesianFibration_postcompose
          (pBase p) q (isCartesianFibration_pBase p hp) hq)
        (IsPullback.of_hasPullback (postcompose (pBase p) q) (operadBaseSection p))
        (SSet.yonedaEquiv.symm e.edge)).1 hcocart
    have hspec : HigherToposTheory.CocartesianSliceExponentials.IsSpecialEdge (pBase p) q
        (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) :=
      (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_isSpecialEdge
        (isCartesianFibration_pBase p hp) hq _).1 hcocart'
    let H := (familyMapsHomEquiv p q g ⟨SSet.yonedaEquiv.symm e.edge, heg⟩).val
    have hHcart : ∀ a : (Δ[1] : SSet.{u}) ⟶ pullback (pBase p) g,
        IsCartesianEdge (pullback.snd (pBase p) g) a → IsCocartesianEdge q (a ≫ H) := by
      intro a ha
      have hcomp_eq : (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) ≫
          (exponential (pBase p) C).hom = g := by
        rw [Category.assoc, ← postcompose_hom (pBase p) q, pullback.condition_assoc,
          operadBaseSection_hom, Category.comp_id, heg]
      have heq : pullback.map (pBase p) ((SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) ≫
          (exponential (pBase p) C).hom) (pBase p) g (𝟙 O) (𝟙 Δ[1]) (𝟙 S) (by simp) (by
            rw [Category.id_comp, Category.comp_id, hcomp_eq]) ≫ H =
          HigherToposTheory.CocartesianSliceExponentials.simplexTranspose (pBase p)
            (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) := by
        let jOver : Over.mk ((SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) ≫
            (exponential (pBase p) C).hom) ⟶ Over.mk g :=
          Over.homMk (𝟙 Δ[1]) (by simpa using hcomp_eq.symm)
        have htrans := transposeEquiv_precompose (pBase p) jOver
          (Over.homMk (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) hcomp_eq :
            Over.mk g ⟶ exponential (pBase p) C)
        have hleft : jOver ≫ Over.homMk (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _)
            hcomp_eq =
            Over.homMk (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) (by simp) := by
          apply Over.OverMorphism.ext; simp [jOver]
        rw [hleft] at htrans
        refine Eq.trans ?_ htrans.symm
        congr 1
      let a' : (Δ[1] : SSet.{u}) ⟶ pullback (pBase p)
          ((SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) ≫ (exponential (pBase p) C).hom) :=
        pullback.lift (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _) (by
          rw [Category.assoc, pullback.condition, Category.assoc, hcomp_eq])
      have ha' : a' ≫ pullback.map (pBase p) _ (pBase p) g (𝟙 O) (𝟙 Δ[1]) (𝟙 S) (by simp)
          (by rw [Category.id_comp, Category.comp_id, hcomp_eq]) = a := by
        apply pullback.hom_ext <;> simp [a']
      rw [← ha', Category.assoc, heq]
      refine hspec a' ?_
      have hcart_pb := (isCartesianFibration_pBase p hp).isCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback (pBase p) g) a
      have ha'_fst : a' ≫ pullback.fst (pBase p)
          ((SSet.yonedaEquiv.symm e.edge ≫ pullback.fst _ _) ≫ (exponential (pBase p) C).hom) =
          a ≫ pullback.fst (pBase p) g := pullback.lift_fst _ _ _
      rw [ha'_fst]
      exact hcart_pb.1 ha
    -- Fiber inclusions into `pullback (pBase p) g`.
    have hg1 : stdSimplex.δ 1 ≫ g = SSet.const s := by
      rw [gEdge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have hg0 : stdSimplex.δ 0 ≫ g = SSet.const t := by
      rw [gEdge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    let iS : familyFiber p s ⟶ pullback (pBase p) g :=
      pullback.map (pBase p) (SSet.const s) (pBase p) g (𝟙 O) (stdSimplex.δ 1) (𝟙 S)
        (by simp) (by simpa using hg1.symm)
    let iT : familyFiber p t ⟶ pullback (pBase p) g :=
      pullback.map (pBase p) (SSet.const t) (pBase p) g (𝟙 O) (stdSimplex.δ 0) (𝟙 S)
        (by simp) (by simpa using hg0.symm)
    have hHs : iS ≫ H = familyMapsVertexMap p q x := by
      have hx : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x :=
        e.δ_one_yonedaEquiv_symm
      have h := familyMapsHomEquiv_precomp p q (stdSimplex.δ 1) hg1
        (SSet.yonedaEquiv.symm e.edge) heg
      refine h.symm.trans ?_
      exact congrArg (fun u ↦ (familyMapsHomEquiv p q (SSet.const s) u).val)
        (Subtype.ext hx)
    have hHt : iT ≫ H = familyMapsVertexMap p q y := by
      have hy : stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm y :=
        e.δ_zero_yonedaEquiv_symm
      have h := familyMapsHomEquiv_precomp p q (stdSimplex.δ 0) hg0
        (SSet.yonedaEquiv.symm e.edge) heg
      refine h.symm.trans ?_
      exact congrArg (fun u ↦ (familyMapsHomEquiv p q (SSet.const t) u).val)
        (Subtype.ext hy)
    -- Apply `isOperadMap_of_exists_lift` to `familyMapsVertexMap p q y`.
    have hX' : IsOperadMap (familyFiberMap p s) q (familyMapsVertexMap p q x) := hX
    refine isOperadMap_of_exists_lift (familyMapsVertexMap_comp p q y) fun M N α hα aT haT ↦ ?_
    obtain ⟨bT, fT, hfT_fib, -, hfT_p⟩ := exists_fiber_lift hLifts hα haT
    obtain ⟨Ie⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).1 inferInstance
    let Ig : gEdge.InvStruct := Ie.map (familyMapsProj p q)
    let mM : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ M
    let U : Edge (X := S ⊗ FinitePointed.nerve.{u}) (s, mM)
        (p.app (op ⦋0⦌) ((incFiber p t).app _ aT)) :=
      Edge.mk (gEdge.edge, (Edge.id mM).edge)
        (Prod.ext gEdge.src_eq (Edge.id mM).src_eq)
        (Prod.ext (gEdge.tgt_eq.trans (fiberι_over aT).symm)
          ((Edge.id mM).tgt_eq.trans haT.symm))
    let Uinv : Edge (X := S ⊗ FinitePointed.nerve.{u})
        (p.app (op ⦋0⦌) ((incFiber p t).app _ aT)) (s, mM) :=
      Edge.mk (Ig.inv.edge, (Edge.id mM).edge)
        (Prod.ext (Ig.inv.src_eq.trans (fiberι_over aT).symm)
          ((Edge.id mM).src_eq.trans haT.symm))
        (Prod.ext Ig.inv.tgt_eq (Edge.id mM).tgt_eq)
    have hUInv : Nonempty U.InvStruct :=
      ⟨⟨Uinv,
        Edge.CompStruct.mk (Ig.homInvId.simplex, (Edge.CompStruct.idCompId mM).simplex)
          (Prod.ext Ig.homInvId.d₂ (Edge.CompStruct.idCompId mM).d₂)
          (Prod.ext Ig.homInvId.d₀ (Edge.CompStruct.idCompId mM).d₀)
          (Prod.ext Ig.homInvId.d₁ (Edge.CompStruct.idCompId mM).d₁),
        Edge.CompStruct.mk (Ig.invHomId.simplex, (Edge.CompStruct.idCompId mM).simplex)
          (Prod.ext Ig.invHomId.d₂ (Edge.CompStruct.idCompId mM).d₂)
          (Prod.ext Ig.invHomId.d₀ (Edge.CompStruct.idCompId mM).d₀)
          (Prod.ext (Ig.invHomId.d₁.trans (congrArg (S.σ 0) (fiberι_over aT).symm))
            ((Edge.CompStruct.idCompId mM).d₁.trans
              (congrArg (FinitePointed.nerve.σ 0) haT.symm)))⟩⟩
    obtain ⟨aS_O, kO, hkO_inv, haS_p, hkO_p, -⟩ := exists_source_transport hp U hUInv
    have haS_base : (pBase p).app (op ⦋0⦌) aS_O = s := congrArg Prod.fst haS_p
    have haS_op : (pOperad p).app (op ⦋0⦌) aS_O = mM := congrArg Prod.snd haS_p
    obtain ⟨aS, rfl⟩ := exists_fiber_vertex (p := p) haS_base
    let fT_O : Edge ((incFiber p t).app _ aT) ((incFiber p t).app _ bT) := fT.map (incFiber p t)
    have hfT_O_base : (pBase p).app (op ⦋1⦌) fT_O.edge = S.σ 0 t := map_fiberι_edge fT
    let cBase : Edge (p.app (op ⦋0⦌) ((incFiber p s).app _ aS))
        (p.app (op ⦋0⦌) ((incFiber p t).app _ bT)) :=
      Edge.mk (gEdge.edge, (fT_O.map (pOperad p)).edge)
        (Prod.ext (gEdge.src_eq.trans haS_base.symm)
          ((fT_O.map (pOperad p)).src_eq.trans (haT.trans haS_op.symm)))
        (Prod.ext (gEdge.tgt_eq.trans (fiberι_over bT).symm)
          ((fT_O.map (pOperad p)).tgt_eq))
    let τBase₁ : Edge.CompStruct (kO.map p) (fT_O.map p) cBase :=
      Edge.CompStruct.mk
        ((Edge.CompStruct.compId gEdge).simplex,
          (Edge.CompStruct.idComp (fT_O.map (pOperad p))).simplex)
        ((Prod.ext (Edge.CompStruct.compId gEdge).d₂
          ((Edge.CompStruct.idComp (fT_O.map (pOperad p))).d₂.trans
            (congrArg (FinitePointed.nerve.σ 0) haT))).trans hkO_p.symm)
        (Prod.ext ((Edge.CompStruct.compId gEdge).d₀.trans hfT_O_base.symm)
          (Edge.CompStruct.idComp (fT_O.map (pOperad p))).d₀)
        (Prod.ext (Edge.CompStruct.compId gEdge).d₁
          (Edge.CompStruct.idComp (fT_O.map (pOperad p))).d₁)
    let H₂₁ := horn₂₁.isPushout.{u}
    let d₂₁ := H₂₁.desc (SSet.yonedaEquiv.symm kO.edge) (SSet.yonedaEquiv.symm fT_O.edge) (by
      rw [kO.δ_zero_yonedaEquiv_symm, fT_O.δ_one_yonedaEquiv_symm])
    have hd₂₁_2 : horn₂₁.ι₀₁ ≫ d₂₁ = SSet.yonedaEquiv.symm kO.edge := H₂₁.inl_desc _ _ _
    have hd₂₁_0 : horn₂₁.ι₁₂ ≫ d₂₁ = SSet.yonedaEquiv.symm fT_O.edge := H₂₁.inr_desc _ _ _
    have sq₂₁ : CommSq d₂₁ (horn 2 1).ι p (SSet.yonedaEquiv.symm τBase₁.simplex) := ⟨by
      apply H₂₁.hom_ext
      · rw [← Category.assoc, hd₂₁_2, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
          τBase₁.d₂, SSet.yonedaEquiv_symm_comp]
        rfl
      · rw [← Category.assoc, hd₂₁_0, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
          τBase₁.d₀, SSet.yonedaEquiv_symm_comp]
        rfl⟩
    have : HasLiftingProperty (horn 2 1).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
    let σ₁ : (Δ[2] : SSet.{u}) ⟶ O := sq₂₁.lift
    have hσ₁_2 : stdSimplex.δ 2 ≫ σ₁ = SSet.yonedaEquiv.symm kO.edge := by
      rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, sq₂₁.fac_left, hd₂₁_2]
    have hσ₁_0 : stdSimplex.δ 0 ≫ σ₁ = SSet.yonedaEquiv.symm fT_O.edge := by
      rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, sq₂₁.fac_left, hd₂₁_0]
    have hσ₁_p : σ₁ ≫ p = SSet.yonedaEquiv.symm τBase₁.simplex := sq₂₁.fac_right
    let t₁ := SSet.yonedaEquiv σ₁
    have ht₁_2 : O.δ (2 : Fin 3) t₁ = kO.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁_2, Equiv.apply_symm_apply]
    have ht₁_0 : O.δ (0 : Fin 3) t₁ = fT_O.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁_0, Equiv.apply_symm_apply]
    let dO : Edge ((incFiber p s).app _ aS) ((incFiber p t).app _ bT) :=
      Edge.mk (O.δ (1 : Fin 3) t₁)
        ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t₁).symm.trans
          ((congrArg _ ht₁_2).trans kO.src_eq))
        ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t₁).trans
          ((congrArg _ ht₁_0).trans fT_O.tgt_eq))
    let τ₁ : Edge.CompStruct kO fT_O dO := Edge.CompStruct.mk t₁ ht₁_2 ht₁_0 rfl
    have hdO_p : p.app (op ⦋1⦌) dO.edge = cBase.edge := by
      have h : p.app (op ⦋1⦌) (O.δ (1 : Fin 3) t₁) =
          (S ⊗ FinitePointed.nerve.{u}).δ (1 : Fin 3) τBase₁.simplex := by
        rw [SSet.δ_naturality_apply]
        have h2 : p.app (op ⦋2⦌) t₁ = τBase₁.simplex := by
          change p.app (op ⦋2⦌) (SSet.yonedaEquiv σ₁) = τBase₁.simplex
          rw [← SSet.yonedaEquiv_comp, hσ₁_p, Equiv.apply_symm_apply]
        rw [h2]
      exact h.trans τBase₁.d₁
    obtain ⟨bS, fS, hfS_fib, -, hfS_p⟩ := exists_fiber_lift hLifts hα haS_op
    let fS_O : Edge ((incFiber p s).app _ aS) ((incFiber p s).app _ bS) := fS.map (incFiber p s)
    have hfS_O_base : (pBase p).app (op ⦋1⦌) fS_O.edge = S.σ 0 s := map_fiberι_edge fS
    have hfS_O_op : (pOperad p).app (op ⦋1⦌) fS_O.edge = (pOperad p).app (op ⦋1⦌) fT_O.edge :=
      hfS_fib.1.trans hfT_fib.1.symm
    have hbS_op : (pOperad p).app (op ⦋0⦌) ((incFiber p s).app _ bS) = ComposableArrows.mk₀ N := by
      have h1 : FinitePointed.nerve.δ (0 : Fin 2) ((fS_O.map (pOperad p)).edge) =
          (pOperad p).app (op ⦋0⦌) ((incFiber p s).app _ bS) := (fS_O.map (pOperad p)).tgt_eq
      rw [← h1]
      change FinitePointed.nerve.δ (0 : Fin 2) ((familyFiberMap p s).app (op ⦋1⦌) fS.edge) = _
      rw [hfS_fib.1]
      exact ComposableArrows.ext₀ rfl
    have hbT_op : (pOperad p).app (op ⦋0⦌) ((incFiber p t).app _ bT) = ComposableArrows.mk₀ N := by
      have h1 : FinitePointed.nerve.δ (0 : Fin 2) ((fT_O.map (pOperad p)).edge) =
          (pOperad p).app (op ⦋0⦌) ((incFiber p t).app _ bT) := (fT_O.map (pOperad p)).tgt_eq
      rw [← h1]
      change FinitePointed.nerve.δ (0 : Fin 2) ((familyFiberMap p t).app (op ⦋1⦌) fT.edge) = _
      rw [hfT_fib.1]
      exact ComposableArrows.ext₀ rfl
    let tBase₂ : (S ⊗ FinitePointed.nerve.{u}) _⦋2⦌ :=
      ((Edge.CompStruct.idComp gEdge).simplex,
        (Edge.CompStruct.compId (fS_O.map (pOperad p))).simplex)
    have htBase₂_2 : (S ⊗ FinitePointed.nerve.{u}).δ (2 : Fin 3) tBase₂ =
        ((Edge.id s).edge, (fS_O.map (pOperad p)).edge) :=
      Prod.ext (Edge.CompStruct.idComp gEdge).d₂ (Edge.CompStruct.compId (fS_O.map (pOperad p))).d₂
    have htBase₂_1 : (S ⊗ FinitePointed.nerve.{u}).δ (1 : Fin 3) tBase₂ =
        (gEdge.edge, (fS_O.map (pOperad p)).edge) :=
      Prod.ext (Edge.CompStruct.idComp gEdge).d₁ (Edge.CompStruct.compId (fS_O.map (pOperad p))).d₁
    have htBase₂_0 : (S ⊗ FinitePointed.nerve.{u}).δ (0 : Fin 3) tBase₂ =
        (gEdge.edge, (Edge.id (ComposableArrows.mk₀ N)).edge) :=
      Prod.ext (Edge.CompStruct.idComp gEdge).d₀
        ((Edge.CompStruct.compId (fS_O.map (pOperad p))).d₀.trans
          (congrArg (FinitePointed.nerve.σ 0) hbS_op))
    obtain ⟨σ₂, hσ₂_2, hσ₂_1, hσ₂_p⟩ := exists_triangle_of_isCocartesianEdge hfS_p
      (SSet.yonedaEquiv.symm dO.edge)
      (by rw [fS_O.δ_one_yonedaEquiv_symm, dO.δ_one_yonedaEquiv_symm])
      (SSet.yonedaEquiv.symm tBase₂)
      (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, htBase₂_2, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm (Prod.ext hfS_O_base.symm rfl))
      (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, htBase₂_1, SSet.yonedaEquiv_symm_comp]
        have h1 : (gEdge.edge, (fS_O.map (pOperad p)).edge) = cBase.edge := Prod.ext rfl hfS_O_op
        exact congrArg SSet.yonedaEquiv.symm (h1.trans hdO_p.symm))
    let t₂ := SSet.yonedaEquiv σ₂
    have ht₂_2 : O.δ (2 : Fin 3) t₂ = fS_O.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₂_2, Equiv.apply_symm_apply]
    have ht₂_1 : O.δ (1 : Fin 3) t₂ = dO.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₂_1, Equiv.apply_symm_apply]
    let uO : Edge ((incFiber p s).app _ bS) ((incFiber p t).app _ bT) :=
      Edge.mk (O.δ (0 : Fin 3) t₂)
        ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t₂).symm.trans
          ((congrArg _ ht₂_2).trans fS_O.tgt_eq))
        ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t₂).symm.trans
          ((congrArg _ ht₂_1).trans dO.tgt_eq))
    let τ₂ : Edge.CompStruct fS_O uO dO := Edge.CompStruct.mk t₂ ht₂_2 rfl ht₂_1
    have huO_p : p.app (op ⦋1⦌) uO.edge = (gEdge.edge, (Edge.id (ComposableArrows.mk₀ N)).edge) := by
      have h : p.app (op ⦋1⦌) (O.δ (0 : Fin 3) t₂) =
          (S ⊗ FinitePointed.nerve.{u}).δ (0 : Fin 3) tBase₂ := by
        rw [SSet.δ_naturality_apply]
        have h2 : p.app (op ⦋2⦌) t₂ = tBase₂ := by
          change p.app (op ⦋2⦌) (SSet.yonedaEquiv σ₂) = tBase₂
          rw [← SSet.yonedaEquiv_comp, hσ₂_p, Equiv.apply_symm_apply]
        rw [h2]
      exact h.trans htBase₂_0
    have : IsIso (HomotopyCategory.homMk kO) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct kO).2 hkO_inv
    have hdO_cocart : IsCocartesianEdge p (SSet.yonedaEquiv.symm dO.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₁ (isCocartesianEdge_of_isIso_homMk p kO)).1 hfT_p
    have huO_cocart : IsCocartesianEdge p (SSet.yonedaEquiv.symm uO.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₂ hfS_p).2 hdO_cocart
    have huO_inv : Nonempty uO.InvStruct := by
      refine nonempty_invStruct_of_isCocartesianEdge (p := p) uO huO_cocart ?_
      let mN : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ N
      let uOinv : Edge (p.app (op ⦋0⦌) ((incFiber p t).app _ bT))
          (p.app (op ⦋0⦌) ((incFiber p s).app _ bS)) :=
        Edge.mk (Ig.inv.edge, (Edge.id mN).edge)
          (Prod.ext (Ig.inv.src_eq.trans (fiberι_over bT).symm)
            ((Edge.id mN).src_eq.trans hbT_op.symm))
          (Prod.ext (Ig.inv.tgt_eq.trans (fiberι_over bS).symm)
            ((Edge.id mN).tgt_eq.trans hbS_op.symm))
      exact ⟨⟨uOinv,
        Edge.CompStruct.mk (Ig.homInvId.simplex, (Edge.CompStruct.idCompId mN).simplex)
          ((Prod.ext Ig.homInvId.d₂ (Edge.CompStruct.idCompId mN).d₂).trans huO_p.symm)
          (Prod.ext Ig.homInvId.d₀ (Edge.CompStruct.idCompId mN).d₀)
          (Prod.ext (Ig.homInvId.d₁.trans (congrArg (S.σ 0) (fiberι_over bS).symm))
            ((Edge.CompStruct.idCompId mN).d₁.trans
              (congrArg (FinitePointed.nerve.σ 0) hbS_op.symm))),
        Edge.CompStruct.mk (Ig.invHomId.simplex, (Edge.CompStruct.idCompId mN).simplex)
          (Prod.ext Ig.invHomId.d₂ (Edge.CompStruct.idCompId mN).d₂)
          ((Prod.ext Ig.invHomId.d₀ (Edge.CompStruct.idCompId mN).d₀).trans huO_p.symm)
          (Prod.ext (Ig.invHomId.d₁.trans (congrArg (S.σ 0) (fiberι_over bT).symm))
            ((Edge.CompStruct.idCompId mN).d₁.trans
              (congrArg (FinitePointed.nerve.σ 0) hbT_op.symm)))⟩⟩
    -- Lift `σ₁` and `σ₂` to `pullback (pBase p) g`.
    have hσ₁_base : σ₁ ≫ pBase p = stdSimplex.σ (1 : Fin 2) ≫ g := by
      rw [pBase, ← Category.assoc, hσ₁_p]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
        Equiv.apply_symm_apply]
      rfl
    have hσ₂_base : σ₂ ≫ pBase p = stdSimplex.σ (0 : Fin 2) ≫ g := by
      rw [pBase, ← Category.assoc, hσ₂_p]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
        Equiv.apply_symm_apply]
      rfl
    let S₁ : (Δ[2] : SSet.{u}) ⟶ pullback (pBase p) g :=
      pullback.lift σ₁ (stdSimplex.σ (1 : Fin 2)) hσ₁_base
    let S₂ : (Δ[2] : SSet.{u}) ⟶ pullback (pBase p) g :=
      pullback.lift σ₂ (stdSimplex.σ (0 : Fin 2)) hσ₂_base
    have hS₁_2_fst : (stdSimplex.δ 2 ≫ S₁) ≫ pullback.fst (pBase p) g =
        SSet.yonedaEquiv.symm kO.edge := by
      rw [Category.assoc, pullback.lift_fst, hσ₁_2]
    have hS₁_0 : stdSimplex.δ 0 ≫ S₁ = SSet.yonedaEquiv.symm fT.edge ≫ iT := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hσ₁_0, Category.assoc, pullback.lift_fst,
          Category.comp_id]
        exact (SSet.yonedaEquiv_symm_comp _ _).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        have h01 : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          ext i
          fin_cases i <;> rfl
        rw [h01, ← Category.assoc]
        congr 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hS₁_1_eq_S₂_1 : stdSimplex.δ 1 ≫ S₁ = stdSimplex.δ 1 ≫ S₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, ht₂_1]
        rfl
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        ext i
        fin_cases i <;> rfl
    have hS₂_2 : stdSimplex.δ 2 ≫ S₂ = SSet.yonedaEquiv.symm fS.edge ≫ iS := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hσ₂_2, Category.assoc, pullback.lift_fst,
          Category.comp_id]
        exact (SSet.yonedaEquiv_symm_comp _ _).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        have h20 : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
          change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          ext i
          fin_cases i <;> rfl
        rw [h20, ← Category.assoc]
        congr 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hS₂_0_fst : (stdSimplex.δ 0 ≫ S₂) ≫ pullback.fst (pBase p) g =
        SSet.yonedaEquiv.symm uO.edge := by
      rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      rfl
    have hcart_k : IsCartesianEdge (pullback.snd (pBase p) g) (stdSimplex.δ 2 ≫ S₁) := by
      rw [(isCartesianFibration_pBase p hp).isCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback (pBase p) g), hS₁_2_fst]
      have : InnerFibration (pBase p) :=
        IsCategoricalFibration.innerFibration (isCategoricalFibration_pBase p hp)
      rw [HigherToposTheory.isCartesianEdge_iff_invStruct_of_kanBase]
      exact hkO_inv.map fun I ↦ I.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have hcart_u : IsCartesianEdge (pullback.snd (pBase p) g) (stdSimplex.δ 0 ≫ S₂) := by
      rw [(isCartesianFibration_pBase p hp).isCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback (pBase p) g), hS₂_0_fst]
      have : InnerFibration (pBase p) :=
        IsCategoricalFibration.innerFibration (isCategoricalFibration_pBase p hp)
      rw [HigherToposTheory.isCartesianEdge_iff_invStruct_of_kanBase]
      exact huO_inv.map fun I ↦ I.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have hHk : IsCocartesianEdge q ((stdSimplex.δ 2 ≫ S₁) ≫ H) := hHcart _ hcart_k
    have hHu : IsCocartesianEdge q ((stdSimplex.δ 0 ≫ S₂) ≫ H) := hHcart _ hcart_u
    have hHfS : IsCocartesianEdge q ((stdSimplex.δ 2 ≫ S₂) ≫ H) := by
      rw [hS₂_2, Category.assoc, hHs]
      exact (hX'.2 _ (isInertEdge_iff.2 ⟨M, N, α, hα, hfS_fib⟩)).2
    have hHd : IsCocartesianEdge q ((stdSimplex.δ 1 ≫ S₂) ≫ H) := by
      rw [HigherToposTheory.isCocartesianEdge_iff_shared] at hHfS hHu ⊢
      have h := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
        q (S₂ ≫ H) (by simpa only [Category.assoc] using hHfS)
      exact h.1 (by simpa only [Category.assoc] using hHu)
    have hHfT : IsCocartesianEdge q ((stdSimplex.δ 0 ≫ S₁) ≫ H) := by
      rw [HigherToposTheory.isCocartesianEdge_iff_shared] at hHk hHd ⊢
      have h := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
        q (S₁ ≫ H) (by simpa only [Category.assoc] using hHk)
      exact h.2 (by
        rw [← Category.assoc, hS₁_1_eq_S₂_1]
        exact hHd)
    refine ⟨bT, fT, hfT_fib, ?_, ?_⟩
    · exact Eq.trans
        (ConcreteCategory.congr_hom (congr_app (familyMapsVertexMap_comp p q y) (op ⦋1⦌)) fT.edge)
        hfT_fib.1
    · change IsCocartesianEdge q
        (SSet.yonedaEquiv.symm ((familyMapsVertexMap p q y).app (op ⦋1⦌) fT.edge))
      rw [← SSet.yonedaEquiv_symm_comp, ← hHt, ← Category.assoc, ← hS₁_0]
      exact hHfT

/-- `familyAlgProj p q : familyAlg p q ⟶ S` is a categorical fibration. -/
theorem isCategoricalFibration_familyAlgProj [S.KanComplex] [O.Quasicategory] [C.Quasicategory]
    (hp : IsCategoricalFibration p) (hLifts : HasFiberwiseInertLifts p)
    (hq : IsCocartesianFibration q) :
    IsCategoricalFibration (familyAlgProj p q) := by
  have : InnerFibration (familyMapsProj p q) :=
    IsCategoricalFibration.innerFibration
      (isCocartesianFibration_familyMapsProj p q hp hq).isCategoricalFibration
  have : (familyMaps p q).Quasicategory := quasicategory_of_innerFibration (familyMapsProj p q)
  have := isClosedUnderIsomorphisms_familyAlgProperty p q hp hLifts hq
  rw [isCategoricalFibration_iff_categoricalFibrations]
  exact SSet.categoricalFibrations.comp_mem _ _
    (HigherToposTheory.categoricalFibrations_fullSubcategory_ι (familyAlgProperty p q))
    ((isCategoricalFibration_iff_categoricalFibrations _).1
      (isCategoricalFibration_familyMapsProj p q hp hq))

/-! ### Sections of `familyAlgProj p q` -/

/-- The canonical map from sections of `familyAlgProj p q` into sections of `familyMapsProj p q`. -/
noncomputable abbrev familyAlgSectionIncl {K : SSet.{u}} (b : K ⟶ S) :
    sectionSpace (familyAlgProj p q) b ⟶ sectionSpace (familyMapsProj p q) b :=
  sectionSpacePostcompose (familyAlgProj p q) (familyMapsProj p q) (familyAlg p q).ι rfl b

theorem mono_familyAlgSectionIncl {K : SSet.{u}} (b : K ⟶ S) :
    Mono (familyAlgSectionIncl p q b) := by
  constructor
  intro Z f g h
  apply (sectionSpaceHomEquiv (familyAlgProj p q) b Z).injective
  apply Subtype.ext
  rw [← cancel_mono (familyAlg p q).ι,
    ← sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl b f,
    ← sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl b g, h]

/-- Helper: a map `f : A ⟶ sectionSpace (familyMapsProj p q) b` factors through
`familyAlgSectionIncl p q b` iff every vertex `(k, a)` of its uncurried map `K ⊗ A ⟶ familyMaps p q`
lies in `familyAlg p q`. -/
theorem exists_lift_familyAlgSection {K A : SSet.{u}} (b : K ⟶ S)
    (f : A ⟶ sectionSpace (familyMapsProj p q) b)
    (hf : ∀ (k : K _⦋0⦌) (a : A _⦋0⦌),
      ((sectionSpaceHomEquiv (familyMapsProj p q) b A f).val.app (op ⦋0⦌) (k, a)) ∈
        (familyAlg p q).obj (op ⦋0⦌)) :
    ∃ g : A ⟶ sectionSpace (familyAlgProj p q) b, g ≫ familyAlgSectionIncl p q b = f := by
  let h := sectionSpaceHomEquiv (familyMapsProj p q) b A f
  have hrange : Subcomplex.range h.val ≤ familyAlg p q := by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact (mem_fullSubcategory_obj_zero _ _).1 (hf _ _)
  let l := Subcomplex.lift h.val hrange
  let g : A ⟶ sectionSpace (familyAlgProj p q) b :=
    (sectionSpaceHomEquiv (familyAlgProj p q) b A).symm
      ⟨l, by rw [familyAlgProj, ← Category.assoc, Subcomplex.lift_ι, h.property]⟩
  refine ⟨g, ?_⟩
  apply (sectionSpaceHomEquiv (familyMapsProj p q) b A).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl b g, Equiv.apply_symm_apply,
    Subcomplex.lift_ι]

private theorem familyMapsVertexMap_ndrec {x : (familyMaps p q) _⦋0⦌} {s : S _⦋0⦌}
    (hs : (familyMapsProj p q).app (op ⦋0⦌) x = s) :
    Eq.ndrec (motive := fun t ↦ familyFiber p t ⟶ C) (familyMapsVertexMap p q x) hs =
      (familyMapsHomEquiv p q (SSet.const s)
        ⟨SSet.yonedaEquiv.symm x, by
          rw [SSet.yonedaEquiv_symm_comp, hs, SSet.yonedaEquiv_symm_zero]⟩).val := by
  subst hs
  rfl

/-- Evaluating a vertex of `sectionSpace (familyMapsProj p q) b` (with `b = SSet.const s`)
matches `familyMapsPointSectionsIso`. -/
private theorem familyMapsVertexMap_of_pointSection {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s)
    (x : (sectionSpace (familyMapsProj p q) b) _⦋0⦌) :
    let v := (sectionSpaceHomEquiv (familyMapsProj p q) b _ (𝟙 _)).val.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, x)
    ∃ hs : (familyMapsProj p q).app (op ⦋0⦌) v = s,
      (overMappingSpaceVertexEquiv (Over.mk (familyFiberMap p s)) (Over.mk q)
        ((familyMapsPointSectionsIso p q hb).hom.app (op ⦋0⦌) x)).left =
      Eq.ndrec (motive := fun t ↦ familyFiber p t ⟶ C) (familyMapsVertexMap p q v) hs := by
  subst hb
  let X := sectionSpace (familyMapsProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let h := sectionSpaceHomEquiv (familyMapsProj p q) (SSet.const s) X (𝟙 X)
  let pt : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ X := lift (𝟙 Δ[0]) (SSet.const x)
  let v := h.val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, x)
  have hpt : pt ≫ h.val = SSet.yonedaEquiv.symm v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    congr 1
    apply Prod.ext
    · have h1 : (SSet.yonedaEquiv pt).1 = SSet.yonedaEquiv (pt ≫ fst Δ[0] X) :=
        (SSet.yonedaEquiv_comp pt (fst Δ[0] X)).symm
      rw [h1]
      simp only [pt, lift_fst]
      exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
    · have h2 : (SSet.yonedaEquiv pt).2 = SSet.yonedaEquiv (pt ≫ snd Δ[0] X) :=
        (SSet.yonedaEquiv_comp pt (snd Δ[0] X)).symm
      rw [h2]
      simp only [pt, lift_snd, SSet.yonedaEquiv_const]
  have hs : (familyMapsProj p q).app (op ⦋0⦌) v = s := by
    have h1 := congrArg SSet.yonedaEquiv (by
      rw [← SSet.yonedaEquiv_symm_comp, ← hpt, Category.assoc, h.property, lift_fst_assoc,
        Category.id_comp] : SSet.yonedaEquiv.symm ((familyMapsProj p q).app (op ⦋0⦌) v) =
        SSet.const s)
    simpa only [Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using h1
  refine ⟨hs, ?_⟩
  have hOver : (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm ((familyMapsPointSectionsIso p q rfl).hom.app (op ⦋0⦌) x))).val =
      fst (familyFiber p s) Δ[0] ≫
        (overMappingSpaceVertexEquiv (Over.mk (familyFiberMap p s)) (Over.mk q)
          ((familyMapsPointSectionsIso p q rfl).hom.app (op ⦋0⦌) x)).left := by
    have h0 := HigherToposTheory.overMappingSpaceVertexEquiv_symm_apply
      (Over.mk (familyFiberMap p s)) (Over.mk q)
      (overMappingSpaceVertexEquiv _ _ ((familyMapsPointSectionsIso p q rfl).hom.app (op ⦋0⦌) x))
    rwa [Equiv.symm_apply_apply] at h0
  let sec := lift (𝟙 (familyFiber p s)) (stdSimplex.isTerminalObj₀.from _)
  have hL : sec ≫ (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm ((familyMapsPointSectionsIso p q rfl).hom.app (op ⦋0⦌) x))).val =
      (overMappingSpaceVertexEquiv (Over.mk (familyFiberMap p s)) (Over.mk q)
        ((familyMapsPointSectionsIso p q rfl).hom.app (op ⦋0⦌) x)).left := by
    rw [hOver, lift_fst_assoc, Category.id_comp]
  rw [← hL, ← SSet.yonedaEquiv_symm_comp]
  have hpar : (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm x ≫ (familyMapsPointSectionsIso p q rfl).hom)).val =
      familyFiber p s ◁ SSet.yonedaEquiv.symm x ≫
        (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) X
          (familyMapsPointSectionsIso p q rfl).hom).val :=
    sectionSpaceHomEquiv_comp_parameter q (familyFiberMap p s)
      (familyMapsPointSectionsIso p q rfl).hom (SSet.yonedaEquiv.symm x)
  rw [hpar, familyMapsVertexMap_ndrec p q hs]
  simp only [familyMapsPointSectionsIso, familyMapsPointSectionsHomEquiv, Equiv.coe_fn_mk]
  have hpre := familyMapsHomEquiv_precomp p q pt
    (by rw [lift_fst_assoc, Category.id_comp]) h.val h.property
  have hpt_eq : (⟨pt ≫ h.val, by rw [Category.assoc, h.property, lift_fst_assoc, Category.id_comp]⟩ :
      {f : Δ[0] ⟶ familyMaps p q // f ≫ familyMapsProj p q = SSet.const s}) =
      ⟨SSet.yonedaEquiv.symm v, by
        rw [SSet.yonedaEquiv_symm_comp, hs, SSet.yonedaEquiv_symm_zero]⟩ := Subtype.ext hpt
  rw [hpt_eq] at hpre
  rw [hpre]
  have hmid : (sec ≫ familyFiber p s ◁ SSet.yonedaEquiv.symm x) ≫
      (isPullback_familyFiber_const p rfl X).isoPullback.hom =
      pullback.map (pBase p) (SSet.const s) (pBase p) (fst Δ[0] X ≫ SSet.const s) (𝟙 O) pt (𝟙 S)
        (by simp) (by simp [pt]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst, Category.comp_id,
        Category.assoc, lift_whiskerLeft_assoc, lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd, Category.assoc,
        lift_whiskerLeft_assoc]
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [pt, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  dsimp only [X]
  rw [Equiv.apply_symm_apply]
  calc sec ≫ familyFiber p s ◁ SSet.yonedaEquiv.symm x ≫
        (isPullback_familyFiber_const p rfl X).isoPullback.hom ≫
          (familyMapsHomEquiv p q (fst Δ[0] X ≫ SSet.const s) ⟨h.val, h.property⟩).val
      = ((sec ≫ familyFiber p s ◁ SSet.yonedaEquiv.symm x) ≫
          (isPullback_familyFiber_const p rfl X).isoPullback.hom) ≫
          (familyMapsHomEquiv p q (fst Δ[0] X ≫ SSet.const s) ⟨h.val, h.property⟩).val := by
        simp only [Category.assoc]
    _ = pullback.map (pBase p) (SSet.const s) (pBase p) (fst Δ[0] X ≫ SSet.const s) (𝟙 O) pt (𝟙 S)
          (by simp) (by simp [pt]) ≫
          (familyMapsHomEquiv p q (fst Δ[0] X ≫ SSet.const s) ⟨h.val, h.property⟩).val :=
        congrArg (· ≫ (familyMapsHomEquiv p q (fst Δ[0] X ≫ SSet.const s) ⟨h.val, h.property⟩).val)
          hmid

/-- Sections of `familyAlgProj p q` over `b = SSet.const s` are isomorphic to `Alg_{O_s}(C)`. -/
noncomputable def familyAlgPointSectionsIso {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) :
    sectionSpace (familyAlgProj p q) b ≅
      (algebraSubcomplex (familyFiberMap p s) q : SSet.{u}) := by
  let e := familyMapsPointSectionsIso p q hb
  let incl := familyAlgSectionIncl p q b
  have : Mono incl := mono_familyAlgSectionIncl p q b
  have hmem (x : (sectionSpace (familyMapsProj p q) b) _⦋0⦌) :
      ((sectionSpaceHomEquiv (familyMapsProj p q) b _ (𝟙 _)).val.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, x)) ∈ (familyAlg p q).obj (op ⦋0⦌) ↔
      e.hom.app (op ⦋0⦌) x ∈ (algebraSubcomplex (familyFiberMap p s) q).obj (op ⦋0⦌) := by
    obtain ⟨hs, hmap⟩ := familyMapsVertexMap_of_pointSection p q hb x
    dsimp only [familyAlg]
    rw [mem_fullSubcategory_obj_zero, mem_algebraSubcomplex_zero, hmap]
    have hnd : ∀ {t : S _⦋0⦌} (ht : t = s) (F : familyFiber p t ⟶ C),
        IsOperadMap (familyFiberMap p t) q F ↔
          IsOperadMap (familyFiberMap p s) q (Eq.ndrec (motive := fun r ↦ familyFiber p r ⟶ C) F ht) := by
      rintro t rfl F; rfl
    exact hnd hs _
  have hrange : Subcomplex.range (incl ≫ e.hom) ≤ algebraSubcomplex (familyFiberMap p s) q := by
    rintro d _ ⟨y, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    have hcomp := sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl b
      (𝟙 (sectionSpace (familyAlgProj p q) b))
    rw [Category.id_comp] at hcomp
    have hpar := sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) b
      (𝟙 (sectionSpace (familyMapsProj p q) b)) incl
    rw [Category.comp_id incl] at hpar
    have hnat := congrArg (fun u : Δ[0] ⊗ sectionSpace (familyAlgProj p q) b ⟶ familyMaps p q ↦
      u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
        (sectionSpace (familyAlgProj p q) b).map v.op y))
      (hpar.symm.trans hcomp)
    refine (mem_fullSubcategory_obj_zero _ _).1 ((hmem _).1 ?_)
    have hmem_alg : (((sectionSpaceHomEquiv (familyAlgProj p q) b _ (𝟙 _)).val ≫
        (familyAlg p q).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
          (sectionSpace (familyAlgProj p q) b).map v.op y)) ∈ (familyAlg p q).obj (op ⦋0⦌) :=
      ((sectionSpaceHomEquiv (familyAlgProj p q) b _ (𝟙 _)).val.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, (sectionSpace (familyAlgProj p q) b).map v.op y)).property
    have hwl : ((Δ[0] ◁ incl).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0,
        (sectionSpace (familyAlgProj p q) b).map v.op y)) =
        (stdSimplex.obj₀Equiv.symm 0,
          incl.app (op ⦋0⦌) ((sectionSpace (familyAlgProj p q) b).map v.op y)) := rfl
    change ((sectionSpaceHomEquiv (familyMapsProj p q) b _ (𝟙 _)).val.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0,
        incl.app (op ⦋0⦌) ((sectionSpace (familyAlgProj p q) b).map v.op y))) ∈ _
    rw [← hwl]
    exact hnat.symm ▸ hmem_alg
  have hlift := exists_lift_familyAlgSection p q b
    ((algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv) (fun k a ↦ by
      have hk : k = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.eq_zero _
      subst hk
      have hpar := sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) b
        (𝟙 (sectionSpace (familyMapsProj p q) b))
        ((algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv)
      rw [Category.comp_id ((algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv)] at hpar
      have hnat := congrArg
        (fun u : Δ[0] ⊗ (algebraSubcomplex (familyFiberMap p s) q : SSet.{u}) ⟶ familyMaps p q ↦
          u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, a)) hpar
      rw [hnat]
      change (sectionSpaceHomEquiv (familyMapsProj p q) b _ (𝟙 _)).val.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0,
          ((algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv).app (op ⦋0⦌) a) ∈ _
      refine (hmem _).2 ?_
      have heinv : e.hom.app (op ⦋0⦌)
          (((algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv).app (op ⦋0⦌) a) =
          (algebraSubcomplex (familyFiberMap p s) q).ι.app (op ⦋0⦌) a := by
        rw [NatTrans.comp_app, types_comp_apply]
        exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) _
      rw [heinv]
      exact a.property)
  let invMap := hlift.choose
  have hinv : invMap ≫ incl = (algebraSubcomplex (familyFiberMap p s) q).ι ≫ e.inv :=
    hlift.choose_spec
  exact
    { hom := Subcomplex.lift (incl ≫ e.hom) hrange
      inv := invMap
      hom_inv_id := by
        rw [← cancel_mono incl, Category.assoc, hinv, Subcomplex.lift_ι_assoc, Category.assoc,
          e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (algebraSubcomplex (familyFiberMap p s) q).ι, Category.assoc,
          Subcomplex.lift_ι, ← Category.assoc, hinv, Category.assoc, e.inv_hom_id,
          Category.comp_id, Category.id_comp] }

theorem familyAlgPointSectionsIso_hom_ι {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) :
    (familyAlgPointSectionsIso p q hb).hom ≫ (algebraSubcomplex (familyFiberMap p s) q).ι =
      familyAlgSectionIncl p q b ≫ (familyMapsPointSectionsIso p q hb).hom := by
  unfold familyAlgPointSectionsIso
  dsimp only
  exact Subcomplex.lift_ι _ _

/-- Global sections of `familyAlgProj p q` are isomorphic to `Alg_O(C)`. -/
noncomputable def familyAlgGlobalSectionsIso [S.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    [InnerFibration p] (hLifts : HasFiberwiseInertLifts p) :
    sectionSpace (familyAlgProj p q) (𝟙 S) ≅ (algebraSubcomplex (pOperad p) q : SSet.{u}) := by
  let e := familyMapsGlobalSectionsIso p q
  let incl := familyAlgSectionIncl p q (𝟙 S)
  have : Mono incl := mono_familyAlgSectionIncl p q (𝟙 S)
  have hInf : algebraSubcomplex (pOperad p) q =
      ⨅ s, (algebraSubcomplex (familyFiberMap p s) q).preimage (resAll p q s) := by
    refine algebraSubcomplex_eq_iInf_familyFibers hLifts (resAll p q) fun s ↦ ?_
    simp [resAll]
  have hmem (s : S _⦋0⦌) (x : (sectionSpace (familyMapsProj p q) (𝟙 S)) _⦋0⦌) :
      ((sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌) (s, x)) ∈
        (familyAlg p q).obj (op ⦋0⦌) ↔
      (resAll p q s).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) ∈
        (algebraSubcomplex (familyFiberMap p s) q).obj (op ⦋0⦌) := by
    let r := sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyMapsProj p q) (𝟙 S)
    have hpar := sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q)
      ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S) (𝟙 _) r
    rw [Category.comp_id r] at hpar
    have hcomp := congrArg
      (fun u : Δ[0] ⊗ sectionSpace (familyMapsProj p q) (𝟙 S) ⟶ familyMaps p q ↦
        u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, x))
      (hpar.symm.trans
        (sectionSpaceHomEquiv_comp_restriction (familyMapsProj p q) (𝟙 S) (SSet.const s) (𝟙 _)))
    have hv_eq : (sectionSpaceHomEquiv (familyMapsProj p q) (SSet.const s ≫ 𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, r.app (op ⦋0⦌) x) =
        (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌) (s, x) := by
      have hwr : (((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ _).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0, x)) = (s, x) := by
        apply Prod.ext
        · change ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = s
          exact SSet.yonedaEquiv_const s
        · rfl
      change (sectionSpaceHomEquiv (familyMapsProj p q) (SSet.const s ≫ 𝟙 S) _ (𝟙 _)).val.app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, r.app (op ⦋0⦌) x) =
          (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌)
            (((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ▷ _).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0, x)) at hcomp
      exact hcomp.trans (congrArg _ hwr)
    rw [← hv_eq]
    obtain ⟨hs, hmap⟩ := familyMapsVertexMap_of_pointSection p q (Category.comp_id (SSet.const s))
      (r.app (op ⦋0⦌) x)
    have hres_eq : (familyMapsPointSectionsIso p q (Category.comp_id (SSet.const s))).hom.app (op ⦋0⦌)
        (r.app (op ⦋0⦌) x) = (resAll p q s).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (congr_app (familyMapsRestriction_comp_iso p q s) (op ⦋0⦌)) x
    dsimp only [familyAlg]
    rw [← hres_eq, mem_fullSubcategory_obj_zero, mem_algebraSubcomplex_zero, hmap]
    have hnd : ∀ {t : S _⦋0⦌} (ht : t = s) (F : familyFiber p t ⟶ C),
        IsOperadMap (familyFiberMap p t) q F ↔
          IsOperadMap (familyFiberMap p s) q (Eq.ndrec (motive := fun r ↦ familyFiber p r ⟶ C) F ht) := by
      rintro t rfl F; rfl
    exact hnd hs _
  have hrange : Subcomplex.range (incl ≫ e.hom) ≤ algebraSubcomplex (pOperad p) q := by
    rw [hInf]
    rintro d _ ⟨y, rfl⟩
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    intro s v
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine (mem_fullSubcategory_obj_zero _ _).1 ((hmem s _).1 ?_)
    have hcomp := sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl (𝟙 S)
      (𝟙 (sectionSpace (familyAlgProj p q) (𝟙 S)))
    rw [Category.id_comp] at hcomp
    have hpar := sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) (𝟙 S)
      (𝟙 (sectionSpace (familyMapsProj p q) (𝟙 S))) incl
    rw [Category.comp_id incl] at hpar
    have hnat := congrArg (fun u : S ⊗ sectionSpace (familyAlgProj p q) (𝟙 S) ⟶ familyMaps p q ↦
      u.app (op ⦋0⦌) (s, (sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y))
      (hpar.symm.trans hcomp)
    have hmem_alg : (((sectionSpaceHomEquiv (familyAlgProj p q) (𝟙 S) _ (𝟙 _)).val ≫
        (familyAlg p q).ι).app (op ⦋0⦌) (s,
          (sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y)) ∈ (familyAlg p q).obj (op ⦋0⦌) :=
      ((sectionSpaceHomEquiv (familyAlgProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌)
        (s, (sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y)).property
    have hwl : ((S ◁ incl).app (op ⦋0⦌) (s,
        (sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y)) =
        (s, incl.app (op ⦋0⦌) ((sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y)) := rfl
    change ((sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌)
      (s, incl.app (op ⦋0⦌) ((sectionSpace (familyAlgProj p q) (𝟙 S)).map v.op y))) ∈ _
    rw [← hwl]
    exact hnat.symm ▸ hmem_alg
  have hlift := exists_lift_familyAlgSection p q (𝟙 S)
    ((algebraSubcomplex (pOperad p) q).ι ≫ e.inv) (fun s a ↦ by
      have hpar := sectionSpaceHomEquiv_comp_parameter (familyMapsProj p q) (𝟙 S)
        (𝟙 (sectionSpace (familyMapsProj p q) (𝟙 S)))
        ((algebraSubcomplex (pOperad p) q).ι ≫ e.inv)
      rw [Category.comp_id ((algebraSubcomplex (pOperad p) q).ι ≫ e.inv)] at hpar
      have hnat := congrArg
        (fun u : S ⊗ (algebraSubcomplex (pOperad p) q : SSet.{u}) ⟶ familyMaps p q ↦
          u.app (op ⦋0⦌) (s, a)) hpar
      rw [hnat]
      change (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) _ (𝟙 _)).val.app (op ⦋0⦌)
        (s, ((algebraSubcomplex (pOperad p) q).ι ≫ e.inv).app (op ⦋0⦌) a) ∈ _
      refine (hmem s _).2 ?_
      have heinv : e.hom.app (op ⦋0⦌)
          (((algebraSubcomplex (pOperad p) q).ι ≫ e.inv).app (op ⦋0⦌) a) =
          (algebraSubcomplex (pOperad p) q).ι.app (op ⦋0⦌) a := by
        rw [NatTrans.comp_app, types_comp_apply]
        exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) _
      rw [heinv]
      have ha' : ((algebraSubcomplex (pOperad p) q).ι.app (op ⦋0⦌) a) ∈
          (⨅ s, (algebraSubcomplex (familyFiberMap p s) q).preimage (resAll p q s)).obj (op ⦋0⦌) :=
        hInf ▸ a.property
      rw [Subfunctor.iInf_obj, Set.mem_iInter] at ha'
      exact ha' s)
  let invMap := hlift.choose
  have hinv : invMap ≫ incl = (algebraSubcomplex (pOperad p) q).ι ≫ e.inv :=
    hlift.choose_spec
  exact
    { hom := Subcomplex.lift (incl ≫ e.hom) hrange
      inv := invMap
      hom_inv_id := by
        rw [← cancel_mono incl, Category.assoc, hinv, Subcomplex.lift_ι_assoc, Category.assoc,
          e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (algebraSubcomplex (pOperad p) q).ι, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc, hinv, Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp] }

theorem familyAlgGlobalSectionsIso_hom_ι [S.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    [InnerFibration p] (hLifts : HasFiberwiseInertLifts p) :
    (familyAlgGlobalSectionsIso p q hLifts).hom ≫ (algebraSubcomplex (pOperad p) q).ι =
      familyAlgSectionIncl p q (𝟙 S) ≫ (familyMapsGlobalSectionsIso p q).hom := by
  unfold familyAlgGlobalSectionsIso
  dsimp only
  exact Subcomplex.lift_ι _ _

/-- Restriction of global sections of `familyAlgProj p q` to a vertex `s` satisfies the
characterization of `resAlg s` in `HASpec.familyFreeAlgebras`. -/
theorem familyAlgRestriction_comp_iso [S.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    [InnerFibration p] (hLifts : HasFiberwiseInertLifts p) (s : S _⦋0⦌) :
    (familyAlgGlobalSectionsIso p q hLifts).inv ≫
      sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyAlgProj p q) (𝟙 S) ≫
      (familyAlgPointSectionsIso p q (Category.comp_id (SSet.const s))).hom ≫
      (algebraSubcomplex (familyFiberMap p s) q).ι =
    (algebraSubcomplex (pOperad p) q).ι ≫ resAll p q s := by
  have h1 := familyAlgPointSectionsIso_hom_ι p q (Category.comp_id (SSet.const s))
  have h2 : (familyAlgGlobalSectionsIso p q hLifts).inv ≫ familyAlgSectionIncl p q (𝟙 S) =
      (algebraSubcomplex (pOperad p) q).ι ≫ (familyMapsGlobalSectionsIso p q).inv := by
    rw [← cancel_mono (familyMapsGlobalSectionsIso p q).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← familyAlgGlobalSectionsIso_hom_ι p q hLifts,
      Iso.inv_hom_id_assoc]
  have hcomm : sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
        (familyAlgProj p q) (𝟙 S) ≫ familyAlgSectionIncl p q (SSet.const s ≫ 𝟙 S) =
      familyAlgSectionIncl p q (𝟙 S) ≫
        sectionSpaceRestriction (SSet.const s) (familyMapsProj p q) (𝟙 S) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, sectionSpacePostcompose_fst]
      have hres1 : sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
          (familyAlgProj p q) (𝟙 S) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (pre (SSet.const s)).app (familyAlg p q : SSet.{u}) :=
        pullback.lift_fst _ _ _
      have hres2 : sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
          (familyMapsProj p q) (𝟙 S) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (pre (SSet.const s)).app (familyMaps p q) :=
        pullback.lift_fst _ _ _
      rw [reassoc_of% hres1, hres2, sectionSpacePostcompose_fst_assoc, (pre _).naturality]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, ← Category.assoc (sectionSpaceRestriction _ _ _), hcomm, Category.assoc,
    familyMapsRestriction_comp_iso, ← Category.assoc, h2, Category.assoc, Iso.inv_hom_id_assoc]

/-! ### The forgetful map `familyForgetOne p q : familyAlg p q ⟶ (familyFunObj p q).left` -/

/-- The forgetful map `familyMaps p q ⟶ (familyFunObj p q).left` over `S`. -/
noncomputable def familyMapsForgetOneOver :
    Over.mk (familyMapsProj p q) ⟶ familyFunObj p q :=
  (transposeEquiv (pOne p) (familyMapsProj p q) (fiberOne q)).symm
    (pullback.lift
      (pullback.lift (pullback.fst (pOne p) (familyMapsProj p q) ≫
          pullback.fst (pOperad p) (SSet.const oneObj))
        (pullback.snd (pOne p) (familyMapsProj p q))
        (by rw [Category.assoc, ← pOne, pullback.condition]) ≫
        (familyMapsHomEquiv p q (familyMapsProj p q) ⟨𝟙 _, Category.id_comp _⟩).val)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc, (familyMapsHomEquiv p q _ _).property, pullback.lift_fst_assoc,
          Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          SSet.comp_const]))

/-- The forgetful map `familyAlg p q ⟶ (familyFunObj p q).left` over `S`. -/
@[expose] noncomputable def familyForgetOne : (familyAlg p q : SSet.{u}) ⟶ (familyFunObj p q).left :=
  (familyAlg p q).ι ≫ (familyMapsForgetOneOver p q).left

theorem familyForgetOne_comp :
    familyForgetOne p q ≫ familyFunProj p q = familyAlgProj p q := by
  rw [familyForgetOne, Category.assoc, Over.w (familyMapsForgetOneOver p q)]
  rfl

/-- Compatibility of `familyForgetOne p q` with `forgetOne (pOperad p) q` on global sections. -/
theorem familyForgetOne_globalSections [S.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    [InnerFibration p] (hLifts : HasFiberwiseInertLifts p) :
    (familyAlgGlobalSectionsIso p q hLifts).inv ≫
      sectionSpacePostcompose (familyAlgProj p q) (familyFunProj p q) (familyForgetOne p q)
        (familyForgetOne_comp p q) (𝟙 S) ≫
      (familyFunGlobalSectionsIso p q).hom =
    forgetOne (pOperad p) q := by
  let A := (algebraSubcomplex (pOperad p) q : SSet.{u})
  let post := sectionSpacePostcompose (familyAlgProj p q) (familyFunProj p q)
    (familyForgetOne p q) (familyForgetOne_comp p q) (𝟙 S)
  rw [← Category.assoc, show ((familyAlgGlobalSectionsIso p q hLifts).inv ≫ post) ≫
      (familyFunGlobalSectionsIso p q).hom =
      familyFunGlobalSectionsHomEquiv p q A
        ((familyAlgGlobalSectionsIso p q hLifts).inv ≫ post) by
    simpa [familyFunGlobalSectionsIso] using
      (familyFunGlobalSectionsHomEquiv_natural p q ((familyAlgGlobalSectionsIso p q hLifts).inv ≫ post)
        (𝟙 _)).symm]
  apply uncurry_injective
  simp only [familyFunGlobalSectionsHomEquiv, Equiv.coe_fn_mk, uncurry_curry, forgetOne]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    let gSec := (familyAlgGlobalSectionsIso p q hLifts).inv
    have hgSec_incl : gSec ≫ familyAlgSectionIncl p q (𝟙 S) =
        (algebraSubcomplex (pOperad p) q).ι ≫ (familyMapsGlobalSectionsIso p q).inv := by
      rw [← cancel_mono (familyMapsGlobalSectionsIso p q).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, ← familyAlgGlobalSectionsIso_hom_ι p q hLifts,
        Iso.inv_hom_id_assoc]
    have hval : (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A (gSec ≫ post)).val =
        (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A
          ((algebraSubcomplex (pOperad p) q).ι ≫ (familyMapsGlobalSectionsIso p q).inv)).val ≫
          (familyMapsForgetOneOver p q).left := by
      rw [sectionSpaceHomEquiv_postcompose (familyForgetOne p q) (familyForgetOne_comp p q) (𝟙 S) gSec,
        ← hgSec_incl,
        sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl (𝟙 S) gSec,
        Category.assoc, familyForgetOne]
    let mMap := (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A
      ((algebraSubcomplex (pOperad p) q).ι ≫ (familyMapsGlobalSectionsIso p q).inv)).val
    have hmProj : mMap ≫ familyMapsProj p q = fst S A := by
      simpa using (sectionSpaceHomEquiv (familyMapsProj p q) (𝟙 S) A _).property
    let mOver : Over.mk (fst S A) ⟶ Over.mk (familyMapsProj p q) := Over.homMk mMap hmProj
    have hoverEq : Over.homMk (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A (gSec ≫ post)).val
        (by simpa using (sectionSpaceHomEquiv (familyFunProj p q) (𝟙 S) A (gSec ≫ post)).property) =
        mOver ≫ familyMapsForgetOneOver p q := by
      apply Over.OverMorphism.ext
      exact hval
    rw [hoverEq, transposeEquiv_precompose, familyMapsForgetOneOver, Equiv.apply_symm_apply,
      Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
    have hpre : (familyMapsHomEquiv p q (fst S A) ⟨mMap, hmProj⟩).val =
        pullback.map (pBase p) (fst S A) (pBase p) (familyMapsProj p q) (𝟙 O) mMap (𝟙 S)
          (by simp) (by simpa using hmProj.symm) ≫
        (familyMapsHomEquiv p q (familyMapsProj p q) ⟨𝟙 _, Category.id_comp _⟩).val := by
      have h0 := familyMapsHomEquiv_precomp p q mMap hmProj (𝟙 _) (Category.id_comp _)
      refine Eq.trans ?_ h0
      exact congrArg (fun u ↦ (familyMapsHomEquiv p q (fst S A) u).val)
        (Subtype.ext (Category.comp_id mMap).symm)
    have hι : (overMappingSpaceHomEquiv (Over.mk (pOperad p)) (Over.mk q) A
        (algebraSubcomplex (pOperad p) q).ι).val =
        (isPullback_prod_fst (pBase p) A).isoPullback.hom ≫
          (familyMapsHomEquiv p q (fst S A) ⟨mMap, hmProj⟩).val := by
      have h1 : (algebraSubcomplex (pOperad p) q).ι =
          familyMapsGlobalSectionsHomEquiv p q A
            ((algebraSubcomplex (pOperad p) q).ι ≫ (familyMapsGlobalSectionsIso p q).inv) := by
        rw [familyMapsGlobalSectionsHomEquiv_natural]
        simp only [familyMapsGlobalSectionsIso, Equiv.apply_symm_apply, Category.comp_id]
      conv_lhs => rw [h1]
      simp [familyMapsGlobalSectionsHomEquiv, mMap]
    rw [hι, hpre]
    have hmid : ((isPullback_prod_fst (pOne p) A).isoPullback.hom ≫ (Over.mk (pOne p) ◁ mOver).left) ≫
        pullback.lift
          (pullback.fst (pOne p) (familyMapsProj p q) ≫ pullback.fst (pOperad p) (SSet.const oneObj))
          (pullback.snd (pOne p) (familyMapsProj p q))
          (by rw [Category.assoc, ← pOne, pullback.condition]) =
        (pullback.fst (pOperad p) (SSet.const oneObj) ▷ A ≫
          (isPullback_prod_fst (pBase p) A).isoPullback.hom) ≫
        pullback.map (pBase p) (fst S A) (pBase p) (familyMapsProj p q) (𝟙 O) mMap (𝟙 S)
          (by simp) (by simpa using hmProj.symm) := by
      have hw_fst : (Over.mk (pOne p) ◁ mOver).left ≫ pullback.fst (pOne p) (familyMapsProj p q) =
          pullback.fst (pOne p) (fst S A) := Over.whiskerLeft_left_fst mOver
      have hw_snd : (Over.mk (pOne p) ◁ mOver).left ≫ pullback.snd (pOne p) (familyMapsProj p q) =
          pullback.snd (pOne p) (fst S A) ≫ mMap := Over.whiskerLeft_left_snd mOver
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, reassoc_of% hw_fst,
          IsPullback.isoPullback_hom_fst_assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
          Category.assoc, IsPullback.isoPullback_hom_fst]
        exact (whiskerRight_fst _ _).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, hw_snd,
          IsPullback.isoPullback_hom_snd_assoc, Category.assoc, pullback.lift_snd,
          Category.assoc, IsPullback.isoPullback_hom_snd_assoc]
        change (pOne p ▷ A) ≫ mMap =
          (pullback.fst (pOperad p) (SSet.const oneObj) ▷ A ≫ pBase p ▷ A) ≫ mMap
        rw [← comp_whiskerRight]
    exact (congrArg (· ≫ (familyMapsHomEquiv p q (familyMapsProj p q) ⟨𝟙 _, Category.id_comp _⟩).val)
      hmid).trans (by simp only [Category.assoc]; rfl)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Compatibility of `familyForgetOne p q` with `forgetOne (familyFiberMap p s) q` on sections
over `b = SSet.const s`. -/
theorem familyForgetOne_pointSections {b : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌}
    (hb : b = SSet.const s) :
    (familyAlgPointSectionsIso p q hb).inv ≫
      sectionSpacePostcompose (familyAlgProj p q) (familyFunProj p q) (familyForgetOne p q)
        (familyForgetOne_comp p q) b ≫
      (familyFunPointSectionsIso p q hb).hom =
    forgetOne (familyFiberMap p s) q := by
  let A := (algebraSubcomplex (familyFiberMap p s) q : SSet.{u})
  let post := sectionSpacePostcompose (familyAlgProj p q) (familyFunProj p q)
    (familyForgetOne p q) (familyForgetOne_comp p q) b
  rw [← Category.assoc, show ((familyAlgPointSectionsIso p q hb).inv ≫ post) ≫
      (familyFunPointSectionsIso p q hb).hom =
      familyFunPointSectionsHomEquiv p q hb A
        ((familyAlgPointSectionsIso p q hb).inv ≫ post) by
    simpa [familyFunPointSectionsIso] using
      (familyFunPointSectionsHomEquiv_natural p q hb ((familyAlgPointSectionsIso p q hb).inv ≫ post)
        (𝟙 _)).symm]
  apply uncurry_injective
  simp only [familyFunPointSectionsHomEquiv, Equiv.coe_fn_mk, uncurry_curry, forgetOne]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    let gSec := (familyAlgPointSectionsIso p q hb).inv
    have hgSec_incl : gSec ≫ familyAlgSectionIncl p q b =
        (algebraSubcomplex (familyFiberMap p s) q).ι ≫ (familyMapsPointSectionsIso p q hb).inv := by
      rw [← cancel_mono (familyMapsPointSectionsIso p q hb).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, ← familyAlgPointSectionsIso_hom_ι p q hb,
        Iso.inv_hom_id_assoc]
    have hval : (sectionSpaceHomEquiv (familyFunProj p q) b A (gSec ≫ post)).val =
        (sectionSpaceHomEquiv (familyMapsProj p q) b A
          ((algebraSubcomplex (familyFiberMap p s) q).ι ≫
            (familyMapsPointSectionsIso p q hb).inv)).val ≫
          (familyMapsForgetOneOver p q).left := by
      rw [sectionSpaceHomEquiv_postcompose (familyForgetOne p q) (familyForgetOne_comp p q) b gSec,
        ← hgSec_incl,
        sectionSpaceHomEquiv_postcompose (familyAlg p q).ι rfl b gSec,
        Category.assoc, familyForgetOne]
    let mMap := (sectionSpaceHomEquiv (familyMapsProj p q) b A
      ((algebraSubcomplex (familyFiberMap p s) q).ι ≫
        (familyMapsPointSectionsIso p q hb).inv)).val
    have hmProj : mMap ≫ familyMapsProj p q = fst Δ[0] A ≫ b :=
      (sectionSpaceHomEquiv (familyMapsProj p q) b A _).property
    let mOver : Over.mk (fst Δ[0] A ≫ b) ⟶ Over.mk (familyMapsProj p q) :=
      Over.homMk mMap hmProj
    have hoverEq : Over.homMk
        (sectionSpaceHomEquiv (familyFunProj p q) b A (gSec ≫ post)).val
        (sectionSpaceHomEquiv (familyFunProj p q) b A (gSec ≫ post)).property =
        mOver ≫ familyMapsForgetOneOver p q := by
      apply Over.OverMorphism.ext
      exact hval
    rw [hoverEq, transposeEquiv_precompose, familyMapsForgetOneOver, Equiv.apply_symm_apply,
      Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
    have hpre : (familyMapsHomEquiv p q (fst Δ[0] A ≫ b) ⟨mMap, hmProj⟩).val =
        pullback.map (pBase p) (fst Δ[0] A ≫ b) (pBase p) (familyMapsProj p q) (𝟙 O) mMap (𝟙 S)
          (by simp) (by simpa using hmProj.symm) ≫
        (familyMapsHomEquiv p q (familyMapsProj p q) ⟨𝟙 _, Category.id_comp _⟩).val := by
      have h0 := familyMapsHomEquiv_precomp p q mMap hmProj (𝟙 _) (Category.id_comp _)
      refine Eq.trans ?_ h0
      exact congrArg (fun u ↦ (familyMapsHomEquiv p q (fst Δ[0] A ≫ b) u).val)
        (Subtype.ext (Category.comp_id mMap).symm)
    have hι : (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) A
        (algebraSubcomplex (familyFiberMap p s) q).ι).val =
        (isPullback_familyFiber_const p hb A).isoPullback.hom ≫
          (familyMapsHomEquiv p q (fst Δ[0] A ≫ b) ⟨mMap, hmProj⟩).val := by
      have h1 : (algebraSubcomplex (familyFiberMap p s) q).ι =
          familyMapsPointSectionsHomEquiv p q hb A
            ((algebraSubcomplex (familyFiberMap p s) q).ι ≫
              (familyMapsPointSectionsIso p q hb).inv) := by
        rw [familyMapsPointSectionsHomEquiv_natural]
        simp only [familyMapsPointSectionsIso, Equiv.apply_symm_apply, Category.comp_id]
      conv_lhs => rw [h1]
      simp [familyMapsPointSectionsHomEquiv, mMap]
    rw [hι, hpre]
    have hmid : ((isPullback_fiberOne_const p hb A).isoPullback.hom ≫ (Over.mk (pOne p) ◁ mOver).left) ≫
        pullback.lift
          (pullback.fst (pOne p) (familyMapsProj p q) ≫ pullback.fst (pOperad p) (SSet.const oneObj))
          (pullback.snd (pOne p) (familyMapsProj p q))
          (by rw [Category.assoc, ← pOne, pullback.condition]) =
        (pullback.fst (familyFiberMap p s) (SSet.const oneObj) ▷ A ≫
          (isPullback_familyFiber_const p hb A).isoPullback.hom) ≫
        pullback.map (pBase p) (fst Δ[0] A ≫ b) (pBase p) (familyMapsProj p q) (𝟙 O) mMap (𝟙 S)
          (by simp) (by simpa using hmProj.symm) := by
      have hw_fst : (Over.mk (pOne p) ◁ mOver).left ≫ pullback.fst (pOne p) (familyMapsProj p q) =
          pullback.fst (pOne p) (fst Δ[0] A ≫ b) := Over.whiskerLeft_left_fst mOver
      have hw_snd : (Over.mk (pOne p) ◁ mOver).left ≫ pullback.snd (pOne p) (familyMapsProj p q) =
          pullback.snd (pOne p) (fst Δ[0] A ≫ b) ≫ mMap := Over.whiskerLeft_left_snd mOver
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, reassoc_of% hw_fst,
          IsPullback.isoPullback_hom_fst_assoc, Category.assoc (_ ≫ _), pullback.lift_fst,
          Category.comp_id, Category.assoc (_ ▷ A), IsPullback.isoPullback_hom_fst, Category.assoc,
          incFiberOne, pullback.lift_fst]
        exact (whiskerRight_fst_assoc _ _ _).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, hw_snd,
          IsPullback.isoPullback_hom_snd_assoc, Category.assoc (_ ≫ _), pullback.lift_snd,
          Category.assoc, IsPullback.isoPullback_hom_snd_assoc]
        change (stdSimplex.isTerminalObj₀.from _ ▷ A) ≫ mMap =
          ((pullback.fst (familyFiberMap p s) (SSet.const oneObj) ▷ A) ≫
            (stdSimplex.isTerminalObj₀.from _ ▷ A)) ≫ mMap
        rw [← comp_whiskerRight]
        congr 2
    exact (congrArg (· ≫ (familyMapsHomEquiv p q (familyMapsProj p q) ⟨𝟙 _, Category.id_comp _⟩).val)
      hmid).trans (by simp only [Category.assoc]; rfl)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The fiber of `familyForgetOne p q` over `s` is conjugated to `forgetOne (familyFiberMap p s) q`. -/
theorem familyForgetOne_fiber (s : S _⦋0⦌) :
    ((sectionSpaceConstIsoFiber (familyAlgProj p q) s).symm ≪≫
        familyAlgPointSectionsIso p q rfl).inv ≫
      pullback.lift (pullback.fst (familyAlgProj p q) (SSet.const s) ≫ familyForgetOne p q)
        (pullback.snd (familyAlgProj p q) (SSet.const s))
        (by rw [Category.assoc, familyForgetOne_comp, pullback.condition]) ≫
      ((sectionSpaceConstIsoFiber (familyFunProj p q) s).symm ≪≫
        familyFunPointSectionsIso p q rfl).hom =
    forgetOne (familyFiberMap p s) q := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  rw [← sectionSpaceConstIsoFiber_naturality_assoc (familyForgetOne p q)
      (familyForgetOne_comp p q) s, Iso.hom_inv_id_assoc]
  exact familyForgetOne_pointSections p q rfl

end Setup

end HigherAlgebra.Operad.FamilyAlgebraFibrations
