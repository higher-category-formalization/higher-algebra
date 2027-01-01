module

public import HASpec.Ch02.S04.S03.I016
import HigherAlgebra.Quasicategory.OvercategoryEvaluation
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import all HigherToposTheory.Chapter2.LocallyCartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherAlgebra.Operad.InitialObjects
import all HigherAlgebra.Operad.UnitalInclusions
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherAlgebra.Quasicategory.NerveCommaObject
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.NerveProductComparison
import LeanFormalizations.Quasicategories.RightMappingSpaceEdgeBaseChange
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherAlgebra.Operad.CocartesianOperadAlgebras
import all HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.Generalized.FamilyEdges
import HigherAlgebra.Quasicategory.CocartesianPrecomposition
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.CategoricalFibrationNerve
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Operads.CocartesianLifts
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.IsofibrationEquivalenceCriterion
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Fintype.Card
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherAlgebra.Operad.CoproductDiagramAlgebras
import all HigherAlgebra.Operad.CoproductDiagramEdges
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherAlgebra.Operad.Generalized.FamilyCriterion
import HigherAlgebra.Operad.Generalized.FamilyFibers
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  Limits MonoidalClosed SSet
open HigherAlgebra.Operad.CoproductDiagrams FinitePointed.ChosenInput
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HABook

variable {O X Y C : SSet.{u}}

/-- The comparison uses the literal restriction of the underlying map over finite pointed sets. -/
private def UnaryComparison (r : O ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
    Prop :=
  ∃ R : (algebraSubcomplex r q : SSet.{u}) ⟶
      (ihom (nerveFiber r (FinitePointed.obj 1))).obj (nerveFiber q (FinitePointed.obj 1)),
    R ≫ (ihom (nerveFiber r (FinitePointed.obj 1))).map (nerveFiberι q (FinitePointed.obj 1)) =
      (algebraSubcomplex r q).ι ≫ pullback.fst _ _ ≫
        (pre (nerveFiberι r (FinitePointed.obj 1))).app X ∧ IsCategoricalEquivalence R

/-- The reduction to coproduct diagrams on p. 301 works for an arbitrary source over Fin*. -/
private theorem unaryComparison_of_diagrams [X.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) {q : X ⟶ FinitePointed.nerve.{u}}
    (hq : IsInfinityOperad q) {q' : Y ⟶ FinitePointed.nerve.{u}}
    (e : ∀ K : Over FinitePointed.nerve.{u},
      (K ⟶ Over.mk q') ≃ (pullback K.hom (nerveMap projection) ⟶ C))
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk q'),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g)
    {F : X ⟶ Y} (hF : F ≫ q' = q) (h : IsCategoricalEquivalence F)
    (hC : UnaryComparison r (family C).hom) : UnaryComparison r q := by
  obtain ⟨R', hR', hR'e⟩ := hC
  obtain ⟨θ, -⟩ := exists_iso_family e he
  obtain ⟨R, hR⟩ := exists_restriction_nerveFiber r q (FinitePointed.obj 1)
  have h₁ : ((algebraSubcomplex r q).ι ≫ R) ≫ _ = _ :=
    (Category.assoc _ _ _).trans (congrArg ((algebraSubcomplex r q).ι ≫ ·) hR)
  have hθ : θ.hom.left ≫ (family C).hom = q' := Over.w θ.hom
  refine ⟨_, h₁, isCategoricalEquivalence_restriction_of_equivalence r hq isInfinityOperad_family
    (F := F ≫ θ.hom.left) (by rw [Category.assoc, hθ, hF]) ?_ _ h₁ hR' hR'e⟩
  exact (isCategoricalEquivalence_iff_categoricalEquivalences _).2 (MorphismProperty.comp_mem _ _ _
    ((isCategoricalEquivalence_iff_categoricalEquivalences F).1 h)
    (categoricalEquivalences.of_isIso _))

open CartesianMonoidalCategory MonoidalCategory Opposite
open HigherToposTheory (IsRelativeInitial)
open LeanFormalizations.Quasicategories (cylinderToPrefixJoin)

/-- Identify the cylinder edges of the reviewed cones with the legs used by the family criterion. -/
private theorem coneLeg {J : Type u} (i : J) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) ≫
      cylinderToPrefixJoin (nerve (Discrete J)) = discreteConeLeg i := by
  let t := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let l := lift (𝟙 (Δ[1] : SSet.{u})) t
  have h₁ : l ≫ ((Δ[1] : SSet.{u}) ◁ discreteVertex i) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) := by
    unfold l
    rw [lift_whiskerLeft]
    exact congrArg (lift (𝟙 (Δ[1] : SSet.{u})))
      (SSet.comp_const t (Z := nerve (Discrete J)) (ComposableArrows.mk₀ (Discrete.mk i)))
  have h₂ : l ≫ cylinderToPrefixJoin Δ[0] =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).mp
    rw [LeanFormalizations.Quasicategories.cylinderToPrefixJoin_stdSimplex, Category.assoc,
      LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std, Iso.inv_hom_id]
    exact lift_fst _ _
  rw [← h₁, Category.assoc,
    LeanFormalizations.Quasicategories.cylinderToPrefixJoin_naturality, ← Category.assoc, h₂]
  rfl

open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)

/-- Condition (∗) of p. 301, on the actual chosen-input pullback. -/
private def InvertsInert (r : O ⟶ FinitePointed.nerve.{u}) [C.Quasicategory]
    (A : pullback r (nerveMap projection) ⟶ C) : Prop :=
  ∀ d : (Δ[1] : SSet.{u}) ⟶ pullback r (nerveMap projection),
    IsInertEdge r (d ≫ pullback.fst _ _) → IsEquivalenceEdge (d ≫ A)

private theorem evaluation_inverts [C.Quasicategory] :
    InvertsInert (family C).hom (evaluation C) := by
  intro d hd
  obtain ⟨⟨M, N, f, hf, hi⟩, hc⟩ := hd
  have hw := hf.symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (d ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  obtain ⟨i, j, hij, hg⟩ := exists_eq_inputEdge (α := f) hw
  let A : FinitePointed.ChosenInput.{u} := ⟨M, i⟩
  let B : FinitePointed.ChosenInput.{u} := ⟨N, j⟩
  let a : A ⟶ B := ⟨f, hij⟩
  let u := Edge.mk' (SSet.yonedaEquiv d)
  have hu : SSet.yonedaEquiv.symm u.edge = d := Equiv.symm_apply_apply _ _
  rw [← hu, SSet.yonedaEquiv_symm_comp]
  apply (isEquivalenceEdge_edge_iff (u.map (evaluation C))).2
  refine isIso_homMk_map_evaluation (f := a) hi ?_ ⟨?_, ?_⟩
  · refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp, hu]
    exact hg
  · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hu]
    exact hf
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hu]
    exact hc

private theorem operadMap_iff_invertsInert [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (F : Over.mk r ⟶ family C) :
    IsOperadMap r (family C).hom F.left ↔ InvertsInert r (classify r C F) := by
  have hw : F.left ≫ (family C).hom = r := Over.w F
  constructor
  · intro h d hd
    rw [classify_eq_restrict F, ← Category.assoc]
    apply evaluation_inverts
    rw [Category.assoc, restrict, pullback.lift_fst, ← Category.assoc]
    exact h.2 _ hd
  · refine fun h ↦ ⟨hw, fun k hk ↦ ?_⟩
    obtain ⟨M, N, f, hf, hi⟩ := hk.1
    have he := (Category.assoc k _ _).trans ((congrArg (k ≫ ·) hw).trans hf)
    refine ⟨⟨M, N, f, he, hi⟩, isCocartesianEdge_of_components hi _ he fun g hg ↦ ?_⟩
    have hkg : k ≫ r = g ≫ nerveMap projection := by rw [← hw, ← Category.assoc, hg]
    have hcomp := component_classify_symm r (classify r C F) k g hkg
    rw [Equiv.symm_apply_apply] at hcomp
    rw [hcomp]
    exact h _ (by rw [pullback.lift_fst]; exact hk)

open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)

private def InertRestriction (r : O ⟶ FinitePointed.nerve.{u}) (C : SSet.{u}) [C.Quasicategory] :
    Prop :=
  IsCategoricalEquivalence
    ((functorSubcategory (pullback r (nerveMap projection)) C (InvertsInert r)).ι ≫
      (pre (fiberInclusion r)).app C)

/-- Transfer the restriction of diagrams satisfying (∗) to restriction of algebras. -/
private theorem unaryComparison_of_inertRestriction [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (h : InertRestriction r C) :
    UnaryComparison r (family C).hom := by
  let W := pullback r (nerveMap projection)
  let T := functorSubcategory W C (InvertsInert r)
  let A := algebraSubcomplex r (family C).hom
  have hp (x : (overMappingSpace (Over.mk r) (family C)) _⦋0⦌) :
      operadMapProperty r (family C).hom (HomotopyCategory.mk x) ↔
        InvertsInert r ((functionSpaceVertexEquiv W C).symm
          ((toDiagrams r C).app (op ⦋0⦌) x)) := by
    rw [functionSpaceVertexEquiv_symm_toDiagrams]
    exact operadMap_iff_invertsInert r (overMappingSpaceVertexEquiv (Over.mk r) (family C) x)
  have hp' (y : ((ihom W).obj C) _⦋0⦌) :
      InvertsInert r ((functionSpaceVertexEquiv W C).symm y) ↔
        operadMapProperty r (family C).hom
          (HomotopyCategory.mk ((inv (toDiagrams r C)).app (op ⦋0⦌) y)) := by
    rw [hp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
    rfl
  obtain ⟨Ψ, hΨ, hΨe⟩ : ∃ Ψ : (A : SSet.{u}) ⟶ (T : SSet.{u}),
      Ψ ≫ T.ι = A.ι ≫ toDiagrams r C ∧ categoricalEquivalences Ψ :=
    ⟨_, Subcomplex.lift_ι _ _,
      HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
        (operadMapProperty r (family C).hom)
        (fun z ↦ InvertsInert r ((functionSpaceVertexEquiv W C).symm
          (HomotopyCategory.objEquiv z))) (toDiagrams r C)
        (categoricalEquivalences.of_isIso _) hp fun {y₁ y₂} ⟨i⟩ ↦
          (hp' y₁).trans (((operadMapProperty r (family C).hom).prop_iff_of_iso
            ((mapHomotopyCategory (inv (toDiagrams r C))).mapIso i)).trans (hp' y₂).symm)⟩
  obtain ⟨R, hR⟩ := exists_restriction_nerveFiber r (family C).hom (FinitePointed.obj 1)
  refine ⟨A.ι ≫ R, (Category.assoc _ _ _).trans (congrArg (A.ι ≫ ·) hR),
    (isCategoricalEquivalence_iff_categoricalEquivalences _).2 ?_⟩
  have hf : fiberInclusion r ≫ pullback.fst _ _ = nerveFiberι r (FinitePointed.obj 1) :=
    pullback.lift_fst _ _ _
  have hs : fiberInclusion r ≫ pullback.snd _ _ =
      SSet.const (chosenInputVertex (FinitePointed.obj 1) ⟨0⟩) := pullback.lift_snd _ _ _
  have eq : (A.ι ≫ R) ≫ (ihom _).map (fiberProjection C (FinitePointed.obj 1) ⟨0⟩) =
      Ψ ≫ T.ι ≫ (pre (fiberInclusion r)).app C := by
    rw [Category.assoc, comp_map_fiberProjection r C _ _ hs (hR.trans (by rw [hf]; rfl)),
      reassoc_of% hΨ]
  refine MorphismProperty.of_postcomp _ _ _ (categoricalEquivalences.of_isIso
    ((ihom _).map (fiberProjection C (FinitePointed.obj 1) ⟨0⟩))) ?_
  rw [eq]
  exact MorphismProperty.comp_mem _ _ _ hΨe
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 h)

open SSet.HomotopyCategory (homMk homMk_comp_homMk)

/-- The two inputs used on pp. 301–302. There is an inert projection to a unary
object at every chosen input, and each such projection has a colocalizing section. -/
private def ChosenSections [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
  let W := pullback r (nerveMap projection)
  let P := overUnit (pullback.snd r (nerveMap projection))
  let I := fun {w d : W _⦋0⦌} (f : Edge w d) ↦
    IsInertEdge r (SSet.yonedaEquiv.symm (f.map (pullback.fst r (nerveMap projection))).edge)
  (∀ w : W _⦋0⦌, ∃ (d : W _⦋0⦌) (f : Edge w d), P (HomotopyCategory.mk d) ∧ I f) ∧
    ∀ {w d : W _⦋0⦌} (f : Edge w d), P (HomotopyCategory.mk d) → I f →
      ∃ s : Edge d w, homMk s ≫ homMk f = 𝟙 _ ∧ IsColocalizing P s

private theorem inert_comp [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    {x y z : O _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (τ : Edge.CompStruct e f g)
    (he : IsInertEdge r (SSet.yonedaEquiv.symm e.edge))
    (hf : IsInertEdge r (SSet.yonedaEquiv.symm f.edge)) :
    IsInertEdge r (SSet.yonedaEquiv.symm g.edge) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  obtain ⟨L, M, a, ha, ha', hca⟩ := isInertEdge_iff.mp he
  obtain ⟨M', N, b, hb, hb', hcb⟩ := isInertEdge_iff.mp hf
  obtain rfl : M = M' := congrArg (fun t : ComposableArrows FinitePointed.{u} 0 ↦ t.obj 0)
    (ha'.target.symm.trans hb'.source)
  exact isInertEdge_iff.mpr ⟨_, _, _, ha.comp hb, ha'.comp τ hb',
    (isCocartesianEdge_iff_of_compStruct τ hca).mp hcb⟩

private theorem inverts_iff [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (hs : ChosenSections r)
    (A : pullback r (nerveMap projection) ⟶ C) :
    InvertsInert r A ↔ InvertsColocalizing (overUnit (pullback.snd r (nerveMap projection))) A := by
  let a := pullback.fst r (nerveMap projection)
  let F := mapHomotopyCategory A
  constructor
  · intro h d w s₀ h₀
    obtain ⟨d', f, hd, hf⟩ := hs.1 w
    obtain ⟨s, hsf, hsc⟩ := hs.2 f hd hf
    obtain ⟨k, _, hk⟩ := h₀.2.exists_isIso hsc h₀.1 hd
    have hi : IsIso (F.map (homMk f)) := by
      have ht := h (SSet.yonedaEquiv.symm f.edge) (by rw [SSet.yonedaEquiv_symm_comp]; exact hf)
      rw [SSet.yonedaEquiv_symm_comp] at ht
      exact (isEquivalenceEdge_edge_iff (f.map A)).mp ht
    have hcomp : F.map (homMk s) ≫ F.map (homMk f) = 𝟙 _ := by
      rw [← F.map_comp, hsf, F.map_id]
    have : IsIso (F.map (homMk s)) := by
      rw [IsIso.eq_inv_of_inv_hom_id hcomp]
      infer_instance
    change IsIso (F.map (homMk s₀))
    rw [← hk, F.map_comp]
    infer_instance
  · intro h t ht
    obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
    let e := Edge.mk' v
    obtain ⟨d, f, hd, hf⟩ := hs.1 ((pullback r (nerveMap projection)).δ 0 v)
    obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct e f
    have hi {x} (l : Edge x d) (hl : IsInertEdge r (SSet.yonedaEquiv.symm (l.map a).edge)) :
        IsIso (F.map (homMk l)) := by
      obtain ⟨s, hsl, hsc⟩ := hs.2 l hd hl
      have : IsIso (F.map (homMk s)) := h s ⟨hd, hsc⟩
      have hcomp : F.map (homMk s) ≫ F.map (homMk l) = 𝟙 _ := by
        rw [← F.map_comp, hsl, F.map_id]
      rw [IsIso.eq_inv_of_hom_inv_id hcomp]
      infer_instance
    rw [SSet.yonedaEquiv_symm_comp] at ht ⊢
    have h₁ := hi f hf
    have h₂ := hi g (inert_comp r (τ.map a) ht hf)
    apply (isEquivalenceEdge_edge_iff (e.map A)).mpr
    change IsIso (F.map (homMk e))
    have : IsIso (F.map (homMk e) ≫ F.map (homMk f)) := by
      rw [← F.map_comp, homMk_comp_homMk τ]
      exact h₂
    exact IsIso.of_isIso_comp_right _ (F.map (homMk f))

private theorem restriction_of_sections [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (hs : ChosenSections r) : InertRestriction r C := by
  let P := overUnit (pullback.snd r (nerveMap projection))
  have h := isCategoricalEquivalence_restrict_invertsColocalizing (K := C) (P := P) fun w ↦ by
    obtain ⟨d, f, hd, hf⟩ := hs.1 w
    obtain ⟨s, _, hsc⟩ := hs.2 f hd hf
    exact ⟨d, s, hd, hsc⟩
  obtain ⟨θ, hθ⟩ := exists_iso_overUnit r
  have : IsIso ((pre θ.hom).app C) :=
    inferInstanceAs (IsIso ((internalHom.map θ.hom.op).app C))
  have heq : InvertsInert r (C := C) = InvertsColocalizing P := by
    funext A
    exact propext (inverts_iff r hs A)
  unfold InertRestriction
  rw [heq, ← hθ, pre_map, NatTrans.comp_app, ← Category.assoc]
  exact (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (MorphismProperty.comp_mem _ _ _ ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 h)
      (categoricalEquivalences.of_isIso _))

/-- An isomorphism of pointed sets transports the chosen non-basepoint. -/
private theorem projection_isofibration :
    quasicategoryIsofibrations (nerveMap projection.{u}) := by
  apply categoricalFibrations_le_quasicategoryIsofibrations
  apply categoricalFibrations_of_exists_isCocartesianLift
  intro M N f hf x hx
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : A.1 = M := congrArg (fun t : ComposableArrows FinitePointed.{u} 0 ↦ t.obj 0) hx
  have hi : (inv f).toFun (f.toFun (some A.2)) = some A.2 :=
    congrArg (fun k : A.1 ⟶ A.1 ↦ k.toFun (some A.2)) (IsIso.hom_inv_id f)
  obtain ⟨j, hj⟩ : ∃ j, f.toFun (some A.2) = some j := by
    cases h : f.toFun (some A.2) with
    | none => rw [h, (inv f).map_point] at hi; contradiction
    | some j => exact ⟨j, rfl⟩
  let B : FinitePointed.ChosenInput.{u} := ⟨N, j⟩
  let g : A ⟶ B := ⟨f, hj⟩
  have hg : IsIso g := ⟨⟨inv f, hj ▸ hi⟩, Subtype.ext (IsIso.hom_inv_id f),
    Subtype.ext (IsIso.inv_hom_id f)⟩
  have : IsIso (homMk (nerve.edgeMk g)) :=
    (HigherToposTheory.isIso_homMk_nerve_iff _).2 (by rw [nerve.homEquiv_edgeMk]; exact hg)
  have : InnerFibration (nerveMap projection.{u}) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  exact ⟨_, nerve.edgeMk g, nerveMap_app_mk₁ projection g,
    isCocartesianEdge_of_isIso_homMk _ _⟩

/-- Pull the specified source equivalence back along Γ∗. The map r itself need not be
a categorical fibration. -/
private theorem chosenInput_equivalence [O.Quasicategory] [Y.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : Y ⟶ FinitePointed.nerve.{u}}
    (E : Over.mk r ⟶ Over.mk p) (he : IsCategoricalEquivalence E.left) :
    IsCategoricalEquivalence (restrict E) := by
  apply (isCategoricalEquivalence_iff_categoricalEquivalences _).2
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap
    (C := O) (C' := Y) (p := 𝟙 _) (q := 𝟙 _) (r := E.left) (IsPullback.of_hasPullback r _)
    (IsPullback.of_hasPullback p _) projection_isofibration projection_isofibration
    (by rw [Category.comp_id]; exact (Over.w E).symm) (by simp)
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 he)
    (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
    (pullback.lift_fst _ _ _) (by rw [Category.comp_id]; exact pullback.lift_snd _ _ _)

/-- Apply the mapping-space comparison of p. 301 to the identity of the unary target. -/
private theorem section_of_colocalizing {W : SSet.{u}} [W.Quasicategory]
    {P : ObjectProperty W.HomotopyCategory} {w d : W _⦋0⦌} {f : Edge w d}
    (hd : P (HomotopyCategory.mk d)) (hf : IsColocalizing P f) :
    ∃ s : Edge d w, homMk s ≫ homMk f = 𝟙 _ ∧ IsColocalizing P s := by
  obtain ⟨k, hk⟩ := (hf.bijective_comp_homMk hd).surjective (𝟙 _)
  obtain ⟨s, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom k
  have hw : homMk s ≫ homMk f = homMk (Edge.id d) := hk.trans (HomotopyCategory.homMk_id d).symm
  have : IsIso (homMk (Edge.id d)) := by rw [HomotopyCategory.homMk_id]; infer_instance
  exact ⟨s, hk, (hf.comp_iff hw).mpr (isColocalizing_of_isIso_homMk (Edge.id d))⟩

private def HasUnaryProjections (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
  let W := pullback r (nerveMap projection)
  ∀ w : W _⦋0⦌, ∃ (d : W _⦋0⦌) (f : Edge w d),
    overUnit (pullback.snd r (nerveMap projection)) (HomotopyCategory.mk d) ∧
    IsInertEdge r (SSet.yonedaEquiv.symm (f.map (pullback.fst r (nerveMap projection))).edge)

/-- The mapping-space assertion on p. 301 before choosing a section. -/
private def UnaryMapping [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
  let W := pullback r (nerveMap projection)
  let P := overUnit (pullback.snd r (nerveMap projection))
  ∀ {w d : W _⦋0⦌} (f : Edge w d), P (HomotopyCategory.mk d) →
    IsInertEdge r (SSet.yonedaEquiv.symm (f.map (pullback.fst r (nerveMap projection))).edge) →
      IsColocalizing P f

private theorem sections_of_unaryMapping [O.Quasicategory] [Y.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : Y ⟶ FinitePointed.nerve.{u}}
    {e : O ⟶ Y} (he : IsOperadMap r p e) (heq : IsCategoricalEquivalence e)
    (hr : HasUnaryProjections r) (hp : UnaryMapping p) : ChosenSections r := by
  let E : Over.mk r ⟶ Over.mk p := Over.homMk e he.1
  let a := pullback.fst r (nerveMap projection)
  let b := pullback.fst p (nerveMap projection)
  let G := restrict E
  have hG := chosenInput_equivalence E heq
  have hff := ((HigherToposTheory.SimplicialMap.isGeometricEquivalence_iff G).mp hG).1
  have hfst : G ≫ b = a ≫ e := pullback.lift_fst _ _ _
  have hsnd : G ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hu (z : (pullback r (nerveMap projection)) _⦋0⦌)
      (hz : overUnit (pullback.snd r (nerveMap projection)) (HomotopyCategory.mk z)) :
      overUnit (pullback.snd p (nerveMap projection)) (HomotopyCategory.mk (G.app (op ⦋0⦌) z)) :=
    by
      unfold overUnit at hz ⊢
      exact (ConcreteCategory.congr_hom (congr_app hsnd (op ⦋0⦌)) z).trans hz
  refine ⟨hr, fun {w d} f hd hf ↦ section_of_colocalizing hd ?_⟩
  have hi : IsInertEdge p (SSet.yonedaEquiv.symm ((f.map G).map b).edge) := by
    have hh := he.2 _ hf
    rw [SSet.yonedaEquiv_symm_comp] at hh
    have ht : ((f.map G).map b).edge = ((f.map a).map e).edge :=
      ConcreteCategory.congr_hom (congr_app hfst (op ⦋1⦌)) f.edge
    rw [ht]
    exact hh
  have h := hp (f.map G) (hu d hd) hi
  exact isColocalizing_iff.mpr fun z hz ↦ (isIso_map_postcompose_iff hff z f).mpr
    (isColocalizing_iff.mp h _ (hu z hz))

open HigherToposTheory (fullVertexImage toFullVertexImage toFullVertexImage_ι
  surjective_toFullVertexImage_vertices isCategoricalEquivalence_toFullVertexImage_iff
  IsCocartesianEdge isCocartesianEdge_iff_hasLift_firstOuterHorn)
open HomotopicalAlgebra

/-- The source map in the reviewed statement is only known to be an inner fibration.
Factor through the full vertex image so that the intermediate inner fibration is
surjective on vertices and fully faithful. -/
private theorem reflect_projection [O.Quasicategory] [Y.Quasicategory]
    (e : O ⟶ Y) (he : IsCategoricalEquivalence e) (p : Y ⟶ FinitePointed.nerve.{u})
    (t : (Δ[1] : SSet.{u}) ⟶ O) (ht : IsCocartesianEdge p (t ≫ e)) :
    IsCocartesianEdge (e ≫ p) t := by
  let V := fullVertexImage e
  have : (V : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let F := MorphismProperty.factorizationData innerAnodyneExtensions innerFibrations
    (toFullVertexImage e)
  have : InnerFibration F.p := ⟨F.hp⟩
  have : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  have hi := HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions F.hi
  have hq := (isCategoricalEquivalence_toFullVertexImage_iff e).mpr
    ((HigherToposTheory.SimplicialMap.isGeometricEquivalence_iff e).mp he).1
  have hcat : categoricalEquivalences F.p := categoricalEquivalences.of_precomp F.i F.p
    hi.categoricalEquivalences (by rw [F.fac]; exact hq.categoricalEquivalences)
  have hs : Function.Surjective (F.p.app (op ⦋0⦌)) := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_toFullVertexImage_vertices e x
    exact ⟨F.i.app _ y, ConcreteCategory.congr_hom (congr_app F.fac (op ⦋0⦌)) y⟩
  have hl := LeanFormalizations.Quasicategories.rlp_monomorphisms_of_innerFibration_of_fullyFaithful_of_surjective
    F.p hs ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      F.p).mp hcat).2
  have hh : IsCocartesianEdge F.p (t ≫ F.i) :=
    (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).mpr fun _ _ _ sq _ ↦
      (hl _ (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq
  have hw : F.i ≫ F.p ≫ V.ι = e := by rw [← Category.assoc, F.fac]; exact toFullVertexImage_ι _
  have hco : IsCocartesianEdge (F.p ≫ V.ι ≫ p) (t ≫ F.i) :=
    Operads.isCocartesianEdge_comp _ _ _ hh (Operads.isCocartesianEdge_comp _ _ _
      (isCocartesianEdge_fullSubcategory_ι _) (by rwa [Category.assoc, Category.assoc, hw]))
  have hr : InnerFibration (e ≫ p) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have sq : CommSq (𝟙 O) F.i (e ≫ p) (F.p ≫ V.ι ≫ p) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, ← Category.assoc, F.fac, toFullVertexImage_ι]⟩
  have : HasLiftingProperty F.i (e ≫ p) := F.hi _ hr.1
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).mpr fun n d c s hd ↦ ?_
  have s' : CommSq (d ≫ F.i) (horn (0 + n + 2) 0).ι (F.p ≫ V.ι ≫ p) c :=
    ⟨by rw [Category.assoc, ← sq.w, Category.id_comp, s.w]⟩
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).mp hco n s'
    (by rw [← Category.assoc, hd])).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ sq.lift, by rw [← Category.assoc, l.fac_left,
    Category.assoc, sq.fac_left, Category.comp_id], by rw [Category.assoc, sq.fac_right, l.fac_right]⟩

/-- Every isomorphism out of the unary pointed set is the identity. -/
private theorem unary_iso {N : FinitePointed.{u}} (f : FinitePointed.obj 1 ⟶ N) [IsIso f] :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 (FinitePointed.obj.{u} 1)) := by
  let a : Option (ULift.{u} (Fin 1)) ≃ Option (ULift.{u} (Fin N.arity)) :=
    ⟨f.toFun, (inv f).toFun,
      fun x ↦ congrArg (fun k : FinitePointed.obj 1 ⟶ FinitePointed.obj 1 ↦ k.toFun x)
        (IsIso.hom_inv_id f),
      fun x ↦ congrArg (fun k : N ⟶ N ↦ k.toFun x) (IsIso.inv_hom_id f)⟩
  have hn : N.arity = 1 := by simpa using (Fintype.card_congr a).symm
  obtain rfl : FinitePointed.obj 1 = N := congrArg FinitePointed.obj hn.symm
  have : f = 𝟙 _ := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact f.map_point
    | some i =>
      change f.toFun (some i) = some i
      cases h : f.toFun (some i) with
      | none => exact False.elim (Option.some_ne_none i (a.injective (h.trans f.map_point.symm)))
      | some j => exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [this]

private theorem unary_lift [O.Quasicategory] [Y.Quasicategory]
    {p : Y ⟶ FinitePointed.nerve.{u}} (hp : HasInertLifts p)
    (e : O ⟶ Y) (he : IsCategoricalEquivalence e)
    (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) (x : O _⦋0⦌)
    (hx : (e ≫ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ (z : O _⦋0⦌) (f : Edge x z), IsCocartesianLift (e ≫ p) f (FinitePointed.ρ M i) := by
  obtain ⟨y, g, hg⟩ := hp M _ _ (FinitePointed.isInert_ρ M i) (e.app _ x) hx
  let E := mapHomotopyCategory e
  have : E.IsEquivalence := he.isEquivalence_mapHomotopyCategory
  obtain ⟨z, ⟨I⟩⟩ : ∃ z : O _⦋0⦌, Nonempty (HomotopyCategory.mk y ≅
      HomotopyCategory.mk (e.app (op ⦋0⦌) z)) :=
    ⟨HomotopyCategory.objEquiv (E.objPreimage (HomotopyCategory.mk y)),
      ⟨(E.objObjPreimageIso (HomotopyCategory.mk y)).symm⟩⟩
  obtain ⟨k, hk⟩ : ∃ k : Edge y (e.app _ z), homMk k = I.hom :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom I.hom
  have hki : IsIso (homMk k) := by rw [hk]; infer_instance
  let kf := E.preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk z)
    (homMk g ≫ I.hom)
  obtain ⟨f, hf⟩ : ∃ f : Edge x z, homMk f = kf :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom kf
  have hgf : homMk g ≫ homMk k = homMk (f.map e) := by
    change _ = E.map (homMk f)
    rw [hk, hf, show E.map kf = _ from E.map_preimage _]
    rfl
  obtain ⟨τ⟩ := nonempty_compStruct_iff.mpr hgf
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  refine ⟨z, f, ?_, reflect_projection e he p _ ?_⟩
  · obtain ⟨K⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).mp hki
    have hz : p.app (op ⦋0⦌) (e.app _ z) = ComposableArrows.mk₀ ((p.app (op ⦋0⦌) (e.app _ z)).obj 0) :=
      ComposableArrows.ext₀ rfl
    obtain ⟨a, ha⟩ := exists_edgeOver (p := p) k hg.1.target hz
    obtain ⟨b, hb⟩ := exists_edgeOver (p := p) K.inv hz hg.1.target
    have : IsIso a := ⟨b, (ha.comp K.homInvId hb).unique (EdgeOver.id hg.1.target),
      (hb.comp K.invHomId ha).unique (EdgeOver.id hz)⟩
    have hka : EdgeOver p k (𝟙 (FinitePointed.obj 1)) := ha.trans (unary_iso a)
    have hh := hg.1.comp τ hka
    rw [Category.comp_id] at hh
    exact hh
  · rw [SSet.yonedaEquiv_symm_comp]
    exact (isCocartesianEdge_iff_of_compStruct τ hg.2).mp (isCocartesianEdge_of_isIso_homMk p k)

private theorem unary_projections [O.Quasicategory] [Y.Quasicategory]
    {p : Y ⟶ FinitePointed.nerve.{u}} (hp : HasInertLifts p)
    (e : O ⟶ Y) (he : IsCategoricalEquivalence e) : HasUnaryProjections (e ≫ p) := by
  let r := e ≫ p
  let a := pullback.fst r (nerveMap projection)
  let b := pullback.snd r (nerveMap projection)
  have sq : IsPullback a b r (nerveMap projection) := IsPullback.of_hasPullback _ _
  intro w
  obtain ⟨A, hA⟩ : ∃ A : FinitePointed.ChosenInput.{u}, b.app _ w = ComposableArrows.mk₀ A :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨z, f, hf⟩ := unary_lift hp e he A.1 A.2 (a.app _ w) (by
    change r.app _ (a.app _ w) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.w]
    exact (congrArg ((nerveMap projection).app _) hA).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨d, rfl, hd⟩ := Types.exists_of_isPullback (sq.app (op ⦋0⦌)) z
    (ComposableArrows.mk₀ unit) (hf.1.target.trans (ComposableArrows.ext₀ rfl).symm)
  obtain ⟨π, rfl, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq f
    (Edge.mk (ComposableArrows.mk₁ (toUnit A)) ((nerve.edgeMk _).src_eq.trans hA.symm)
      ((nerve.edgeMk (toUnit A)).tgt_eq.trans hd.symm))
    (hf.1.trans (nerveMap_app_mk₁ projection (toUnit A)).symm)
  exact ⟨d, π, hd, isInertEdge_iff.mpr ⟨_, _, _, FinitePointed.isInert_ρ A.1 A.2, hf⟩⟩

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace rightMappingSpacePostcompose
  toKanHomotopyCategory)

/-- Postcomposition with the selected projection on the component over the inclusion. -/
private def ProjectionComparison [Y.Quasicategory] (r : Y ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∀ (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) (x d : Y _⦋0⦌) (f : Edge x d)
    (hf : IsCocartesianLift r f (M.ρ i)) (z : Y _⦋0⦌),
    r.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    HasSimplicialHomotopyInverse
      (mappingSpaceOverPostcompose z f hf.1 (FinitePointed.inclusion_comp_ρ_self M i))

private theorem unaryMapping_of_projectionComparison [Y.Quasicategory]
    {r : Y ⟶ FinitePointed.nerve.{u}} (h : ProjectionComparison r) : UnaryMapping r := by
  let W := pullback r (nerveMap projection)
  let a := pullback.fst r (nerveMap projection)
  let b := pullback.snd r (nerveMap projection)
  have sq : IsPullback a b r (nerveMap projection) := IsPullback.of_hasPullback _ _
  intro w d f hd hf z hz
  have hd' : b.app (op ⦋0⦌) d = ComposableArrows.mk₀ unit := hd
  have hz' : b.app (op ⦋0⦌) z = ComposableArrows.mk₀ unit := hz
  obtain ⟨A, hw⟩ : ∃ A : FinitePointed.ChosenInput.{u}, b.app _ w = ComposableArrows.mk₀ A :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨g, hg⟩ := exists_edgeOver (p := b) f hw hd'
  have hbase : EdgeOver r (f.map a) (projection.map g) := by
    change (a ≫ r).app (op ⦋1⦌) f.edge = _
    rw [sq.w, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg ((nerveMap projection).app _) hg).trans (nerveMap_app_mk₁ projection g)
  have hc : IsCocartesianLift r (f.map a) (A.1.ρ A.2) := by
    obtain ⟨M, N, k, hk, hk'⟩ := isInertEdge_iff.mp hf
    have hi : FinitePointed.IsInert (projection.map g) :=
      isInert_of_nerveEdge_eq (hk'.1.symm.trans hbase) hk
    have heq : projection.map g = A.1.ρ A.2 := by
      have heq := comp_ρ_eq (f := projection.map g) hi g.2
      change projection.map g ≫ (FinitePointed.obj 1).ρ unit.2 = _ at heq
      erw [ρ_one unit.2, Category.comp_id] at heq
      exact heq
    exact ⟨heq ▸ hbase, hf.2⟩
  obtain ⟨l₁, h₁, _⟩ := exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (fromUnit A)
    eq_fromUnit hz' hw
  obtain ⟨l₂, h₂, _⟩ := exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (𝟙 unit)
    (fun g ↦ (eq_fromUnit g).trans (eq_fromUnit _).symm) hz' hd'
  let q := mappingSpaceOverPostcompose (a.app (op ⦋0⦌) z) (f.map a) hc.1
    (FinitePointed.inclusion_comp_ρ_self A.1 A.2)
  let l₁' : rightMappingSpace z w ⟶ (mappingSpaceOver r (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) w)
    (FinitePointed.inclusion A.1 A.2) : SSet.{u}) := l₁
  let l₂' : rightMappingSpace z d ⟶ (mappingSpaceOver r (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) d)
    (𝟙 (FinitePointed.obj 1)) : SSet.{u}) := l₂
  have i₁ : IsIso l₁' := ‹_›
  have i₂ : IsIso l₂' := ‹_›
  have kan (x y : W _⦋0⦌) := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have kan' (x y : Y _⦋0⦌) := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have H : toKanHomotopyCategory.map (rightMappingSpacePostcompose z f ≫ l₂') =
      toKanHomotopyCategory.map (l₁' ≫ q) := by
    rw [HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy]
    refine HigherAlgebra.SimplicialSet.nonempty_homotopy_of_comp_ι ?_
    rw [Category.assoc, Category.assoc, mappingSpaceOverPostcompose_ι, ← Category.assoc l₁',
      show l₂' ≫ (mappingSpaceOver r _ _ _).ι = _ from h₂,
      show l₁' ≫ (mappingSpaceOver r _ _ _).ι = _ from h₁,
      ← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
      Functor.map_comp]
    exact (HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
      a z f).symm
  have hi := h A.1 A.2 _ _ (f.map a) hc (a.app _ z)
    ((ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) z).trans
      ((congrArg ((nerveMap projection).app _) hz').trans (ComposableArrows.ext₀ rfl)))
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hi ⊢
  rw [Functor.map_comp, Functor.map_comp] at H
  have : IsIso (toKanHomotopyCategory.map q) := hi
  exact IsIso.of_isIso_fac_right H

section AlongEdge

private abbrev IntervalArity := ULift.{u} (Fin 2) × FinitePointed.{u}

private noncomputable def intervalNerve :
    (Δ[1] : SSet.{u}) ⊗ FinitePointed.nerve.{u} ≅ nerve IntervalArity.{u} :=
  ((stdSimplex.isoNerve 1) ⊗ᵢ Iso.refl _) ≪≫
    asIso (HigherToposTheory.nerveProdComparison _ _)

variable {B : SSet.{u}} (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) (β : (Δ[1] : SSet.{u}) ⟶ B)

private noncomputable abbrev alongEdge := pullback (p ≫ fst B FinitePointed.nerve.{u}) β

private noncomputable def intervalMap : alongEdge p β ⟶ nerve IntervalArity.{u} :=
  lift (pullback.snd _ _) (pullback.fst _ _ ≫ p ≫ snd B _) ≫ intervalNerve.hom

private theorem intervalSquare :
    IsPullback (pullback.fst (p ≫ fst B FinitePointed.nerve.{u}) β) (intervalMap p β)
      p (intervalNerve.inv ≫ β ▷ FinitePointed.nerve.{u}) := by
  have sq := HigherToposTheory.isPullback_whiskerRight_fst (T := FinitePointed.nerve.{u}) β
  have h : lift (pullback.snd (p ≫ fst B FinitePointed.nerve.{u}) β)
      (pullback.fst _ _ ≫ p ≫ snd B _) ≫ β ▷ FinitePointed.nerve.{u} =
      pullback.fst _ _ ≫ p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, pullback.condition]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  have t := IsPullback.of_right (h₂₁ := p) (v₁₁ := pullback.fst (p ≫ fst B _) β)
    (by rw [lift_fst]; exact (IsPullback.of_hasPullback (p ≫ fst B _) β).flip) h sq.flip
  exact t.flip.of_iso (.refl _) (.refl _) intervalNerve (.refl _)
    (by simp) (by simp [intervalMap]) (by simp) (by simp)

private theorem intervalInitial (w : (alongEdge p β) _⦋0⦌)
    (hw : IsRelativeInitial p ((pullback.fst (p ≫ fst B FinitePointed.nerve.{u}) β).app (op ⦋0⦌) w)) :
    IsRelativeInitial (intervalMap p β) w := by
  let sq := HigherToposTheory.isPullback_whiskerRight_fst (T := FinitePointed.nerve.{u}) β
  have hi := HigherToposTheory.isRelativeInitial_pullback_of_isRelativeInitial
    (r := fst B FinitePointed.nerve.{u}) (p := p) rfl β w hw
  refine (HigherToposTheory.isRelativeInitial_of_iso (p := intervalMap p β)
    (p' := HigherToposTheory.baseChangeMap (r := p) (q := fst B _) rfl β)
    (.refl _) (intervalNerve.symm ≪≫ sq.isoPullback) ?_ w).2 hi
  apply pullback.hom_ext
  · simpa only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.id_comp, Category.assoc,
      sq.isoPullback_hom_fst, HigherToposTheory.baseChangeMap_fst] using (intervalSquare p β).w.symm
  · simp [intervalMap, sq.isoPullback_hom_snd, HigherToposTheory.baseChangeMap_snd]

private noncomputable abbrev forgetInterval : alongEdge p β ⟶ Y := pullback.fst _ _
private noncomputable abbrev timeMap : alongEdge p β ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _

private theorem intervalVertex (v : Y _⦋0⦌) (t : Fin 2)
    (h : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm t) =
      (p ≫ fst B FinitePointed.nerve.{u}).app _ v) :
    ∃ w : (alongEdge p β) _⦋0⦌, (forgetInterval p β).app _ w = v ∧
      (timeMap p β).app _ w = stdSimplex.obj₀Equiv.symm t :=
  Types.exists_of_isPullback ((IsPullback.of_hasPullback (p ≫ fst B _) β).app _) _ _ h.symm

open LeanFormalizations.Quasicategories (rightMappingSpaceMap rightMappingSpaceEdgePoint) in
private theorem intervalMappingFiber (v w : (alongEdge p β) _⦋0⦌)
    (hv : (timeMap p β).app _ v = stdSimplex.obj₀Equiv.symm 0)
    (hw : (timeMap p β).app _ w = stdSimplex.obj₀Equiv.symm 1)
    (h₀ : β.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ v))
    (h₁ : β.app _ (stdSimplex.obj₀Equiv.symm 1) =
      (p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ w)) :
    IsPullback (rightMappingSpaceMap (forgetInterval p β) v w)
      (stdSimplex.isTerminalObj₀.from _) (rightMappingSpaceMap (p ≫ fst B _)
        ((forgetInterval p β).app _ v) ((forgetInterval p β).app _ w))
      (SSet.const (rightMappingSpaceEdgePoint β h₀ h₁)) :=
  LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap_of_edge
    (IsPullback.of_hasPullback (p ≫ fst B _) β) v w hv hw

open scoped CategoryTheory.Prod

private theorem intervalLift {v : (alongEdge p β) _⦋0⦌} {t : Fin 2}
    (hv : (timeMap p β).app _ v = stdSimplex.obj₀Equiv.symm t)
    {w : Y _⦋0⦌} (e : Edge ((forgetInterval p β).app _ v) w)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p ≫ fst B FinitePointed.nerve.{u} =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ v)))
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : EdgeOver (p ≫ snd B _) e f) :
    ∃ (w' : (alongEdge p β) _⦋0⦌) (d : Edge v w'),
      (forgetInterval p β).app _ w' = w ∧
      (timeMap p β).app _ w' = stdSimplex.obj₀Equiv.symm t ∧
      (forgetInterval p β).app _ d.edge = e.edge ∧
      EdgeOver (intervalMap p β) d
        ((𝟙 (ULift.up.{u} t)) ×ₘ f) := by
  have sq := IsPullback.of_hasPullback (p ≫ fst B FinitePointed.nerve.{u}) β
  let l := Edge.id ((timeMap p β).app _ v)
  have h : (e.map (p ≫ fst B _)).edge = (l.map β).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he, Edge.map_id, Edge.id_edge,
      HigherToposTheory.yonedaEquiv_symm_σ_zero]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (congr_app sq.w _) v)
  obtain ⟨s, hs, ht⟩ := Types.exists_of_isPullback (sq.app (op ⦋1⦌)) e.edge l.edge h
  have src : (alongEdge p β).δ 1 s = v := by
    apply Types.ext_of_isPullback (sq.app (op ⦋0⦌))
    · exact (δ_naturality_apply (forgetInterval p β) 1 s).trans
        ((congrArg (Y.δ 1) hs).trans e.src_eq)
    · exact (δ_naturality_apply (timeMap p β) 1 s).trans
        ((congrArg _ ht).trans l.src_eq)
  refine ⟨_, Edge.mk s src rfl, ?_, ?_, hs, ?_⟩
  · exact (δ_naturality_apply (forgetInterval p β) 0 s).trans
      ((congrArg (Y.δ 0) hs).trans e.tgt_eq)
  · exact (δ_naturality_apply (timeMap p β) 0 s).trans
      ((congrArg _ ht).trans (l.tgt_eq.trans hv))
  · unfold EdgeOver intervalMap intervalNerve
    simp only [Iso.trans_hom, asIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, HigherToposTheory.nerveProdComparison_app]
    change (((stdSimplex.isoNerve 1).hom.app (op ⦋1⦌) ((timeMap p β).app _ s)).prod'
      ((p ≫ snd B FinitePointed.nerve.{u}).app (op ⦋1⦌) ((forgetInterval p β).app _ s))) = _
    change (forgetInterval p β).app _ s = _ at hs
    change (timeMap p β).app _ s = _ at ht
    rw [hs, ht, show (p ≫ snd B _).app _ e.edge = _ from hf]
    dsimp only [l]
    rw [hv]
    refine ComposableArrows.ext₁ rfl rfl ?_
    change (𝟙 (ULift.up.{u} t) ×ₘ f) = 𝟙 _ ≫ (𝟙 _ ×ₘ f) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

private abbrev across {M N : FinitePointed.{u}} (f : M ⟶ N) :
    ((ULift.up.{u} (0 : Fin 2), M) : IntervalArity.{u}) ⟶ (ULift.up 1, N) :=
  (homOfLE (show (ULift.up.{u} (0 : Fin 2)) ≤ ULift.up 1 by decide)) ×ₘ f

private instance intervalQuasicategory [InnerFibration p] : (alongEdge p β).Quasicategory := by
  have : InnerFibration (intervalMap p β) :=
    HigherToposTheory.innerFibration_of_isPullback (intervalSquare p β) inferInstance
  exact quasicategory_of_innerFibration (intervalMap p β)

private theorem intervalProduct [InnerFibration p] {M : FinitePointed.{u}}
    (i : ULift.{u} (Fin M.arity)) {x z : (alongEdge p β) _⦋0⦌}
    (hx : (timeMap p β).app _ x = stdSimplex.obj₀Equiv.symm 1)
    (hz : (intervalMap p β).app _ z =
      ComposableArrows.mk₀ (ULift.up (0 : Fin 2), FinitePointed.obj 1))
    {y : ULift.{u} (Fin M.arity) → Y _⦋0⦌}
    (d : ∀ j, Edge ((forgetInterval p β).app _ x) (y j))
    (hd : ∀ j, EdgeOver (p ≫ snd B _) (d j) (M.ρ j))
    (hb : ∀ j, SSet.yonedaEquiv.symm (d j).edge ≫ p ≫ fst B _ =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ x)))
    (hp : IsRelativeProduct p ((forgetInterval p β).app _ x)
      (fun j ↦ SSet.yonedaEquiv.symm (d j).edge)) :
    ∃ (w : ULift.{u} (Fin M.arity) → (alongEdge p β) _⦋0⦌) (e : ∀ j, Edge x (w j)),
      (∀ j, (forgetInterval p β).app _ (w j) = y j) ∧
      (∀ j, (timeMap p β).app _ (w j) = stdSimplex.obj₀Equiv.symm 1) ∧
      (∀ j, (forgetInterval p β).app _ (e j).edge = (d j).edge) ∧
      (∀ j, EdgeOver (intervalMap p β) (e j) ((𝟙 (ULift.up.{u} (1 : Fin 2))) ×ₘ M.ρ j)) ∧
      IsMappingSpaceProduct (intervalMap p β) (fun j ↦ (𝟙 (ULift.up.{u} (1 : Fin 2))) ×ₘ M.ρ j)
        (across (FinitePointed.inclusion M i)) z x w e := by
  choose w e hw ht he ho using fun j ↦ intervalLift p β hx (d j) (hb j) (hd j)
  refine ⟨w, e, hw, ht, he, ho, ?_⟩
  obtain ⟨c, ⟨hc, hl⟩, -⟩ := existsUnique_discreteCone x
    (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) fun j ↦ by
      rw [(e j).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc hl ho (ho i).source).mp
    (isRelativeLimitDiagram_of_isPullback (intervalSquare p β)
      ((isRelativeProduct_iff ?_ fun j ↦ ?_).mp hp)) z _ _ hz
  · rw [← Category.assoc, hc, SSet.const_comp]
  · rw [← Category.assoc, hl, SSet.yonedaEquiv_symm_comp, he]

open LeanFormalizations.Quasicategories (IsWeaklyContractible rightMappingSpaceVertexEquiv
  isInitial_iff_rlp_monomorphisms_rightMappingSpace isWeaklyContractible_iff_rlp_monomorphisms
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map rightMappingSpace_kanComplex)
open HigherToposTheory (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection
  trivialKanFibrations relativeInitialComparison relativeInitialComparison_fst)

private abbrev startZero : IntervalArity.{u} := (ULift.up 0, FinitePointed.obj 0)

private noncomputable def startInitial : Limits.IsInitial startZero.{u} :=
  Limits.IsInitial.ofUniqueHom (fun y ↦
    homOfLE (show (ULift.up.{u} (0 : Fin 2)) ≤ y.1 from Fin.zero_le _) ×ₘ
      FinitePointed.zero_isZero_obj.isInitial.to y.2) fun y g ↦ by
        ext
        · exact Subsingleton.elim _ _
        · exact FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _

private theorem intervalNullary [InnerFibration p] {z y : (alongEdge p β) _⦋0⦌}
    (hz : (intervalMap p β).app _ z = ComposableArrows.mk₀ startZero)
    (hi : IsRelativeInitial (intervalMap p β) z)
    {N : IntervalArity.{u}} (hy : (intervalMap p β).app _ y = ComposableArrows.mk₀ N)
    (f : startZero ⟶ N) :
    IsWeaklyContractible (mappingSpaceOver (intervalMap p β) z y f : SSet.{u}) := by
  have hbase : LeanFormalizations.Quasicategories.IsInitial _
      ((intervalMap p β).app _ z) := by
    rw [hz]
    exact (HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial _).2 ⟨startInitial⟩
  have hinit : LeanFormalizations.Quasicategories.IsInitial _ z := by
    rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection] at hbase ⊢
    rw [← relativeInitialComparison_fst (intervalMap p β) z]
    exact trivialKanFibrations.comp_mem _ _ hi (trivialKanFibrations.of_isPullback
      (IsPullback.of_hasPullback (intervalMap p β) _).flip hbase)
  have htop : mappingSpaceOver (intervalMap p β) z y f = ⊤ := by
    apply top_unique
    intro n a _ i
    obtain ⟨g, hg⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv z y
      ((LeanFormalizations.Quasicategories.rightMappingSpace z y).map i.op a)) hz hy
    rwa [startInitial.hom_ext g f] at hg
  rw [htop]
  have := rightMappingSpace_kanComplex z y
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (Subcomplex.topIso _).hom (by infer_instance)).2
      ((isWeaklyContractible_iff_rlp_monomorphisms _).2
        ((isInitial_iff_rlp_monomorphisms_rightMappingSpace z).1 hinit y))

private theorem intervalOffIndex [B.Quasicategory] [InnerFibration p]
    {z w : (alongEdge p β) _⦋0⦌}
    (hz : (timeMap p β).app _ z = stdSimplex.obj₀Equiv.symm 0)
    (hw : (intervalMap p β).app _ w =
      ComposableArrows.mk₀ (ULift.up (1 : Fin 2), FinitePointed.obj 1))
    {z₀ : Y _⦋0⦌} (a : Edge ((forgetInterval p β).app _ z) z₀)
    (ha : IsCocartesianLift (p ≫ snd B _) a (FinitePointed.toZero (FinitePointed.obj 1)))
    (hb : SSet.yonedaEquiv.symm a.edge ≫ p ≫ fst B _ =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ z)))
    (hi : IsRelativeInitial p z₀) {M : FinitePointed.{u}} {i k : ULift.{u} (Fin M.arity)}
    (hk : k ≠ i) :
    IsWeaklyContractible (mappingSpaceOver (intervalMap p β) z w
      (across (FinitePointed.inclusion M i) ≫ (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ k)) :
        SSet.{u}) := by
  obtain ⟨v, e, hv, -, he, ho⟩ := intervalLift p β hz a hb ha.1
  have hi' := intervalInitial p β v (hv.symm ▸ hi)
  have hc : IsCocartesianLift (intervalMap p β) e
      (𝟙 (ULift.up.{u} (0 : Fin 2)) ×ₘ FinitePointed.toZero (FinitePointed.obj 1)) := by
    refine ⟨ho, HigherToposTheory.isCocartesianEdge_of_isPullback (intervalSquare p β) _ ?_⟩
    rw [SSet.yonedaEquiv_symm_comp, show (pullback.fst (p ≫ fst B FinitePointed.nerve.{u}) β).app _ e.edge = _ from he]
    exact (isCocartesianEdge_comp_iff_of_image p (snd B _) _ ((isCocartesianEdge_snd_iff _).2
      (by rw [Category.assoc, hb]; exact HigherToposTheory.isEquivalenceEdge_const _))).1 ha.2
  let f := across (FinitePointed.zero_isZero_obj.{u}.to_ (FinitePointed.obj 1))
  obtain ⟨φ, hφ⟩ := hc.exists_hasSimplicialHomotopyInverse f hw
  have h := (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan φ).2 hφ)).1
      (intervalNullary p β ho.target hi' hw f)
  have eq : across (FinitePointed.inclusion M i) ≫ (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ k) =
      (𝟙 (ULift.up.{u} (0 : Fin 2)) ×ₘ FinitePointed.toZero (FinitePointed.obj 1)) ≫ f := by
    ext
    · exact Subsingleton.elim _ _
    · exact (FinitePointed.inclusion_comp_ρ_of_ne hk.symm).trans
        (congrArg (· ≫ FinitePointed.zero_isZero_obj.to_ (FinitePointed.obj 1))
          (FinitePointed.zero_isZero_obj.eq_of_tgt _ _))
  rwa [eq]

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory)

/-- The selected input comparison with both endpoints fixed over an edge of B. -/
private theorem intervalComparison [B.Quasicategory] [InnerFibration p] {M : FinitePointed.{u}}
    (i : ULift.{u} (Fin M.arity)) {x z : (alongEdge p β) _⦋0⦌}
    (hx : (timeMap p β).app _ x = stdSimplex.obj₀Equiv.symm 1)
    (hz : (timeMap p β).app _ z = stdSimplex.obj₀Equiv.symm 0)
    {y : ULift.{u} (Fin M.arity) → Y _⦋0⦌}
    (d : ∀ j, Edge ((forgetInterval p β).app _ x) (y j))
    (hd : ∀ j, EdgeOver (p ≫ snd B _) (d j) (M.ρ j))
    (hb : ∀ j, SSet.yonedaEquiv.symm (d j).edge ≫ p ≫ fst B _ =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ x)))
    (hp : IsRelativeProduct p ((forgetInterval p β).app _ x)
      (fun j ↦ SSet.yonedaEquiv.symm (d j).edge))
    {z₀ : Y _⦋0⦌} (a : Edge ((forgetInterval p β).app _ z) z₀)
    (ha : IsCocartesianLift (p ≫ snd B _) a (FinitePointed.toZero (FinitePointed.obj 1)))
    (hb₀ : SSet.yonedaEquiv.symm a.edge ≫ p ≫ fst B _ =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ ((forgetInterval p β).app _ z)))
    (hi : IsRelativeInitial p z₀) :
    ∃ (w : (alongEdge p β) _⦋0⦌) (e : Edge x w)
      (ho : EdgeOver (intervalMap p β) e (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ i)),
      (forgetInterval p β).app _ w = y i ∧
      (timeMap p β).app _ w = stdSimplex.obj₀Equiv.symm 1 ∧
      (forgetInterval p β).app _ e.edge = (d i).edge ∧
      HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose
        (f := across (FinitePointed.inclusion M i)) z e ho rfl) := by
  obtain ⟨_, _, -, -, -, ha'⟩ := intervalLift p β hz a hb₀ ha.1
  obtain ⟨w, e, hw, ht, he, ho, hprod⟩ :=
    intervalProduct p β i hx ha'.source d hd hb hp
  refine ⟨w i, e i, ho i, hw i, ht i, he i, ?_⟩
  let A := fun j ↦ (mappingSpaceOver (intervalMap p β) z (w j)
    (across (FinitePointed.inclusion M i) ≫ (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ j)) : SSet.{u})
  have hkan (j) : (A j).KanComplex := inferInstance
  have : (∏ᶜ A).KanComplex := LeanFormalizations.Quasicategories.kanComplex_pi _ hkan
  have h₁ := (isMappingSpaceProduct_iff ho).mp hprod
  have h₂ := HigherAlgebra.Operad.hasSimplicialHomotopyInverse_π A i fun k hk ↦
    intervalOffIndex p β hz (ho k).target a ha hb₀ hi hk
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h₁ h₂ ⊢
  have h := IsIso.comp_isIso' h₁ h₂
  rw [← Functor.map_comp, Limits.Pi.lift_comp_π] at h
  exact h

open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap
  rightMappingSpacePostcompose)

section StrictComparison

open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (rightMappingSpaceMap)

private theorem baseFibration [B.Quasicategory]
    (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) [InnerFibration p]
    (z x : Y _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
    Fibration ((mappingSpaceOver (p ≫ snd B _) z x f).ι ≫
      rightMappingSpaceMap (p ≫ fst B _) z x) := by
  have sq : IsPullback (fst B FinitePointed.nerve.{u}) (snd B _)
      (terminal.from B) (terminal.from _) :=
    .of_is_product' (tensorProductIsBinaryProduct _ _) terminalIsTerminal
  have : InnerFibration (p ≫ fst B _) := ⟨innerFibrations.comp_mem _ _
    (mem_innerFibrations p) (innerFibrations.of_isPullback sq.flip
      ((quasicategory_iff_innerFibration _).1 inferInstance).mem)⟩
  have := LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap (p ≫ fst B _) z x
  have hf : Fibration (mappingSpaceOver (p ≫ snd B _) z x f).ι := by
    rw [← componentSubcomplex_edgeOver_eq]
    exact LeanFormalizations.Quasicategories.componentSubcomplex_fibration _
  infer_instance

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (rightMappingSpaceVertexEquiv rightMappingSpace_kanComplex)

private theorem forgetComponent (p : Y ⟶ B ⊗ FinitePointed.nerve.{u})
    (β : (Δ[1] : SSet.{u}) ⟶ B) (v w : (alongEdge p β) _⦋0⦌)
    {M N : IntervalArity.{u}} (l : M ⟶ N) {f : M.2 ⟶ N.2} (hl : l.2 = f) :
    let a := forgetInterval p β
    let A := mappingSpaceOver (intervalMap p β) v w l
    let C := mappingSpaceOver (p ≫ snd B _) (a.app _ v) (a.app _ w) f
    ∃ k : (A : SSet.{u}) ⟶ (C : SSet.{u}), k ≫ C.ι = A.ι ≫ rightMappingSpaceMap a v w := by
  intro a A C
  refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
  apply HigherToposTheory.range_le_fullSubcategory_of_vertices
  intro u
  change EdgeOver (p ≫ snd B _) (rightMappingSpaceVertexEquiv _ _
    ((rightMappingSpaceMap a v w).app _ u.val)) f
  rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
  have h := (mem_mappingSpaceOver_zero (p := intervalMap p β) (f := l)).mp u.property
  have h' := congrArg ((nerveMap (CategoryTheory.Prod.snd (ULift.{u} (Fin 2))
    FinitePointed.{u})).app (op ⦋1⦌)) h
  rw [nerveMap_app_mk₁] at h'
  subst f
  unfold intervalMap intervalNerve at h'
  simp only [Iso.trans_hom, asIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    HigherToposTheory.nerveProdComparison_app] at h'
  exact h'

end StrictComparison

end AlongEdge

section RelativeTriangles

open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen
open HigherToposTheory (simplicialOvercategoryFiber simplicialOvercategoryFiberHomEquiv
  restrictionFiberSquareTop restrictionFiberSquareBottom restrictionFiberSquareLeft
  restrictionFiberSquareRight simplicialOvercategoryFiberRestrict)
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap
  rightMappingSpaceHomEquiv rightMappingSpacePostcompose toKanHomotopyCategory
  rightMappingSpace_kanComplex HasSimplicialHomotopyInverse rightMappingSpaceVertexEquiv
  isIso_toKanHomotopyCategory_map_iff_of_kan kanPullbackMapOver)

variable {B T : SSet.{u}}

open HigherToposTheory (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
  simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialOvercategoryFiberHomEquiv_restrict simplicialOvercategoryFiberHomEquiv_change_id)
open LeanFormalizations.Quasicategories (rightMappingSpaceMap_homEquiv)

private noncomputable abbrev collapseCone (A : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.σ (0 : Fin 1))

private theorem coneEnd (i : Fin 2) (A : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ i) ≫ collapseCone A = 𝟙 _ := by
  unfold collapseCone
  rw [← Functor.map_comp, prod_comp, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ i ≫ stdSimplex.σ 0) (𝟙 _),
    ← prod_id, CategoryTheory.Functor.map_id]

/-- Extend a family of arrows across the chosen leg with the entire base
triangle prescribed by degeneracy, including on higher simplices. -/
private theorem verticalCone (b : Y ⟶ B) [InnerFibration b] {z x y : Y _⦋0⦌}
    (e : Edge x y) (hb : SSet.yonedaEquiv.symm e.edge ≫ b = SSet.const (b.app _ x))
    (j : T ⟶ rightMappingSpace z x) :
    ∃ c : simplicialJoin T (Δ[1] : SSet.{u}) ⟶ Y,
      simplicialJoinInl _ _ ≫ c = SSet.const z ∧
      simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm e.edge ∧
      simplicialJoinBifunctor.map (𝟙 T ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ c =
        (rightMappingSpaceHomEquiv T z x j).val ∧
      c ≫ b = collapseCone T ≫ (rightMappingSpaceHomEquiv T z x j).val ≫ b := by
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let d := SSet.yonedaEquiv.symm e.edge
  let ζ : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const z
  let J : simplicialJoin T Δ[0] ⟶ Y := (rightMappingSpaceHomEquiv T z x j).val
  have jl : simplicialJoinInl T Δ[0] ≫ J = SSet.const z := (rightMappingSpaceHomEquiv T z x j).property.1
  have jr : simplicialJoinInr T Δ[0] ≫ J = SSet.const x := (rightMappingSpaceHomEquiv T z x j).property.2
  let a := (simplicialOvercategoryFiberHomEquiv (k ≫ d) ζ T).symm
    ⟨J, by rw [jl, show ζ = SSet.const z from rfl, SSet.comp_const],
      jr.trans (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)).symm⟩
  let l := (simplicialOvercategoryFiberHomEquiv (d ≫ b) (ζ ≫ b) T).symm
    ⟨collapseCone T ≫ J ≫ b, by
      rw [collapseCone, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc (simplicialJoinInl _ _),
        jl, ← Category.assoc, show ζ = SSet.const z from rfl, SSet.comp_const], by
      rw [collapseCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), jr, SSet.const_comp, SSet.comp_const,
        show d ≫ b = _ from hb]⟩
  have comm : a ≫ restrictionFiberSquareRight k b d ζ =
      l ≫ restrictionFiberSquareBottom k b d ζ := by
    apply HigherToposTheory.simplicialOvercategoryFiber_hom_ext
    delta restrictionFiberSquareRight restrictionFiberSquareBottom
    rw [simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_restrict]
    simp only [a, l, Equiv.apply_symm_apply, ← Category.assoc, k, coneEnd, Category.id_comp]
  have h := HigherToposTheory.trivialKanFibrations_restrictionFiberSquare_gap
    (HigherToposTheory.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
      k HigherToposTheory.isLeftAnodyne_stdSimplex_δ_one d b) ζ
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h
  let gap := pullback.lift (restrictionFiberSquareTop k d ζ) (restrictionFiberSquareLeft b d ζ)
    (HigherToposTheory.restrictionFiberSquare_commSq k b d ζ).w
  let sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : T.Subcomplex).ι gap
      (pullback.lift a l comm) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((h _ (show Mono (⊥ : T.Subcomplex).ι from inferInstance)).sq_hasLift sq).exists_lift
  have h₁ : fill.l ≫ restrictionFiberSquareTop k d ζ = a := by
    simpa only [gap, Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) fill.fac_right
  have h₂ : fill.l ≫ restrictionFiberSquareLeft b d ζ = l := by
    simpa only [gap, Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) fill.fac_right
  let c := simplicialOvercategoryFiberHomEquiv d ζ T fill.l
  refine ⟨c.val, c.property.1.trans (SSet.comp_const _ _), c.property.2, ?_, ?_⟩
  · exact (simplicialOvercategoryFiberHomEquiv_restrict k rfl ζ fill.l).symm.trans
      (by rw [show fill.l ≫ _ = _ from h₁]; simp only [a, Equiv.apply_symm_apply]; rfl)
  · exact (simplicialOvercategoryFiberHomEquiv_change_id d b (Category.id_comp _) ζ fill.l).symm.trans
      (by rw [show fill.l ≫ _ = _ from h₂]; simp only [l, Equiv.apply_symm_apply]; rfl)

private noncomputable abbrev probe {z x : Y _⦋0⦌} (j : T ⟶ rightMappingSpace z x) :
    simplicialJoin T Δ[0] ⟶ Y := (rightMappingSpaceHomEquiv T z x j).val

private noncomputable abbrev side (A : SSet.{u}) (i : Fin 2) :=
  simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ i)

/-- An actual triangle over a test object gives a representative of postcomposition
on the specified components, with prescribed target face. -/
private theorem coneComposite [Y.Quasicategory] {C : Type u} [SmallCategory C]
    {r : Y ⟶ nerve C} {z x y : Y _⦋0⦌} (e : Edge x y)
    {M N P : C} {f : M ⟶ N} {g : N ⟶ P} {l : M ⟶ P} (he : EdgeOver r e g) (w : f ≫ g = l)
    (j : T ⟶ (mappingSpaceOver r z x f : SSet.{u}))
    (c : simplicialJoin T (Δ[1] : SSet.{u}) ⟶ Y)
    (hc : simplicialJoinInl _ _ ≫ c = SSet.const z)
    (hr : simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm e.edge)
    (hs : side T 1 ≫ c = probe (j ≫ (mappingSpaceOver r z x f).ι)) :
    ∃ k : T ⟶ (mappingSpaceOver r z y l : SSet.{u}),
      probe (k ≫ (mappingSpaceOver r z y l).ι) = side T 0 ≫ c ∧
      toKanHomotopyCategory.map k =
        toKanHomotopyCategory.map (j ≫ mappingSpaceOverPostcompose z e he w) := by
  let d := SSet.yonedaEquiv.symm e.edge
  let ζ := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Y)
  let a := (simplicialOvercategoryFiberHomEquiv d ζ T).symm
    ⟨c, hc.trans (SSet.comp_const _ _).symm, hr⟩
  have hx : stdSimplex.δ 1 ≫ d = SSet.const x :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)
  have hy : stdSimplex.δ 0 ≫ d = SSet.const y :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  let u := overcategoryEvaluation _ hx (show ζ = SSet.const z from rfl)
  let v := overcategoryEvaluation _ hy (show ζ = SSet.const z from rfl)
  have hu : a ≫ u = j ≫ (mappingSpaceOver r z x f).ι := by
    apply (rightMappingSpaceHomEquiv T z x).injective
    apply Subtype.ext
    unfold u
    rw [overcategoryEvaluation_homEquiv]
    simp only [a, Equiv.apply_symm_apply]
    exact hs
  have hv : Subcomplex.range (a ≫ v) ≤ mappingSpaceOver r z y l := by
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices
    intro s
    have t := (nonempty_compStruct_overcategoryEvaluation e (𝟙 _) (Category.id_comp d)
      (show ζ = SSet.const z from rfl) (Category.comp_id _) (Category.comp_id _) hx hy
      (a.app _ s)).some
    have h : EdgeOver r (rightMappingSpaceVertexEquiv z x (u.app _ (a.app _ s))) f := by
      change EdgeOver r (rightMappingSpaceVertexEquiv z x ((a ≫ u).app _ s)) f
      rw [hu]
      exact mem_mappingSpaceOver_zero.mp (j.app _ s).property
    exact w ▸ h.comp t he
  let k := Subcomplex.lift _ hv
  have hk : k ≫ (mappingSpaceOver r z y l).ι = a ≫ v := Subcomplex.lift_ι _ _
  refine ⟨k, ?_, ?_⟩
  · rw [hk]
    unfold v probe
    erw [overcategoryEvaluation_homEquiv]
    simp only [a, Equiv.apply_symm_apply]
  have := rightMappingSpace_kanComplex z y
  have h := nonempty_homotopy_overcategoryEvaluation e (𝟙 _) (Category.id_comp d)
    (show ζ = SSet.const z from rfl) (Category.comp_id _) (Category.comp_id _) hx hy
  apply (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
  apply HigherAlgebra.SimplicialSet.nonempty_homotopy_of_comp_ι
  rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, hk, Category.assoc,
    mappingSpaceOverPostcompose_ι, ← Category.assoc j, ← hu, Category.assoc, Functor.map_comp,
    Functor.map_comp _ a]
  exact congrArg (toKanHomotopyCategory.map a ≫ ·)
    ((HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 h)

private theorem probe_map {z x : Y _⦋0⦌} (b : Y ⟶ B) (j : T ⟶ rightMappingSpace z x) :
    probe (j ≫ rightMappingSpaceMap b z x) = probe j ≫ b :=
  rightMappingSpaceMap_homEquiv b z x j

private theorem probe_transport {z x y : B _⦋0⦌} (h : y = x) (j : T ⟶ rightMappingSpace z y) :
    probe (j ≫ eqToHom (congrArg (rightMappingSpace z) h)) = probe j := by
  subst x
  rw [eqToHom_refl, Category.comp_id]

private theorem probe_ext {z x : Y _⦋0⦌} {j k : T ⟶ rightMappingSpace z x}
    (h : probe j = probe k) : j = k :=
  (rightMappingSpaceHomEquiv T z x).injective (Subtype.ext h)

private theorem coneOverBase {z x y : Y _⦋0⦌} (b : Y ⟶ B)
    (h : b.app _ y = b.app _ x)
    (j : T ⟶ rightMappingSpace z x) (k : T ⟶ rightMappingSpace z y)
    (c : simplicialJoin T Δ[1] ⟶ Y) (hk : probe k = side T 0 ≫ c)
    (hb : c ≫ b = collapseCone T ≫ probe j ≫ b) :
    k ≫ rightMappingSpaceMap b z y ≫ eqToHom (congrArg (rightMappingSpace (b.app _ z)) h) =
      j ≫ rightMappingSpaceMap b z x := by
  apply probe_ext
  rw [← Category.assoc, probe_transport h, probe_map, probe_map, hk, Category.assoc, hb,
    ← Category.assoc, show side T 0 ≫ collapseCone T = _ from coneEnd 0 T, Category.id_comp]

private theorem probe_pre {A : SSet.{u}} {z x : Y _⦋0⦌} (u : A ⟶ T)
    (j : T ⟶ rightMappingSpace z x) :
    probe (u ≫ j) = simplicialJoinBifunctor.map (u ×ₘ 𝟙 _) ≫ probe j :=
  LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality z x u j

private theorem cone_pre {A K D : SSet.{u}} (u : A ⟶ T) (l : K ⟶ D) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ l) ≫ simplicialJoinBifunctor.map (u ×ₘ 𝟙 D) =
    simplicialJoinBifunctor.map (u ×ₘ 𝟙 K) ≫ simplicialJoinBifunctor.map (𝟙 T ×ₘ l) := by
  rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.id_comp]

private theorem probe_left {z x : Y _⦋0⦌} (j : T ⟶ rightMappingSpace z x) :
    simplicialJoinInl _ _ ≫ probe j = SSet.const z :=
  (rightMappingSpaceHomEquiv T z x j).property.1

private theorem probe_right {z x : Y _⦋0⦌} (j : T ⟶ rightMappingSpace z x) :
    simplicialJoinInr _ _ ≫ probe j = SSet.const x :=
  (rightMappingSpaceHomEquiv T z x j).property.2

/-- Base change of the very same triangle. Its interval coordinate is the
degeneracy of the incoming arrow, so the target still lies over that arrow. -/
private theorem pullCone {A P I : SSet.{u}} {a : P ⟶ Y} {t : P ⟶ I} {b : Y ⟶ B} {β : I ⟶ B}
    (sq : IsPullback a t b β) {z x y : P _⦋0⦌} (e : Edge x y)
    (ht : SSet.yonedaEquiv.symm e.edge ≫ t = SSet.const (t.app _ x))
    (j : A ⟶ rightMappingSpace z x) (u : A ⟶ T)
    (J : T ⟶ rightMappingSpace (a.app _ z) (a.app _ x))
    (hu : u ≫ J = j ≫ rightMappingSpaceMap a z x)
    (c : simplicialJoin T Δ[1] ⟶ Y)
    (hc : simplicialJoinInl _ _ ≫ c = SSet.const (a.app _ z))
    (hr : simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm (e.map a).edge)
    (hs : side T 1 ≫ c = probe J)
    (hb : c ≫ b = collapseCone T ≫ probe J ≫ b) :
    ∃ l : simplicialJoin A Δ[1] ⟶ P, simplicialJoinInl _ _ ≫ l = SSet.const z ∧
      simplicialJoinInr _ _ ≫ l = SSet.yonedaEquiv.symm e.edge ∧
      side A 1 ≫ l = probe j ∧
      l ≫ a = simplicialJoinBifunctor.map (u ×ₘ 𝟙 _) ≫ c := by
  let U := simplicialJoinBifunctor.map (u ×ₘ 𝟙 (Δ[1] : SSet.{u}))
  have h : (U ≫ c) ≫ b = (collapseCone A ≫ probe j ≫ t) ≫ β := by
    rw [Category.assoc, hb, Category.assoc, Category.assoc, ← sq.w, ← Category.assoc (probe j),
      ← probe_map a, ← hu, probe_pre, Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc U, ← Category.assoc (collapseCone A),
      collapseCone, cone_pre]
  let l := sq.lift _ _ h
  have ha : l ≫ a = U ≫ c := sq.lift_fst _ _ h
  have hi : l ≫ t = collapseCone A ≫ probe j ≫ t := sq.lift_snd _ _ h
  refine ⟨l, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, ha⟩
  · rw [Category.assoc, ha, ← Category.assoc, show simplicialJoinInl A _ ≫ U = _ from
      simplicialJoinInl_naturality u (𝟙 _), Category.assoc, hc, SSet.comp_const, SSet.const_comp]
  · rw [Category.assoc, hi, collapseCone, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc, probe_left]
  · rw [Category.assoc, ha, ← Category.assoc, show simplicialJoinInr A _ ≫ U = _ from
      simplicialJoinInr_naturality u (𝟙 _), Category.id_comp, hr, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [Category.assoc, hi, collapseCone, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), probe_right, SSet.const_comp,
      SSet.comp_const, ht]
  · rw [Category.assoc, ha, ← probe_map, ← hu, probe_pre, ← hs, ← Category.assoc,
      ← Category.assoc, side, cone_pre]
  · rw [Category.assoc, hi, ← Category.assoc, show side A 1 ≫ collapseCone A = _ from coneEnd 1 A,
      Category.id_comp]

private theorem pulledTarget {A P : SSet.{u}} (a : P ⟶ Y)
    {z y : P _⦋0⦌} (u : A ⟶ T) (k : T ⟶ rightMappingSpace (a.app _ z) (a.app _ y))
    (k' : A ⟶ rightMappingSpace z y)
    (c : simplicialJoin T Δ[1] ⟶ Y) (l : simplicialJoin A Δ[1] ⟶ P)
    (hk : probe k = side T 0 ≫ c) (hk' : probe k' = side A 0 ≫ l)
    (hl : l ≫ a = simplicialJoinBifunctor.map (u ×ₘ 𝟙 _) ≫ c) :
    k' ≫ rightMappingSpaceMap a z y = u ≫ k := by
  apply probe_ext
  rw [probe_map, hk', probe_pre, hk, Category.assoc, hl, ← Category.assoc,
    ← Category.assoc, side, cone_pre]

open LeanFormalizations.Quasicategories (rightMappingSpaceEdgePoint)

private theorem intervalComponentSquare (p : Y ⟶ B ⊗ FinitePointed.nerve.{u})
    (β : (Δ[1] : SSet.{u}) ⟶ B) (z x : (alongEdge p β) _⦋0⦌)
    {M N : IntervalArity.{u}} (l : M ⟶ N) {f : M.2 ⟶ N.2} (hl : l.2 = f)
    (hz : (intervalMap p β).app _ z = ComposableArrows.mk₀ M)
    (hx : (intervalMap p β).app _ x = ComposableArrows.mk₀ N) :
    let a := forgetInterval p β
    let A := mappingSpaceOver (intervalMap p β) z x l
    let U := mappingSpaceOver (p ≫ snd B _) (a.app _ z) (a.app _ x) f
    ∀ u : (A : SSet.{u}) ⟶ (U : SSet.{u}), u ≫ U.ι = A.ι ≫ rightMappingSpaceMap a z x →
      IsPullback u A.ι U.ι (rightMappingSpaceMap a z x) := by
  intro a A U u hu
  have lift (s : PullbackCone U.ι (rightMappingSpaceMap a z x)) :
      Subcomplex.range s.snd ≤ A := by
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices
    intro v
    let e := rightMappingSpaceVertexEquiv z x (s.snd.app _ v)
    obtain ⟨g, hg⟩ := exists_edgeOver e hz hx
    have he : EdgeOver (p ≫ snd B FinitePointed.nerve.{u}) (e.map a) f := by
      unfold e
      rw [← HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← s.condition]
      exact mem_mappingSpaceOver_zero.mp (s.fst.app _ v).property
    have hg' : EdgeOver (p ≫ snd B FinitePointed.nerve.{u}) (e.map a) g.2 := by
      have H := congrArg ((nerveMap (CategoryTheory.Prod.snd (ULift.{u} (Fin 2))
        FinitePointed.{u})).app (op ⦋1⦌)) hg
      rw [nerveMap_app_mk₁] at H
      unfold intervalMap intervalNerve at H
      simp only [Iso.trans_hom, asIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
        HigherToposTheory.nerveProdComparison_app] at H
      exact H
    have eq : g = l := CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
      ((hg'.unique he).trans hl.symm)
    exact eq ▸ hg
  refine ⟨⟨hu⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift _ (lift s))
    (fun s ↦ ?_) (fun s ↦ Subcomplex.lift_ι _ _) (fun s m _ hm ↦ ?_)⟩⟩
  · rw [← cancel_mono U.ι, Category.assoc, hu, ← Category.assoc, Subcomplex.lift_ι, s.condition]
  · rw [← cancel_mono A.ι, hm, Subcomplex.lift_ι]

private theorem componentFiber (p : Y ⟶ B ⊗ FinitePointed.nerve.{u})
    (β : (Δ[1] : SSet.{u}) ⟶ B) (z x : (alongEdge p β) _⦋0⦌)
    {M N : IntervalArity.{u}} (l : M ⟶ N) {f : M.2 ⟶ N.2} (hl : l.2 = f)
    (hz : (intervalMap p β).app _ z = ComposableArrows.mk₀ M)
    (hx : (intervalMap p β).app _ x = ComposableArrows.mk₀ N)
    (h₀ : (timeMap p β).app _ z = stdSimplex.obj₀Equiv.symm 0)
    (h₁ : (timeMap p β).app _ x = stdSimplex.obj₀Equiv.symm 1) :
    let a := forgetInterval p β
    let b := p ≫ fst B FinitePointed.nerve.{u}
    let A := mappingSpaceOver (intervalMap p β) z x l
    let U := mappingSpaceOver (p ≫ snd B _) (a.app _ z) (a.app _ x) f
    ∀ u : (A : SSet.{u}) ⟶ (U : SSet.{u}), u ≫ U.ι = A.ι ≫ rightMappingSpaceMap a z x →
      ∀ (c : B _⦋0⦌) (h : b.app _ (a.app _ x) = c) hβ₀ hβ₁,
      IsPullback u (stdSimplex.isTerminalObj₀.from _)
        (U.ι ≫ rightMappingSpaceMap b (a.app _ z) (a.app _ x) ≫
          eqToHom (congrArg (rightMappingSpace (b.app _ (a.app _ z))) h))
        (SSet.const (rightMappingSpaceEdgePoint β hβ₀ hβ₁)) := by
  intro a b A U u hu c h hβ₀ hβ₁
  subst c
  rw [eqToHom_refl, Category.comp_id]
  have sq := (intervalComponentSquare p β z x l hl hz hx u hu).paste_vert
    (intervalMappingFiber p β z x h₀ h₁ hβ₀ hβ₁)
  rwa [stdSimplex.isTerminalObj₀.hom_ext (A.ι ≫ _) (stdSimplex.isTerminalObj₀.from _)] at sq

private theorem fiberComparison {A C U V Z : SSet.{u}} [A.KanComplex] [C.KanComplex]
    [U.KanComplex] [V.KanComplex] {s : U ⟶ Z} {t : V ⟶ Z} [Fibration s] [Fibration t]
    {u : A ⟶ U} {v : C ⟶ V} {pt : (Δ[0] : SSet.{u}) ⟶ Z}
    (hu : IsPullback u (stdSimplex.isTerminalObj₀.from _) s pt)
    (hv : IsPullback v (stdSimplex.isTerminalObj₀.from _) t pt)
    (g : U ⟶ V) (w : g ≫ t = s) (k : A ⟶ C) (hk : k ≫ v = u ≫ g)
    (hi : HasSimplicialHomotopyInverse k) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver g w pt) := by
  have he : hu.isoPullback.hom ≫ kanPullbackMapOver g w pt = k ≫ hv.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hv.isoPullback_hom_fst, hk, kanPullbackMapOver,
        pullback.lift_fst, ← Category.assoc, hu.isoPullback_hom_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (pullback s pt).KanComplex := by
    have := LeanFormalizations.Quasicategories.kanFibration_pullback_snd s pt
    have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
    exact isFibrant_of_fibration (pullback.snd s pt)
  have : (pullback t pt).KanComplex := by
    have := LeanFormalizations.Quasicategories.kanFibration_pullback_snd t pt
    have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
    exact isFibrant_of_fibration (pullback.snd t pt)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hi ⊢
  have h := congrArg toKanHomotopyCategory.map he
  rw [Functor.map_comp, Functor.map_comp] at h
  exact IsIso.of_isIso_fac_left h

private theorem timeConstant {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (hx : x = stdSimplex.obj₀Equiv.symm 1) (hy : y = stdSimplex.obj₀Equiv.symm 1) :
    SSet.yonedaEquiv.symm e.edge = SSet.const x := by
  subst x y
  have H : (stdSimplex.isoNerve 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      ComposableArrows.mk₀ (ULift.up.{u} (1 : Fin 2)) := ComposableArrows.ext₀ rfl
  obtain ⟨f, hf⟩ := exists_edgeOver e H H
  have hid := EdgeOver.id H
  rw [Subsingleton.elim f (𝟙 _)] at hf
  have he : e = Edge.id _ := Edge.ext
    ((ConcreteCategory.bijective_of_isIso ((stdSimplex.isoNerve 1).hom.app (op ⦋1⦌))).1
      (hf.trans hid.symm))
  rw [he, Edge.id_edge, HigherToposTheory.yonedaEquiv_symm_σ_zero]

private theorem basePoint {z x : B _⦋0⦌} (v : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace z x) :
    ∃ (β : (Δ[1] : SSet.{u}) ⟶ B), ∃ h₀ h₁,
      v = SSet.const (rightMappingSpaceEdgePoint (x := z) (y := x) β h₀ h₁) := by
  let e := rightMappingSpaceVertexEquiv z x (SSet.yonedaEquiv v)
  let β := SSet.yonedaEquiv.symm e.edge
  have hs : β.app _ (stdSimplex.obj₀Equiv.symm 0) = z := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← stdSimplex.δ_one_eq_const, show stdSimplex.δ 1 ≫ β = _
      from e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have ht : β.app _ (stdSimplex.obj₀Equiv.symm 1) = x := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, show stdSimplex.δ 0 ≫ β = _
      from e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine ⟨β, hs, ht, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_const]
  apply (rightMappingSpaceVertexEquiv z x).injective
  apply Edge.ext
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceEdgePoint_edge]
  exact (SSet.yonedaEquiv.apply_symm_apply e.edge).symm

private theorem coneId [Y.Quasicategory] {C : Type u} [SmallCategory C]
    {r : Y ⟶ nerve C} {z x y : Y _⦋0⦌} (e : Edge x y)
    {M N P : C} {f : M ⟶ N} {g : N ⟶ P} {l : M ⟶ P} (he : EdgeOver r e g) (w : f ≫ g = l)
    (c : simplicialJoin (mappingSpaceOver r z x f : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ Y)
    (hc : simplicialJoinInl _ _ ≫ c = SSet.const z)
    (hr : simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm e.edge)
    (hs : side (mappingSpaceOver r z x f : SSet.{u}) 1 ≫ c = probe (mappingSpaceOver r z x f).ι) :
    ∃ k : (mappingSpaceOver r z x f : SSet.{u}) ⟶ (mappingSpaceOver r z y l : SSet.{u}),
      probe (k ≫ (mappingSpaceOver r z y l).ι) = side (mappingSpaceOver r z x f : SSet.{u}) 0 ≫ c ∧
      toKanHomotopyCategory.map k =
        toKanHomotopyCategory.map (mappingSpaceOverPostcompose z e he w) := by
  obtain ⟨k, hk, heq⟩ := coneComposite (z := z) e he w (𝟙 (mappingSpaceOver r z x f : SSet.{u}))
    c hc hr (by rw [Category.id_comp]; exact hs)
  rw [Category.id_comp] at heq
  exact ⟨k, hk, heq⟩

private theorem liftedComparison {P I : SSet.{u}} [P.Quasicategory] {a : P ⟶ Y}
    {t : P ⟶ I} {b : Y ⟶ B} {β : I ⟶ B} (sq : IsPullback a t b β)
    {D : Type u} [SmallCategory D] {r : P ⟶ nerve D} {z x y : P _⦋0⦌}
    (e : Edge x y) {M N Q : D} (l : M ⟶ N) {m : N ⟶ Q} (ho : EdgeOver r e m)
    (ht : SSet.yonedaEquiv.symm e.edge ≫ t = SSet.const (t.app _ x))
    (fixed : HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose (f := l) z e ho rfl)) :
    let A := mappingSpaceOver r z x l
    let C := mappingSpaceOver r z y (l ≫ m)
    ∀ (u : (A : SSet.{u}) ⟶ T) (j : T ⟶ rightMappingSpace (a.app _ z) (a.app _ x))
      (k : T ⟶ rightMappingSpace (a.app _ z) (a.app _ y)),
      u ≫ j = A.ι ≫ rightMappingSpaceMap a z x →
      ∀ (c : simplicialJoin T Δ[1] ⟶ Y),
      simplicialJoinInl _ _ ≫ c = SSet.const (a.app _ z) →
      simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm (e.map a).edge →
      side T 1 ≫ c = probe j →
      c ≫ b = collapseCone T ≫ probe j ≫ b →
      probe k = side T 0 ≫ c →
      ∃ f : (A : SSet.{u}) ⟶ (C : SSet.{u}),
        (f ≫ C.ι) ≫ rightMappingSpaceMap a z y = u ≫ k ∧ HasSimplicialHomotopyInverse f := by
  intro A C u j k hu c hc hr hs hb hg
  obtain ⟨d, dc, dr, ds, da⟩ := pullCone sq (z := z) e ht A.ι u j hu c hc hr hs hb
  obtain ⟨f, hf, hf'⟩ := coneId (z := z) e ho (f := l) (l := l ≫ m) rfl d dc dr ds
  refine ⟨f, pulledTarget a (z := z) (y := y) u k (f ≫ C.ι) c d hg hf da, ?_⟩
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, hf']
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 fixed

/-- On a fixed edge of B the global cone pulls back to a cone for the
interval comparison. Its target represents the induced map of strict fibers. -/
private theorem selectedFiber [B.Quasicategory] [Y.Quasicategory]
    (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) [InnerFibration p]
    (β : (Δ[1] : SSet.{u}) ⟶ B) {M : FinitePointed.{u}} (i : ULift.{u} (Fin M.arity))
    {z x y : (alongEdge p β) _⦋0⦌} (e : Edge x y)
    (hz : (timeMap p β).app _ z = stdSimplex.obj₀Equiv.symm 0)
    (hx : (timeMap p β).app _ x = stdSimplex.obj₀Equiv.symm 1)
    (hy : (timeMap p β).app _ y = stdSimplex.obj₀Equiv.symm 1)
    (hz' : (intervalMap p β).app _ z =
      ComposableArrows.mk₀ (ULift.up (0 : Fin 2), FinitePointed.obj 1))
    (ho : EdgeOver (intervalMap p β) e (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ i))
    (fixed : HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose
      (f := across (FinitePointed.inclusion M i)) z e ho rfl)) :
    let a := forgetInterval p β
    let b := p ≫ fst B FinitePointed.nerve.{u}
    let r := p ≫ snd B FinitePointed.nerve.{u}
    let U := mappingSpaceOver r (a.app _ z) (a.app _ x) (FinitePointed.inclusion M i)
    let V := mappingSpaceOver r (a.app _ z) (a.app _ y) (𝟙 (FinitePointed.obj 1))
    let s := U.ι ≫ rightMappingSpaceMap b (a.app _ z) (a.app _ x)
    ∀ h : b.app _ (a.app _ y) = b.app _ (a.app _ x),
      let t := V.ι ≫ rightMappingSpaceMap b (a.app _ z) (a.app _ y) ≫
        eqToHom (congrArg (rightMappingSpace (b.app _ (a.app _ z))) h)
      ∀ (g : (U : SSet.{u}) ⟶ (V : SSet.{u})) (w : g ≫ t = s)
        (c : simplicialJoin (U : SSet.{u}) Δ[1] ⟶ Y),
        simplicialJoinInl _ _ ≫ c = SSet.const (a.app _ z) →
        simplicialJoinInr _ _ ≫ c = SSet.yonedaEquiv.symm (e.map a).edge →
        side _ 1 ≫ c = probe U.ι →
        c ≫ b = collapseCone _ ≫ probe U.ι ≫ b →
        probe (g ≫ V.ι) = side _ 0 ≫ c →
        ∀ h₀ h₁, HasSimplicialHomotopyInverse (kanPullbackMapOver g w
          (SSet.const (rightMappingSpaceEdgePoint β h₀ h₁) : (Δ[0] : SSet.{u}) ⟶ _)) := by
  intro a b r U V s h t g w c hc hr hs hb hg h₀ h₁
  have : (alongEdge p β).Quasicategory := intervalQuasicategory p β
  let l := across (FinitePointed.inclusion M i)
  let m := 𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ i
  obtain ⟨u, hu⟩ := forgetComponent p β z x l (f := FinitePointed.inclusion M i) rfl
  obtain ⟨v, hv⟩ := forgetComponent p β z y (l ≫ m) (FinitePointed.inclusion_comp_ρ_self M i)
  have su := componentFiber p β z x l (f := FinitePointed.inclusion M i) rfl hz' ho.source hz hx u hu _ rfl h₀ h₁
  rw [eqToHom_refl, Category.comp_id] at su
  have tv := componentFiber p β z y (l ≫ m) (FinitePointed.inclusion_comp_ρ_self M i)
    hz' ho.target hz hy v hv _ h h₀ h₁
  have ht : SSet.yonedaEquiv.symm e.edge ≫ timeMap p β = SSet.const ((timeMap p β).app _ x) := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact timeConstant (e.map (timeMap p β)) hx hy
  obtain ⟨k, hk, hi⟩ := liftedComparison (P := alongEdge p β) (r := intervalMap p β)
    (T := (U : SSet.{u})) (a := a) (b := b) (t := timeMap p β) (β := β) (x := x) (y := y)
    (D := IntervalArity.{u}) (m := m)
    (IsPullback.of_hasPullback b β) (z := z) e l ho ht fixed u U.ι (g ≫ V.ι) hu c hc hr hs hb hg
  have hkv : k ≫ v = u ≫ g := by
    rw [← cancel_mono V.ι, Category.assoc, hv, ← Category.assoc, Category.assoc u]
    exact hk
  have : Fibration s := baseFibration p (a.app _ z) (a.app _ x) (FinitePointed.inclusion M i)
  have : Fibration t := by
    unfold t
    rw [← Category.assoc]
    have := baseFibration p (a.app _ z) (a.app _ y) (𝟙 (FinitePointed.obj 1))
    infer_instance
  exact fiberComparison (s := s) (t := t) su tv g w k hkv hi

/-- Test the representative over the mapping space of B on every vertex. Each
vertex is a base edge, so the interval comparison applies to its strict fiber. -/
private theorem globalFromFixed [B.Quasicategory] [Y.Quasicategory]
    (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) [InnerFibration p]
    {M : FinitePointed.{u}} (i : ULift.{u} (Fin M.arity)) (z : Y _⦋0⦌)
    {x y : Y _⦋0⦌} (d : Edge x y) (hd : EdgeOver (p ≫ snd B _) d (M.ρ i))
    (hb : SSet.yonedaEquiv.symm d.edge ≫ p ≫ fst B _ =
      SSet.const ((p ≫ fst B FinitePointed.nerve.{u}).app _ x))
    (fixed : ∀ β : (Δ[1] : SSet.{u}) ⟶ B,
      β.app _ (stdSimplex.obj₀Equiv.symm 0) = (p ≫ fst B FinitePointed.nerve.{u}).app _ z →
      β.app _ (stdSimplex.obj₀Equiv.symm 1) = (p ≫ fst B FinitePointed.nerve.{u}).app _ x →
      ∃ (v w t : (alongEdge p β) _⦋0⦌) (e : Edge w t)
        (ho : EdgeOver (intervalMap p β) e (𝟙 (ULift.up.{u} (1 : Fin 2)) ×ₘ M.ρ i)),
        (forgetInterval p β).app _ v = z ∧ (forgetInterval p β).app _ w = x ∧
        (forgetInterval p β).app _ t = y ∧ (forgetInterval p β).app _ e.edge = d.edge ∧
        (timeMap p β).app _ v = stdSimplex.obj₀Equiv.symm 0 ∧
        (timeMap p β).app _ w = stdSimplex.obj₀Equiv.symm 1 ∧
        (timeMap p β).app _ t = stdSimplex.obj₀Equiv.symm 1 ∧
        (intervalMap p β).app _ v =
          ComposableArrows.mk₀ (ULift.up (0 : Fin 2), FinitePointed.obj 1) ∧
        HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose
          (f := across (FinitePointed.inclusion M i)) v e ho rfl)) :
    HasSimplicialHomotopyInverse (mappingSpaceOverPostcompose z d hd
      (FinitePointed.inclusion_comp_ρ_self M i)) := by
  let r := p ≫ snd B FinitePointed.nerve.{u}
  let b := p ≫ fst B FinitePointed.nerve.{u}
  let U := mappingSpaceOver r z x (FinitePointed.inclusion M i)
  let V := mappingSpaceOver r z y (𝟙 (FinitePointed.obj 1))
  have sq : IsPullback (fst B FinitePointed.nerve.{u}) (snd B _)
      (terminal.from B) (terminal.from _) :=
    .of_is_product' (tensorProductIsBinaryProduct _ _) terminalIsTerminal
  have : InnerFibration b := ⟨innerFibrations.comp_mem _ _
    (mem_innerFibrations p) (innerFibrations.of_isPullback sq.flip
      ((quasicategory_iff_innerFibration _).1 inferInstance).mem)⟩
  obtain ⟨c, hc, hr, hs, hbase⟩ := verticalCone b d hb U.ι
  obtain ⟨g, hg, H⟩ := coneId (z := z) d hd (FinitePointed.inclusion_comp_ρ_self M i)
    c hc hr hs
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← H,
    isIso_toKanHomotopyCategory_map_iff_of_kan]
  have h : b.app _ y = b.app _ x := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, ← d.δ_zero_yonedaEquiv_symm,
      Category.assoc, show SSet.yonedaEquiv.symm d.edge ≫ b = _ from hb, SSet.comp_const]
  let s := U.ι ≫ rightMappingSpaceMap b z x
  let t := V.ι ≫ rightMappingSpaceMap b z y ≫ eqToHom (congrArg (rightMappingSpace (b.app _ z)) h)
  have w : g ≫ t = s := by
    unfold t
    rw [← Category.assoc]
    exact coneOverBase b h U.ι (g ≫ V.ι) c hg hbase
  have := rightMappingSpace_kanComplex (b.app _ z) (b.app _ x)
  have : Fibration s := baseFibration p z x _
  have : Fibration t := by
    unfold t
    rw [← Category.assoc]
    have := baseFibration p z y (𝟙 (FinitePointed.obj 1))
    infer_instance
  apply HigherToposTheory.hasSimplicialHomotopyInverse_of_kan_vertexFibers g w
  intro pt
  obtain ⟨β, h₀, h₁, rfl⟩ := basePoint pt
  obtain ⟨v, w', t', e, ho, rfl, rfl, rfl, he, hv, hw, ht, hv', hi⟩ := fixed β h₀ h₁
  exact selectedFiber p β i e hv hw ht hv' ho hi h g w c hc
    (hr.trans (congrArg SSet.yonedaEquiv.symm he.symm)) hs hbase hg h₀ h₁

end RelativeTriangles

/-- The selected leg of a product relative to the family projection. The other legs
receive the zero map from the unary source, whose nullary lift is relatively initial. -/
private def RelativeProjection [Y.Quasicategory] {B : SSet.{u}}
    (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) : Prop :=
  let r := p ≫ snd B FinitePointed.nerve.{u}
  let b := p ≫ fst B FinitePointed.nerve.{u}
  ∀ (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) (x z : Y _⦋0⦌)
    (y : ULift.{u} (Fin M.arity) → Y _⦋0⦌) (d : ∀ j, Edge x (y j))
    (hd : ∀ j, IsCocartesianLift r (d j) (M.ρ j)),
    (∀ j, SSet.yonedaEquiv.symm (d j).edge ≫ b = SSet.const (b.app (op ⦋0⦌) x)) →
    IsRelativeProduct p x (fun j ↦ SSet.yonedaEquiv.symm (d j).edge) →
    ∀ (z₀ : Y _⦋0⦌) (a : Edge z z₀),
    IsCocartesianLift r a (FinitePointed.toZero (FinitePointed.obj 1)) →
    SSet.yonedaEquiv.symm a.edge ≫ b = SSet.const (b.app (op ⦋0⦌) z) →
    IsRelativeInitial p z₀ →
    HasSimplicialHomotopyInverse
      (mappingSpaceOverPostcompose z (d i) (hd i).1 (FinitePointed.inclusion_comp_ρ_self M i))

private theorem relativeProjection {B : SSet.{u}} [B.Quasicategory] [Y.Quasicategory]
    (p : Y ⟶ B ⊗ FinitePointed.nerve.{u}) (hp : IsOperadFamily p) : RelativeProjection p := by
  have : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.1
  intro M i x z y d hd hb hprod z₀ a ha hb₀ h₀
  apply globalFromFixed p i z (d i) (hd i).1 (hb i)
  intro β hβ₀ hβ₁
  obtain ⟨v, rfl, hv⟩ := intervalVertex p β z 0 hβ₀
  obtain ⟨w, rfl, hw⟩ := intervalVertex p β x 1 hβ₁
  obtain ⟨t, e, ho, ht, ht', he, H⟩ :=
    intervalComparison p β i hw hv d (fun j ↦ (hd j).1) hb hprod a ha hb₀ h₀
  obtain ⟨_, _, -, -, -, ha'⟩ := intervalLift p β hv a hb₀ ha.1
  exact ⟨v, w, t, e, ho, rfl, rfl, ht, he, hv, hw, ht', ha'.source, H⟩

/-- Use the lifts over constant edges of B. Any other lift of the chosen projection
differs from this one by an equivalence over the identity of the unary pointed set. -/
private theorem comparison_of_relativeProjection [Y.Quasicategory] {B : SSet.{u}}
    [B.Quasicategory] {p : Y ⟶ B ⊗ FinitePointed.nerve.{u}} (hp : IsOperadFamily p)
    (h₀ : ∀ y, (p ≫ snd B FinitePointed.nerve.{u}).app (op ⦋0⦌) y =
      ComposableArrows.mk₀ (FinitePointed.obj 0) → IsRelativeInitial p y)
    (h : RelativeProjection p) : ProjectionComparison (p ≫ snd B FinitePointed.nerve.{u}) := by
  have : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.1
  have hmap := ((hasFiberwiseInertLifts_iff hp.1).mp hp.2.1).2
  have hprod := (hasInertRelativeProducts_iff_hasInertProducts hp.2.1 hmap).mp hp.2.2.1
  intro M i x w f hf z hz
  choose y d hd _ hb using fun j ↦ hp.2.1.exists_edge (FinitePointed.isInert_ρ M j) hf.1.source
  obtain ⟨z₀, a, ha, -, hb₀⟩ := hp.2.1.exists_edge (FinitePointed.isInert_toZero _) hz
  have hi := h M i x z y d hd hb (hprod M x hf.1.source y d hd) z₀ a ha hb₀
    (h₀ z₀ ha.1.target)
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, hk⟩ := (hd i).exists_invStruct hf
  exact HigherAlgebra.SimplicialSet.hasSimplicialHomotopyInverse_of_homotopy_comp hi
    (hasSimplicialHomotopyInverse_mappingSpaceOverPostcompose z I (𝟙 _) hk)
    (nonempty_homotopy_mappingSpaceOverPostcompose_comp z τ (hd i).1 hk hf.1 _ _ _)

/-- Higher Algebra, Proposition 2.4.3.16. Restriction to the unary fiber for
algebras over a unital generalized operad. -/
public theorem unitalGeneralizedOperadAlgebras :
    HASpec.unitalGeneralizedOperadAlgebras.{u} := by
  refine fun O X _ _ r q ⟨B, Y, hB, hY, p, ⟨hp, hl, hc, hf⟩, h₀, e, he, heq⟩
    ⟨hq, C, hC, Z, q', ⟨a, ha⟩, F, hF, h⟩ ↦ ?_
  refine unaryComparison_of_diagrams r hq a ha hF.1 h ?_
  have H : IsOperadFamily p := by
    refine ⟨hp, ?_, ?_, ?_⟩
    · intro b M N f hfi x hx hM
      obtain ⟨g, hg, hw, hco⟩ := hl b M N f hfi x (Prod.ext hx hM)
      refine ⟨g, ?_, ?_, ?_, hco⟩
      · rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hg]
      · rw [← Category.assoc, hw, lift_fst]
      · rw [← Category.assoc, hw, lift_snd]
    · intro b N x f hx hN hlegs
      refine ⟨existsUnique_discreteCone x f (fun i ↦ (hlegs i).1), ?_⟩
      rintro c ⟨hpoint, hleg⟩
      apply hc b N c
      · change (HigherToposTheory.simplicialLeftConePoint.app _ ≫ c ≫ p).app _ _ = _
        rw [← Category.assoc, hpoint, SSet.const_comp]
        apply Eq.trans _ (Prod.ext hx hN : p.app _ x = (b, ComposableArrows.mk₀ N))
        exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ (B ⊗ FinitePointed.nerve.{u}).map f.op
          (p.app (op ⦋0⦌) x)) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (by
            rw [op_id, (B ⊗ FinitePointed.nerve.{u}).map_id]; rfl)
      · intro i
        dsimp only
        erw [coneLeg i, ← Category.assoc, hleg]
        exact ⟨(hlegs i).2.2.2.1, CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, (hlegs i).2.1, lift_fst])
          (by rw [Category.assoc, (hlegs i).2.2.1, lift_snd]; rfl)⟩
    · intro b
      obtain ⟨_, hb⟩ := hf b
      exact IsInfinityOperad.of_isIso hb (isPullback_familyFiber p b).isoPullback.hom
        (isPullback_familyFiber p b).isoPullback_hom_snd
  obtain ⟨⟨_, hg⟩, -⟩ := (isOperadFamily_iff_isGeneralizedOperad hp).mp H
  have hr : HasUnaryProjections r := he.1 ▸ unary_projections hg.1 e heq
  have hm : UnaryMapping (p ≫ snd B FinitePointed.nerve.{u}) :=
    unaryMapping_of_projectionComparison (comparison_of_relativeProjection H h₀
      (relativeProjection p H))
  exact unaryComparison_of_inertRestriction r (restriction_of_sections r
    (sections_of_unaryMapping he heq hr hm))

end HABook
