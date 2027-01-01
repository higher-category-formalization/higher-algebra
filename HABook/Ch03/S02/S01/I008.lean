module

public import HASpec.Ch03.S02.S01.I008
import HigherAlgebra.Operad.FinalObjects
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherAlgebra.FinitePointed.Defs
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt
import HigherToposTheory.Chapter5.FactorizationHelpers
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.RelativeColimits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import all HABook.Ch03.S01.S01.I015
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import all HigherAlgebra.Operad.StrictConcatenation
import HigherToposTheory.Chapter2.NerveSimplices
import Mathlib.Data.Fin.Tuple.Basic
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
import HABook.Ch03.S01.S01.I006
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HABook.Ch03.S02.S01.I001
import all HigherAlgebra.Quasicategories.CompositePointedSimplices
import HigherAlgebra.Operad.ConcatenationUniqueness
import HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import HigherAlgebra.Quasicategory.NerveCommaObject
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HABook.Ch03.S01.S01.I010
import HigherAlgebra.FactorizationSystems.Nerve
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import all HABook.Ch03.S01.S01.I008
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.CartesianMappingFibers
import all HigherToposTheory.Chapter2.CartesianInitialObjects
import HigherAlgebra.Pointed.CofiberSequences
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import all HigherToposTheory.Chapter1.MappingSpaces
import HABook.Ch03.S02.S01.I007
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SimplicialMap (IsCategoricalFibration IsCategoricalEquivalence)
open HigherToposTheory.ElementaryToposCartesianClosed (isColimitDiagram_of_fullyFaithful)
open HigherAlgebra.Operad.ConcatenationUniqueness
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsInitial IsPointed IsZero sectionSpace sectionSpaceHomEquiv
    sectionSpaceHomEquiv_comp_parameter isInitial_iff_boundary rightAnodyneExtensions
    rightAnodyneExtensions_of_section innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join
    simplicialJoinRightUnitor simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HABook

private abbrev arityZeroProperty {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty X.HomotopyCategory :=
  fun x ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) =
    ComposableArrows.mk₀ (FinitePointed.obj 0)

private abbrev arityZero {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
  fullSubcategory X (arityZeroProperty r)

private theorem arityZero_terminal {X : SSet.{u}} [X.Quasicategory]
    {r : X ⟶ FinitePointed.nerve.{u}} (hr : Operad.IsInfinityOperad r) :
    trivialKanFibrations (terminal.from (arityZero r : SSet.{u})) := by
  obtain ⟨hFinal, x, _, hxf⟩ := Operad.finalObjectsOfOperad X r hr
  have hProperty : arityZeroProperty r = stronglyFinal X := by
    funext obj
    exact propext ((hFinal _).symm.trans (stronglyFinal_iff_isFinal obj).symm)
  have hq := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk x, (stronglyFinal_iff_isFinal _).2 hxf⟩
  change trivialKanFibrations (terminal.from (fullSubcategory X (arityZeroProperty r) : SSet.{u}))
  rw [hProperty]
  exact hq.2

/-- The restriction of the operadic fibration over the nullary object is a trivial Kan fibration. -/
private theorem arityZero_restriction {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (p ≫ r))
    (hp : IsCategoricalFibration p) :
    ∃ p₀ : (arityZero (p ≫ r) : SSet.{u}) ⟶ (arityZero r : SSet.{u}),
      p₀ ≫ (arityZero r).ι = (arityZero (p ≫ r)).ι ≫ p ∧ trivialKanFibrations p₀ := by
  let A := arityZero (p ≫ r)
  let B := arityZero r
  have lands (x : (A : SSet.{u}) _⦋0⦌) :
      arityZeroProperty r (HomotopyCategory.mk (p.app (op ⦋0⦌) x.val)) :=
    (mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) _).1 x.property
  let p₀ : (A : SSet.{u}) ⟶ (B : SSet.{u}) := Subcomplex.lift (A.ι ≫ p)
    (range_le_fullSubcategory_of_vertices (arityZeroProperty r) _ lands)
  have comm : p₀ ≫ B.ι = A.ι ≫ p := Subcomplex.lift_ι _ _
  refine ⟨p₀, comm, ?_⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨?_, ?_⟩
  · intro K L i hi
    let : Mono i := hi.1
    constructor
    intro f g sq
    have ambient : CommSq (f ≫ A.ι) i p (g ≫ B.ι) :=
      ⟨by rw [Category.assoc, ← comm, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l⟩ := ((hp i (IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)).sq_hasLift
      ambient).exists_lift
    have hl : Subcomplex.range l.l ≤ A := by
      apply range_le_fullSubcategory_of_vertices
      intro x
      have hx := (mem_fullSubcategory_obj_zero (arityZeroProperty r) _).1
        (g.app (op ⦋0⦌) x).property
      change r.app (op ⦋0⦌) (p.app (op ⦋0⦌) (l.l.app (op ⦋0⦌) x)) = _
      rw [show p.app (op ⦋0⦌) (l.l.app (op ⦋0⦌) x) = (g.app (op ⦋0⦌) x).val from
        ConcreteCategory.congr_hom (congr_app l.fac_right (op ⦋0⦌)) x]
      exact hx
    let lift := Subcomplex.lift l.l hl
    have hlift : lift ≫ A.ι = l.l := Subcomplex.lift_ι _ _
    exact CommSq.HasLift.mk' ⟨lift,
      (cancel_mono A.ι).1 (by rw [Category.assoc, hlift, l.fac_left]),
      (cancel_mono B.ι).1 (by rw [Category.assoc, comm, ← Category.assoc, hlift, l.fac_right])⟩
  · have ht {X : SSet.{u}} {f : X ⟶ (⊤_ SSet.{u})} (hf : trivialKanFibrations f) :
        categoricalEquivalences f := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences] at hf
      exact hf.2
    apply categoricalEquivalences.of_postcomp p₀ (terminal.from (B : SSet.{u})) (ht (arityZero_terminal hO))
    rw [terminal.comp_from]
    exact ht (arityZero_terminal hC)

/-- The strict restriction space over arity zero has fillers against all monomorphisms. -/
private theorem arityZero_sectionSpace_terminal {O C : SSet.{u}} [O.Quasicategory]
    [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (p ≫ r))
    (hp : IsCategoricalFibration p) :
    trivialKanFibrations (terminal.from (sectionSpace p ((arityZero r).ι ≫ 𝟙 O))) := by
  obtain ⟨p₀, hcomm, htriv⟩ := arityZero_restriction hO hC hp
  let A := arityZero (p ≫ r)
  let B := arityZero r
  let b := B.ι ≫ 𝟙 O
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv ⊢
  intro K L i hi
  let : Mono i := hi
  constructor
  intro f g _
  let family := sectionSpaceHomEquiv p b K f
  have hb : family.val ≫ p = CartesianMonoidalCategory.fst _ K ≫ B.ι := by
    simpa only [b, Category.comp_id] using family.property
  have hr : Subcomplex.range family.val ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hx := (mem_fullSubcategory_obj_zero (arityZeroProperty r) _).1
      ((CartesianMonoidalCategory.fst (B : SSet.{u}) K).app (op ⦋0⦌) x).property
    change r.app (op ⦋0⦌) (p.app (op ⦋0⦌) (family.val.app (op ⦋0⦌) x)) = _
    rw [show p.app (op ⦋0⦌) (family.val.app (op ⦋0⦌) x) =
        ((CartesianMonoidalCategory.fst (B : SSet.{u}) K).app (op ⦋0⦌) x).val from
      ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) x]
    exact hx
  let f₀ := Subcomplex.lift family.val hr
  have hf₀ : f₀ ≫ A.ι = family.val := Subcomplex.lift_ι _ _
  have hp₀ : f₀ ≫ p₀ = CartesianMonoidalCategory.fst _ K :=
    (cancel_mono B.ι).1 (by rw [Category.assoc, hcomm, ← Category.assoc, hf₀, hb])
  let sq : CommSq f₀ ((tensorLeft (B : SSet.{u})).map i) p₀
      (CartesianMonoidalCategory.fst _ L) :=
    ⟨hp₀.trans (CartesianMonoidalCategory.whiskerLeft_fst (B : SSet.{u}) i).symm⟩
  obtain ⟨l⟩ := ((htriv _ (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  have hl : (l.l ≫ A.ι) ≫ p = CartesianMonoidalCategory.fst _ L ≫ b := by
    dsimp only [b]
    rw [Category.comp_id, Category.assoc, ← hcomm, ← Category.assoc, l.fac_right]
  refine CommSq.HasLift.mk' ⟨(sectionSpaceHomEquiv p b L).symm ⟨l.l ≫ A.ι, hl⟩, ?_,
    terminal.hom_ext _ _⟩
  apply (sectionSpaceHomEquiv p b K).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  change (tensorLeft (B : SSet.{u})).map i ≫ l.l ≫ A.ι = family.val
  rw [← Category.assoc, l.fac_left, hf₀]

/-- The last paragraph of the proof on p. 356. Given a trivial algebra, transfer
triviality to any initial algebra using the isomorphism closure from 3.2.1.7. -/
private theorem initialAlgebra_tfae (Alg : SSet.{u})
    (trivial : ObjectProperty Alg.HomotopyCategory) (kan : Alg _⦋0⦌ → Prop)
    (closed : trivial.IsClosedUnderIsomorphisms)
    (exists_trivial : ∃ B : Alg _⦋0⦌, trivial (HomotopyCategory.mk B))
    (hKan : ∀ A, trivial (HomotopyCategory.mk A) ↔ kan A)
    (hInitial : ∀ A, kan A → LeanFormalizations.Quasicategories.IsInitial Alg A) :
    (∃ A, LeanFormalizations.Quasicategories.IsInitial Alg A) ∧
      ∀ A, [LeanFormalizations.Quasicategories.IsInitial Alg A, kan A,
        trivial (HomotopyCategory.mk A)].TFAE := by
  obtain ⟨B, hB⟩ := exists_trivial
  have iB := hInitial B ((hKan B).1 hB)
  refine ⟨⟨B, iB⟩, fun A ↦ ?_⟩
  apply List.tfae_of_forall (b := trivial (HomotopyCategory.mk A))
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · refine ⟨fun iA ↦ ?_, fun hA ↦ hInitial A ((hKan A).1 hA)⟩
    obtain ⟨jB⟩ := (SimplicialMap.IsHInitial.of_isInitial iB).isInitial_homotopyCategory
    obtain ⟨jA⟩ := (SimplicialMap.IsHInitial.of_isInitial iA).isInitial_homotopyCategory
    exact closed.of_iso (jB.uniqueUpToIso jA) hB
  · exact (hKan A).symm
  · exact Iff.rfl

open HigherAlgebra.Operad HigherAlgebra.Operad.OrderedBinary

set_option maxHeartbeats 600000 in
private theorem indexedConcat_exact :
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let finConcatObj {n : ℕ} (M : Fin n → FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (∑ j : Fin n, (M j).arity)
  let finConcatMap {n : ℕ} {M N : Fin n → FinitePointed.{u}} (f : ∀ j : Fin n, M j ⟶ N j) :
      finConcatObj M ⟶ finConcatObj N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        let p := finSigmaFinEquiv.symm k
        match (f p.1).toFun (some ⟨p.2⟩) with
        | none => none
        | some ⟨b⟩ => some ⟨finSigmaFinEquiv ⟨p.1, b⟩⟩, rfl⟩
  let finProj {n : ℕ} (i : Fin n) (M : Fin n → FinitePointed.{u}) :
      finConcatObj M ⟶ M i :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        let p := finSigmaFinEquiv.symm k
        if h : p.1 = i then some ⟨h ▸ p.2⟩ else none, rfl⟩
  let finConcatFunctor (n : ℕ) : (Fin n → FinitePointed.{u}) ⥤ FinitePointed.{u} :=
    { obj := finConcatObj
      map := finConcatMap
      map_id M := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (some ⟨finSigmaFinEquiv (finSigmaFinEquiv.symm k)⟩ :
            Option (ULift.{u} (Fin (finConcatObj M).arity))) = some ⟨k⟩
          rw [Equiv.apply_symm_apply]
      map_comp {M₁ M₂ M₃} f g := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (finConcatMap (fun j ↦ f j ≫ g j)).toFun (some ⟨k⟩) =
            (finConcatMap g).toFun ((finConcatMap f).toFun (some ⟨k⟩))
          dsimp only [finConcatMap]
          have hfg : (f (finSigmaFinEquiv.symm k).1 ≫ g (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) =
              (g (finSigmaFinEquiv.symm k).1).toFun
                ((f (finSigmaFinEquiv.symm k).1).toFun (some ⟨(finSigmaFinEquiv.symm k).2⟩)) := rfl
          rw [hfg]
          cases hf : (f (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
          | none => dsimp only; rw [(g _).map_point]
          | some b =>
            rcases b with ⟨b⟩
            dsimp only
            rw [Equiv.symm_apply_apply]
            dsimp only
            cases (g (finSigmaFinEquiv.symm k).1).toFun (some ⟨b⟩) with
            | none => rfl
            | some c => rcases c with ⟨c⟩; rfl }
  let finConcatHomotopy (n : ℕ) (i : Fin n) :
      ((Fin n → FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down with
        | 0 => finConcatObj p.1
        | 1 => p.1 i
      map {p q} f :=
        match p, q, f with
        | ⟨_, ⟨0⟩⟩, ⟨_, ⟨0⟩⟩, f => finConcatMap f.1
        | ⟨M, ⟨0⟩⟩, ⟨_, ⟨1⟩⟩, f => finProj i M ≫ f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨1⟩⟩, f => f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨0⟩⟩, f =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨M, ⟨a⟩⟩
        fin_cases a <;> dsimp only
        · exact (finConcatFunctor n).map_id M
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨M₁, ⟨a⟩⟩
        rcases q with ⟨M₂, ⟨b⟩⟩
        rcases r with ⟨M₃, ⟨c⟩⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · exact (finConcatFunctor n).map_comp f.1 g.1
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((finProj i M₁ ≫ (f ≫ g).1 i).map_point).trans
              ((finConcatMap f.1 ≫ finProj i M₂ ≫ g.1 i).map_point).symm
          | some k =>
            rcases k with ⟨k⟩
            change (g.1 i).toFun ((f.1 i).toFun ((finProj i M₁).toFun (some ⟨k⟩))) =
              (g.1 i).toFun ((finProj i M₂).toFun ((finConcatMap f.1).toFun (some ⟨k⟩)))
            dsimp only [finConcatMap, finProj]
            by_cases h : (finSigmaFinEquiv.symm k).1 = i
            · rw [dite_eq_left h]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none =>
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = none := by
                  subst h; exact hf
                rw [hf']
              | some b =>
                rcases b with ⟨b⟩
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = some ⟨h ▸ b⟩ := by
                  subst h; exact hf
                dsimp only
                rw [hf', Equiv.symm_apply_apply, dite_eq_left h]
            · rw [dite_eq_right h, (f.1 i).map_point]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none => rfl
              | some b =>
                rcases b with ⟨b⟩
                dsimp only
                rw [Equiv.symm_apply_apply, dite_eq_right h] }
  let mkFinArrows {n : ℕ} {m : SimplexCategoryᵒᵖ}
      (y : Fin n → ComposableArrows FinitePointed.{u} m.unop.len) :
      Fin (m.unop.len + 1) ⥤ (Fin n → FinitePointed.{u}) :=
    { obj k j := (y j).obj k
      map {k l} h j := (y j).map h
      map_id k := by funext j; exact (y j).map_id k
      map_comp h₁ h₂ := by funext j; exact (y j).map_comp h₁ h₂ }
  let finConcatNerve (n : ℕ) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x) ⋙
          finConcatFunctor n
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x
        change mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) ⋙ finConcatFunctor n = _
        rw [hnat]
        rfl }
  let finProjNerve (n : ℕ) (i : Fin n) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        let F := mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)
        let c : Fin (m.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom x.2) k))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        (F.prod' c) ⋙ finConcatHomotopy n i
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x.1
        change ((mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1))).prod' _) ⋙
            finConcatHomotopy n i = _
        rw [hnat]
        rfl }
  let IsConcat (n : ℕ) {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = Limits.Pi.map (fun _ : Fin n ↦ pAct) ≫ finConcatNerve n ∧
    ∀ i : Fin n,
      ∃ H : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = F ≫ (actSub p).ι ∧
        ι₁ ≫ H = Pi.π _ i ≫ (actSub p).ι ∧
        H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ pAct) ⊗ₘ 𝟙 _) ≫ finProjNerve n i ∧
        ∀ x : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) _⦋0⦌,
          IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)

  ∀ (n : ℕ) {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})),
    IsConcat n p F ↔ HigherAlgebra.Operad.StrictConcatenation.IsConcat n p F := by
  intro active activeEdge actSub finConcatObj finConcatMap finProj finConcatFunctor
    finConcatHomotopy mkFinArrows finConcatNerve finProjNerve IsConcat n X p F
  have base (n : ℕ) : finConcatNerve n = StrictConcatenation.finConcatNerve n ∧
      ∀ i, finProjNerve n i = StrictConcatenation.finProjNerve n i := by
    have hm {M N : Fin n → FinitePointed.{u}} (f : ∀ j, M j ⟶ N j) :
        finConcatMap f = StrictConcatenation.finConcatMap f := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let t : Σ j, Fin (M j).arity := finSigmaFinEquiv.symm x.down
        cases h : (f t.1).toFun (some ⟨t.2⟩) with
        | none => rfl
        | some z => obtain ⟨z⟩ := z; rfl
    have hc : finConcatFunctor n = StrictConcatenation.finConcatFunctor n := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      change finConcatMap f = 𝟙 _ ≫ StrictConcatenation.finConcatMap f ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using hm f
    have hpoint (i : Fin n) (M : Fin n → FinitePointed.{u}) : finProj i M = StrictConcatenation.orderedBlockProjection M i := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let β : (Σ j : Fin n, Fin (M j).arity) ≃ Fin (∑ j, (M j).arity) := finSigmaFinEquiv
        let t := β.symm x.down
        change (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none) =
          (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none)
        rfl
    have hh (i : Fin n) : finConcatHomotopy n i = StrictConcatenation.finConcatHomotopy n i := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      rcases x with ⟨M, ⟨j⟩⟩
      rcases y with ⟨N, ⟨k⟩⟩
      fin_cases j <;> fin_cases k
      · change finConcatMap f.1 = 𝟙 _ ≫ StrictConcatenation.finConcatMap f.1 ≫ 𝟙 _
        simpa only [Category.id_comp, Category.comp_id] using hm f.1
      · change finProj i M ≫ f.1 i = 𝟙 _ ≫ (StrictConcatenation.orderedBlockProjection M i ≫ f.1 i) ≫ 𝟙 _
        rw [hpoint, Category.id_comp, Category.comp_id]
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · change f.1 i = 𝟙 _ ≫ f.1 i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    have hconcat : finConcatNerve n = StrictConcatenation.finConcatNerve n := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change mkFinArrows _ ⋙ finConcatFunctor n = CategoryTheory.Functor.pi' _ ⋙ StrictConcatenation.finConcatFunctor n
      rw [hc]
      rfl
    have hproj (i : Fin n) : finProjNerve n i = StrictConcatenation.finProjNerve n i := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change (mkFinArrows _).prod' _ ⋙ finConcatHomotopy n i = (CategoryTheory.Functor.pi' _).prod' _ ⋙ StrictConcatenation.finConcatHomotopy n i
      rw [hh]
      rfl
    exact ⟨hconcat, hproj⟩
  obtain ⟨hconcat, hproj⟩ := base n
  change
    (_ ≫ (actSub p).ι ≫ p = _ ≫ finConcatNerve n ∧
      ∀ i, ∃ H : ((∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⊗ Δ[1]) ⟶ X,
        ι₀ ≫ H = F ≫ (actSub p).ι ∧
        ι₁ ≫ H = Pi.π _ i ≫ (actSub p).ι ∧
        H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ⊗ₘ 𝟙 _) ≫ finProjNerve n i ∧
        ∀ x, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) ↔ _
  rw [hconcat]
  simp only [hproj]
  rfl



set_option maxHeartbeats 600000 in
private theorem unitWeakComparison {A B U V : SSet.{u}}
    (p : A ⟶ B) (v : U ⟶ A) (w : V ⟶ B) (m : U ⟶ V) (hm : m ≫ w = v ≫ p)
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (h : let g := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ e
         let i := LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
         let g₀ := i ≫ g
         let comp := simplicialUndercategoryRelativeComparison i g p
         let projR : relativeSimplicialUndercategory i g p ⟶ A :=
           pullback.fst _ _ ≫ simplicialUndercategoryProjection g₀
         let ψ : pullback (simplicialUndercategoryProjection g) v ⟶ pullback projR v :=
           pullback.lift (pullback.fst _ _ ≫ comp) (pullback.snd _ _) (by
             rw [Category.assoc, show comp ≫ projR = simplicialUndercategoryProjection g by
               dsimp only [comp, projR]
               rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst,
                 simplicialUndercategoryChange_projection, Category.comp_id]]
             exact pullback.condition)
         trivialKanFibrations ψ) :
    let i := simplicialRightConeDiagram.app (Δ[0] : SSet.{u})
    let d := (simplicialJoinStdIso 0 0).hom ≫ e
    trivialKanFibrations (pullback.lift (restrictTargets v i d) (postTargets m hm d)
      (targets_square m hm i d)) := by
  intro i d
  apply (trivialKanFibrations_targets_iff m hm i d).2
  have eq : HigherToposTheory.simplicialJoinStdIso 0 0 =
      LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0 :=
    RelativeNerve.iso_to_stdSimplex_eq _ _
  change trivialKanFibrations (restrictedComparison i ((simplicialJoinStdIso 0 0).hom ≫ e) p v)
  rw [eq]
  exact h



private theorem binProj_value_left (M N : FinitePointed.{u}) :
    binProj1 M N =
      ⟨fun x ↦ match x with
        | none => none
        | some ⟨⟨i, _⟩⟩ => if h : i < M.arity then some ⟨⟨i, h⟩⟩ else none, rfl⟩ := by
  apply Pointed.Hom.ext
  funext k
  rcases k with _ | ⟨⟨k⟩⟩
  · rfl
  · let b : Sum (Fin M.arity) (Fin N.arity) ≃ Fin (M.arity + N.arity) := finSumFinEquiv
    obtain ⟨v, rfl⟩ := b.surjective k
    rcases v with x | y
    · change (match b.symm (b (Sum.inl x)) with
        | Sum.inl a => some (ULift.up a : ULift.{u} (Fin M.arity))
        | Sum.inr _ => none) = _
      rw [Equiv.symm_apply_apply]
      simp [b, finSumFinEquiv_apply_left, x.isLt]
    · change (match b.symm (b (Sum.inr y)) with
        | Sum.inl a => some (ULift.up a : ULift.{u} (Fin M.arity))
        | Sum.inr _ => none) = _
      rw [Equiv.symm_apply_apply]
      simp [b, finSumFinEquiv_apply_right]

private theorem binProj_value_right (M N : FinitePointed.{u}) :
    binProj2 M N =
      ⟨fun x ↦ match x with
        | none => none
        | some ⟨⟨i, hi⟩⟩ => if h : M.arity ≤ i then some ⟨⟨i - M.arity, by change i < M.arity + N.arity at hi; omega⟩⟩ else none, rfl⟩ := by
  apply Pointed.Hom.ext
  funext k
  rcases k with _ | ⟨⟨k⟩⟩
  · rfl
  · let b : Sum (Fin M.arity) (Fin N.arity) ≃ Fin (M.arity + N.arity) := finSumFinEquiv
    obtain ⟨v, rfl⟩ := b.surjective k
    rcases v with x | y
    · change (match b.symm (b (Sum.inl x)) with
        | Sum.inl _ => none
        | Sum.inr b => some (ULift.up b : ULift.{u} (Fin N.arity))) = _
      rw [Equiv.symm_apply_apply]
      simp [b, finSumFinEquiv_apply_left, Nat.not_le_of_lt x.isLt]
    · change (match b.symm (b (Sum.inr y)) with
        | Sum.inl _ => none
        | Sum.inr b => some (ULift.up b : ULift.{u} (Fin N.arity))) = _
      rw [Equiv.symm_apply_apply]
      simp [b, finSumFinEquiv_apply_right]

set_option backward.isDefEq.respectTransparency false in
private theorem binaryProjection_slice (x :
    (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) _⦋0⦌) (i : Fin 2) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ binProjNerve i =
      if i = 0 then nerveEdge (binProj1 (x.1.obj 0) (x.2.obj 0))
      else nerveEdge (binProj2 (x.1.obj 0) (x.2.obj 0)) := by
  have cons₀ (z : FinitePointed.nerve.{u} _⦋0⦌) :
      (SSet.const (X := Δ[1]) z).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) =
        ComposableArrows.mk₁ (𝟙 (z.obj 0)) := by
    have hz : z = ComposableArrows.mk₀ (z.obj 0) := ComposableArrows.ext₀ rfl
    change FinitePointed.nerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z = _
    have he : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by decide
    rw [he]
    exact (congrArg (FinitePointed.nerve.map (SimplexCategory.σ 0).op) hz).trans (nerve.σ₀_mk₀_eq _)
  fin_cases i
  · change lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ binProjNerve 0 =
      nerveEdge (binProj1 (x.1.obj 0) (x.2.obj 0))
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
    let c : Fin 2 ⥤ ULift.{u} (Fin 2) :=
      Monotone.functor (f := fun k ↦ ULift.up k) (fun _ _ h ↦ ULift.up_le.2 h)
    change (((SSet.const (X := Δ[1]) x.1).app _ (SSet.yonedaEquiv (𝟙 _))).prod'
      ((SSet.const (X := Δ[1]) x.2).app _ (SSet.yonedaEquiv (𝟙 _)))).prod' c ⋙
      binConcatHomotopy 0 = _
    rw [cons₀, cons₀]
    apply ComposableArrows.ext
    case h => intro k; fin_cases k <;> rfl
    case w =>
      intro k hk
      change k < 1 at hk
      have eq : k = 0 := by omega
      subst k
      change binProj1 (x.1.obj 0) (x.2.obj 0) ≫ 𝟙 _ =
        𝟙 _ ≫ binProj1 (x.1.obj 0) (x.2.obj 0) ≫ 𝟙 _
      rw [Category.id_comp]
  · change lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ binProjNerve 1 =
      nerveEdge (binProj2 (x.1.obj 0) (x.2.obj 0))
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
    let c : Fin 2 ⥤ ULift.{u} (Fin 2) :=
      Monotone.functor (f := fun k ↦ ULift.up k) (fun _ _ h ↦ ULift.up_le.2 h)
    change (((SSet.const (X := Δ[1]) x.1).app _ (SSet.yonedaEquiv (𝟙 _))).prod'
      ((SSet.const (X := Δ[1]) x.2).app _ (SSet.yonedaEquiv (𝟙 _)))).prod' c ⋙
      binConcatHomotopy 1 = _
    rw [cons₀, cons₀]
    apply ComposableArrows.ext
    case h => intro k; fin_cases k <;> rfl
    case w =>
      intro k hk
      change k < 1 at hk
      have eq : k = 0 := by omega
      subst k
      change binProj2 (x.1.obj 0) (x.2.obj 0) ≫ 𝟙 _ =
        𝟙 _ ≫ binProj2 (x.1.obj 0) (x.2.obj 0) ≫ 𝟙 _
      rw [Category.id_comp]


private theorem binaryUnitProjection {C : SSet.{u}} (s : C ⟶ FinitePointed.nerve.{u})
    {F : (∏ᶜ fun _ : Fin 2 ↦ (StrictConcatenation.actSub s : SSet.{u})) ⟶
      (StrictConcatenation.actSub s : SSet.{u})} (hF : StrictConcatenation.IsConcat 2 s F)
    (a : (Δ[1] : SSet.{u}) ⟶ (StrictConcatenation.actSub s : SSet.{u}))
    (c : (StrictConcatenation.actSub s : SSet.{u}) _⦋0⦌) (i : Fin 2) :
    let A := StrictConcatenation.actSub s
    let v := lift a (SSet.const c)
    let g := v ≫ pairToFinTwo (A : SSet.{u}) ≫ F ≫ A.ι
    let b := if i = 0 then a ≫ A.ι else SSet.const c.val
    let ar (x : C _⦋0⦌) := (s.app (op ⦋0⦌) x).obj 0
    ∃ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = g ∧ ι₁ ≫ H = b ∧
      ∀ j : Fin 2,
        let x := ar ((a ≫ A.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
        let y := ar c.val
        let k := lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u})) ≫ H
        (k ≫ s = if i = 0 then nerveEdge (binProj1 x y) else nerveEdge (binProj2 x y)) ∧
          IsCocartesianEdge s k := by
  intro A v g b ar
  obtain ⟨_, hproj⟩ := strictlyOrdered s F hF
  obtain ⟨H, h₀, h₁, hs, hc⟩ := hproj i
  refine ⟨(v ▷ Δ[1]) ≫ H, ?_, ?_, fun j ↦ ?_⟩
  · change (v ≫ ι₀) ≫ H = _
    rw [Category.assoc, h₀]
    rfl
  · change (v ≫ ι₁) ≫ H = _
    rw [Category.assoc, h₁]
    by_cases hi : i = 0
    · simp only [b, hi, ite_true]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
    · simp only [b, hi, ite_false]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
      rfl
  · dsimp only
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    refine ⟨?_, hc _⟩
    rw [Category.assoc, hs, ← Category.assoc, tensorHom_id, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    let m := A.ι ≫ s
    have hv : v ≫ (m ⊗ₘ m) = lift (a ≫ m) (SSet.const (m.app (op ⦋0⦌) c)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [v, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc]
      · simp only [v, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    change lift (SSet.const ((v ≫ (m ⊗ₘ m)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
      (𝟙 (Δ[1] : SSet.{u})) ≫ binProjNerve i = _
    rw [hv, binaryProjection_slice]
    have he : (SSet.const (X := Δ[1]) (m.app (op ⦋0⦌) c)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j) = m.app (op ⦋0⦌) c := by
      simp [SSet.const_app, SimplexCategory.const_eq_id]
    change (if i = 0 then nerveEdge (binProj1 (((a ≫ m).app (op ⦋0⦌) _).obj 0)
      (((SSet.const (X := Δ[1]) (m.app (op ⦋0⦌) c)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j)).obj 0))
      else nerveEdge (binProj2 (((a ≫ m).app (op ⦋0⦌) _).obj 0)
      (((SSet.const (X := Δ[1]) (m.app (op ⦋0⦌) c)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j)).obj 0))) = _
    rw [he]
    rfl

-- Each nullary-source operation is indexed by a point. Restricting along the
-- diagonal of the product of points recovers the actual concatenated edge.
set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_pointConcatenation_iff {n : ℕ} {A C O : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] (q : C ⟶ O) [InnerFibration q]
    (f : Fin n → ((Δ[1] : SSet.{u}) ⟶ A)) (F : (∏ᶜ fun _ : Fin n ↦ A) ⟶ C) :
    IsCocartesianEdge q (Pi.lift f ≫ F) ↔
      HigherToposTheory.IsRelativeColimitDiagram q (Pi.lift (fun i : Fin n ↦
        simplicialRightConeFunctor.map (Pi.π (fun _ : Fin n ↦ (Δ[0] : SSet.{u})) i) ≫
          (simplicialJoinStdIso 0 0).hom ≫ f i) ≫ F) := by
  let K := fun _ : Fin n ↦ (Δ[0] : SSet.{u})
  let d : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ K := Pi.lift fun _ ↦ 𝟙 _
  have t : IsTerminal (∏ᶜ K) := IsTerminal.ofUniqueHom
    (fun _ ↦ Pi.lift fun _ ↦ stdSimplex.isTerminalObj₀.from _)
    (fun _ _ ↦ Pi.hom_ext _ _ fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso d := isIso_of_isTerminal stdSimplex.isTerminalObj₀ t d
  let a : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (simplicialJoinStdIso 0 0).hom
  let c := Pi.lift (fun i : Fin n ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫
    a ≫ f i)
  have hd : simplicialRightConeFunctor.map d ≫ c = a ≫ Pi.lift f := by
    apply Pi.hom_ext
    intro i
    unfold c
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    rw [← Category.assoc, ← Functor.map_comp, show d ≫ Pi.π K i = 𝟙 _ from Pi.lift_comp_π _ i,
      simplicialRightConeFunctor.map_id, Category.id_comp]
  rw [← isRelativeColimitDiagram_iff_isCocartesianEdge]
  change HigherToposTheory.IsRelativeColimitDiagram q (a ≫ Pi.lift f ≫ F) ↔ HigherToposTheory.IsRelativeColimitDiagram q (c ≫ F)
  rw [← Category.assoc, ← hd, Category.assoc]
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q
    (isCofinal_of_isIso d) (c ≫ F)).symm

private theorem cocartesian_of_arrowEquivalence {C O : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] (p : C ⟶ O) [InnerFibration p]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : AreHomotopic f g)
    (hf : IsCocartesianEdge p f) : IsCocartesianEdge p g := by
  obtain ⟨a, b, ha, hb, hw⟩ := arrow_equivalence_components h
  obtain ⟨d, ⟨t⟩⟩ := exists_compStruct (typedEdge f) b
  have tu : Nonempty (Edge.CompStruct a (typedEdge g) d) := nonempty_compStruct_iff.2
    (hw.symm.trans (homMk_comp_homMk t))
  have hf' : IsCocartesianEdge p (SSet.yonedaEquiv.symm (typedEdge f).edge) :=
    by rwa [typedEdge_map f]
  have hd := (isCocartesianEdge_iff_of_compStruct t hf').1
    (isCocartesianEdge_of_isIso_homMk p b)
  rw [← typedEdge_map g]
  exact (isCocartesianEdge_iff_of_compStruct tu.some (isCocartesianEdge_of_isIso_homMk p a)).2 hd

private theorem cocartesian_of_sameProjectionData {C O : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] (p : C ⟶ O) [InnerFibration p]
    {s : C ⟶ FinitePointed.nerve.{u}} (hs : IsInfinityOperad s)
    {f g : (Δ[1] : SSet.{u}) ⟶ C} {b : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    {n : ℕ} {a : Fin n → ((Δ[1] : SSet.{u}) ⟶ (StrictConcatenation.actSub s : SSet.{u}))}
    {β : Fin n → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (hf : HasProjectionData s f b a β) (hg : HasProjectionData s g b a β)
    (hc : IsCocartesianEdge p f) : IsCocartesianEdge p g := by
  obtain ⟨k, hk₀, hk₁, _⟩ := exists_verticalEquivalence hs hf hg
  apply cocartesian_of_arrowEquivalence p ?_ hc
  exact (areHomotopic_iff_areLeftHomotopic f g).2 ⟨coherentIsoCylinder _, k, hk₀, hk₁⟩

private theorem triangle_projection_square {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = stdSimplex.δ 2 ≫ t ∧ ι₁ ≫ H = stdSimplex.δ 1 ≫ t ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        SSet.const (t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        stdSimplex.δ 0 ≫ t := by
  let κ := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ HigherAlgebra.Quasicategories.collapse.{u}
  refine ⟨κ ≫ t, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    apply congrArg (· ≫ t)
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom a i = 0 then 0 else Fin.succ 0) =
      Fin.succAbove 2 (stdSimplex.asOrderHom a i)
    generalize stdSimplex.asOrderHom a i = j
    fin_cases j <;> rfl
  · rw [← Category.assoc]
    apply congrArg (· ≫ t)
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom a i = 0 then 0 else Fin.succ 1) =
      Fin.succAbove 1 (stdSimplex.asOrderHom a i)
    generalize stdSimplex.asOrderHom a i = j
    fin_cases j <;> rfl
  · rw [← SSet.const_comp, ← Category.assoc]
    apply congrArg (· ≫ t)
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.stdSimplex.ext
    intro i
    rfl
  · rw [← Category.assoc]
    apply congrArg (· ≫ t)
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.stdSimplex.ext
    intro i
    rfl



private theorem nullaryNerveEdge_eq {f g : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (hf : edgeSource f = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hg : edgeSource g = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (h : edgeTarget f = edgeTarget g) : f = g := by
  obtain ⟨M, N, a, ha⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv f)
  obtain ⟨M', N', b, hb⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv g)
  obtain rfl : f = nerveEdge a := SSet.yonedaEquiv.injective (ha.trans (yonedaEquiv_nerveEdge a).symm)
  obtain rfl : g = nerveEdge b := SSet.yonedaEquiv.injective (hb.trans (yonedaEquiv_nerveEdge b).symm)
  have hfs : M = FinitePointed.obj 0 :=
    congrArg (fun z : FinitePointed.nerve.{u} _⦋0⦌ ↦ z.obj 0) hf
  have hgs : M' = FinitePointed.obj 0 :=
    congrArg (fun z : FinitePointed.nerve.{u} _⦋0⦌ ↦ z.obj 0) hg
  have hft : N = N' := congrArg (fun z : FinitePointed.nerve.{u} _⦋0⦌ ↦ z.obj 0) h
  subst M M' N'
  congr 1
  apply Pointed.Hom.ext
  funext j
  rcases j with _ | ⟨⟨k⟩⟩
  · exact a.map_point.trans b.map_point.symm
  · exact k.elim0

private abbrev squareSlice (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem nullarySquare_eq {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}
    (h : ∀ i : Fin 2, squareSlice i ≫ f = squareSlice i ≫ g)
    (hf : squareSlice 0 ≫ f = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))) : f = g := by
  have hvert (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
    have he := ConcreteCategory.congr_hom (congr_app (h (stdSimplex.obj₀Equiv x.1)) (op ⦋0⦌)) x.2
    change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv x.1), x.2) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv x.1), x.2) at he
    rwa [Equiv.symm_apply_apply] at he
  apply HigherAlgebra.nerve_hom_ext_of_edges
  intro x
  let e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := SSet.yonedaEquiv.symm x
  have hx (i : Fin 2) :
      (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)).1 =
        stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 i) := rfl
  have he : e ≫ f = e ≫ g := by
    by_cases hzero : stdSimplex.asOrderHom x.1 0 = 0
    · have hs : (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = stdSimplex.obj₀Equiv.symm 0 :=
        (hx 0).trans (congrArg stdSimplex.obj₀Equiv.symm hzero)
      let z := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hz : z = (squareSlice 0).app (op ⦋0⦌) z.2 := Prod.ext hs rfl
      have hstart : f.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0) := by
        rw [hz]
        exact ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) z.2
      exact nullaryNerveEdge_eq hstart ((hvert z).symm.trans hstart) (hvert _)
    · have ht (i : Fin 2) : stdSimplex.asOrderHom x.1 i = 1 := by
        have h0 : stdSimplex.asOrderHom x.1 0 = 1 := by
          generalize stdSimplex.asOrderHom x.1 0 = j at hzero ⊢
          fin_cases j
          · exact (hzero rfl).elim
          · rfl
        have e := (stdSimplex.asOrderHom x.1).monotone (Fin.zero_le i)
        rw [h0] at e
        exact le_antisymm (Fin.le_last _) e
      let b : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm x.2
      have hfac : e = b ≫ squareSlice 1 := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply Prod.ext
        · exact SSet.stdSimplex.ext _ _ ht
        · rfl
      rw [hfac, Category.assoc, Category.assoc, h 1]
  simpa only [SSet.yonedaEquiv_comp, e, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv he




private theorem exists_nullaryProjection {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (hs : IsInfinityOperad s)
    (f : (Δ[1] : SSet.{u}) ⟶ C) {n : ℕ}
    (ht : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ (FinitePointed.obj n))
    (i : Fin n) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = f ∧
      IsInertEdge s (stdSimplex.δ 0 ≫ σ) ∧
      s.app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 0 ≫ σ)) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
      (stdSimplex.δ 0 ≫ σ) ≫ s = nerveEdge (StrictConcatenation.orderedBlockProjection (unaryBlocks n) i) := by
  let M := StrictConcatenation.finConcatObj (unaryBlocks n)
  let ρ := StrictConcatenation.orderedBlockProjection (unaryBlocks n) i
  have hρ : FinitePointed.IsInert ρ := (StrictConcatenation.orderedBlockDecomposition (unaryBlocks n)).1 ⟨i⟩
  have ht' : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ M :=
    ht.trans (congrArg _ (unaryBlocksEq n))
  obtain ⟨z, b, hb, hbc⟩ := hs.1 M _ ρ hρ _ ht'
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct (typedEdge f) b
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm τ.simplex
  have h₂ : stdSimplex.δ 2 ≫ σ = f := by
    rw [← typedEdge_map f]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact τ.d₂
  have he : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm b.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact τ.d₀
  have heBase := (symm_edge_comp_eq_nerveEdge_iff b ρ).2 hb
  refine ⟨σ, h₂, ⟨⟨M, _, ρ, ?_, hρ⟩, ?_⟩, ?_, ?_⟩
  · rw [he]; exact heBase
  · rw [he]; exact hbc
  · rw [he, HigherToposTheory.ColimitCompletion.edgeTarget_yonedaEquiv_symm]
    exact hb.target
  · rw [he]; exact heBase

set_option maxHeartbeats 800000 in
private theorem activeEdge_lifts {C : SSet.{u}} (s : C ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ C)
    (he : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ s = nerveEdge f ∧
      f.toFun ⁻¹' {none} = {none}) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ (StrictConcatenation.actSub s : SSet.{u}),
      a ≫ (StrictConcatenation.actSub s).ι = e := by
  obtain ⟨M, N, f, hf, ha⟩ := he
  let g : (Δ[1] : SSet.{u}) ⟶ activeNerve.{u} :=
    nerveEdge (show (⟨M⟩ : WideSubcategory activeArity.{u}) ⟶ ⟨N⟩ from ⟨f, ha⟩)
  have hg : g ≫ activeNerveIncl = e ≫ s :=
    (nerveEdge_comp_nerveMap (wideSubcategoryInclusion activeArity) _).trans hf.symm
  have hr₀ : Subcomplex.range e ≤ activeSub s := by
    change Subcomplex.range e ≤ activeNerveRange.preimage s
    rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ← hg, Subcomplex.range_comp]
    exact (Subcomplex.image_monotone (f := activeNerveIncl) (le_top : Subcomplex.range g ≤ ⊤)).trans (Subcomplex.image_top _).le
  have hr : Subcomplex.range e ≤ StrictConcatenation.actSub s := by
    intro d t ht
    exact (mem_activeSub_iff s t).1 (hr₀ d ht)
  exact ⟨Subcomplex.lift e hr, Subcomplex.lift_ι _ _⟩


set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem unitEdge_of_projectedUnitFamily {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (p : C ⟶ O) [InnerFibration p] {s : C ⟶ FinitePointed.nerve.{u}} (hs : IsInfinityOperad s)
    (f : (Δ[1] : SSet.{u}) ⟶ C) {n : ℕ}
    (hz : s.app (op ⦋0⦌) (edgeSource f) = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (ht : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ (FinitePointed.obj n))
    (a : Fin n → ((Δ[1] : SSet.{u}) ⟶ (StrictConcatenation.actSub s : SSet.{u})))
    (σ : Fin n → ((Δ[2] : SSet.{u}) ⟶ C))
    (h₂ : ∀ i, stdSimplex.δ 2 ≫ σ i = f)
    (h₁ : ∀ i, stdSimplex.δ 1 ≫ σ i = a i ≫ (StrictConcatenation.actSub s).ι)
    (h₀ : ∀ i, (stdSimplex.δ 0 ≫ σ i) ≫ s =
      nerveEdge (StrictConcatenation.orderedBlockProjection (unaryBlocks n) i))
    (hproj : ∀ i, IsCocartesianEdge s (stdSimplex.δ 0 ≫ σ i))
    (haz : ∀ i, s.app (op ⦋0⦌) (edgeSource (a i ≫ (StrictConcatenation.actSub s).ι)) =
      ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hat : ∀ i, s.app (op ⦋0⦌) (edgeTarget (a i ≫ (StrictConcatenation.actSub s).ι)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    {F : (∏ᶜ fun _ : Fin n ↦ (StrictConcatenation.actSub s : SSet.{u})) ⟶
      (StrictConcatenation.actSub s : SSet.{u})}
    (hF : StrictConcatenation.IsConcat n s F)
    (hc : IsCocartesianEdge p (Pi.lift a ≫ F ≫ (StrictConcatenation.actSub s).ι)) :
    IsCocartesianEdge p f := by
  let : InnerFibration s := (innerFibration_nerve_iff_quasicategory s).2 inferInstance
  let A := StrictConcatenation.actSub s
  let c := Limits.Pi.map (fun _ : Fin n ↦ A.ι ≫ s)
  let v := Pi.lift a
  let b := v ≫ c ≫ StrictConcatenation.finConcatNerve n
  let β (i : Fin n) := (v ▷ Δ[1]) ≫ (c ▷ Δ[1]) ≫ StrictConcatenation.finProjNerve n i
  have hπ (i : Fin n) : v ≫ c ≫ Pi.π _ i = a i ≫ A.ι ≫ s := by
    rw [Pi.map_π, ← Category.assoc, Pi.lift_comp_π]
  have hdata : HasProjectionData s (v ≫ F ≫ A.ι) b a β := by
    have ha : (fun i : Fin n ↦ v ≫ Pi.π _ i) = a := funext (Pi.lift_comp_π a)
    simpa only [Category.assoc, ha] using HABook.Blocks.precompData v (HABook.Blocks.concatData hF)
  let M (j : Fin 2) (i : Fin n) :=
    ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app (op ⦋0⦌)
      ((v ≫ c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).obj 0
  have hm (j : Fin 2) (i : Fin n) : M j i = FinitePointed.obj j.val := by
    have e := ConcreteCategory.congr_hom (congr_app (hπ i) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j)
    change ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app _
        ((v ≫ c).app _ _) : FinitePointed.nerve.{u} _⦋0⦌) =
      s.app (op ⦋0⦌) ((a i ≫ A.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) at e
    fin_cases j
    · exact congrArg (fun x : FinitePointed.nerve.{u} _⦋0⦌ ↦ x.obj 0) (e.trans (haz i))
    · exact congrArg (fun x : FinitePointed.nerve.{u} _⦋0⦌ ↦ x.obj 0) (e.trans (hat i))
  have hM₀ : StrictConcatenation.finConcatObj (M 0) = FinitePointed.obj 0 := by
    rw [show M 0 = fun _ ↦ FinitePointed.obj 0 from funext (hm 0)]
    change FinitePointed.obj (∑ _ : Fin n, 0) = _
    rw [Finset.sum_const_zero]
  have hM₁ : StrictConcatenation.finConcatObj (M 1) = FinitePointed.obj n := by
    rw [show M 1 = unaryBlocks n from funext (hm 1)]
    exact (unaryBlocksEq n).symm
  have hb (j : Fin 2) : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      ComposableArrows.mk₀ (StrictConcatenation.finConcatObj (M j)) := StrictConcatenation.finConcatNerve_vertex _
  have hfBase : f ≫ s = b := by
    apply nullaryNerveEdge_eq
    · exact hz
    · exact (hb 0).trans (congrArg _ hM₀)
    · exact ht.trans ((hb 1).trans (congrArg _ hM₁)).symm
  have hbSlice (j : Fin 2) (i : Fin n) : squareSlice j ≫ β i =
      nerveEdge (StrictConcatenation.orderedBlockProjection (M j) i) := by
    unfold β squareSlice
    rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact StrictConcatenation.finProjNerve_slice _ _
  apply cocartesian_of_sameProjectionData p hs hdata ?_ hc
  refine ⟨hfBase, hdata.2.1, fun i ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHleft, hHright⟩ := triangle_projection_square (σ i)
  have hleft : squareSlice 0 ≫ (H ≫ s) =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0)) := by
    have eh := congrArg (fun d : (Δ[1] : SSet.{u}) ⟶ C ↦ edgeSource d) (h₂ i)
    rw [← Category.assoc, show squareSlice 0 ≫ H = _ from hHleft, SSet.const_comp]
    exact congrArg (SSet.const (X := Δ[1])) ((congrArg (s.app (op ⦋0⦌)) eh).trans hz)
  have hright : squareSlice 1 ≫ (H ≫ s) = nerveEdge (StrictConcatenation.orderedBlockProjection (unaryBlocks n) i) := by
    rw [← Category.assoc, show squareSlice 1 ≫ H = _ from hHright]
    exact h₀ i
  have hβleft : squareSlice 0 ≫ β i = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0)) := by
    rw [hbSlice]
    apply nullaryNerveEdge_eq
    · exact congrArg ComposableArrows.mk₀ hM₀
    · rfl
    · exact congrArg ComposableArrows.mk₀ (hm 0 i)
  refine ⟨H, hH₀.trans (h₂ i), hH₁.trans (h₁ i), ?_, fun d ↦ ?_⟩
  · refine nullarySquare_eq (fun j ↦ ?_) hleft
    fin_cases j
    · exact hleft.trans hβleft.symm
    · change squareSlice 1 ≫ H ≫ s = squareSlice 1 ≫ β i
      rw [hright, hbSlice, show M 1 = unaryBlocks n from funext (hm 1)]
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective d
    fin_cases j
    · change IsCocartesianEdge s (squareSlice 0 ≫ H)
      rw [show squareSlice 0 ≫ H = _ from hHleft]
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const s _)
    · change IsCocartesianEdge s (squareSlice 1 ≫ H)
      rw [show squareSlice 1 ≫ H = _ from hHright]
      exact hproj i

private theorem arityZero_isZero {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : Operad.IsInfinityOperad r) (hpt : IsPointed O) (z : O _⦋0⦌) :
    r.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0) ↔ IsZero O z := by
  obtain ⟨h, _⟩ := Operad.finalObjectsOfOperad O r hr
  obtain ⟨x, hx⟩ := hpt
  exact ⟨fun hz ↦ Pointed.isZero_of_isFinal hx ((h _).2 hz), fun hz ↦ (h _).1 hz.2⟩

private theorem arityZero_comma_terminal {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : Operad.IsInfinityOperad r) (hpt : IsPointed O)
    (x : O _⦋0⦌) :
    trivialKanFibrations (terminal.from (commaLink (arityZeroProperty r) x)) := by
  let A := arityZero r
  let σ : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  let π := linkProjection A.ι σ
  have hπ : trivialKanFibrations π := by
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers π
      ((isRightFibration_iff_rightFibrations π).2 (rightFibrations_linkProjection A.ι σ))
    intro v
    let z := SSet.yonedaEquiv v
    have hz : v ≫ A.ι = SSet.const z.val := by
      rw [← SSet.yonedaEquiv_symm_zero]
      exact ((SSet.yonedaEquiv_symm_comp z A.ι).symm.trans (by rw [Equiv.symm_apply_apply])).symm
    let E := pullbackLeftPullbackSndIso (simplicialOvercategoryProjection σ) A.ι v
    let ei : pullback π v ≅ HigherToposTheory.rightMappingSpace z.val x :=
      E ≪≫ eqToIso (congrArg (fun w ↦ pullback (simplicialOvercategoryProjection σ) w) hz)
    have hzero : IsZero O z.val := (arityZero_isZero hr hpt z.val).1
      ((mem_fullSubcategory_obj_zero (arityZeroProperty r) _).1 z.property)
    have hr := rlp_terminal_from_rightMappingSpace_of_isInitial hzero.1 x
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from (pullback π v) = ei.hom ≫ terminal.from _ from
      terminalIsTerminal.hom_ext _ _]
    exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
      (MorphismProperty.of_isIso _ _) hr
  change trivialKanFibrations (terminal.from (relativeLink A.ι (SSet.yonedaEquiv.symm x)))
  rw [show SSet.yonedaEquiv.symm x = σ from SSet.yonedaEquiv_symm_zero x]
  rw [show terminal.from (relativeLink A.ι σ) = π ≫ terminal.from (A : SSet.{u}) from
    terminalIsTerminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ hπ (arityZero_terminal hr)

private theorem arityZero_comma_point_rightAnodyne {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : Operad.IsInfinityOperad r) (hpt : IsPointed O)
    (x : O _⦋0⦌) (v : (Δ[0] : SSet.{u}) ⟶ commaLink (arityZeroProperty r) x) :
    rightAnodyneExtensions v := by
  let t := stdSimplex.isTerminalObj₀.from (commaLink (arityZeroProperty r) x)
  have hi : IsIso (stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal stdSimplex.isTerminalObj₀ _
  have ht : trivialKanFibrations t := by
    rw [show t = terminal.from _ ≫ stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact trivialKanFibrations.comp_mem _ _ (arityZero_comma_terminal hr hpt x)
      (MorphismProperty.of_isIso _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  exact rightAnodyneExtensions_of_section ht v
    (stdSimplex.isTerminalObj₀.hom_ext _ _)


open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)

private theorem commaPoint_of_edge {O : SSet.{u}} (P : ObjectProperty O.HomotopyCategory)
    (z : (fullSubcategory O P : SSet.{u}) _⦋0⦌) (x : O _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ O)
    (h₁ : stdSimplex.δ 1 ≫ e = SSet.const z.val)
    (h₀ : stdSimplex.δ 0 ≫ e = SSet.const x) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ commaLink P x,
      v ≫ linkProjection (fullSubcategory O P).ι (SSet.yonedaEquiv.symm x) = SSet.const z ∧
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ inducedCommaCone P (𝟙 O) x =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ e := by
  let X := fullSubcategory O P
  let σ := SSet.yonedaEquiv.symm x
  let Q := (Δ[0] : SSet.{u})
  let d := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ e
  have hd : LeanFormalizations.Quasicategories.simplicialJoinInr Q Q ≫ d = σ := by
    dsimp only [d]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr, h₀]
    exact (SSet.yonedaEquiv_symm_zero x).symm
  let k := (simplicialOvercategoryHomEquiv σ Q).symm ⟨d, hd⟩
  have hk : k ≫ simplicialOvercategoryProjection σ = SSet.const z ≫ X.ι := by
    rw [simplicialOvercategoryProjection_homEquiv σ k]
    dsimp only [k]
    rw [Equiv.apply_symm_apply]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Q Q ≫ d = SSet.const z ≫ X.ι
    dsimp only [d]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl, h₁, SSet.const_comp]
    rfl
  let v := pullback.lift k (SSet.const z) hk
  refine ⟨v, pullback.lift_snd _ _ _, ?_⟩
  rw [inducedCommaCone, Category.comp_id]
  have hv := linkEvaluation_on_probe X.ι σ v
  rw [show v ≫ pullback.fst _ _ = k from pullback.lift_fst _ _ _] at hv
  dsimp only [k] at hv
  rw [Equiv.apply_symm_apply] at hv
  exact hv

private theorem arityZero_kan_iff_cocartesian {C O : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (hr : Operad.IsInfinityOperad r) (hpt : IsPointed O) (p : C ⟶ O) [InnerFibration p]
    (F : O ⟶ C) {z x : O _⦋0⦌} (hz : IsZero O z)
    (e : (Δ[1] : SSet.{u}) ⟶ O)
    (hs : stdSimplex.δ 1 ≫ e = SSet.const z)
    (ht : stdSimplex.δ 0 ≫ e = SSet.const x) :
    IsRelativeLeftKanExtensionAt (arityZeroProperty r) p F x ↔ IsCocartesianEdge p (e ≫ F) := by
  let P := arityZeroProperty r
  let A := arityZero r
  let z₀ : (A : SSet.{u}) _⦋0⦌ := ⟨z,
    (mem_fullSubcategory_obj_zero (arityZeroProperty r) z).2 ((arityZero_isZero hr hpt z).2 hz)⟩
  obtain ⟨v, _, hv⟩ := commaPoint_of_edge P z₀ x e hs ht
  have hrav := arityZero_comma_point_rightAnodyne hr hpt x v
  let d := inducedCommaCone P F x
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (v ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hj : j ≫ d = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ (e ≫ F) := by
    have h := congrArg (· ≫ F) hv
    dsimp only [j, d]
    rw [← Category.assoc]
    exact h.trans (Category.assoc _ _ _)
  change HigherToposTheory.IsRelativeColimitDiagram p d ↔ IsCocartesianEdge p (e ≫ F)
  let : Mono v := mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext
    (v ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})))
  have hcmp := trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
    ((isCofinal_iff_isRightAnodyne_of_mono v).2 ((isRightAnodyne_iff_rightAnodyneExtensions v).2 hrav)) d
  change HigherToposTheory.IsRelativeColimitDiagram p d ↔ HigherToposTheory.IsRelativeColimitDiagram p
    (j ≫ d) at hcmp
  refine hcmp.trans ?_
  calc
    _ ↔ HigherToposTheory.IsRelativeColimitDiagram p
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ (e ≫ F)) :=
        Iff.of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram p) hj)
    _ ↔ _ := by
      rw [← RelativeNerve.iso_to_stdSimplex_eq (HigherToposTheory.simplicialJoinStdIso 0 0)
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0),
        isRelativeColimitDiagram_iff_isCocartesianEdge]


open HigherToposTheory.RelativeHomotopyBoundary (areHomotopic_of_comp_isIso_left)
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)

private theorem arityZero_edge_isIso {C : SSet.{u}} [C.Quasicategory]
    {s : C ⟶ FinitePointed.nerve.{u}} (hs : Operad.IsInfinityOperad s)
    {x y : C _⦋0⦌} (hx : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hy : s.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (a : Edge x y) : IsIso (homMk a) := by
  obtain ⟨h, _⟩ := Operad.finalObjectsOfOperad C s hs
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 ((h _).2 hx)).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 ((h _).2 hy)).isTerminal_homotopyCategory
  exact isIso_of_isTerminal tx ty _

private theorem replace_nullary_source {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O} [InnerFibration p]
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (p ≫ r))
    (hp : SimplicialMap.IsCategoricalFibration p) (hpt : IsPointed O)
    {x y z : C _⦋0⦌} (hx : (p ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hz : z ∈ (arityZero (p ≫ r)).obj (op ⦋0⦌))
    (f : Edge x y) (b : Edge (p.app (op ⦋0⦌) z) (p.app (op ⦋0⦌) y))
    (hf : IsCocartesianEdge p (SSet.yonedaEquiv.symm f.edge)) :
    ∃ g : Edge z y,
      p.app (op ⦋1⦌) g.edge = b.edge ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge) ∧
      AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) := by
  obtain ⟨p₀, _, hTriv⟩ := arityZero_restriction hO hC hp
  let A := arityZero (p ≫ r)
  let B := arityZero r
  let x₀ : (A : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) x).2 hx⟩
  let z₀ : (A : SSet.{u}) _⦋0⦌ := ⟨z, hz⟩
  let tB := stdSimplex.isTerminalObj₀.from (B : SSet.{u})
  have ht : IsIso (stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal stdSimplex.isTerminalObj₀ _
  have hB : trivialKanFibrations tB := by
    rw [show tB = terminal.from _ ≫ stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact trivialKanFibrations.comp_mem _ _ (arityZero_terminal hO) (MorphismProperty.of_isIso _ _)
  let dB : Edge (tB.app (op ⦋0⦌) (p₀.app (op ⦋0⦌) z₀))
      (tB.app (op ⦋0⦌) (p₀.app (op ⦋0⦌) x₀)) :=
    (Edge.id (tB.app (op ⦋0⦌) (p₀.app (op ⦋0⦌) x₀))).ofEq
      (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)) rfl
  obtain ⟨d, _⟩ := exists_edge_lift_of_trivialKanFibrations hB
    (p₀.app (op ⦋0⦌) z₀) (p₀.app (op ⦋0⦌) x₀) dB
  obtain ⟨a₀, _⟩ := exists_edge_lift_of_trivialKanFibrations hTriv z₀ x₀ d
  let a : Edge z x := a₀.map A.ι
  have hai : IsIso (homMk a) := arityZero_edge_isIso hC
    ((mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) z).1 hz) hx a
  obtain ⟨k, ⟨t⟩⟩ := exists_compStruct a f
  have hz' : r.app (op ⦋0⦌) (p.app (op ⦋0⦌) z) =
      ComposableArrows.mk₀ (FinitePointed.obj 0) :=
    (mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) z).1 hz
  have hinit := (arityZero_isZero hO hpt _).1 hz'
  obtain ⟨i⟩ := (SimplicialMap.IsHInitial.of_isInitial hinit.1).isInitial_homotopyCategory
  obtain ⟨g, hg, hkg⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration
      p k b (i.hom_ext _ _)
  have τ : Nonempty (Edge.CompStruct a f g) :=
    nonempty_compStruct_iff.2 ((homMk_comp_homMk t).trans hkg.symm)
  exact ⟨g, congrArg Edge.edge hg,
    (isCocartesianEdge_iff_of_compStruct τ.some (isCocartesianEdge_of_isIso_homMk p a)).1 hf,
    (areHomotopic_of_comp_isIso_left τ.some hai).symm⟩


private theorem nullary_cocartesian_arrowEquivalence {C O : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (p ≫ r))
    (hp : SimplicialMap.IsCategoricalFibration p) (hpt : IsPointed O)
    {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (hf₀ : (p ≫ r).app (op ⦋0⦌) (edgeSource f) = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hg₀ : (p ≫ r).app (op ⦋0⦌) (edgeSource g) = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hfg : edgeTarget (f ≫ p) = edgeTarget (g ≫ p))
    (hf : IsCocartesianEdge p f) (hg : IsCocartesianEdge p g) : AreHomotopic f g := by
  let : InnerFibration p := hp.innerFibration
  let f' := typedEdge f
  let g' := typedEdge g
  let b := (g'.map p).ofEq rfl hfg.symm
  have hmem : edgeSource g ∈ (arityZero (p ≫ r)).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) _).2 hg₀
  obtain ⟨k, hk, hkc, h₁⟩ := replace_nullary_source hO hC hp hpt hf₀ hmem f' b
    ((congrArg (IsCocartesianEdge p) (typedEdge_map f)).mpr hf)
  obtain ⟨a, ha, ⟨τ⟩⟩ := exists_edge_of_compStruct (p := p) hkc g'
    (Edge.CompStruct.compId (g'.map p)) hk rfl
  have hac := (isCocartesianEdge_iff_of_compStruct τ hkc).2
    ((congrArg (IsCocartesianEdge p) (typedEdge_map g)).mpr hg)
  have hai := (isIso_homMk_iff_nonempty_invStruct a).2
    (nonempty_invStruct_of_isCocartesianEdge (p := p) a hac
      ⟨(Edge.InvStruct.invStructId _).ofEq ha.symm⟩)
  have h₂ := HigherToposTheory.RelativeHomotopyBoundary.areHomotopic_of_comp_isIso_right τ hai
  rw [typedEdge_map f] at h₁
  rw [typedEdge_map g] at h₂
  exact h₁.trans h₂

local notation "Join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "inl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "pointEdge" => LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0

private abbrev P₀ {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) := arityZeroProperty r

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem commaColimits_of_compatibleCocartesianEdges
    {O C : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) [InnerFibration p]
    (F₀ : (fullSubcategory O (P₀ r) : SSet.{u}) ⟶ C)
    (hbase : F₀ ≫ p = (fullSubcategory O (P₀ r)).ι ≫ 𝟙 O)
    (h : ∀ x : O _⦋0⦌, ∃ (v : (Δ[0] : SSet.{u}) ⟶ commaLink (P₀ r) x)
        (f : (Δ[1] : SSet.{u}) ⟶ C),
      rightAnodyneExtensions v ∧
      stdSimplex.δ (1 : Fin 2) ≫ f =
        v ≫ linkProjection (fullSubcategory O (P₀ r)).ι (SSet.yonedaEquiv.symm x) ≫ F₀ ∧
      (pointEdge).hom ≫ f ≫ p =
        (joinMap).map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ inducedCommaCone (P₀ r) (𝟙 O) x ∧
      IsCocartesianEdge p f) :
    HasRelativeCommaColimits (P₀ r) F₀ p (𝟙 O) := by
  intro x
  obtain ⟨v, f, hv, hfSource, hfBase, hf⟩ := h x
  let L := commaLink (P₀ r) x
  let Q : SSet.{u} := Δ[0]
  let N : SSet.{u} := ⊥_ SSet.{u}
  let j : N ⟶ Q := initial.to _
  let b : L ⟶ C :=
    linkProjection (fullSubcategory O (P₀ r)).ι (SSet.yonedaEquiv.symm x) ≫ F₀
  let g := inducedCommaCone (P₀ r) (𝟙 O) x
  let c₀ : Join Q Q ⟶ C := (pointEdge).hom ≫ f
  let W := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj joinMap) v j
  have hl (X : SSet.{u}) :
      (simplicialJoinRightUnitor X).inv ≫ (joinMap).map (𝟙 X ×ₘ j) = inl X Q := by
    change inl X N ≫ (joinMap).map (𝟙 X ×ₘ j) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  have he : W.inl ≫ W.ι = (joinMap).map (𝟙 L ×ₘ j) := W.inl_ι
  have heRight : W.inr ≫ W.ι = (joinMap).map (v ×ₘ 𝟙 Q) := W.inr_ι
  have hb : inl L Q ≫ g = b ≫ p := by
    change inl L Q ≫ linkEvaluation (fullSubcategory O (P₀ r)).ι
      (SSet.yonedaEquiv.symm x) ≫ 𝟙 O = b ≫ p
    rw [← Category.assoc, show inl L Q ≫ linkEvaluation (fullSubcategory O (P₀ r)).ι
      (SSet.yonedaEquiv.symm x) = _ from linkEvaluation_inl _ _]
    dsimp only [b]
    rw [Category.assoc (linkProjection (fullSubcategory O (P₀ r)).ι
      (SSet.yonedaEquiv.symm x)) F₀ p, hbase, Category.assoc]
  have hjoin : (joinMap).map (𝟙 Q ×ₘ j) ≫ c₀ =
      (joinMap).map (v ×ₘ 𝟙 N) ≫ (simplicialJoinRightUnitor L).hom ≫ b := by
    apply (cancel_epi (simplicialJoinRightUnitor Q).inv).1
    rw [← Category.assoc _ _ c₀, hl Q,
      reassoc_of% (LeanFormalizations.Quasicategories.simplicialJoinRightUnitor_naturality v),
      Iso.inv_hom_id_assoc]
    change inl Q Q ≫ (pointEdge).hom ≫ f = _
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
    exact hfSource
  let top : W.pt ⟶ C := W.isPushout.desc ((simplicialJoinRightUnitor L).hom ≫ b) c₀ hjoin.symm
  have hsq : CommSq top W.ι p g := ⟨by
    apply W.isPushout.hom_ext
    · rw [← Category.assoc, W.isPushout.inl_desc, ← Category.assoc W.inl, he]
      apply (cancel_epi (simplicialJoinRightUnitor L).inv).1
      calc
        _ = b ≫ p := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = _ := by rw [← Category.assoc (simplicialJoinRightUnitor L).inv, hl L, hb]
    · rw [← Category.assoc, W.isPushout.inr_desc, ← Category.assoc W.inr, heRight]
      exact hfBase⟩
  let : Mono j := by
    dsimp [j, N]
    infer_instance
  have hLift := innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join v hv j
    W.isPushout.flip W.inr_ι W.inl_ι p ((SSet.innerFibration_iff p).1 inferInstance)
  obtain ⟨lift⟩ := (hLift.sq_hasLift hsq).exists_lift
  let c := lift.l
  have hPrefix : inl L Q ≫ c = b := by
    rw [← hl L, ← he, Category.assoc, Category.assoc, lift.fac_left,
      W.isPushout.inl_desc, Iso.inv_hom_id_assoc]
  have hEdge : (joinMap).map (v ×ₘ 𝟙 Q) ≫ c = c₀ := by
    rw [← heRight, Category.assoc, lift.fac_left, W.isPushout.inr_desc]
  refine ⟨c, hPrefix, lift.fac_right, isRelativeColimitDiagram_of_rightAnodyne_restrict v hv p c ?_⟩
  rw [hEdge]
  apply (isRelativeColimitDiagram_iff_relativeColimits p c₀).2
  change HigherToposTheory.IsRelativeColimitDiagram p ((pointEdge).hom ≫ f)
  rw [← RelativeNerve.iso_to_stdSimplex_eq
    (HigherToposTheory.simplicialJoinStdIso 0 0) (pointEdge)]
  exact (isRelativeColimitDiagram_iff_isCocartesianEdge p f).2 hf

private theorem catFibration {O C : SSet.{u}} {p : C ⟶ O}
    (hp : IsCategoricalFibration p) : categoricalFibrations p := by
  intro K L i hi
  let : Mono i := hi.1
  exact hp i (IsCategoricalEquivalence.of_categoricalEquivalences i hi.2)


private theorem arityZero_hasCommaColimits {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O} (hO : Operad.IsInfinityOperad r)
    (hC : Operad.IsInfinityOperad (p ≫ r)) (hp : SimplicialMap.IsCategoricalFibration p)
    (hpt : IsPointed O)
    (hunit : ∀ x : O _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C, edgeTarget (f ≫ p) = x ∧
      (p ≫ r).app (op ⦋0⦌) (edgeSource f) = ComposableArrows.mk₀ (FinitePointed.obj 0) ∧
      IsCocartesianEdge p f) :
    ∀ F₀ : (arityZero r : SSet.{u}) ⟶ C, F₀ ≫ p = (arityZero r).ι ≫ 𝟙 O →
      HasRelativeCommaColimits (arityZeroProperty r) F₀ p (𝟙 O) := by
  intro F₀ hF₀
  let : InnerFibration p := hp.innerFibration
  let P := arityZeroProperty r
  let A := arityZero r
  have hData : ∀ x : O _⦋0⦌, ∃ (v : (Δ[0] : SSet.{u}) ⟶ commaLink P x)
      (f : (Δ[1] : SSet.{u}) ⟶ C),
      rightAnodyneExtensions v ∧
      stdSimplex.δ (1 : Fin 2) ≫ f =
        v ≫ linkProjection A.ι (SSet.yonedaEquiv.symm x) ≫ F₀ ∧
      (pointEdge).hom ≫ f ≫ p =
        (joinMap).map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ inducedCommaCone P (𝟙 O) x ∧
      IsCocartesianEdge p f := by
    intro x
    obtain ⟨f, hTarget, hZero, hCo⟩ := hunit x
    let f' := typedEdge f
    let y := edgeSource f
    let z : (A : SSet.{u}) _⦋0⦌ := ⟨p.app (op ⦋0⦌) y, (mem_fullSubcategory_obj_zero P _).2 hZero⟩
    have hBase : p.app (op ⦋0⦌) (F₀.app (op ⦋0⦌) z) = z.val := by
      have h := ConcreteCategory.congr_hom (congr_app hF₀ (op ⦋0⦌)) z
      exact h.trans rfl
    have hZ : F₀.app (op ⦋0⦌) z ∈ (arityZero (p ≫ r)).obj (op ⦋0⦌) := by
      apply (mem_fullSubcategory_obj_zero (arityZeroProperty (p ≫ r)) _).2
      change r.app (op ⦋0⦌) (p.app (op ⦋0⦌) (F₀.app (op ⦋0⦌) z)) = _
      rw [hBase]
      exact hZero
    let b := (f'.map p).ofEq hBase.symm rfl
    obtain ⟨g, hgp, hgCo, _⟩ := replace_nullary_source hO hC hp hpt hZero hZ f' b
      ((congrArg (IsCocartesianEdge p) (typedEdge_map f)).mpr hCo)
    let e := SSet.yonedaEquiv.symm g.edge
    have hep : e ≫ p = f ≫ p := by
      calc
        _ = SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) g.edge) :=
          SSet.yonedaEquiv_symm_comp g.edge p
        _ = SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) f'.edge) :=
          congrArg SSet.yonedaEquiv.symm hgp
        _ = _ := (SSet.yonedaEquiv_symm_comp f'.edge p).symm.trans (congrArg (· ≫ p) (typedEdge_map f))
    have hs : stdSimplex.δ 1 ≫ (f ≫ p) = SSet.const z.val := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
      rfl
    have ht : stdSimplex.δ 0 ≫ (f ≫ p) = SSet.const x := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
      exact congrArg SSet.const hTarget
    obtain ⟨v, hv, hvEval⟩ := commaPoint_of_edge P z x (f ≫ p) hs ht
    refine ⟨v, e, arityZero_comma_point_rightAnodyne hO hpt x v, ?_, ?_, hgCo⟩
    · rw [← Category.assoc, hv, SSet.const_comp]
      exact g.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    · exact (congrArg ((pointEdge).hom ≫ ·) hep).trans hvEval.symm
  exact commaColimits_of_compatibleCocartesianEdges r p F₀ hF₀ hData

private theorem pointwise_extension_cocartesian {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : Operad.IsInfinityOperad r) (hpt : IsPointed O)
    {p : C ⟶ O} [InnerFibration p] (F : O ⟶ C)
    (hF : ∀ x, IsRelativeLeftKanExtensionAt (arityZeroProperty r) p F x)
    (e : (Δ[1] : SSet.{u}) ⟶ O) :
    IsCocartesianEdge p (e ≫ F) := by
  obtain ⟨z, hz⟩ := hpt
  obtain ⟨j⟩ := (SimplicialMap.IsHInitial.of_isInitial hz.1).isInitial_homotopyCategory
  obtain ⟨a, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (j.to (HomotopyCategory.mk (edgeSource e)))
  obtain ⟨b, ⟨τ⟩⟩ := exists_compStruct a (typedEdge e)
  have co {x : O _⦋0⦌} (g : Edge z x) :
      IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge ≫ F) := by
    apply (arityZero_kan_iff_cocartesian r hr ⟨z, hz⟩ p F hz
      (SSet.yonedaEquiv.symm g.edge)
      (g.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (g.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))).1
    exact hF x
  have hc {x : O _⦋0⦌} (g : Edge z x) :
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (g.map F).edge) :=
    (congrArg (IsCocartesianEdge p) (SSet.yonedaEquiv_symm_comp g.edge F)).mp (co g)
  have h := (isCocartesianEdge_iff_of_compStruct (τ.map F) (hc a)).2 (hc b)
  have he : SSet.yonedaEquiv.symm ((typedEdge e).map F).edge = e ≫ F :=
    (SSet.yonedaEquiv_symm_comp (typedEdge e).edge F).symm.trans (congrArg (· ≫ F) (typedEdge_map e))
  exact (congrArg (IsCocartesianEdge p) he).mp h

/-- A strict pointwise extension of a nullary section preserves the actual inert edges. -/
private theorem exists_arityZero_operadExtension
    {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (p ≫ r))
    (hp : Operad.IsOperadFibration (p ≫ r) r p) (hpt : IsPointed O)
    (extensions : HasPointwiseExtensions (arityZeroProperty r) p (𝟙 O)) :
    ∃ F : O ⟶ C, F ≫ p = 𝟙 O ∧ Operad.IsOperadMap r (p ≫ r) F ∧
      ∀ x, IsRelativeLeftKanExtensionAt (arityZeroProperty r) p F x := by
  let : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  obtain ⟨p₀, hComm, hTriv⟩ := arityZero_restriction hO hC hp.2
  obtain ⟨s₀, hs₀⟩ := exists_section_of_trivialKanFibrations hTriv
  let F₀ := s₀ ≫ (arityZero (p ≫ r)).ι
  have hF₀ : F₀ ≫ p = (arityZero r).ι ≫ 𝟙 O := by
    dsimp only [F₀]
    rw [Category.assoc, ← hComm, ← Category.assoc, hs₀, Category.id_comp, Category.comp_id]
  obtain ⟨F, hF⟩ := extensions F₀ hF₀
  have hFKan := (isPointwiseRelativeLeftKanExtension_iff_forall hF.prefix_eq hF.base_eq).1 hF
  refine ⟨F, hF.base_eq, ⟨?_, ?_⟩, hFKan⟩
  · rw [← Category.assoc, hF.base_eq, Category.id_comp]
  · intro e he
    have hc := pointwise_extension_cocartesian hO hpt F hFKan e
    apply (Operad.IsOperadFibration.isInertEdge_iff hp (e ≫ F)).2
    exact ⟨hc, by rwa [Category.assoc, hF.base_eq, Category.comp_id]⟩

private theorem image_of_nullary_leftAdjoint_initial {X Y : SSet.{u}}
    (L : X ⟶ Y) (R : Y ⟶ X) (h : IsQuasicategoryLeftAdjoint L R)
    (hx : trivialKanFibrations (terminal.from X)) (x : X _⦋0⦌) :
    IsInitial Y (L.app (op ⦋0⦌) x) := by
  have hpoint : IsInitial (⊤_ SSet.{u}) ((terminal.from X).app (op ⦋0⦌) x) := by
    apply isInitial_iff_boundary.2
    intro n f _
    exact ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩
  have hinit : IsInitial X x := (HigherToposTheory.isInitial_iff_of_trivialKanFibrations hx x).2 hpoint
  let d : simplicialRightCone (⊥_ SSet.{u}) ⟶ X := SSet.const x
  have hd := isColimitDiagram_iff_isInitial_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial d
  have hL := isColimitDiagram_iff_isInitial_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial (d ≫ L)
  have he : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) Δ[0] ≫ d) = x := by
    dsimp only [d]
    erw [SSet.comp_const, SSet.yonedaEquiv_const]
  have heL : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) Δ[0] ≫ (d ≫ L)) =
      L.app (op ⦋0⦌) x := by
    erw [← Category.assoc, SSet.yonedaEquiv_comp, he]
  exact heL ▸ hL.1 (h.isColimitDiagram_comp d (hd.2 (he.symm ▸ hinit)))

private theorem initial_in_fullSubcategory {Y : SSet.{u}} [Y.Quasicategory]
    (P : ObjectProperty Y.HomotopyCategory) (y : (fullSubcategory Y P : SSet.{u}) _⦋0⦌)
    (hy : IsInitial Y y.val) : IsInitial (fullSubcategory Y P : SSet.{u}) y := by
  let A := fullSubcategory Y P
  let : (A : SSet.{u}).Quasicategory := quasicategory_fullSubcategory P
  let d : simplicialRightCone (⊥_ SSet.{u}) ⟶ (A : SSet.{u}) := SSet.const y
  have hd : IsColimitDiagram (d ≫ A.ι) := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial _).2
    erw [← Category.assoc, SSet.yonedaEquiv_comp]
    have eh : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) Δ[0] ≫ d) = y := by
      dsimp only [d]
      erw [SSet.comp_const, SSet.yonedaEquiv_const]
    rw [eh]
    exact hy
  have hu := (isColimitDiagram_iff_isInitial_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial d).1
    (isColimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) d hd)
  dsimp only [d] at hu
  erw [SSet.comp_const, SSet.yonedaEquiv_const] at hu
  exact hu

private theorem pointwise_extension_initial {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) (hO : Operad.IsInfinityOperad r)
    (hC : Operad.IsInfinityOperad (p ≫ r)) (hp : IsCategoricalFibration p)
    (he : HasPointwiseExtensions (arityZeroProperty r) p (𝟙 O))
    (P : ObjectProperty (sectionSpace p (𝟙 O)).HomotopyCategory)
    (a : (fullSubcategory (sectionSpace p (𝟙 O)) P : SSet.{u}) _⦋0⦌)
    (ha : pointwiseExtensionObjects (arityZeroProperty r) p (𝟙 O) (HomotopyCategory.mk a.val)) :
    IsInitial (fullSubcategory (sectionSpace p (𝟙 O)) P : SSet.{u}) a := by
  let : InnerFibration p := hp.innerFibration
  let : (sectionSpace p (𝟙 O)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  obtain ⟨L, hL, _, hEss⟩ := exists_pointwiseKanExtensionSection_leftAdjoint
    (arityZeroProperty r) p (𝟙 O) (catFibration hp) he
  have he' : (mapHomotopyCategory L).essImage (HomotopyCategory.mk a.val) := hEss.symm ▸ ha
  obtain ⟨w, ⟨e⟩⟩ := he'
  let z := HomotopyCategory.objEquiv w
  have hz := image_of_nullary_leftAdjoint_initial L _ hL (arityZero_sectionSpace_terminal hO hC hp) z
  have hz' : IsInitial (sectionSpace p (𝟙 O)) a.val :=
    (isInitial_iff_of_vertexIso (show HomotopyCategory.mk (L.app (op ⦋0⦌) z) ≅
      HomotopyCategory.mk a.val from e)).1 hz
  exact initial_in_fullSubcategory P a hz'

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- HA 3.2.1.8. A trivial algebra exists, and triviality is equivalent to initiality
and to being the pointwise relative left Kan extension from arity zero. -/
public theorem trivialAlgebraInitial : HASpec.trivialAlgebraInitial.{u} := by
  unfold HASpec.trivialAlgebraInitial
  intro inert active ρ add pr₁ pr₂ isInfinityOperad inertEdge activeEdge isOperadMap
    isOperadFibration actSub O C instO instC r p s hO hC hp hPointed Cact Oact pAct c₁ C₁ iC₁
    isWeakOperadicColimit isConcat isOperadicColimit overZero overOne exhibitsXUnit exhibitsUnitObject
    hasUnitObjects FunOver mapOver Alg isTrivial P₀ hUnit
  let : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  -- The unary projections of a unit edge supply the family of point cones.
  have unitFamilyCocartesian (n : ℕ)
      (a : Fin n → ((Δ[1] : SSet.{u}) ⟶ (Cact : SSet.{u})))
      (hu : ∀ i, exhibitsXUnit (a i ≫ Cact.ι)) :
      ∃ F, StrictConcatenation.IsConcat n s F ∧ IsCocartesianEdge p (Pi.lift a ≫ F ≫ Cact.ι) := by
    let : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration hp.2
    let O₁ : SSet.{u} := pullback r c₁
    let iO₁ : O₁ ⟶ (Oact : SSet.{u}) :=
      SSet.Subcomplex.lift (pullback.fst r c₁) (by
        rintro d _ ⟨t, rfl⟩ e
        refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, rfl⟩
        apply SSet.yonedaEquiv.injective
        have ht : (pullback.fst r c₁ ≫ r).app d t = (pullback.snd r c₁ ≫ c₁).app d t :=
          congrArg (fun f : O₁ ⟶ FinitePointed.nerve ↦ f.app d t) pullback.condition
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          show SSet.yonedaEquiv (nerveEdge (𝟙 (FinitePointed.obj 1))) =
            ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1)) from Equiv.apply_symm_apply _ _]
        have h1 : r.app (op ⦋1⦌) (O.map e.op ((pullback.fst r c₁).app d t)) =
            c₁.app (op ⦋1⦌) ((Δ[0] : SSet.{u}).map e.op ((pullback.snd r c₁).app d t)) := by
          rw [NatTrans.naturality_apply r, NatTrans.naturality_apply c₁]
          exact congrArg (FinitePointed.nerve.map e.op) ht
        change r.app (op ⦋1⦌) (O.map e.op ((pullback.fst r c₁).app d t)) = _
        rw [h1]
        change FinitePointed.nerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (ComposableArrows.mk₀ (FinitePointed.obj 1)) = _
        have hDeg : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext k
          let a : Fin 1 := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k
          let b : Fin 1 := (SimplexCategory.σ (0 : Fin 1)).toOrderHom k
          exact congrArg Fin.val (Subsingleton.elim a b)
        rw [hDeg]
        exact nerve.σ₀_mk₀_eq (FinitePointed.obj 1))
    let qOne : C₁ ⟶ O₁ := pullback.lift (pullback.fst s c₁ ≫ p) (pullback.snd s c₁)
      (by rw [Category.assoc]; exact pullback.condition)
    have hm : qOne ≫ iO₁ = iC₁ ≫ pAct := by
      apply (cancel_mono Oact.ι).1
      have wO : iO₁ ≫ Oact.ι = pullback.fst r c₁ := SSet.Subcomplex.lift_ι _ _
      have wC : iC₁ ≫ Cact.ι = pullback.fst s c₁ := SSet.Subcomplex.lift_ι _ _
      have wp : pAct ≫ Oact.ι = Cact.ι ≫ p := SSet.Subcomplex.lift_ι _ _
      rw [Category.assoc, wO, pullback.lift_fst, Category.assoc, wp, ← Category.assoc, wC]
    let K := fun _ : Fin n ↦ (Δ[0] : SSet.{u})
    let d := fun i ↦ (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ a i
    have hvertex : (HigherToposTheory.simplicialJoinStdIso 0 0).hom.app (op ⦋0⦌)
        (simplicialRightConeVertex (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 1 := by
      have h : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ 0 := by
        change HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _ = _
        rw [RelativeNerve.iso_to_stdSimplex_eq (HigherToposTheory.simplicialJoinStdIso 0 0)
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0)]
        exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
      have he := congrArg SSet.yonedaEquiv h
      have hδ : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1 := by
        rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app (Δ[0] : SSet.{u}))
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom).symm.trans (he.trans hδ)
    have h1 (i : Fin n) :
        ((d i ≫ Cact.ι) ≫ (p ≫ r)).app (op ⦋0⦌) (simplicialRightConeVertex (K i)) =
          ComposableArrows.mk₀ (FinitePointed.obj 1) := by
      change s.app (op ⦋0⦌) ((a i ≫ Cact.ι).app (op ⦋0⦌)
        ((HigherToposTheory.simplicialJoinStdIso 0 0).hom.app (op ⦋0⦌) _)) = _
      rw [hvertex]
      exact (hu i).2.1
    have hw : ∀ i, IsWeaklyContractible (K i) :=
      fun _ ↦ HigherToposTheory.isWeaklyContractible_stdSimplex ⦋0⦌
    have provider := HABook.operadicColimitContractibleRelative O C r p hO hC hp n K d (by
      intro i
      let a₀ : (Δ[1] : SSet.{u}) ⟶ (Cact : SSet.{u}) := SSet.const (edgeSource (a i))
      let iso : simplicialRightCone (Δ[0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
        HigherToposTheory.simplicialJoinStdIso 0 0
      let cone := iso.hom ≫ a₀
      have he :
          IsEquivalenceEdge (iso.inv ≫
            simplicialRightConeFunctor.map (𝟙 (Δ[0] : SSet.{u})) ≫ cone ≫ Cact.ι) := by
        dsimp only [cone]
        have hmap := simplicialRightConeFunctor.{u}.map_id (Δ[0] : SSet.{u})
        rw [hmap, Category.id_comp, Category.assoc iso.hom, Iso.inv_hom_id_assoc]
        dsimp only [a₀]
        rw [SSet.const_comp]
        exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
      obtain ⟨G, hG, _⟩ := HABook.operadicColimitPointCone O C r p hO hC hp
        Δ[0] (Iso.refl _) cone he
      refine ⟨G, hG, fun c ↦ ?_⟩
      have hStrict : StrictConcatenation.IsConcat 2 s G := indexedConcat_exact 2 s G |>.1 hG
      let e := a i
      let g := lift e (SSet.const c) ≫ pairToFinTwo (Cact : SSet.{u}) ≫ G
      have hge : e ≫ Pi.lift (fun j : Fin 2 ↦ if j = 0 then 𝟙 _ else SSet.const c) ≫ G = g := by
        have h := lift_const_pairToFinTwo (Cact : SSet.{u}) c
        calc
          _ = e ≫ (lift (𝟙 _) (SSet.const c) ≫ pairToFinTwo (Cact : SSet.{u})) ≫ G := by rw [h]
          _ = g := by
            rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
              Category.comp_id, SSet.comp_const]
            rfl
      have hWitness : isConcat (e ≫ Cact.ι) c.val (g ≫ Cact.ι) := by
        obtain ⟨H₁, h₁₀, h₁₁, hp₁⟩ := binaryUnitProjection s hStrict e c 0
        obtain ⟨H₂, h₂₀, h₂₁, hp₂⟩ := binaryUnitProjection s hStrict e c 1
        let M (j : Fin 2) := (s.app (op ⦋0⦌) ((e ≫ Cact.ι).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm j))).obj 0
        let N := (s.app (op ⦋0⦌) c.val).obj 0
        have hpr₁ (j : Fin 2) : binProj1 (M j) N = pr₁ (M j) N := by
          refine (binProj_value_left (M j) N).trans ?_
          apply Pointed.Hom.ext
          funext x
          rcases x with _ | ⟨⟨i, hi⟩⟩ <;> rfl
        have hpr₂ (j : Fin 2) : binProj2 (M j) N = pr₂ (M j) N := by
          refine (binProj_value_right (M j) N).trans ?_
          apply Pointed.Hom.ext
          funext x
          rcases x with _ | ⟨⟨i, hi⟩⟩ <;> rfl
        have left (j : Fin 2) := (hp₁ j).1.trans (congrArg nerveEdge (hpr₁ j))
        have right (j : Fin 2) := (hp₂ j).1.trans (congrArg nerveEdge (hpr₂ j))
        exact ⟨H₁, H₂, h₁₀, h₁₁, left 0, (hp₁ 0).2, left 1, (hp₁ 1).2,
          h₂₀, h₂₁, right 0, (hp₂ 0).2, right 1, (hp₂ 1).2⟩
      obtain ⟨g', hg', hh⟩ := (hu i).2.2.2 c.val (g ≫ Cact.ι) hWitness
      have hgg : g' = g := (cancel_mono Cact.ι).1 hg'
      rw [hgg] at hh
      have hgd : d i ≫ Pi.lift (fun j : Fin 2 ↦ if j = 0 then 𝟙 _ else SSet.const c) ≫ G =
          (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ g := by
        dsimp only [d]
        rw [Category.assoc, hge]
      rw [hgd]
      exact unitWeakComparison pAct iC₁ iO₁ qOne hm g hh
      ) h1 hw
    obtain ⟨⟨F, hF⟩, hcol⟩ := provider
    refine ⟨F, (indexedConcat_exact n s F).1 hF, ?_⟩
    exact (isCocartesianEdge_pointConcatenation_iff p a
      (F ≫ Cact.ι)).2 (hcol F hF)
  have unitCocartesian (f : (Δ[1] : SSet.{u}) ⟶ C)
      (hf : exhibitsUnitObject f) : IsCocartesianEdge p f := by
    let n := ((s.app (op ⦋0⦌) (edgeTarget f)).obj 0).arity
    have ht : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ (FinitePointed.obj n) :=
      ComposableArrows.ext₀ (by cases (s.app (op ⦋0⦌) (edgeTarget f)).obj 0; rfl)
    have hProj := fun i : Fin n ↦ exists_nullaryProjection s hC f ht i
    choose σ h₂ hInert hUnary hp₀ using hProj
    have hx (i : Fin n) : exhibitsXUnit (stdSimplex.δ 1 ≫ σ i) :=
      hf.2 (σ i) (h₂ i) (hInert i) (hUnary i)
    have lifts (i : Fin n) : ∃ a : (Δ[1] : SSet.{u}) ⟶ (Cact : SSet.{u}),
        a ≫ Cact.ι = stdSimplex.δ 1 ≫ σ i :=
      activeEdge_lifts s _ (hx i).2.2.1
    choose a ha using lifts
    have hUnitA : ∀ i, exhibitsXUnit (a i ≫ Cact.ι) := by
      intro i
      rw [ha i]
      exact hx i
    obtain ⟨F, hF, hco⟩ := unitFamilyCocartesian n a hUnitA
    exact unitEdge_of_projectedUnitFamily p hC f hf.1 ht a σ h₂ (fun i ↦ (ha i).symm) hp₀
      (fun i ↦ (hInert i).2) (fun i ↦ (hUnitA i).1) (fun i ↦ (hUnitA i).2.1) hF hco
  have unitAt (x : O _⦋0⦌) :
      ∃ f : (Δ[1] : SSet.{u}) ⟶ C, edgeTarget (f ≫ p) = x ∧
        (p ≫ r).app (op ⦋0⦌) (edgeSource f) = ComposableArrows.mk₀ (FinitePointed.obj 0) ∧
        IsCocartesianEdge p f := by
    obtain ⟨f, hf, hu⟩ := hUnit x
    exact ⟨f, hf, hu.1, unitCocartesian f hu⟩
  -- Extend an arbitrary strict nullary section over the identity of the base.
  have hExtensions : HasPointwiseExtensions P₀ p (𝟙 O) := by
    intro F₀ hF₀
    exact (exists_pointwiseRelativeLeftKanExtension_iff P₀ F₀ p (𝟙 O) (catFibration hp.2) hF₀).2
      (arityZero_hasCommaColimits hO hC hp.2 hPointed unitAt F₀ hF₀)
  -- The comma point criterion applies to the prescribed edge out of every zero object.
  have hTrivIff (F : O ⟶ C) (hFo : F ≫ p = 𝟙 O) :
      isTrivial F ↔ ∀ x, IsRelativeLeftKanExtensionAt P₀ p F x := by
    constructor
    · intro h x
      have hpt := hPointed
      obtain ⟨z, hz⟩ := hpt
      obtain ⟨j⟩ := (SimplicialMap.IsHInitial.of_isInitial hz.1).isInitial_homotopyCategory
      obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
        (j.to (HomotopyCategory.mk x))
      let u : (Δ[1] : SSet.{u}) ⟶ O := SSet.yonedaEquiv.symm e.edge
      have hs : stdSimplex.δ 1 ≫ u = SSet.const z :=
        e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
      have ht : stdSimplex.δ 0 ≫ u = SSet.const x :=
        e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
      exact (arityZero_kan_iff_cocartesian r hO hPointed p F hz u hs ht).2
        (unitCocartesian _ (h z hz x u hs ht))
    · intro h z hz x u hs ht
      have hc := (arityZero_kan_iff_cocartesian r hO hPointed p F hz u hs ht).1 (h x)
      have hSource : (p ≫ r).app (op ⦋0⦌) (edgeSource (u ≫ F)) =
          ComposableArrows.mk₀ (FinitePointed.obj 0) := by
        have hsrc := congrArg SSet.yonedaEquiv hs
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hsrc
        change edgeSource u = z at hsrc
        change ((F ≫ p) ≫ r).app (op ⦋0⦌) (edgeSource u) = _
        rw [hFo, Category.id_comp, hsrc]
        exact (arityZero_isZero hO hPointed z).2 hz
      obtain ⟨f, hfx, huf⟩ := hUnit x
      have hTarget : edgeTarget (f ≫ p) = edgeTarget ((u ≫ F) ≫ p) := by
        rw [Category.assoc, hFo, Category.comp_id, hfx]
        have h := congrArg SSet.yonedaEquiv ht
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h
        exact h.symm
      have hfg := nullary_cocartesian_arrowEquivalence hO hC hp.2 hPointed
        huf.1 hSource hTarget (unitCocartesian f huf) hc
      exact ((HABook.operadicUnitObject O C r p hO hC hp).2 f (u ≫ F) hfg).2.1 huf
  obtain ⟨F, hFBase, hFOp, hFKan⟩ :=
    exists_arityZero_operadExtension hO hC hp hPointed hExtensions
  let v : FunOver _⦋0⦌ :=
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p)).symm (Over.homMk F hFBase)
  have hv : mapOver v = F := by
    dsimp only [mapOver, v]
    rw [Equiv.apply_symm_apply]
    rfl
  have exists_trivial : ∃ A : (Alg : SSet.{u}) _⦋0⦌,
      isTrivial (mapOver A.val) := by
    refine ⟨⟨v, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩, ?_⟩
    · change isOperadMap r s (mapOver v)
      rw [hv]
      exact hFOp
    · change isTrivial (mapOver v)
      rw [hv]
      exact (hTrivIff F hFBase).2 hFKan
  have hOver (a : (Alg : SSet.{u}) _⦋0⦌) : mapOver a.val ≫ p = 𝟙 O :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) a.val)
  -- Use the adjoint to the arity-zero restriction and the closure of triviality under equivalence.
  apply initialAlgebra_tfae (Alg : SSet.{u})
    (fun A ↦ isTrivial (mapOver (HomotopyCategory.objEquiv A).val))
    (fun a ↦ ∀ x : O _⦋0⦌, IsRelativeLeftKanExtensionAt P₀ p (mapOver a.val) x)
    (HABook.trivialAlgebraObject O C r p hO hC hp hPointed).2 exists_trivial
    (fun a ↦ hTrivIff _ (hOver a))
  intro a ha
  apply pointwise_extension_initial r p hO hC hp.2 hExtensions _ a
  let F' := (strictSectionVertexEquiv p (𝟙 O) a.val).val
  have hEq : F' = mapOver a.val := by
    rfl
  change IsPointwiseRelativeLeftKanExtension P₀ ((fullSubcategory O P₀).ι ≫ F') p (𝟙 O) F'
  rw [hEq]
  exact (isPointwiseRelativeLeftKanExtension_iff_forall rfl (hOver a)).2 ha

end HABook
