module

public import HASpec.Ch02.S03.S03.I023
import all HigherAlgebra.AdjointableDiagrams.CylinderComma
import HigherAlgebra.AdjointableDiagrams.CylinderMappingSpaces
import HigherAlgebra.Operad.AlgebraLimits.InertRecognition
import all HigherAlgebra.Operad.ApproximationCancellation
import all HigherAlgebra.Operad.SymmetricCompatibleLocalization
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import all HigherAlgebra.Quasicategory.RelativeRightKanExtension
import all HigherAlgebra.Quasicategory.CartesianFiberRestriction
import HigherAlgebra.Quasicategory.RelativeLimitExponent
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherAlgebra.Quasicategory.CorrespondenceSections
import all HigherAlgebra.Operad.ApproximationMonoidRestriction
import HigherAlgebra.Operad.InertCommaProjection
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.UnaryComma
import all HigherAlgebra.Operad.TrivialOperadAlgebras
import all HigherAlgebra.Operad.UnaryCommaComparison
import all HigherAlgebra.Operad.UnaryInertComponents
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.RelativeLimitExtension
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter1.SimplicialJoin
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import all HigherAlgebra.MarkedSimplicialSet.MarkedCones
import HigherToposTheory.Chapter1.SimplicialOvercategories
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits
import all HigherAlgebra.Quasicategory.RelativeLimit
import all HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import all HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter4.RelativeColimitEquivalence
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction

open CategoryTheory HigherAlgebra Limits Opposite SSet HigherToposTheory
open HigherAlgebra.AdjointableDiagrams.CartesianCylinder
open HigherAlgebra.Operad
open HigherAlgebra.Quasicategory
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsLeftCofinal isLeftCofinal_of_rlp_monomorphisms
  isLeftCofinal_of_leftAnodyne leftAnodyneExtensions)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook
namespace WeakApproximationAlgebra
noncomputable section

variable {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)
  (z : (cylinder f) _⦋0⦌)

private abbrev baseVertex : (Δ[0] : SSet.{u}) ⟶ O :=
  SSet.const ((toBase f).app (op ⦋0⦌) z)

local notation "R" => rightCommaLink (targetProperty f) z
local notation "π" => simplicialUndercategoryProjection (baseVertex f z)

private abbrev commaComparison (hz : ¬ targetProperty f (vertexAt z 0)) :
    R ≅ pullback f π :=
  (isPullback_rightCommaTarget f z hz).isoPullback

private abbrev inertCylinderComma (hz : ¬ targetProperty f (vertexAt z 0)) :
    (R : SSet.{u}).Subcomplex :=
  (inertCommaSubcomplex p f (baseVertex f z)).preimage (commaComparison f z hz).hom

/-- The inert part of the outgoing comma in the Cartesian cylinder is cofinal
for limits. The comparison records the retracted arrow and the same target in C. -/
private theorem isLeftCofinal_inertCylinderComma [O.Quasicategory]
    (hz : ¬ targetProperty f (vertexAt z 0)) (hf : IsCategoricalFibration f)
    (h : ∀ (c : C _⦋0⦌),
      let OverC : SSet.{u} := simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      let q : (Δ[0] : SSet.{u}) ⟶ O := SSet.const (f.app (op ⦋0⦌) c)
      let OverFC : SSet.{u} := simplicialOvercategory q
      let overF : OverC ⟶ OverFC :=
        Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk f (SSet.const_comp c f)))
      ∀ α : OverFC _⦋0⦌,
        let a : (Δ[0] : SSet.{u}) ⟶ OverFC := SSet.const α
        let t := simplicialUndercategoryProjection a
        let A := fullSubcategory (pullback overF t) fun x ↦
          let v := (pullback.snd overF t).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)
          IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv a v).val ≫ simplicialOvercategoryProjection q)
        IsWeaklyContractible (A : SSet.{u})) :
    IsLeftCofinal (inertCylinderComma p f z hz).ι := by
  let := hf.innerFibration
  let := SSet.quasicategory_of_innerFibration f
  let A := inertCommaSubcomplex p f (baseVertex f z)
  let e := commaComparison f z hz
  have hc : IsLeftCofinal A.ι := isLeftCofinal_inertCommaInclusion p f (baseVertex f z) h
  let j := A.fromPreimage e.hom
  let : IsIso j := (A.isPullback_fromPreimage e.hom).isIso_fst_of_isIso
  have hj : IsLeftCofinal j :=
    isLeftCofinal_of_rlp_monomorphisms (fun _ _ _ _ ↦ inferInstance)
  have he : IsLeftCofinal e.inv :=
    isLeftCofinal_of_rlp_monomorphisms (fun _ _ _ _ ↦ inferInstance)
  have hw : j ≫ A.ι ≫ e.inv = (inertCylinderComma p f z hz).ι := by
    rw [← Category.assoc, A.fromPreimage_ι, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [← hw]
  exact hj.comp (hc.comp he)

private abbrev HasProjectionLifts : Prop :=
  ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
    (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
    ∀ i : ULift.{u} (Fin N.arity),
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
        stdSimplex.δ 1 ≫ e = SSet.const c ∧
        e ≫ f ≫ p = nerveEdge (FinitePointed.ρ N i) ∧
        IsLocallyCocartesianEdge (f ≫ p) e ∧ IsInertEdge p (e ≫ f)

variable {Y : SSet.{u}} (q : Y ⟶ FinitePointed.nerve.{u}) (A : C ⟶ Y)

private abbrev IsAlgebra : Prop :=
  A ≫ q = f ≫ p ∧
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ (i : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ C),
        stdSimplex.δ 1 ≫ e = SSet.const c →
        e ≫ f ≫ p = nerveEdge (FinitePointed.ρ N i) →
        IsLocallyCocartesianEdge (f ≫ p) e → IsInertEdge q (e ≫ A)

/-- A cone with the inert unary projection legs is the relative product. -/
private theorem isRelativeLimitDiagram_projectionCone [Y.Quasicategory]
    (hq : HasSegalMappingSpaces q) {N : FinitePointed.{u}} {y : Y _⦋0⦌}
    {L : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ Y}
    (hy : q.app (op ⦋0⦌) y = nerveVertex N)
    (hpoint : simplicialLeftConePoint.app _ ≫ L = SSet.const y)
    (hbase : ∀ i, discreteConeLeg i ≫ L ≫ q = nerveEdge (FinitePointed.ρ N i))
    (hlegs : ∀ i, IsInertEdge q (discreteConeLeg i ≫ L)) :
    IsRelativeLimitDiagram q L := by
  let a (i : ULift.{u} (Fin N.arity)) := discreteConeLeg i ≫ L
  have hs (i) : stdSimplex.δ 1 ≫ a i = SSet.const y := by
    dsimp only [a]
    rw [← Category.assoc, δ_one_discreteConeLeg, hpoint]
  let e (i) : Edge y (Y.δ 0 (SSet.yonedaEquiv (a i))) :=
    Edge.mk (SSet.yonedaEquiv (a i))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]) rfl
  have he (i) : SSet.yonedaEquiv.symm (e i).edge = a i := Equiv.symm_apply_apply _ _
  have hl (i) : IsCocartesianLift q (e i) (FinitePointed.ρ N i) :=
    ⟨(symm_edge_comp_eq_nerveEdge_iff (e i) _).1
        ((congrArg (· ≫ q) (he i)).trans ((Category.assoc _ _ _).trans (hbase i))),
      (he i).symm ▸ (hlegs i).2⟩
  exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct hpoint
    (fun i ↦ (he i).symm) (fun i ↦ (hl i).1) hy).2
      (fun w M g hw ↦ hq M N g w y hw hy _ e hl)

section Inner

variable (x : (Δ[0] : SSet.{u}) ⟶ O)

private abbrev inertIndex : SSet.{u} := inertCommaSubcomplex p f x
local notation "r" => inertCommaForget p f x ≫ f ≫ p
private abbrev innerUnary : ObjectProperty (inertIndex p f x).HomotopyCategory :=
  overOne ((inertCommaSubcomplex p f x).ι ≫
    pullback.fst f (simplicialUndercategoryProjection x) ≫ f ≫ p)

local notation "U" => innerUnary p f x

/-- Inside the inert comma, the outgoing comma into the unary part splits
over the projections of the current target. The locally coCartesian lifts
are initial in those components, as recorded by the left anodyne family. -/
private theorem innerRightKan [O.Quasicategory] [Y.Quasicategory]
    (hf : HasProjectionLifts p f) (hq : HasSegalMappingSpaces q)
    (hA : IsAlgebra p f q A) :
    IsPointwiseRelativeRightKanExtension U
      ((fullSubcategory (inertIndex p f x) U).ι ≫ inertCommaForget p f x ≫ A) q r
      (inertCommaForget p f x ≫ A) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨rfl, by rw [Category.assoc, hA.1], ?_⟩
  intro b
  let c := (inertCommaForget p f x).app (op ⦋0⦌) b
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective ((f ≫ p).app (op ⦋0⦌) c)
  have hb : (r).app (op ⦋0⦌) b = nerveVertex N := hN
  choose e he₀ he₁ he₂ he₃ using hf c N hN
  choose l hl₀ hl₁ hl₂ using fun i ↦
    exists_localComma_lift p f x b (e i) (he₀ i) (he₃ i) (he₂ i)
  have hl (i) : l i ≫ (r) = nerveEdge (FinitePointed.ρ N i) := by
    rw [← Category.assoc, hl₁, he₁]
  obtain ⟨j, hj, hjlegs⟩ := isLeftAnodyneFamily_overOne
    (range_inertCommaProjection p f x) hb hl₀ hl hl₂
  let B := rightCommaCone U b ≫ inertCommaForget p f x ≫ A
  change IsRelativeLimitDiagram q B
  refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q hj B).2 ?_
  let L := simplicialLeftConeFunctor.map j ≫ B
  have hpoint : simplicialLeftConePoint.app _ ≫ L = SSet.const (A.app (op ⦋0⦌) c) := by
    calc
      _ = SSet.const b ≫ inertCommaForget p f x ≫ A := by
        simpa only [L, B, Category.assoc] using
          congrArg (· ≫ inertCommaForget p f x ≫ A) (point_comp_map_rightCommaCone j)
      _ = _ := by rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  have hleg (i) : discreteConeLeg i ≫ L = e i ≫ A := by
    calc
      _ = l i ≫ inertCommaForget p f x ≫ A := by
        simpa only [L, B, Category.assoc] using
          congrArg (· ≫ inertCommaForget p f x ≫ A) (hjlegs i)
      _ = _ := by rw [← Category.assoc, hl₁ i]
  apply isRelativeLimitDiagram_projectionCone q hq (N := N) (L := L)
    (show q.app (op ⦋0⦌) (A.app (op ⦋0⦌) c) = _ from
      (congrArg (fun t : C ⟶ FinitePointed.nerve.{u} ↦ t.app (op ⦋0⦌) c) hA.1).trans hN)
    hpoint
  · intro i
    rw [← Category.assoc, hleg, Category.assoc, hA.1, he₁]
  · intro i
    rw [hleg]
    exact hA.2 c N hN i (e i) (he₀ i) (he₁ i) (he₂ i)

end Inner

/-- The genuine relative product of the unary cone points, over the complete
base cone of projections, including its apex at arity zero. -/
private theorem exists_projectionProduct [Y.Quasicategory] (hq : IsInfinityOperad q)
    (N : FinitePointed.{u}) (y : ULift.{u} (Fin N.arity) → Y _⦋0⦌)
    (hy : ∀ i, q.app (op ⦋0⦌) (y i) = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ L : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ Y,
      L ≫ q = inertCone N ∧ IsRelativeLimitDiagram q L ∧
      ∀ i, stdSimplex.δ 0 ≫ discreteConeLeg i ≫ L = SSet.const (y i) ∧
        IsInertEdge q (discreteConeLeg i ≫ L) := by
  obtain ⟨w, e, hw, he⟩ := hq.2.2 N y hy
  obtain ⟨L, ⟨htip, hleg⟩, -⟩ := existsUnique_discreteCone w
    (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
    (fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  have ho (i) : discreteConeLeg i ≫ L ≫ q = nerveEdge (FinitePointed.ρ N i) := by
    rw [← Category.assoc, hleg]
    exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1
  have hi (i) : IsInertEdge q (discreteConeLeg i ≫ L) := by
    rw [hleg]
    exact ⟨⟨_, _, _, (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1,
      FinitePointed.isInert_ρ N i⟩, (he i).2⟩
  have hbase : L ≫ q = inertCone N := by
    apply (existsUnique_discreteCone (nerveVertex N) (fun i ↦ nerveEdge (FinitePointed.ρ N i))
      (fun _ ↦ δ_one_nerveEdge _)).unique
    · refine ⟨?_, ho⟩
      rw [← Category.assoc, htip, SSet.const_comp, hw]
      rfl
    · exact ⟨point_inertCone N, leg_inertCone N⟩
  refine ⟨L, hbase, isRelativeLimitDiagram_projectionCone q hq.2.1 hw htip ho hi,
    fun i ↦ ⟨?_, hi i⟩⟩
  rw [hleg]
  exact (e i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem existsUnique_joinCofan {I : Type u} {K : I → SSet.{u}} {U T Z : SSet.{u}}
    (k : ∀ i, K i ⟶ U) (hk : IsColimit (Cofan.mk U k)) (a : T ⟶ Z)
    (b : ∀ i, simplicialJoin T (K i) ⟶ Z)
    (hb : ∀ i, simplicialJoinInl T (K i) ≫ b i = a) :
    ∃! d : simplicialJoin T U ⟶ Z, simplicialJoinInl T U ≫ d = a ∧
      ∀ i, simplicialJoinBifunctor.map (𝟙 T ×ₘ k i) ≫ d = b i := by
  let F := simplicialJoinUnderLeft T
  let := simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete I) T
  let H := (isColimitMapCoconeCofanMkEquiv F K k) (isColimitOfPreserves F hk)
  let D (i) : F.obj (K i) ⟶ Under.mk a := Under.homMk (b i) (hb i)
  let m := Cofan.IsColimit.desc H D
  refine ⟨m.right, ⟨Under.w m, fun i ↦ congrArg Under.Hom.right (Cofan.IsColimit.fac H D i)⟩,
    fun d hd ↦ ?_⟩
  let D' : F.obj U ⟶ Under.mk a := Under.homMk d hd.1
  refine congrArg Under.Hom.right (Cofan.IsColimit.hom_ext H D' m fun i ↦ ?_)
  rw [Cofan.IsColimit.fac H D i]
  exact Under.UnderMorphism.ext (hd.2 i)

private theorem joinCofan_hom_ext {I : Type u} {K : I → SSet.{u}} {U T Z : SSet.{u}}
    (k : ∀ i, K i ⟶ U) (hk : IsColimit (Cofan.mk U k))
    {a b : simplicialJoin T U ⟶ Z}
    (h : simplicialJoinInl T U ≫ a = simplicialJoinInl T U ≫ b)
    (h' : ∀ i, simplicialJoinBifunctor.map (𝟙 T ×ₘ k i) ≫ a =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ k i) ≫ b) : a = b := by
  exact (existsUnique_joinCofan k hk _ _ (fun i ↦ by rw [← Category.assoc,
    simplicialJoinInl_naturality, Category.id_comp])).unique ⟨h, h'⟩ ⟨rfl, fun _ ↦ rfl⟩

private theorem trivialKanFibrations_relativeComparison_coproduct {I : Type u}
    {K L : I → SSet.{u}} {X S : SSet.{u}}
    (j : ∀ i, K i ⟶ L i) (F : ∀ i, L i ⟶ X) (p : X ⟶ S)
    (h : ∀ i, trivialKanFibrations (simplicialOvercategoryRelativeComparison (j i) (F i) p)) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison (Limits.Sigma.map j)
      (Limits.Sigma.desc F) p) := by
  apply (HigherAlgebra.MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift _ _ _).2
  intro m P hP
  let A := (∂Δ[m] : SSet.{u})
  let B := (Δ[m] : SSet.{u})
  let s : A ⟶ B := (boundary m).ι
  let J := Limits.Sigma.map j
  let l (i) := Limits.Sigma.ι L i
  let k (i) := Limits.Sigma.ι K i
  let Q (i) : JoinLiftingProblem s (j i) p :=
    { left := simplicialJoinBifunctor.map (𝟙 A ×ₘ l i) ≫ P.left
      right := simplicialJoinBifunctor.map (𝟙 B ×ₘ k i) ≫ P.right
      base := simplicialJoinBifunctor.map (𝟙 B ×ₘ l i) ≫ P.base
      w := by
        simpa only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id, Limits.Sigma.ι_map, k, l, J] using
          congrArg (simplicialJoinBifunctor.map (𝟙 A ×ₘ k i) ≫ ·) P.w
      w_left := by
        simpa only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id] using
          congrArg (simplicialJoinBifunctor.map (𝟙 A ×ₘ l i) ≫ ·) P.w_left
      w_right := by
        simpa only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id, Limits.Sigma.ι_map, k, l, J] using
          congrArg (simplicialJoinBifunctor.map (𝟙 B ×ₘ k i) ≫ ·) P.w_right }
  have hlift (i) : (Q i).HasLift := by
    apply (HigherAlgebra.MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift
      (j i) (F i) p).1 (h i) m (Q i)
    change simplicialJoinInr A (L i) ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ l i) ≫ P.left = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hP,
      Limits.Sigma.ι_comp_desc]
  choose b hb₁ hb₂ hb₃ using hlift
  have hb (i) : simplicialJoinInl B (L i) ≫ b i = simplicialJoinInl B (∐ K) ≫ P.right := by
    have w := congrArg (simplicialJoinInl B (K i) ≫ ·) (hb₂ i)
    simpa only [Q, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] using w
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ :=
    existsUnique_joinCofan l (coproductIsCoproduct L) _ b hb
  have hleft : s ≫ simplicialJoinInl B (∐ K) ≫ P.right =
      simplicialJoinInl A (∐ L) ≫ P.left := by
    have H := congrArg (simplicialJoinInl A (∐ K) ≫ ·) P.w
    change simplicialJoinInl A (∐ K) ≫ simplicialJoinBifunctor.map (s ×ₘ 𝟙 (∐ K)) ≫ P.right =
      simplicialJoinInl A (∐ K) ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ J) ≫ P.left at H
    rwa [reassoc_of% (simplicialJoinInl_naturality s (𝟙 (∐ K))),
      reassoc_of% (simplicialJoinInl_naturality (𝟙 A) J)] at H
  refine ⟨g, ?_, ?_, ?_⟩
  · apply joinCofan_hom_ext l (coproductIsCoproduct L)
    · change simplicialJoinInl A (∐ L) ≫ simplicialJoinBifunctor.map (s ×ₘ 𝟙 (∐ L)) ≫ g = _
      rw [reassoc_of% (simplicialJoinInl_naturality s (𝟙 (∐ L))), hg₀, hleft]
    · intro i
      change simplicialJoinBifunctor.map (𝟙 A ×ₘ l i) ≫
        simplicialJoinBifunctor.map (s ×ₘ 𝟙 (∐ L)) ≫ g = _
      have H : simplicialJoinBifunctor.map (𝟙 A ×ₘ l i) ≫
          simplicialJoinBifunctor.map (s ×ₘ 𝟙 (∐ L)) =
          simplicialJoinBifunctor.map (s ×ₘ 𝟙 (L i)) ≫
            simplicialJoinBifunctor.map (𝟙 B ×ₘ l i) := by
        simp only [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      rw [reassoc_of% H, hg, hb₁]
  · apply joinCofan_hom_ext k (coproductIsCoproduct K)
    · change simplicialJoinInl B (∐ K) ≫ simplicialJoinBifunctor.map (𝟙 B ×ₘ J) ≫ g = _
      rw [reassoc_of% (simplicialJoinInl_naturality (𝟙 B) J), hg₀]
    · intro i
      change simplicialJoinBifunctor.map (𝟙 B ×ₘ k i) ≫
        simplicialJoinBifunctor.map (𝟙 B ×ₘ J) ≫ g = _
      have H : simplicialJoinBifunctor.map (𝟙 B ×ₘ k i) ≫
          simplicialJoinBifunctor.map (𝟙 B ×ₘ J) =
          simplicialJoinBifunctor.map (𝟙 B ×ₘ j i) ≫
            simplicialJoinBifunctor.map (𝟙 B ×ₘ l i) := by
        simp only [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, k, l, J,
          Limits.Sigma.ι_map]
      rw [reassoc_of% H, hg, hb₂]
  · apply joinCofan_hom_ext l (coproductIsCoproduct L)
    · rw [← Category.assoc, hg₀, Category.assoc]
      have H := congrArg (simplicialJoinInl B (∐ K) ≫ ·) P.w_right.symm
      change _ = simplicialJoinInl B (∐ K) ≫ simplicialJoinBifunctor.map (𝟙 B ×ₘ J) ≫
        P.base at H
      rwa [reassoc_of% (simplicialJoinInl_naturality (𝟙 B) J)] at H
    · intro i
      rw [← Category.assoc, hg, hb₃]

private theorem exists_coneExtension {K L X S : SSet.{u}} (j : K ⟶ L) (F : L ⟶ X) (p : X ⟶ S)
    (h : trivialKanFibrations (simplicialOvercategoryRelativeComparison j F p))
    (a : simplicialLeftCone K ⟶ X) (b : simplicialLeftCone L ⟶ S)
    (ha : simplicialLeftConeDiagram.app K ≫ a = j ≫ F)
    (hb : simplicialLeftConeDiagram.app L ≫ b = F ≫ p)
    (hab : a ≫ p = simplicialLeftConeFunctor.map j ≫ b) :
    ∃ c : simplicialLeftCone L ⟶ X,
      simplicialLeftConeDiagram.app L ≫ c = F ∧ c ≫ p = b ∧
      simplicialLeftConeFunctor.map j ≫ c = a := by
  let a' := (simplicialOvercategoryHomEquiv (j ≫ F) Δ[0]).symm ⟨a, ha⟩
  let b' := (simplicialOvercategoryHomEquiv (F ≫ p) Δ[0]).symm ⟨b, hb⟩
  let u := simplicialOvercategoryRelativeComparison j F p
  have hw : a' ≫ simplicialOvercategoryChange (r := j ≫ F ≫ p) (j ≫ F) (𝟙 K) p (by simp) =
      b' ≫ simplicialOvercategoryRestrict (p := F ≫ p) (r := j ≫ F ≫ p) j rfl := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [a', b', Equiv.apply_symm_apply]
    exact hab
  let w : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialOvercategory j F p := pullback.lift a' b' hw
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations h
  let t := w ≫ v
  have ht : t ≫ u = w := by rw [Category.assoc, hv, Category.comp_id]
  have hta : t ≫ simplicialOvercategoryRestrict (p := F) (r := j ≫ F) j rfl = a' := by
    rw [← simplicialOvercategoryRelativeComparison_fst, ← Category.assoc, ht, pullback.lift_fst]
  have htb : t ≫ simplicialOvercategoryPostcomp F p = b' := by
    rw [← simplicialOvercategoryRelativeComparison_snd, ← Category.assoc, ht, pullback.lift_snd]
  refine ⟨(simplicialOvercategoryHomEquiv F Δ[0] t).val,
    (simplicialOvercategoryHomEquiv F Δ[0] t).property, ?_, ?_⟩
  · have H := congrArg (fun g ↦ (simplicialOvercategoryHomEquiv (F ≫ p) Δ[0] g).val) htb
    change _ = _ at H
    rw [show simplicialOvercategoryPostcomp F p =
      simplicialOvercategoryChange F (𝟙 L) p (Category.id_comp _) from rfl,
      simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at H
    simp only [b', Equiv.apply_symm_apply] at H
    exact H
  · have H := congrArg (fun g ↦ (simplicialOvercategoryHomEquiv (j ≫ F) Δ[0] g).val) hta
    rw [simplicialOvercategoryHomEquiv_restrict] at H
    simp only [a', Equiv.apply_symm_apply] at H
    exact H

private theorem overComparison_iff_op {K L X S : SSet.{u}} (j : K ⟶ L) (F : L ⟶ X) (p : X ⟶ S) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison j F p) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison
        (opFunctor.map j) (opFunctor.map F) (opFunctor.map p)) := by
  open LeanFormalizations.Quasicategories in
  let O := SSet.opFunctor.{u}
  let η (T : SSet.{u}) : T.op.op ≅ T := opFunctorCompOpFunctorIso.app T
  have hη {T U : SSet.{u}} (g : T ⟶ U) : O.map (O.map g) ≫ (η U).hom = (η T).hom ≫ g :=
    opFunctorCompOpFunctorIso.hom.naturality g
  let e₁ := LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfReindex
    (η K).hom (η L).hom (O.map (O.map j)) j (hη j).symm
    (O.map (O.map F)) (F ≫ (η X).inv)
    (by rw [← Category.assoc, ← hη F, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (O.map (O.map p))
  let e₂ := LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfAmbient
    j (η X) (η S) (F ≫ (η X).inv) F (O.map (O.map p)) p
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) (hη p)
  rw [trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared,
    trivialKanFibrations_eq_rlp_monomorphisms]
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (simplicialOvercategoryRelativeComparisonIsoShared j F p ≪≫ e₂.symm ≪≫ e₁)).trans
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_relativeComparison_op_iff
        (O.map j) (O.map F) (O.map p)).symm

/-- The relative cone comparison transports the universal property without
changing the prescribed base cone. -/
private theorem isRelativeLimitDiagram_iff_of_overComparison {K L X S : SSet.{u}}
    [S.Quasicategory] (j : K ⟶ L) [Mono j] (p : X ⟶ S) (c : simplicialLeftCone L ⟶ X)
    (h : trivialKanFibrations
      (simplicialOvercategoryRelativeComparison j (simplicialLeftConeDiagram.app L ≫ c) p)) :
    IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map j ≫ c) := by
  let : S.op.Quasicategory := quasicategory_op
  let : Mono (opFunctor.map j) := inferInstanceAs (Mono (opEquivalence.functor.map j))
  let F := simplicialLeftConeDiagram.app L ≫ c
  have hs : simplicialJoinInl L.op Δ[0] ≫ oppositeLimitConeDiagram c = opFunctor.map F :=
    oppositeLimitConeDiagram_diagram c
  have h' := (overComparison_iff_op j F p).1 h
  rw [HigherAlgebra.Quasicategory.isRelativeLimitDiagram_iff_op,
    HigherAlgebra.Quasicategory.isRelativeLimitDiagram_iff_op,
    HigherAlgebra.Quasicategory.oppositeLimitConeDiagram_map_comp]
  exact PointwiseKanExtension.isRelativeColimit_iff_of_trivialKanFibrations_comparison
    (opFunctor.map j) (opFunctor.map F) (opFunctor.map p) h' _ hs

/-- Restricting cones along a cofinal monomorphism gives a trivial relative
comparison. Both absolute restrictions are categorical equivalences by HTT 4.1.1.8. -/
private theorem overComparison_of_leftCofinal {K L X S : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (j : K ⟶ L) [Mono j]
    (hj : IsLeftCofinal j) (F : L ⟶ X) (p : X ⟶ S) [InnerFibration p] :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison j F p) := by
  let : X.op.Quasicategory := quasicategory_op
  let : S.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := HigherAlgebra.Quasicategory.innerFibration_op p
  let v := opFunctor.map j
  let : Mono v := inferInstanceAs (Mono (opEquivalence.functor.map j))
  let G := opFunctor.map F
  let q := opFunctor.map p
  let u := simplicialUndercategoryRelativeComparison v G q
  let b := simplicialUndercategoryChange (r := v ≫ G ≫ q) (G ≫ q) v (𝟙 S.op) (by simp)
  have hc := (isLeftCofinal_iff_isCofinal_opFunctor j).1 hj
  have hb : trivialKanFibrations b := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨categoricalFibrations_restrict v G q,
      hc.categoricalEquivalences_simplicialUndercategoryRestrict _⟩
  apply (overComparison_iff_op j F p).2
  apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    v G q).2
  let a := simplicialUndercategoryChange (r := v ≫ G ≫ q) (v ≫ G) (𝟙 K.op) q (by simp)
  have hfst : trivialKanFibrations (pullback.fst a b) := trivialKanFibrations.pullback_fst _ _ hb
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hfst
  have he := (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hfst).categoricalEquivalences
  apply categoricalEquivalences.of_postcomp u (pullback.fst a b) he
  rw [simplicialUndercategoryRelativeComparison_fst]
  exact hc.categoricalEquivalences_simplicialUndercategoryRestrict G

/-- The overcategory comparison in the dual of HTT 4.3.2.7, with the original
full inclusion and the strict base of the right Kan extension. -/
private theorem overComparison_of_rightKan {B X S : SSet.{u}}
    [B.Quasicategory] [X.Quasicategory] [S.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {p : X ⟶ S} [InnerFibration p]
    {F : B ⟶ X} {G : B ⟶ S} {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ X}
    (h : IsPointwiseRelativeRightKanExtension P F₀ p G F) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison (fullSubcategory B P).ι F p) := by
  let : B.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : S.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := HigherAlgebra.Quasicategory.innerFibration_op p
  let e := (fullSubcategoryOppositeIso P).symm
  let j := (fullSubcategory B.op (oppositeObjectProperty P)).ι
  let k := opFunctor.map (fullSubcategory B P).ι
  let : Mono k := inferInstanceAs (Mono (opEquivalence.functor.map _))
  let F' := opFunctor.map F
  let p' := opFunctor.map p
  have hleft := (isPointwiseRelativeRightKanExtension_iff_opposite P F₀ p G F).1 h
  have hj := trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension hleft
  have he : IsRightAnodyne e.hom := fun _ _ _ _ ↦ inferInstance
  have hi : IsRightAnodyne (𝟙 B.op) := fun _ _ _ _ ↦ inferInstance
  have hs : j ≫ 𝟙 B.op = e.hom ≫ k := by
    dsimp only [k]
    rw [Category.comp_id, ← fullSubcategoryOppositeIso_hom_ι]
    exact (Iso.inv_hom_id_assoc (fullSubcategoryOppositeIso P) _).symm
  apply (overComparison_iff_op (fullSubcategory B P).ι F p).2
  refine (trivialKanFibrations_relativeComparison_iff_of_rightAnodyne_square
    j k e.hom he (𝟙 B.op) hi hs F' p').1 ?_
  rw [Category.id_comp]
  exact hj

private theorem leftAnodyneExtensions_coproduct {I : Type u} {K L : I → SSet.{u}}
    (j : ∀ i, K i ⟶ L i) (h : ∀ i, leftAnodyneExtensions (j i)) :
    leftAnodyneExtensions (Limits.Sigma.map j) := by
  intro X S p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  have s (i) : CommSq (Limits.Sigma.ι K i ≫ a) (j i) p (Limits.Sigma.ι L i ≫ b) := by
    refine ⟨?_⟩
    rw [Category.assoc, sq.w, ← Category.assoc, Limits.Sigma.ι_map, Category.assoc]
  have H (i) : ∃ l : L i ⟶ X,
      j i ≫ l = Limits.Sigma.ι K i ≫ a ∧ l ≫ p = Limits.Sigma.ι L i ≫ b := by
    let := (h i p hp).sq_hasLift (s i)
    exact ⟨(s i).lift, (s i).fac_left, (s i).fac_right⟩
  choose l h₁ h₂ using H
  refine CommSq.HasLift.mk' ⟨Limits.Sigma.desc l, ?_, ?_⟩
  · apply Limits.Sigma.hom_ext
    intro i
    rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_comp_desc, h₁]
  · apply Limits.Sigma.hom_ext
    intro i
    rw [Limits.Sigma.ι_comp_desc_assoc, h₂]

section Outer

open UnaryInertComponent

variable (c : O _⦋0⦌) (N : FinitePointed.{u})
  (hc : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ N)

private abbrev outerPoint : (Δ[0] : SSet.{u}) ⟶ O := SSet.const c

private abbrev outerIndex : SSet.{u} := unaryInertComma p f (outerPoint c)

private abbrev outerArity :
    outerIndex p f c ⟶ simplicialUndercategory (outerPoint c ≫ p) :=
  unaryInertCommaToUnder p f (outerPoint c) ≫ simplicialUndercategoryPostcomp (outerPoint c) p

private abbrev projectionEdge (i : ULift.{u} (Fin N.arity)) :
    (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge (FinitePointed.ρ N i)

private theorem constant_projection_cone {K : SSet.{u}} (i : ULift.{u} (Fin N.arity)) :
    (simplicialUndercategoryHomEquiv (outerPoint c ≫ p) K
      (SSet.const (projectionVertex p c N hc i))).val = edgeCone (projectionEdge N i) K := by
  let a : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  let b : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (outerPoint c ≫ p) :=
    SSet.const (projectionVertex p c N hc i)
  rw [← show a ≫ b = SSet.const (projectionVertex p c N hc i) from SSet.comp_const _ _,
    simplicialUndercategoryHomEquiv_naturality, ← map_comp_edgeCone _ a]
  refine congrArg (simplicialLeftConeFunctor.map a ≫ ·) ?_
  rw [show b = SSet.yonedaEquiv.symm (projectionVertex p c N hc i) from
    (SSet.yonedaEquiv_symm_zero _).symm, ← simplicialUndercategoryVertexEquiv_apply_val,
    projectionVertex, UnaryInertComponent.vertex, Equiv.apply_symm_apply]
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0
  change J.hom ≫ projectionEdge N i = _
  apply (cancel_epi J.inv).1
  rw [Iso.inv_hom_id_assoc]
  exact (joinStdIso_inv_comp_edgeCone _).symm

/-- Every simplex of the unary inert comma lies over exactly one projection
of the arity of the original source. The base simplex is constant there. -/
private theorem existsUnique_outerProjection [O.Quasicategory] (n : ℕ)
    (a : (Δ[n] : SSet.{u}) ⟶ outerIndex p f c) :
    ∃! i, a ≫ outerArity p f c = SSet.const (projectionVertex p c N hc i) := by
  let x := outerPoint c
  let h := unaryInertCommaToUnder p f x
  let D : simplicialLeftCone (Δ[n] : SSet.{u}) ⟶ O :=
    (simplicialUndercategoryHomEquiv x Δ[n] (a ≫ h)).val
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0
  let e : (Δ[1] : SSet.{u}) ⟶ O := J.inv ≫ simplicialLeftConeFunctor.map v ≫ D
  have he : IsInertEdge p e := by
    have H := inertProj p f x (SSet.yonedaEquiv (v ≫ a))
    change IsInertEdge p (J.inv ≫
      (simplicialUndercategoryVertexEquiv x (h.app (op ⦋0⦌) (SSet.yonedaEquiv (v ≫ a)))).val) at H
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryVertexEquiv_apply_val,
      Equiv.symm_apply_apply, Category.assoc, simplicialUndercategoryHomEquiv_naturality] at H
    exact H
  have htip : simplicialLeftConePoint.app (Δ[n] : SSet.{u}) ≫ D ≫ p = SSet.const (nerveVertex N) := by
    have hD : simplicialLeftConePoint.app (Δ[n] : SSet.{u}) ≫ D = x :=
      (simplicialUndercategoryHomEquiv x Δ[n] (a ≫ h)).property
    rw [reassoc_of% hD]
    exact (SSet.const_comp c p).trans (congrArg SSet.const hc)
  have hdiag : simplicialLeftConeDiagram.app (Δ[n] : SSet.{u}) ≫ D ≫ p =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    have hD : simplicialLeftConeDiagram.app (Δ[n] : SSet.{u}) ≫ D =
        (a ≫ h) ≫ simplicialUndercategoryProjection x :=
      (simplicialUndercategoryProjection_homEquiv x (a ≫ h)).symm
    calc
      _ = (a ≫ h) ≫ simplicialUndercategoryProjection x ≫ p := by
        simpa only [Category.assoc] using congrArg (· ≫ p) hD
      _ = a ≫ (unaryInertCommaToSource p f x ≫ f ≫ p) := by
        simpa only [h, Category.assoc] using
          congrArg (fun g ↦ a ≫ g ≫ p) (squareProj p f x).symm
      _ = _ := by rw [unitProj p f x, SSet.comp_const]
  have he₁ : stdSimplex.δ 1 ≫ e ≫ p = SSet.const (nerveVertex N) := by
    have hJ : stdSimplex.δ 1 ≫ J.inv = simplicialLeftConePoint.app _ :=
      (Iso.comp_inv_eq _).2 LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
    dsimp only [e]
    simp only [Category.assoc]
    rw [reassoc_of% hJ, ← simplicialLeftConePoint.naturality_assoc]
    exact htip
  have he₀ : stdSimplex.δ 0 ≫ e ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    have hJ : stdSimplex.δ 0 ≫ J.inv = simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) :=
      (Iso.comp_inv_eq _).2 LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
    dsimp only [e]
    simp only [Category.assoc]
    rw [reassoc_of% hJ, ← simplicialLeftConeDiagram.naturality_assoc]
    exact (congrArg (v ≫ ·) hdiag).trans (SSet.comp_const _ _)
  obtain ⟨i, hi⟩ := exists_eq_nerveEdge_ρ he.1 he₁ he₀
  have hfirst (j : ULift.{u} (Fin N.arity)) :
      J.inv ≫ simplicialLeftConeFunctor.map v ≫ edgeCone (projectionEdge N j) Δ[n] =
        projectionEdge N j := by
    rw [map_comp_edgeCone]
    exact joinStdIso_inv_comp_edgeCone _
  have hcone : D ≫ p = edgeCone (projectionEdge N i) Δ[n] := by
    apply cone_hom_ext
    · rw [hdiag, diagram_comp_edgeCone, projectionEdge, δ_zero_nerveEdge, SSet.comp_const]
    · apply (cancel_epi J.inv).1
      simpa only [e, Category.assoc] using hi.trans (hfirst i).symm
  have har : (simplicialUndercategoryHomEquiv (x ≫ p) Δ[n]
      (a ≫ outerArity p f c)).val = D ≫ p := by
    rw [outerArity, ← Category.assoc, show simplicialUndercategoryPostcomp x p =
        simplicialUndercategoryChange x (𝟙 _) p (Category.id_comp _) from rfl,
      simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl
  refine ⟨i, (simplicialUndercategoryHomEquiv _ _).injective (Subtype.ext ?_), ?_⟩
  · rw [har, constant_projection_cone, hcone]
  · intro j hj
    apply ρ_injective N
    apply nerveEdge_injective
    have h := congrArg (fun b ↦ (simplicialUndercategoryHomEquiv (x ≫ p) Δ[n] b).val) hj
    rw [har, constant_projection_cone] at h
    have h' := congrArg (J.inv ≫ simplicialLeftConeFunctor.map v ≫ ·) h
    rw [hfirst] at h'
    exact h'.symm.trans hi

private abbrev componentUnder (i : ULift.{u} (Fin N.arity)) :
    Component p f c N hc i ⟶ simplicialUndercategory (outerPoint c) :=
  pullback.snd f (target p (outerPoint c) (projectionVertex p c N hc i)) ≫
    pullback.fst _ _ ≫ (fullSubcategory _ (inert p (outerPoint c))).ι

private theorem componentUnder_projection (i : ULift.{u} (Fin N.arity)) :
    componentUnder p f c N hc i ≫ simplicialUndercategoryProjection (outerPoint c) =
      forget p f c N hc i ≫ f := by
  simpa (config := { congrConsts := false }) only
    [componentUnder, target, inertTarget, Category.assoc] using
    (pullback.condition (f := f)
      (g := target p (outerPoint c) (projectionVertex p c N hc i))).symm

private theorem componentHom_ext (i : ULift.{u} (Fin N.arity)) {T : SSet.{u}}
    {a b : T ⟶ Component p f c N hc i}
    (h₁ : a ≫ forget p f c N hc i = b ≫ forget p f c N hc i)
    (h₂ : a ≫ componentUnder p f c N hc i = b ≫ componentUnder p f c N hc i) :
    a = b := by
  apply pullback.hom_ext h₁
  apply pullback.hom_ext
  · apply (cancel_mono (fullSubcategory _ (inert p (outerPoint c))).ι).1
    simpa (config := { congrConsts := false }) only [componentUnder, Category.assoc] using h₂
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_componentInclusion [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    ∃ m : Component p f c N hc i ⟶ outerIndex p f c,
      m ≫ unaryInertCommaToSource p f (outerPoint c) = forget p f c N hc i ∧
      m ≫ unaryInertCommaToUnder p f (outerPoint c) = componentUnder p f c N hc i := by
  refine assembleUnit p f (outerPoint c) _ _
    (componentUnder_projection p f c N hc i).symm (forget_comp p f c N hc i) ?_
  intro v
  let b := (pullback.snd f (target p (outerPoint c) (projectionVertex p c N hc i)) ≫
    pullback.fst _ _).app (op ⦋0⦌) v
  have h := (mem_fullSubcategory_obj_zero (inert p (outerPoint c)) b.val).1 b.property
  exact h

private abbrev componentInclusion [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    Component p f c N hc i ⟶ outerIndex p f c :=
  (exists_componentInclusion p f c N hc i).choose

private theorem componentInclusion_source [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    componentInclusion p f c N hc i ≫ unaryInertCommaToSource p f (outerPoint c) =
      forget p f c N hc i :=
  (exists_componentInclusion p f c N hc i).choose_spec.1

private theorem componentInclusion_under [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    componentInclusion p f c N hc i ≫ unaryInertCommaToUnder p f (outerPoint c) =
      componentUnder p f c N hc i :=
  (exists_componentInclusion p f c N hc i).choose_spec.2

private theorem componentInclusion_arity [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    componentInclusion p f c N hc i ≫ outerArity p f c =
      SSet.const (projectionVertex p c N hc i) := by
  calc
    _ = componentUnder p f c N hc i ≫ simplicialUndercategoryPostcomp (outerPoint c) p := by
      simpa only [outerArity, Category.assoc] using
        congrArg (· ≫ simplicialUndercategoryPostcomp (outerPoint c) p)
          (componentInclusion_under p f c N hc i)
    _ = SSet.const (projectionVertex p c N hc i) := by
      change (pullback.snd _ _ ≫ pullback.fst _ _) ≫ arityMap p (outerPoint c) = _
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

/-- The component supplied by the unary-limit provider is the strict fiber
of the full unary index over the indicated projection. -/
private theorem isPullback_componentInclusion [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    IsPullback (componentInclusion p f c N hc i) (stdSimplex.isTerminalObj₀.from _)
      (outerArity p f c) (SSet.const (projectionVertex p c N hc i)) := by
  let x := outerPoint c
  let d := projectionVertex p c N hc i
  let k := componentInclusion p f c N hc i
  let ks := componentInclusion_source p f c N hc i
  let ku := componentInclusion_under p f c N hc i
  refine IsPullback.mk' ((componentInclusion_arity p f c N hc i).trans (SSet.comp_const _ _).symm)
    (fun T a b hh _ ↦ ?_) fun T a b hab ↦ ?_
  · apply componentHom_ext p f c N hc i
    · have h := congrArg (· ≫ unaryInertCommaToSource p f (outerPoint c)) hh
      rw [Category.assoc a, Category.assoc b, ks] at h
      exact h
    · have h := congrArg (· ≫ unaryInertCommaToUnder p f (outerPoint c)) hh
      rw [Category.assoc a, Category.assoc b, ku] at h
      exact h
  · let w := a ≫ unaryInertCommaToUnder p f x
    have hw : Subcomplex.range w ≤ fullSubcategory _ (inert p x) := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have h := inertProj p f x (a.app (op ⦋0⦌) v)
      exact h
    let l := Subcomplex.lift w hw
    have hl : l ≫ (fullSubcategory _ (inert p x)).ι = w := Subcomplex.lift_ι _ _
    let m : T ⟶ Family p x d := pullback.lift l b (by
      calc
        _ = w ≫ simplicialUndercategoryPostcomp x p := by rw [arityMap, reassoc_of% hl]
        _ = _ := by
          simpa (config := { congrConsts := false }) only [outerArity, w, x, d, Category.assoc] using hab)
    have hm : m ≫ pullback.fst _ _ = l := pullback.lift_fst _ _ _
    let t : T ⟶ Component p f c N hc i := pullback.lift
      (a ≫ unaryInertCommaToSource p f x) m (by
        rw [target, ← Category.assoc m, hm, inertTarget, reassoc_of% hl]
        simpa only [w, Category.assoc] using congrArg (a ≫ ·) (squareProj p f x))
    refine ⟨t, unitExt p f x ?_ ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · rw [Category.assoc, ks]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, ku]
      change t ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ (fullSubcategory _ (inert p x)).ι = w
      rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, hl]

private theorem component_baseCone [O.Quasicategory] (i : ULift.{u} (Fin N.arity)) :
    simplicialLeftConeFunctor.map (componentInclusion p f c N hc i) ≫
      (simplicialUndercategoryHomEquiv (outerPoint c ≫ p) _
        (outerArity p f c)).val =
      edgeCone (projectionEdge N i) (Component p f c N hc i) := by
  refine (simplicialUndercategoryHomEquiv_naturality (outerPoint c ≫ p)
    (componentInclusion p f c N hc i) (outerArity p f c)).symm.trans ?_
  rw [componentInclusion_arity]
  exact constant_projection_cone p c N hc i

/-- The outer index is the coproduct of the original projection components.
The characterization is degreewise and includes the empty projection family. -/
private theorem outerIndex_isCoproduct [O.Quasicategory] :
    Nonempty (IsColimit (Cofan.mk (outerIndex p f c) (componentInclusion p f c N hc))) := by
  let K := Component p f c N hc
  let k := componentInclusion p f c N hc
  refine ⟨evaluationJointlyReflectsColimits _ fun d ↦ ?_⟩
  refine (isColimitMapCoconeCofanMkEquiv ((evaluation _ (Type u)).obj d) K k).symm ?_
  obtain ⟨⟨n⟩⟩ := d
  refine ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2 ?_).some
  change Function.Bijective (fun w : Σ i, (K i) _⦋n⦌ ↦ (k w.1).app (op ⦋n⦌) w.2)
  have over (i : ULift.{u} (Fin N.arity)) (w : (K i) _⦋n⦌) :
      SSet.yonedaEquiv.symm ((k i).app (op ⦋n⦌) w) ≫ outerArity p f c =
        SSet.const (projectionVertex p c N hc i) := by
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc,
      componentInclusion_arity, SSet.comp_const]
  constructor
  · rintro ⟨i, w⟩ ⟨j, v⟩ hv
    change (k i).app (op ⦋n⦌) w = (k j).app (op ⦋n⦌) v at hv
    let a := SSet.yonedaEquiv.symm ((k i).app (op ⦋n⦌) w)
    obtain ⟨m, -, hm⟩ := existsUnique_outerProjection p f c N hc n a
    have hj : a ≫ outerArity p f c = SSet.const (projectionVertex p c N hc j) := by
      dsimp only [a]
      rw [hv]
      exact over j v
    have hr : i = j := (hm i (over i w)).trans (hm j hj).symm
    subst j
    have h' : SSet.yonedaEquiv.symm w ≫ k i = SSet.yonedaEquiv.symm v ≫ k i := by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv]
    exact congrArg (Sigma.mk i) (SSet.yonedaEquiv.symm.injective
      ((isPullback_componentInclusion p f c N hc i).hom_ext h'
        (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  · intro w
    let a : (Δ[n] : SSet.{u}) ⟶ outerIndex p f c := SSet.yonedaEquiv.symm w
    obtain ⟨i, hi, -⟩ := existsUnique_outerProjection p f c N hc n a
    let sq := isPullback_componentInclusion p f c N hc i
    let b : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    let e := sq.lift a b (hi.trans (SSet.comp_const _ _).symm)
    refine ⟨⟨i, SSet.yonedaEquiv e⟩, ?_⟩
    change (k i).app (op ⦋n⦌) (SSet.yonedaEquiv e) = w
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]

private theorem exists_initial_component [O.Quasicategory] (hp : HasInertLifts p)
    (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    (i : ULift.{u} (Fin N.arity)) :
    ∃ b, LeanFormalizations.Quasicategories.IsInitial (Component p f c N hc i) b := by
  let x := outerPoint c
  let d := projectionVertex p c N hc i
  let a := projectionEdge N i
  obtain ⟨_, e, he₀⟩ := hp N _ (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) c hc
  let e' := SSet.yonedaEquiv.symm e.edge
  have hs : stdSimplex.δ 1 ≫ e' = x :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hbase : e' ≫ p = a := (symm_edge_comp_eq_nerveEdge_iff e _).2 he₀.1
  obtain ⟨b, hb⟩ := exists_initial p x d e' hs
    ⟨⟨_, _, _, hbase, FinitePointed.isInert_ρ N i⟩, he₀.2⟩ (vertex_map p x e' hs _ hbase)
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (nerveVertex (FinitePointed.obj 1))
  have ht := target_over p x d (vertex_target p x _ (δ_zero_nerveEdge (FinitePointed.ρ N i)))
  let k : Family p x d ⟶ pullback p t := pullback.lift (target p x d)
    (stdSimplex.isTerminalObj₀.from _) (ht.trans (SSet.comp_const _ _).symm)
  have hk : k ≫ pullback.fst p t = target p x d := pullback.lift_fst _ _ _
  let sq := IsPullback.of_hasPullback f (target p x d)
  let bc := isPullback_baseChangeMap (show f ≫ p = f ≫ p from rfl) t
  let l := bc.lift (pullback.fst f (target p x d)) (pullback.snd f (target p x d) ≫ k)
    (sq.w.trans (by rw [Category.assoc, hk]))
  have pb : IsPullback l (pullback.snd f (target p x d))
      (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) k := by
    apply IsPullback.of_right ?_ (bc.lift_snd _ _ _) bc
    rw [bc.lift_fst, hk]
    exact sq
  have h := trivialKanFibrations.of_isPullback pb (trivialKanFibrations_unaryFiberMap hf he)
  exact (exists_isInitial_iff_of_trivialKanFibrations h).2 ⟨b, hb⟩

/-- In the equivalence case the cone at an initial object of the component
computes its relative limit over the constant unary diagram. -/
private theorem exists_relativeLimit_component_of_initial [Y.Quasicategory]
    (hA : A ≫ q = f ≫ p) (i : ULift.{u} (Fin N.arity))
    (b : (Component p f c N hc i) _⦋0⦌)
    (hb : LeanFormalizations.Quasicategories.IsInitial (Component p f c N hc i) b) :
    ∃ L : simplicialLeftCone (Component p f c N hc i) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = forget p f c N hc i ≫ A ∧
      L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧ IsRelativeLimitDiagram q L ∧
      simplicialLeftConeFunctor.map (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) ≫ L =
        SSet.const ((forget p f c N hc i ≫ A).app (op ⦋0⦌) b) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let K := Component p f c N hc i
  let F := forget p f c N hc i ≫ A
  let y := F.app (op ⦋0⦌) b
  let a : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
  let t : simplicialLeftCone K ⟶ FinitePointed.nerve.{u} :=
    SSet.const (nerveVertex (FinitePointed.obj 1))
  have hF : F ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    dsimp only [F]
    rw [Category.assoc, hA, forget_comp]
  have hy : q.app (op ⦋0⦌) y = nerveVertex (FinitePointed.obj 1) :=
    congrArg (fun m : K ⟶ FinitePointed.nerve.{u} ↦ m.app (op ⦋0⦌) b) hF
  obtain ⟨L, hL, hdiag, hover⟩ := exists_leftCone_extension q hb.leftAnodyneExtensions_point a F t
    (by dsimp only [a]; rw [SSet.comp_const, SSet.const_comp])
    (by dsimp only [a, t]; rw [SSet.const_comp, hy, SSet.comp_const])
    (by dsimp only [t]; rw [hF, SSet.comp_const])
  refine ⟨L, hdiag, hover,
    (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q hb.leftAnodyneExtensions_point L).2 ?_,
    hL⟩
  rw [hL]
  refine isRelativeLimitDiagram_of_comp_eq_const q (isWeaklyContractible_stdSimplex _) _ a
    (by dsimp only [a]; rw [SSet.const_comp, hy]) fun e ↦ ?_
  refine ⟨by dsimp only [a]; rw [SSet.comp_const, SSet.const_comp, hy, SSet.comp_const], ?_⟩
  apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst]
  dsimp only [a]
  rw [SSet.comp_const]
  have := HigherToposTheory.isEquivalenceEdge_const y
  change IsIso (HomotopyCategory.homMk
    (Edge.mk' (SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ Y)))) at this
  simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using
    isCocartesianEdge_of_isIso_homMk q (Edge.mk' (SSet.yonedaEquiv
      (SSet.const y : (Δ[1] : SSet.{u}) ⟶ Y)))

/-- Case (2) uses the original component, the actual unary fiber map and the
locally constant hypothesis on A. Its cone has equivalence edges. -/
private theorem exists_relativeLimit_component_of_locallyConstant [O.Quasicategory] [Y.Quasicategory]
    (hp : HasInertLifts p) (hf : categoricalFibrations f)
    (hk : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hw : simplicialGeometricWeakEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    (hA : A ≫ q = f ≫ p)
    (hl : ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
      e ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (e ≫ A))
    (i : ULift.{u} (Fin N.arity)) :
    ∃ L : simplicialLeftCone (Component p f c N hc i) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = forget p f c N hc i ≫ A ∧
      L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧ IsRelativeLimitDiagram q L ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Component p f c N hc i),
        IsEquivalenceEdge (e ≫ L) :=
  UnaryInertComponent.exists_relativeLimit p f c N hc i hp hf hk hw q A hA hl

private abbrev outerBaseCone :
    simplicialLeftCone (outerIndex p f c) ⟶ FinitePointed.nerve.{u} :=
  (simplicialUndercategoryHomEquiv (outerPoint c ≫ p) _ (outerArity p f c)).val

private theorem conePoint_map {K L X : SSet.{u}} (j : K ⟶ L) (c : simplicialLeftCone L ⟶ X) :
    simplicialLeftConePoint.app K ≫ simplicialLeftConeFunctor.map j ≫ c =
      simplicialLeftConePoint.app L ≫ c :=
  (simplicialLeftConePoint.naturality_assoc j c).symm

private theorem coneDiagram_map {K L X : SSet.{u}} (j : K ⟶ L) (c : simplicialLeftCone L ⟶ X) :
    simplicialLeftConeDiagram.app K ≫ simplicialLeftConeFunctor.map j ≫ c =
      j ≫ simplicialLeftConeDiagram.app L ≫ c :=
  (simplicialLeftConeDiagram.naturality_assoc j c).symm


private abbrev coneLeg {K X : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K)
    (d : simplicialLeftCone K ⟶ X) : (Δ[1] : SSet.{u}) ⟶ X :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialLeftConeFunctor.map a ≫ d

private theorem coneLeg_restrict {K L X : SSet.{u}} (k : K ⟶ L)
    (a : (Δ[0] : SSet.{u}) ⟶ K) (d : simplicialLeftCone L ⟶ X) :
    coneLeg a (simplicialLeftConeFunctor.map k ≫ d) = coneLeg (a ≫ k) d :=
  congrArg (_ ≫ ·) (simplicialLeftConeFunctor.map_comp_assoc a k d).symm

private theorem cocartesian_coneLeg_iff {K X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (d : simplicialLeftCone K ⟶ X) (a : (Δ[1] : SSet.{u}) ⟶ K)
    (ha : IsEquivalenceEdge (a ≫ simplicialLeftConeDiagram.app K ≫ d)) :
    IsCocartesianEdge p (coneLeg (stdSimplex.δ 1 ≫ a) d) ↔
      IsCocartesianEdge p (coneLeg (stdSimplex.δ 0 ≫ a) d) := by
  let τ := (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫ simplicialLeftConeFunctor.map a ≫ d
  have h (i : Fin 2) : stdSimplex.δ i.succ ≫ τ = coneLeg (stdSimplex.δ i ≫ a) d := by
    let e₀ := HigherToposTheory.simplicialJoinStdIso.{u} 0 0
    let e₁ := HigherToposTheory.simplicialJoinStdIso.{u} 0 1
    let δ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ i
    have face : stdSimplex.δ i.succ ≫ e₁.inv = e₀.inv ≫ simplicialLeftConeFunctor.map δ := by
      apply (cancel_epi e₀.hom).1
      let m := simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{u})) δ)
      calc
        _ = (e₀.hom ≫ stdSimplex.δ i.succ) ≫ e₁.inv := (Category.assoc _ _ _).symm
        _ = (m ≫ e₁.hom) ≫ e₁.inv :=
          congrArg (· ≫ e₁.inv) (HigherAlgebra.Operad.joinFaceRight i).symm
        _ = m := (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) e₁.hom_inv_id).trans (Category.comp_id m))
        _ = _ := (e₀.hom_inv_id_assoc m).symm
    calc
      _ = (stdSimplex.δ i.succ ≫ e₁.inv) ≫ simplicialLeftConeFunctor.map a ≫ d :=
        (Category.assoc _ _ _).symm
      _ = (e₀.inv ≫ simplicialLeftConeFunctor.map δ) ≫ simplicialLeftConeFunctor.map a ≫ d :=
        congrArg (· ≫ simplicialLeftConeFunctor.map a ≫ d) face
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (e₀.inv ≫ ·) (simplicialLeftConeFunctor.map_comp_assoc δ a d).symm)
  have h₀ : stdSimplex.δ 0 ≫ τ = a ≫ simplicialLeftConeDiagram.app K ≫ d := by
    dsimp only [τ]
    rw [← HigherAlgebra.Operad.joinRightEdge, Category.assoc, Iso.hom_inv_id_assoc]
    exact coneDiagram_map a d
  let s := SSet.yonedaEquiv τ
  have h₀₁ : X.δ 1 (X.δ 1 s) = X.δ 1 (X.δ 2 s) :=
    (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm
  have h₁₂ : X.δ 1 (X.δ 0 s) = X.δ 0 (X.δ 2 s) :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).symm
  have h₀₂ : X.δ 0 (X.δ 1 s) = X.δ 0 (X.δ 0 s) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl s
  let E := Edge.mk' (X.δ 2 s)
  let G : Edge (X.δ 0 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) := Edge.mk (X.δ 0 s) h₁₂ rfl
  let C : Edge (X.δ 1 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) := Edge.mk (X.δ 1 s) h₀₁ h₀₂
  let t : Edge.CompStruct E G C := Edge.CompStruct.mk s rfl rfl rfl
  have Eface : SSet.yonedaEquiv.symm E.edge = coneLeg (stdSimplex.δ 1 ≫ a) d := by
    change SSet.yonedaEquiv.symm (X.δ 2 (SSet.yonedaEquiv τ)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    exact h 1
  have Gface : SSet.yonedaEquiv.symm G.edge = a ≫ simplicialLeftConeDiagram.app K ≫ d := by
    change SSet.yonedaEquiv.symm (X.δ 0 (SSet.yonedaEquiv τ)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    exact h₀
  have Cface : SSet.yonedaEquiv.symm C.edge = coneLeg (stdSimplex.δ 0 ≫ a) d := by
    change SSet.yonedaEquiv.symm (X.δ 1 (SSet.yonedaEquiv τ)) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    exact h 0
  have : IsIso (SSet.HomotopyCategory.homMk G) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff G).1 (Gface.symm ▸ ha)
  rw [← Eface, ← Cface]
  exact ⟨fun hE ↦ (isCocartesianEdge_iff_of_compStruct t hE).1
    (isCocartesianEdge_of_isIso_homMk p G), isCocartesianEdge_first t⟩

private theorem coneLeg_source {K X : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K)
    (d : simplicialLeftCone K ⟶ X) :
    stdSimplex.δ 1 ≫ coneLeg a d = simplicialLeftConePoint.app K ≫ d := by
  have h : stdSimplex.δ 1 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialLeftConePoint.app (Δ[0] : SSet.{u}) := by
    let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have w : simplicialLeftConePoint.app (Δ[0] : SSet.{u}) ≫ e.hom = stdSimplex.δ 1 :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u}
    exact (congrArg (· ≫ e.inv) w.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ simplicialLeftConeFunctor.map a ≫ d) h).trans (conePoint_map a d))

private theorem coneLeg_target {K X : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K)
    (d : simplicialLeftCone K ⟶ X) :
    stdSimplex.δ 0 ≫ coneLeg a d = a ≫ simplicialLeftConeDiagram.app K ≫ d := by
  have h : stdSimplex.δ 0 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) := by
    let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have w : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ e.hom = stdSimplex.δ 0 :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u}
    exact (congrArg (· ≫ e.inv) w.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ simplicialLeftConeFunctor.map a ≫ d) h).trans (coneDiagram_map a d))

private theorem coneLeg_postcomp {K X W : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K)
    (d : simplicialLeftCone K ⟶ X) (g : X ⟶ W) : coneLeg a d ≫ g = coneLeg a (d ≫ g) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

private theorem isRelativeLimitDiagram_iff_projectionLegs [Y.Quasicategory]
    (hq : IsInfinityOperad q) {N : FinitePointed.{u}}
    (P : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ Y)
    (hP : P ≫ q = inertCone N) :
    IsRelativeLimitDiagram q P ↔ ∀ i, IsInertEdge q (discreteConeLeg i ≫ P) := by
  refine ⟨fun h i ↦ isInertEdge_of_isRelativeLimitDiagram hq hP h i, ?_⟩
  intro h
  let y := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ P)
  have hy : simplicialLeftConePoint.app _ ≫ P = SSet.const y :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hbase : q.app (op ⦋0⦌) y = nerveVertex N := by
    dsimp only [y]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hP, point_inertCone]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  exact isRelativeLimitDiagram_projectionCone q hq.2.1 hbase hy
    (fun i ↦ (congrArg (discreteConeLeg i ≫ ·) hP).trans (leg_inertCone N i)) h

set_option maxHeartbeats 600000 in
/-- Assemble the limits of the components over the prescribed base cone.
Adjoin the individual limit points before comparing with their discrete product. -/
private theorem outerRelativeLimit [O.Quasicategory] [Y.Quasicategory]
    (hq : IsInfinityOperad q)
    (L : ∀ i : ULift.{u} (Fin N.arity), simplicialLeftCone (Component p f c N hc i) ⟶ Y)
    (hd : ∀ i, simplicialLeftConeDiagram.app _ ≫ L i = forget p f c N hc i ≫ A)
    (hb : ∀ i, L i ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)))
    (hl : ∀ i, IsRelativeLimitDiagram q (L i)) :
    (∃ B : simplicialLeftCone (outerIndex p f c) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ B = unaryInertCommaToSource p f (outerPoint c) ≫ A ∧
      B ≫ q = outerBaseCone p f c ∧ IsRelativeLimitDiagram q B) ∧
    (∀ (B : simplicialLeftCone (outerIndex p f c) ⟶ Y),
      simplicialLeftConeDiagram.app _ ≫ B = unaryInertCommaToSource p f (outerPoint c) ≫ A →
      B ≫ q = outerBaseCone p f c →
      ∀ a : ∀ i, (Δ[0] : SSet.{u}) ⟶ Component p f c N hc i,
        (∀ i, IsEquivalenceEdge (coneLeg (a i) (L i))) →
        (IsRelativeLimitDiagram q B ↔
          ∀ i, IsInertEdge q (coneLeg (a i ≫ componentInclusion p f c N hc i) B))) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let I := ULift.{u} (Fin N.arity)
  let K := Component p f c N hc
  let K' (i : I) := simplicialLeftCone (K i)
  let K₀ := nerve (Discrete I)
  let k := Limits.Sigma.map (fun i : I ↦ simplicialLeftConeDiagram.app (K i))
  let t : K₀ ⟶ ∐ K' := (discreteNerveIsoCoproduct I).hom ≫
    Limits.Sigma.map (fun i : I ↦ simplicialLeftConePoint.app (K i))
  let D : (∐ K') ⟶ Y := Limits.Sigma.desc L
  let Do := unaryInertCommaToSource p f (outerPoint c) ≫ A
  let j := componentInclusion p f c N hc
  let col := (outerIndex_isCoproduct p f c N hc).some
  let e := (coproductIsCoproduct K).coconePointUniqueUpToIso col
  have he (i : I) : Limits.Sigma.ι K i ≫ e.hom = j i :=
    (coproductIsCoproduct K).comp_coconePointUniqueUpToIso_hom col ⟨i⟩
  have ht (i : I) : discreteVertex i ≫ t =
      simplicialLeftConePoint.app (K i) ≫ Limits.Sigma.ι K' i := by
    have h := discreteNerveIsoCoproduct_inv_comp_ι I i
    have hd' : HigherToposTheory.discreteNerveVertex I i = discreteVertex i := by
      change SSet.yonedaEquiv.symm ((Functor.const _).obj (Discrete.mk i)) =
        (SSet.const (ComposableArrows.mk₀ (Discrete.mk i)) : Δ[0] ⟶ nerve (Discrete I))
      exact (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)).trans
        (SSet.yonedaEquiv_symm_zero _)
    rw [← hd', ← h, Category.assoc]
    change Limits.Sigma.ι _ i ≫ (discreteNerveIsoCoproduct I).inv ≫
      (discreteNerveIsoCoproduct I).hom ≫ Limits.Sigma.map _ = _
    rw [Iso.inv_hom_id_assoc, Limits.Sigma.ι_map]
  have hD : D ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    apply Limits.Sigma.hom_ext
    intro i
    dsimp only [D]
    rw [Limits.Sigma.ι_comp_desc_assoc, hb, SSet.comp_const]
  have hk : k ≫ D = e.hom ≫ Do := by
    apply Limits.Sigma.hom_ext
    intro i
    calc
      _ = simplicialLeftConeDiagram.app (K i) ≫ L i := by
        change Limits.Sigma.ι K i ≫ k ≫ D = _
        dsimp only [k, D]
        rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_comp_desc]
      _ = _ := by
        change _ = Limits.Sigma.ι K i ≫ e.hom ≫ Do
        rw [hd, reassoc_of% (he i)]
        exact ((reassoc_of% (componentInclusion_source p f c N hc i)) A).symm
  obtain ⟨bb, ⟨hb₀, hbᵢ⟩, -⟩ := existsUnique_joinCofan (Limits.Sigma.ι K')
    (coproductIsCoproduct K') (SSet.const (nerveVertex N))
    (fun i ↦ edgeCone (projectionEdge N i) (K' i)) (fun i ↦
      (point_comp_edgeCone _ _).trans (δ_one_nerveEdge _))
  have hbt' : simplicialLeftConePoint.app (∐ K') ≫ bb = SSet.const (nerveVertex N) := hb₀
  have hbl (i : I) : simplicialLeftConeFunctor.map (Limits.Sigma.ι K' i) ≫ bb =
      edgeCone (projectionEdge N i) (K' i) := hbᵢ i
  have hbb : simplicialLeftConeDiagram.app (∐ K') ≫ bb = D ≫ q := by
    rw [hD]
    apply Limits.Sigma.hom_ext
    intro i
    change Limits.Sigma.ι K' i ≫ simplicialLeftConeDiagram.app (∐ K') ≫ bb = _
    rw [← coneDiagram_map (Limits.Sigma.ι K' i) bb, hbl, diagram_comp_edgeCone, projectionEdge,
      δ_zero_nerveEdge, SSet.comp_const, SSet.comp_const]
  have hbk : simplicialLeftConeFunctor.map k ≫ bb =
      simplicialLeftConeFunctor.map e.hom ≫ outerBaseCone p f c := by
    apply joinCofan_hom_ext (Limits.Sigma.ι K) (coproductIsCoproduct K)
    · have htip : simplicialLeftConePoint.app _ ≫ outerBaseCone p f c =
          SSet.const (nerveVertex N) :=
        (simplicialUndercategoryHomEquiv (outerPoint c ≫ p) _ (outerArity p f c)).property.trans
          ((SSet.const_comp c p).trans (congrArg SSet.const hc))
      change simplicialLeftConePoint.app _ ≫ simplicialLeftConeFunctor.map k ≫ bb =
        simplicialLeftConePoint.app _ ≫ simplicialLeftConeFunctor.map e.hom ≫ outerBaseCone p f c
      exact (conePoint_map k bb).trans (hbt'.trans
        (htip.symm.trans (conePoint_map e.hom (outerBaseCone p f c)).symm))
    · intro i
      change simplicialLeftConeFunctor.map (Limits.Sigma.ι K i) ≫
          simplicialLeftConeFunctor.map k ≫ bb =
        simplicialLeftConeFunctor.map (Limits.Sigma.ι K i) ≫
          simplicialLeftConeFunctor.map e.hom ≫ outerBaseCone p f c
      have hki : Limits.Sigma.ι K i ≫ k =
          simplicialLeftConeDiagram.app (K i) ≫ Limits.Sigma.ι K' i := Limits.Sigma.ι_map _ _
      calc
        _ = simplicialLeftConeFunctor.map (Limits.Sigma.ι K i ≫ k) ≫ bb :=
          (simplicialLeftConeFunctor.map_comp_assoc _ _ _).symm
        _ = simplicialLeftConeFunctor.map (simplicialLeftConeDiagram.app (K i)) ≫
            edgeCone (projectionEdge N i) (K' i) := by
          exact (congrArg (fun m ↦ simplicialLeftConeFunctor.map m ≫ bb) hki).trans
            ((simplicialLeftConeFunctor.map_comp_assoc _ _ _).trans
              (congrArg (simplicialLeftConeFunctor.map (simplicialLeftConeDiagram.app (K i)) ≫ ·)
                (hbl i)))
        _ = edgeCone (projectionEdge N i) (K i) := map_comp_edgeCone _ _
        _ = simplicialLeftConeFunctor.map (j i) ≫ outerBaseCone p f c :=
          (component_baseCone p f c N hc i).symm
        _ = simplicialLeftConeFunctor.map (Limits.Sigma.ι K i ≫ e.hom) ≫ outerBaseCone p f c :=
          congrArg (fun m ↦ simplicialLeftConeFunctor.map m ≫ outerBaseCone p f c) (he i).symm
        _ = _ := simplicialLeftConeFunctor.map_comp_assoc _ _ _
  have hbt : simplicialLeftConeFunctor.map t ≫ bb = inertCone N := by
    apply (existsUnique_discreteCone (nerveVertex N) (projectionEdge N)
      (fun _ ↦ δ_one_nerveEdge _)).unique
    · refine ⟨?_, fun i ↦ ?_⟩
      · exact (conePoint_map t bb).trans hbt'
      · change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          simplicialLeftConeFunctor.map (discreteVertex i) ≫
          simplicialLeftConeFunctor.map t ≫ bb = _
        let v := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
        calc
          _ = v ≫ simplicialLeftConeFunctor.map (discreteVertex i ≫ t) ≫ bb :=
            congrArg (v ≫ ·) (simplicialLeftConeFunctor.map_comp_assoc _ _ _).symm
          _ = v ≫ simplicialLeftConeFunctor.map (simplicialLeftConePoint.app (K i)) ≫
              edgeCone (projectionEdge N i) (K' i) :=
            congrArg (v ≫ ·)
              ((congrArg (fun m ↦ simplicialLeftConeFunctor.map m ≫ bb) (ht i)).trans
                ((simplicialLeftConeFunctor.map_comp_assoc _ _ _).trans
                  (congrArg (simplicialLeftConeFunctor.map (simplicialLeftConePoint.app (K i)) ≫ ·)
                    (hbl i))))
          _ = v ≫ edgeCone (projectionEdge N i) (Δ[0] : SSet.{u}) :=
            congrArg (v ≫ ·) (map_comp_edgeCone _ _)
          _ = _ := joinStdIso_inv_comp_edgeCone _
    · exact ⟨point_inertCone N, leg_inertCone N⟩
  have ht' : leftAnodyneExtensions t := by
    refine LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _ (fun _ _ _ _ ↦ inferInstance)
      (leftAnodyneExtensions_coproduct _ fun i ↦ ?_)
    exact LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point (K i)
  let : ∀ i : I, Mono (simplicialLeftConeDiagram.app (K i)) :=
    fun i ↦ mono_simplicialLeftConeDiagram (K i)
  let : Mono k := inferInstanceAs (Mono (Limits.Sigma.map _))
  let : Mono t := anodyneExtensions_le_monomorphisms _
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _ ht')
  have hct := overComparison_of_leftCofinal t (isLeftCofinal_of_leftAnodyne ht') D q
  have hck : trivialKanFibrations (simplicialOvercategoryRelativeComparison k D q) :=
    trivialKanFibrations_relativeComparison_coproduct _ L q fun i ↦
      (isRelativeLimitDiagram_iff q (L i)).1 (hl i)
  constructor
  · let y (i : I) := SSet.yonedaEquiv (simplicialLeftConePoint.app (K i) ≫ L i)
    have hy (i : I) : q.app (op ⦋0⦌) (y i) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
      dsimp only [y]
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hb, SSet.comp_const, SSet.yonedaEquiv_const]
      rfl
    obtain ⟨P, hP, hlim, hleg⟩ := exists_projectionProduct q hq N y hy
    have hdiag : simplicialLeftConeDiagram.app K₀ ≫ P = t ≫ D := by
      refine Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex I).some _ _ fun i ↦ ?_
      change discreteVertex i ≫ simplicialLeftConeDiagram.app K₀ ≫ P = discreteVertex i ≫ t ≫ D
      calc
        _ = stdSimplex.δ 0 ≫ discreteConeLeg i ≫ P :=
          ((reassoc_of% (δ_zero_discreteConeLeg i)) P).symm
        _ = SSet.const (y i) := (hleg i).1
        _ = _ := by
          rw [reassoc_of% (ht i), show Limits.Sigma.ι K' i ≫ D = L i from Limits.Sigma.ι_comp_desc _ _]
          exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    obtain ⟨d, hdd, hdq, hdt⟩ := exists_coneExtension t D q hct P bb hdiag hbb (hP.trans hbt.symm)
    have hdl : IsRelativeLimitDiagram q d := by
      have h := isRelativeLimitDiagram_iff_of_overComparison t q d
        (by rw [hdd]; exact hct)
      exact h.2 (hdt.symm ▸ hlim)
    let B := simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map k ≫ d
    refine ⟨B, ?_, ?_, ?_⟩
    · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫
        simplicialLeftConeFunctor.map k ≫ d = Do
      calc
        _ = e.inv ≫ simplicialLeftConeDiagram.app (∐ K) ≫ simplicialLeftConeFunctor.map k ≫ d :=
          coneDiagram_map e.inv _
        _ = e.inv ≫ k ≫ D := congrArg (e.inv ≫ ·)
          ((coneDiagram_map k d).trans (congrArg (k ≫ ·) hdd))
        _ = _ := (congrArg (e.inv ≫ ·) hk).trans (e.inv_hom_id_assoc Do)
    · change (simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map k ≫ d) ≫ q = _
      rw [Category.assoc, Category.assoc, hdq, hbk,
        ← simplicialLeftConeFunctor.map_comp_assoc, Iso.inv_hom_id,
        simplicialLeftConeFunctor.map_id, Category.id_comp]
    · apply isRelativeLimitDiagram_of_reindexIso e.inv q
      exact (isRelativeLimitDiagram_iff_of_overComparison k q d (by rw [hdd]; exact hck)).1 hdl
  · intro B hBd hBq a ha
    let B₀ := simplicialLeftConeFunctor.map e.hom ≫ B
    have hB₀d : simplicialLeftConeDiagram.app (∐ K) ≫ B₀ = k ≫ D :=
      (coneDiagram_map e.hom B).trans ((congrArg (e.hom ≫ ·) hBd).trans hk.symm)
    have hB₀b : B₀ ≫ q = simplicialLeftConeFunctor.map k ≫ bb := by
      change (simplicialLeftConeFunctor.map e.hom ≫ B) ≫ q = _
      rw [Category.assoc, hBq]
      exact hbk.symm
    obtain ⟨d, hdd, hdq, hdk⟩ := exists_coneExtension k D q hck B₀ bb hB₀d hbb hB₀b
    let P := simplicialLeftConeFunctor.map t ≫ d
    have hP : P ≫ q = inertCone N := (Category.assoc _ _ _).trans
      ((congrArg (simplicialLeftConeFunctor.map t ≫ ·) hdq).trans hbt)
    have hcompare : IsRelativeLimitDiagram q B ↔ IsRelativeLimitDiagram q P := by
      have w : IsRelativeLimitDiagram q B ↔ IsRelativeLimitDiagram q B₀ := by
        refine ⟨isRelativeLimitDiagram_of_reindexIso e.hom q B, fun h ↦ ?_⟩
        have H := isRelativeLimitDiagram_of_reindexIso e.inv q B₀ h
        change IsRelativeLimitDiagram q
          (simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map e.hom ≫ B) at H
        rwa [← simplicialLeftConeFunctor.map_comp_assoc, Iso.inv_hom_id,
          simplicialLeftConeFunctor.map_id, Category.id_comp] at H
      have wk := (isRelativeLimitDiagram_iff_of_overComparison k q d (by rw [hdd]; exact hck)).symm
      rw [hdk] at wk
      exact w.trans (wk.trans
        (isRelativeLimitDiagram_iff_of_overComparison t q d (by rw [hdd]; exact hct)))
    have hlegs (i : I) : IsInertEdge q (discreteConeLeg i ≫ P) ↔ IsInertEdge q (coneLeg (a i ≫ j i) B) := by
      let u : (Δ[1] : SSet.{u}) ⟶ ∐ K' := coneLeg (a i) (Limits.Sigma.ι K' i)
      have hau : u ≫ simplicialLeftConeDiagram.app (∐ K') ≫ d = coneLeg (a i) (L i) :=
        (congrArg (u ≫ ·) hdd).trans
          ((coneLeg_postcomp (a i) (Limits.Sigma.ι K' i) D).trans
            (congrArg (coneLeg (a i)) (Limits.Sigma.ι_comp_desc L i)))
      have end₁ : stdSimplex.δ 1 ≫ u = discreteVertex i ≫ t :=
        (coneLeg_source (a i) (Limits.Sigma.ι K' i)).trans (ht i).symm
      have end₀ : stdSimplex.δ 0 ≫ u = a i ≫ Limits.Sigma.ι K i ≫ k := by
        have hki : Limits.Sigma.ι K i ≫ k =
            simplicialLeftConeDiagram.app (K i) ≫ Limits.Sigma.ι K' i := Limits.Sigma.ι_map _ _
        exact (coneLeg_target (a i) (Limits.Sigma.ι K' i)).trans (congrArg (a i ≫ ·) hki.symm)
      have hl₁ : coneLeg (stdSimplex.δ 1 ≫ u) d = discreteConeLeg i ≫ P :=
        (congrArg (fun v ↦ coneLeg v d) end₁).trans (coneLeg_restrict t (discreteVertex i) d).symm
      have hl₀ : coneLeg (stdSimplex.δ 0 ≫ u) d = coneLeg (a i ≫ j i) B := by
        calc
          _ = coneLeg ((a i ≫ Limits.Sigma.ι K i) ≫ k) d :=
            congrArg (fun v ↦ coneLeg v d) (end₀.trans (Category.assoc _ _ _).symm)
          _ = coneLeg (a i ≫ Limits.Sigma.ι K i) B₀ :=
            (coneLeg_restrict k _ d).symm.trans (congrArg (coneLeg _) hdk)
          _ = coneLeg ((a i ≫ Limits.Sigma.ι K i) ≫ e.hom) B :=
            coneLeg_restrict e.hom _ B
          _ = _ := congrArg (fun v ↦ coneLeg v B)
            ((Category.assoc _ _ _).trans (congrArg (a i ≫ ·) (he i)))
      have hbase₁ : (discreteConeLeg i ≫ P) ≫ q = projectionEdge N i :=
        (Category.assoc _ _ _).trans
          ((congrArg (discreteConeLeg i ≫ ·) hP).trans (leg_inertCone N i))
      have hcc := cocartesian_coneLeg_iff q d u (hau.symm ▸ ha i)
      rw [hl₁, hl₀] at hcc
      refine ⟨fun h ↦ ⟨?_, hcc.1 h.2⟩, fun h ↦
        ⟨⟨_, _, _, hbase₁, FinitePointed.isInert_ρ N i⟩, hcc.2 h.2⟩⟩
      have hbase₀ : coneLeg (a i ≫ j i) B ≫ q = projectionEdge N i := by
        calc
          _ = coneLeg (a i) (simplicialLeftConeFunctor.map (j i) ≫ (B ≫ q)) :=
            (Category.assoc _ _ _).trans ((coneLeg_restrict (j i) (a i) (B ≫ q)).symm)
          _ = coneLeg (a i) (edgeCone (projectionEdge N i) (K i)) := by
            rw [hBq, component_baseCone]
          _ = _ := (congrArg (_ ≫ ·) (map_comp_edgeCone _ _)).trans (joinStdIso_inv_comp_edgeCone _)
      exact ⟨_, _, _, hbase₀, FinitePointed.isInert_ρ N i⟩
    exact hcompare.trans ((isRelativeLimitDiagram_iff_projectionLegs q hq P hP).trans
      (forall_congr' hlegs))

/-- The ordinary unary equivalence reflects the equivalences between the
targets of two inert lifts of the same projection. -/
private theorem component_edges_equivalence [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    (i : ULift.{u} (Fin N.arity)) (a : (Δ[1] : SSet.{u}) ⟶ Component p f c N hc i) :
    IsEquivalenceEdge (a ≫ forget p f c N hc i ≫ A) := by
  let x := outerPoint c
  let u := a ≫ forget p f c N hc i
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (nerveVertex (FinitePointed.obj 1))
  have hu : u ≫ (f ≫ p) = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    exact (Category.assoc a _ _).trans
      ((congrArg (a ≫ ·) (forget_comp p f c N hc i)).trans (SSet.comp_const _ _))
  let l : (Δ[1] : SSet.{u}) ⟶ nerveFiber (f ≫ p) (FinitePointed.obj 1) :=
    pullback.lift u (stdSimplex.isTerminalObj₀.from _) (hu.trans (SSet.comp_const _ _).symm)
  have hl : l ≫ nerveFiberι (f ≫ p) (FinitePointed.obj 1) = u := pullback.lift_fst _ _ _
  let f₁ := nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)
  let m := l ≫ f₁
  have hm : m ≫ nerveFiberι p (FinitePointed.obj 1) = u ≫ f := by
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hl)))
  have hC : IsCocartesianEdge p (u ≫ f) := by
    let j := (unaryInertComma p f x).ι
    have h := (isInertEdge_inertCommaProjection p f x (a ≫ componentInclusion p f c N hc i ≫ j)).2
    change IsCocartesianEdge p ((a ≫ componentInclusion p f c N hc i ≫ j) ≫
      (inertCommaSubcomplex p f x).ι ≫ pullback.fst f (simplicialUndercategoryProjection x) ≫ f) at h
    have h' := congrArg (fun k ↦ a ≫ k ≫ f) (componentInclusion_source p f c N hc i)
    rw [show u ≫ f = a ≫ forget p f c N hc i ≫ f from Category.assoc _ _ _]
    exact h' ▸ (by simpa only [unaryInertCommaToSource, Category.assoc] using h)
  let e := Edge.mk' (SSet.yonedaEquiv m)
  have hme : SSet.yonedaEquiv.symm e.edge = m := Equiv.symm_apply_apply _ _
  have hM : IsEquivalenceEdge m := hme ▸
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff e).2
      ((isIso_homMk_iff_nonempty_invStruct e).2 (nonempty_invStruct_of_nerveFiber_edge e (by
        change IsCocartesianEdge p (SSet.yonedaEquiv.symm
          ((nerveFiberι p (FinitePointed.obj 1)).app _ e.edge))
        rw [← SSet.yonedaEquiv_symm_comp, hme, hm]
        exact hC)))
  have hL : IsEquivalenceEdge l := HigherAlgebra.Operad.isEquivalenceEdge_of_comp he hM
  have H : (l ≫ nerveFiberι (f ≫ p) (FinitePointed.obj 1)) ≫ A = a ≫ forget p f c N hc i ≫ A :=
    (congrArg (· ≫ A) hl).trans (Category.assoc _ _ _)
  exact H ▸ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
    (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hL (nerveFiberι (f ≫ p) (FinitePointed.obj 1))) A

/-- In the categorical-equivalence case the initial point computes the
component limit, and the limit cone can be chosen with equivalence legs. -/
private theorem exists_relativeLimit_component_of_unaryEquivalence
    [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (hp : HasInertLifts p) (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    (hA : A ≫ q = f ≫ p) (i : ULift.{u} (Fin N.arity)) :
    ∃ L : simplicialLeftCone (Component p f c N hc i) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = forget p f c N hc i ≫ A ∧
      L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧
      IsRelativeLimitDiagram q L ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Component p f c N hc i),
        IsEquivalenceEdge (e ≫ L) := by
  obtain ⟨b, hb⟩ := exists_initial_component p f c N hc hp hf he i
  refine exists_isRelativeLimitDiagram_of_locallyConstant q _ (UnaryInertComponent.contractible hb)
    (forget p f c N hc i ≫ A) ?_ fun a ↦ ?_
  · exact (Category.assoc _ A q).trans
      ((congrArg (forget p f c N hc i ≫ ·) hA).trans (forget_comp p f c N hc i))
  · exact (Category.assoc a _ A).symm ▸ component_edges_equivalence p f A c N hc he i a

end Outer

section CylinderLimit

variable (x : (Δ[0] : SSet.{u}) ⟶ O)

private abbrev underInertIndex :
    inertIndex p f x ⟶ simplicialUndercategory x :=
  (inertCommaSubcomplex p f x).ι ≫ pullback.snd f (simplicialUndercategoryProjection x)

private abbrev inertBaseCone :
    simplicialLeftCone (inertIndex p f x) ⟶ FinitePointed.nerve.{u} :=
  (simplicialUndercategoryHomEquiv x _ (underInertIndex p f x)).val ≫ p

private theorem inertBaseCone_diagram :
    simplicialLeftConeDiagram.app _ ≫ inertBaseCone p f x = inertCommaForget p f x ≫ f ≫ p := by
  have h : simplicialLeftConeDiagram.app _ ≫
      (simplicialUndercategoryHomEquiv x _ (underInertIndex p f x)).val =
      underInertIndex p f x ≫ simplicialUndercategoryProjection x :=
    (simplicialUndercategoryProjection_homEquiv x _).symm
  calc
    _ = (simplicialLeftConeDiagram.app _ ≫
        (simplicialUndercategoryHomEquiv x _ (underInertIndex p f x)).val) ≫ p :=
      (Category.assoc _ _ _).symm
    _ = (underInertIndex p f x ≫ simplicialUndercategoryProjection x) ≫ p :=
      congrArg (· ≫ p) h
    _ = _ := by
      simp only [underInertIndex, inertCommaForget, Category.assoc, ← pullback.condition_assoc]

private theorem inertBaseCone_restrict (c : O _⦋0⦌) :
    simplicialLeftConeFunctor.map (unaryInertComma p f (outerPoint c)).ι ≫
      inertBaseCone p f (outerPoint c) = outerBaseCone p f c := by
  let x := outerPoint c
  let j := (unaryInertComma p f x).ι
  let h := underInertIndex p f x
  have w : j ≫ h = unaryInertCommaToUnder p f x := (Category.assoc _ _ _).symm
  change simplicialLeftConeFunctor.map j ≫
    (simplicialUndercategoryHomEquiv x _ h).val ≫ p =
      (simplicialUndercategoryHomEquiv (x ≫ p) _
        (unaryInertCommaToUnder p f x ≫ simplicialUndercategoryPostcomp x p)).val
  rw [← w, show simplicialUndercategoryPostcomp x p =
    simplicialUndercategoryChange x (𝟙 _) p (Category.id_comp _) from rfl,
    simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p)
    (simplicialUndercategoryHomEquiv_naturality x j h).symm)

private theorem quasicategory_inertIndex [C.Quasicategory] [O.Quasicategory] :
    (inertIndex p f x).Quasicategory := by
  let proj := simplicialUndercategoryProjection x
  let : InnerFibration proj :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ isLeftFibration_simplicialUndercategoryProjection x _ i hi⟩
  let : InnerFibration (pullback.fst f proj) := ⟨innerFibrations.pullback_fst _ _ InnerFibration.mem⟩
  let : (pullback f proj).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.fst f proj)
  exact fullSubcategory_quasicategory _

private theorem exists_inertModelLimit [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (hq : HasSegalMappingSpaces q) (hf : HasProjectionLifts p f) (hA : IsAlgebra p f q A)
    (c : O _⦋0⦌)
    (houter : ∃ L : simplicialLeftCone (outerIndex p f c) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = unaryInertCommaToSource p f (outerPoint c) ≫ A ∧
      L ≫ q = outerBaseCone p f c ∧ IsRelativeLimitDiagram q L) :
    ∃ L : simplicialLeftCone (inertIndex p f (outerPoint c)) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = inertCommaForget p f (outerPoint c) ≫ A ∧
      L ≫ q = inertBaseCone p f (outerPoint c) ∧ IsRelativeLimitDiagram q L := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let : (inertIndex p f (outerPoint c)).Quasicategory := quasicategory_inertIndex p f _
  let F := inertCommaForget p f (outerPoint c) ≫ A
  let j := (unaryInertComma p f (outerPoint c)).ι
  have hr := overComparison_of_rightKan (innerRightKan p f q A (outerPoint c) hf hq hA)
  obtain ⟨L, hL, hLb, hlim⟩ := houter
  have hL' : simplicialLeftConeDiagram.app _ ≫ L = j ≫ F := by
    simpa only [j, F, unaryInertCommaToSource, inertCommaForget, Category.assoc] using hL
  have hb : simplicialLeftConeDiagram.app _ ≫ inertBaseCone p f (outerPoint c) = F ≫ q := by
    rw [inertBaseCone_diagram]
    change _ = (inertCommaForget p f (outerPoint c) ≫ A) ≫ q
    exact (congrArg (inertCommaForget p f (outerPoint c) ≫ ·)
      (show A ≫ q = f ≫ p from hA.1).symm).trans (Category.assoc _ A q).symm
  obtain ⟨M, hMd, hMb, hML⟩ := exists_coneExtension j F q hr L _ hL' hb
    (hLb.trans (inertBaseCone_restrict p f c).symm)
  refine ⟨M, hMd, hMb, (isRelativeLimitDiagram_iff_of_overComparison j q M ?_).2 ?_⟩
  · rw [hMd]
    exact hr
  · rw [hML]
    exact hlim

private def cylinderInertIso (hz : ¬ targetProperty f (vertexAt z 0)) :
    (inertCylinderComma p f z hz : SSet.{u}) ≅ inertIndex p f (baseVertex f z) := by
  let K := inertCommaSubcomplex p f (baseVertex f z)
  let e := commaComparison f z hz
  let : IsIso (K.fromPreimage e.hom) := (K.isPullback_fromPreimage e.hom).isIso_fst_of_isIso
  exact asIso (K.fromPreimage e.hom)

private theorem cylinderInertIso_source (hz : ¬ targetProperty f (vertexAt z 0)) :
    (inertCylinderComma p f z hz).ι ≫ rightCommaTarget (targetProperty f) z ≫ (targetIso f).hom ≫ A =
      (cylinderInertIso p f z hz).hom ≫ inertCommaForget p f (baseVertex f z) ≫ A := by
  let x := baseVertex f z
  let T := targetProperty f
  let proj := simplicialUndercategoryProjection x
  let e : R ≅ pullback f proj := commaComparison f z hz
  let K := inertCommaSubcomplex p f x
  let U := inertCylinderComma p f z hz
  let j := K.fromPreimage e.hom
  have fst : e.hom ≫ pullback.fst f proj = rightCommaTarget T z ≫ (targetIso f).hom :=
    (isPullback_rightCommaTarget f z hz).isoPullback_hom_fst
  change U.ι ≫ (rightCommaTarget T z ≫ (targetIso f).hom) ≫ A =
    j ≫ K.ι ≫ pullback.fst f proj ≫ A
  rw [← fst]
  calc
    _ = (U.ι ≫ e.hom) ≫ pullback.fst f proj ≫ A :=
      (congrArg (U.ι ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    _ = (j ≫ K.ι) ≫ pullback.fst f proj ≫ A :=
      congrArg (· ≫ pullback.fst f proj ≫ A) (K.fromPreimage_ι e.hom).symm
    _ = _ := Category.assoc _ _ _

private theorem cylinderInertIso_base (hz : ¬ targetProperty f (vertexAt z 0)) :
    simplicialLeftConeFunctor.map (inertCylinderComma p f z hz).ι ≫
      rightCommaCone (targetProperty f) z ≫ toBase f ≫ p =
      simplicialLeftConeFunctor.map (cylinderInertIso p f z hz).hom ≫ inertBaseCone p f (baseVertex f z) := by
  let x := baseVertex f z
  let T := targetProperty f
  let proj := simplicialUndercategoryProjection x
  let e : R ≅ pullback f proj := commaComparison f z hz
  let K := inertCommaSubcomplex p f x
  let U := inertCylinderComma p f z hz
  let j := K.fromPreimage e.hom
  let b := rightCommaCone T z ≫ toBase f ≫ p
  change simplicialLeftConeFunctor.map U.ι ≫ b =
    simplicialLeftConeFunctor.map j ≫ inertBaseCone p f x
  have snd : e.hom ≫ pullback.snd f proj = rightCommaToUnder f z :=
    (isPullback_rightCommaTarget f z hz).isoPullback_hom_snd
  have h : j ≫ underInertIndex p f x = U.ι ≫ rightCommaToUnder f z := by
    rw [underInertIndex, ← Category.assoc, K.fromPreimage_ι, Category.assoc, snd]
  have H := rightCommaToUnder_val f z U.ι
  rw [← h, simplicialUndercategoryHomEquiv_naturality] at H
  calc
    _ = (simplicialLeftConeFunctor.map U.ι ≫ rightCommaCone T z ≫ toBase f) ≫ p := by
      exact ((Category.assoc (simplicialLeftConeFunctor.map U.ι) _ p).trans
        (congrArg (simplicialLeftConeFunctor.map U.ι ≫ ·) (Category.assoc _ _ _))).symm
    _ = (simplicialLeftConeFunctor.map j ≫
        (simplicialUndercategoryHomEquiv x _ (underInertIndex p f x)).val) ≫ p :=
      congrArg (· ≫ p) H.symm
    _ = _ := Category.assoc _ _ _

private theorem exists_cylinderCommaLimit [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (hz : ¬ targetProperty f (vertexAt z 0)) (hA : A ≫ q = f ≫ p)
    (hco : IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (hlim : ∃ L : simplicialLeftCone (inertIndex p f (baseVertex f z)) ⟶ Y,
      simplicialLeftConeDiagram.app _ ≫ L = inertCommaForget p f (baseVertex f z) ≫ A ∧
      L ≫ q = inertBaseCone p f (baseVertex f z) ∧ IsRelativeLimitDiagram q L) :
    ∃ L : simplicialLeftCone R ⟶ Y,
      IsRelativeCommaLimit (targetProperty f) ((targetIso f).hom ≫ A) q (toBase f ≫ p) L := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let x := baseVertex f z
  let T := targetProperty f
  let U := inertCylinderComma p f z hz
  let j := (cylinderInertIso p f z hz).hom
  let F := rightCommaTarget T z ≫ (targetIso f).hom ≫ A
  let b := rightCommaCone T z ≫ toBase f ≫ p
  have hF : U.ι ≫ F = j ≫ inertCommaForget p f x ≫ A := cylinderInertIso_source p f z A hz
  have hB : simplicialLeftConeFunctor.map U.ι ≫ b =
      simplicialLeftConeFunctor.map j ≫ inertBaseCone p f x := cylinderInertIso_base p f z hz
  have hdiag : simplicialLeftConeDiagram.app R ≫ b = F ≫ q := by
    change simplicialLeftConeDiagram.app R ≫ rightCommaCone T z ≫ toBase f ≫ p =
      (rightCommaTarget T z ≫ (targetIso f).hom ≫ A) ≫ q
    have ht : (targetIso f).hom ≫ A ≫ q =
        (fullSubcategory (cylinder f) T).ι ≫ toBase f ≫ p :=
      (congrArg ((targetIso f).hom ≫ ·) hA).trans
        ((Category.assoc _ _ _).symm.trans ((reassoc_of% (targetIso_hom_comp f)) p))
    exact (diagram_rightCommaCone_assoc T z _).trans
      ((congrArg (rightCommaTarget T z ≫ ·) ht.symm).trans
        ((congrArg (rightCommaTarget T z ≫ ·) (Category.assoc _ A q).symm).trans
          (Category.assoc _ _ q).symm))
  obtain ⟨L, hLd, hLb, hLl⟩ := hlim
  let L' := simplicialLeftConeFunctor.map j ≫ L
  have hL'd : simplicialLeftConeDiagram.app _ ≫ L' = U.ι ≫ F := by
    change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map j ≫ L = _
    rw [coneDiagram_map, hLd, hF]
  have hL'b : L' ≫ q = simplicialLeftConeFunctor.map U.ι ≫ b := by
    change (simplicialLeftConeFunctor.map j ≫ L) ≫ q = _
    rw [Category.assoc, hLb, hB]
  have hcompare := overComparison_of_leftCofinal U.ι hco F q
  obtain ⟨M, hMd, hMb, hML⟩ := exists_coneExtension U.ι F q hcompare L' b hL'd hdiag hL'b
  refine ⟨M, hMd, hMb, (isRelativeLimitDiagram_iff_of_overComparison U.ι q M ?_).2 ?_⟩
  · rw [hMd]
    exact hcompare
  · rw [hML]
    exact isRelativeLimitDiagram_of_reindexIso j q L hLl


/-- The unary portion of the actual cylinder comma, in the strict pullback
coordinates of the weak approximation. -/
private abbrev cylinderUnaryInclusion (hz : ¬ targetProperty f (vertexAt z 0)) :
    outerIndex p f ((toBase f).app (op ⦋0⦌) z) ⟶ R :=
  (unaryInertComma p f (baseVertex f z)).ι ≫
    (cylinderInertIso p f z hz).inv ≫ (inertCylinderComma p f z hz).ι

private theorem cylinderLimit_iff_unary [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (hz : ¬ targetProperty f (vertexAt z 0)) (hco : IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (hq : HasSegalMappingSpaces q) (hproj : HasProjectionLifts p f) (hA : IsAlgebra p f q A)
    (B : simplicialLeftCone R ⟶ Y)
    (hBd : simplicialLeftConeDiagram.app R ≫ B = rightCommaTarget (targetProperty f) z ≫ (targetIso f).hom ≫ A)
    (hBq : B ≫ q = rightCommaCone (targetProperty f) z ≫ toBase f ≫ p) :
    let c := (toBase f).app (op ⦋0⦌) z
    let Bu := simplicialLeftConeFunctor.map (cylinderUnaryInclusion p f z hz) ≫ B
    (simplicialLeftConeDiagram.app _ ≫ Bu = unaryInertCommaToSource p f (outerPoint c) ≫ A) ∧
    (Bu ≫ q = outerBaseCone p f c) ∧
    (IsRelativeLimitDiagram q B ↔ IsRelativeLimitDiagram q Bu) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let x := baseVertex f z
  let c := (toBase f).app (op ⦋0⦌) z
  let : (inertIndex p f x).Quasicategory := quasicategory_inertIndex p f x
  let U := inertCylinderComma p f z hz
  let e := cylinderInertIso p f z hz
  let j := (unaryInertComma p f x).ι
  let D := rightCommaTarget (targetProperty f) z ≫ (targetIso f).hom ≫ A
  let Bi := simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map U.ι ≫ B
  have hBi : simplicialLeftConeDiagram.app _ ≫ Bi = inertCommaForget p f x ≫ A := by
    calc
      _ = e.inv ≫ U.ι ≫ D :=
        (coneDiagram_map e.inv _).trans (congrArg (e.inv ≫ ·)
          ((coneDiagram_map U.ι B).trans (congrArg (U.ι ≫ ·) hBd)))
      _ = _ := (congrArg (e.inv ≫ ·) (cylinderInertIso_source p f z A hz)).trans
        (e.inv_hom_id_assoc _)
  have hBb : Bi ≫ q = inertBaseCone p f x := by
    change (simplicialLeftConeFunctor.map e.inv ≫ simplicialLeftConeFunctor.map U.ι ≫ B) ≫ q = _
    rw [Category.assoc, Category.assoc, hBq, cylinderInertIso_base p f z hz,
      ← simplicialLeftConeFunctor.map_comp_assoc, e.inv_hom_id,
      simplicialLeftConeFunctor.map_id, Category.id_comp]
  have H : simplicialLeftConeFunctor.map (cylinderUnaryInclusion p f z hz) ≫ B =
      simplicialLeftConeFunctor.map j ≫ Bi := by
    change simplicialLeftConeFunctor.map (j ≫ e.inv ≫ U.ι) ≫ B = _
    rw [simplicialLeftConeFunctor.map_comp_assoc, simplicialLeftConeFunctor.map_comp_assoc]
  have hBl : IsRelativeLimitDiagram q B ↔ IsRelativeLimitDiagram q Bi := by
    have hB := isRelativeLimitDiagram_iff_of_overComparison U.ι q B
      (hBd.symm ▸ overComparison_of_leftCofinal U.ι hco D q)
    refine hB.trans ⟨isRelativeLimitDiagram_of_reindexIso e.inv q _, fun h ↦ ?_⟩
    have ht := isRelativeLimitDiagram_of_reindexIso e.hom q Bi h
    change IsRelativeLimitDiagram q
      (simplicialLeftConeFunctor.map e.hom ≫ simplicialLeftConeFunctor.map e.inv ≫
        simplicialLeftConeFunctor.map U.ι ≫ B) at ht
    rwa [← simplicialLeftConeFunctor.map_comp_assoc, e.hom_inv_id,
      simplicialLeftConeFunctor.map_id, Category.id_comp] at ht
  refine ⟨?_, ?_, ?_⟩
  · rw [H]
    exact (coneDiagram_map j Bi).trans ((congrArg (j ≫ ·) hBi).trans (Category.assoc _ _ _).symm)
  · rw [H]
    exact (Category.assoc _ _ _).trans ((congrArg (simplicialLeftConeFunctor.map j ≫ ·) hBb).trans
      (inertBaseCone_restrict p f c))
  · change IsRelativeLimitDiagram q B ↔ IsRelativeLimitDiagram q
      (simplicialLeftConeFunctor.map (cylinderUnaryInclusion p f z hz) ≫ B)
    rw [H]
    refine hBl.trans (isRelativeLimitDiagram_iff_of_overComparison j q Bi ?_)
    rw [hBi]
    exact overComparison_of_rightKan (innerRightKan p f q A x hproj hq hA)

open UnaryInertComponent in
/-- The two unary hypotheses supply the relative comma limits of an algebra.
The locally constant condition belongs to the second alternative. -/
private theorem exists_cylinder_rightKan [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hf : IsCategoricalFibration f) (hproj : HasProjectionLifts p f)
    (hA : IsAlgebra p f q A)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (hmode : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∨
      ((nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
        simplicialGeometricWeakEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
          e ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (e ≫ A))) :
    ∃ F, IsPointwiseRelativeRightKanExtension (targetProperty f) ((targetIso f).hom ≫ A)
      q (toBase f ≫ p) F := by
  let : InnerFibration f := hf.innerFibration
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration f
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hfc : categoricalFibrations f :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).1 hf
  let T := targetProperty f
  let F₀ := (targetIso f).hom ≫ A
  let G := toBase f ≫ p
  have hb : F₀ ≫ q = (fullSubcategory (cylinder f) T).ι ≫ G := by
    change ((targetIso f).hom ≫ A) ≫ q = _
    rw [Category.assoc, hA.1, ← Category.assoc, targetIso_hom_comp, Category.assoc]
  have houtside (x : OutsideVertex T) : ∃ L : simplicialLeftCone (rightCommaLink T x.val) ⟶ Y,
      IsRelativeCommaLimit T F₀ q G L := by
    let c := (toBase f).app (op ⦋0⦌) x.val
    obtain ⟨N, hc⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) c)
    have hL (i : ULift.{u} (Fin N.arity)) : ∃ L : simplicialLeftCone (Component p f c N hc i) ⟶ Y,
        simplicialLeftConeDiagram.app _ ≫ L = forget p f c N hc i ≫ A ∧
        L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧ IsRelativeLimitDiagram q L := by
      rcases hmode with he | ⟨hk, hw, hl⟩
      · obtain ⟨b, hb⟩ := exists_initial_component p f c N hc hp.1 hfc he i
        obtain ⟨L, hLd, hLb, hLl, _⟩ :=
          exists_relativeLimit_component_of_initial p f q A c N hc hA.1 i b hb
        exact ⟨L, hLd, hLb, hLl⟩
      · obtain ⟨L, hLd, hLb, hLl, _⟩ :=
          exists_relativeLimit_component_of_locallyConstant p f q A c N hc hp.1 hfc hk hw hA.1 hl i
        exact ⟨L, hLd, hLb, hLl⟩
    choose L hLd hLb hLl using hL
    exact exists_cylinderCommaLimit p f x.val q A x.property hA.1 (hco x.val x.property)
      (exists_inertModelLimit p f q A hq.2.1 hproj hA c
        (outerRelativeLimit p f q A c N hc hq L hLd hLb hLl).1)
  choose v hv using houtside
  obtain ⟨F, hF, hG, hV⟩ :=
    exists_strictExtension_of_outsideRelativeCommaLimits T F₀ q G hq.categoricalFibrations hb v hv
  refine ⟨F, hF, hG, fun z ↦ ?_⟩
  by_cases hz : T (vertexAt z 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included T q F z hz
  · rw [hV ⟨z, hz⟩]
    exact (hv ⟨z, hz⟩).isLimit

open UnaryInertComponent in
/-- Criterion (b′) for a chosen family of inert crossings in the actual
Cartesian cylinder. The limits of the projection components compare these
legs to the legs of the genuine discrete relative product. -/
private theorem cylinder_rightKan_iff_inert [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hf : IsCategoricalFibration f) (hproj : HasProjectionLifts p f)
    (hA : IsAlgebra p f q A)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (hmode : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∨
      ((nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
        simplicialGeometricWeakEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
          e ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (e ≫ A)))
    (F : cylinder f ⟶ Y)
    (hF : (fullSubcategory (cylinder f) (targetProperty f)).ι ≫ F = (targetIso f).hom ≫ A)
    (hG : F ≫ q = toBase f ≫ p) :
    IsPointwiseRelativeRightKanExtension (targetProperty f) ((targetIso f).hom ≫ A)
      q (toBase f ≫ p) F ↔
      ∀ z (hz : ¬ targetProperty f (vertexAt z 0)) (N : FinitePointed.{u})
        (hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N)
        (a : ∀ i, (Δ[0] : SSet.{u}) ⟶ Component p f ((toBase f).app (op ⦋0⦌) z) N hc i),
        ∀ i, IsInertEdge q (coneLeg
          ((a i ≫ componentInclusion p f _ N hc i) ≫ cylinderUnaryInclusion p f z hz)
          (rightCommaCone (targetProperty f) z ≫ F)) := by
  let : InnerFibration f := hf.innerFibration
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration f
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hfc : categoricalFibrations f :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).1 hf
  have htest (z : (cylinder f) _⦋0⦌) (hz : ¬ targetProperty f (vertexAt z 0))
      (N : FinitePointed.{u})
      (hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N)
      (a : ∀ i, (Δ[0] : SSet.{u}) ⟶ Component p f ((toBase f).app (op ⦋0⦌) z) N hc i) :
      IsRelativeLimitDiagram q (rightCommaCone (targetProperty f) z ≫ F) ↔
        ∀ i, IsInertEdge q (coneLeg
          ((a i ≫ componentInclusion p f _ N hc i) ≫ cylinderUnaryInclusion p f z hz)
          (rightCommaCone (targetProperty f) z ≫ F)) := by
    let c := (toBase f).app (op ⦋0⦌) z
    let T := targetProperty f
    let B := rightCommaCone T z ≫ F
    have hBd : simplicialLeftConeDiagram.app (rightCommaLink T z) ≫ B =
        rightCommaTarget T z ≫ (targetIso f).hom ≫ A :=
      (diagram_rightCommaCone_assoc _ _ _).trans (congrArg (rightCommaTarget T z ≫ ·) hF)
    have hBq : B ≫ q = rightCommaCone T z ≫ toBase f ≫ p :=
      (Category.assoc _ _ _).trans (congrArg (rightCommaCone T z ≫ ·) hG)
    obtain ⟨hd, hb, hl⟩ := cylinderLimit_iff_unary p f z q A hz (hco z hz) hq.2.1 hproj hA B hBd hBq
    have hL (i : ULift.{u} (Fin N.arity)) : ∃ L : simplicialLeftCone (Component p f c N hc i) ⟶ Y,
        simplicialLeftConeDiagram.app _ ≫ L = forget p f c N hc i ≫ A ∧
        L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧ IsRelativeLimitDiagram q L ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Component p f c N hc i),
          IsEquivalenceEdge (e ≫ L) := by
      rcases hmode with he | ⟨hk, hw, hcA⟩
      · exact exists_relativeLimit_component_of_unaryEquivalence p f q A c N hc hp.1 hfc he hA.1 i
      · exact exists_relativeLimit_component_of_locallyConstant p f q A c N hc hp.1 hfc hk hw hA.1 hcA i
    choose L hLd hLb hLl hLe using hL
    let j := cylinderUnaryInclusion p f z hz
    have hLe' (i : ULift.{u} (Fin N.arity)) : IsEquivalenceEdge (coneLeg (a i) (L i)) :=
      hLe i ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map (a i))
    have h := (outerRelativeLimit p f q A c N hc hq L hLd hLb hLl).2
      (simplicialLeftConeFunctor.map j ≫ B) hd hb a hLe'
    exact hl.trans (h.trans (forall_congr' fun i ↦
      Iff.of_eq (congrArg (IsInertEdge q) (coneLeg_restrict j (a i ≫ componentInclusion p f c N hc i) B))))
  refine ⟨fun h z hz N hc a ↦ (htest z hz N hc a).1 (h.pointwise z), fun h ↦ ?_⟩
  refine ⟨hF, hG, fun z ↦ ?_⟩
  by_cases hz : targetProperty f (vertexAt z 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included (targetProperty f) q F z hz
  · let c := (toBase f).app (op ⦋0⦌) z
    obtain ⟨N, hc⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) c)
    have hn (i : ULift.{u} (Fin N.arity)) : Nonempty ((Component p f c N hc i) _⦋0⦌) := by
      rcases hmode with he | ⟨hk, hw, _⟩
      · obtain ⟨b, _⟩ := exists_initial_component p f c N hc hp.1 hfc he i
        exact ⟨b⟩
      · exact IsWeaklyContractible.nonempty (initial_and_weaklyContractible p f c N hc i hp.1 hfc hk hw).2
    let a (i : ULift.{u} (Fin N.arity)) : (Δ[0] : SSet.{u}) ⟶ Component p f c N hc i :=
      SSet.const (hn i).some
    exact (htest z hz N hc a).2 (h z hz N hc a)


open HigherToposTheory.CartesianIntervalCorrespondence in
private theorem cylinderUnaryInclusion_target (hz : ¬ targetProperty f (vertexAt z 0)) :
    cylinderUnaryInclusion p f z hz ≫ rightCommaTarget (targetProperty f) z ≫ (targetIso f).hom =
      unaryInertCommaToSource p f (baseVertex f z) := by
  let e := cylinderInertIso p f z hz
  let j := (unaryInertComma p f (baseVertex f z)).ι
  have h := cylinderInertIso_source p f z (𝟙 C) hz
  simp only [Category.comp_id] at h
  change (j ≫ e.inv ≫ (inertCylinderComma p f z hz).ι) ≫ _ = _
  rw [Category.assoc, Category.assoc, h, e.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm

private theorem cylinderUnaryInclusion_under (hz : ¬ targetProperty f (vertexAt z 0)) :
    cylinderUnaryInclusion p f z hz ≫ rightCommaToUnder f z =
      unaryInertCommaToUnder p f (baseVertex f z) := by
  let x := baseVertex f z
  let K := inertCommaSubcomplex p f x
  let e := commaComparison f z hz
  let u := cylinderInertIso p f z hz
  have h : u.hom ≫ underInertIndex p f x = (inertCylinderComma p f z hz).ι ≫ rightCommaToUnder f z := by
    change K.fromPreimage e.hom ≫ underInertIndex p f x = _
    rw [underInertIndex, ← Category.assoc, K.fromPreimage_ι, Category.assoc]
    congr 1
    exact (isPullback_rightCommaTarget f z hz).isoPullback_hom_snd
  change (((unaryInertComma p f x).ι ≫ u.inv ≫ (inertCylinderComma p f z hz).ι) ≫
    rightCommaToUnder f z) = _
  rw [Category.assoc, Category.assoc, ← h, u.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence in
/-- A chosen inert crossing over a projection defines a point of precisely
the corresponding component of the actual outgoing comma. -/
private theorem exists_component_for_crossing [O.Quasicategory]
    (hz : ¬ targetProperty f (vertexAt z 0))
    (N : FinitePointed.{u})
    (hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N)
    (i : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ cylinder f)
    (hS : stdSimplex.δ 1 ≫ e = SSet.const z)
    (y : (Δ[0] : SSet.{u}) ⟶ C)
    (hT : stdSimplex.δ 0 ≫ e = y ≫ (correspondence f).targetInclusion)
    (hI : IsInertEdge p (e ≫ toBase f))
    (hB : e ≫ toBase f ≫ p = projectionEdge N i) :
    ∃ a : (Δ[0] : SSet.{u}) ⟶ Component p f ((toBase f).app (op ⦋0⦌) z) N hc i,
      coneLeg ((a ≫ componentInclusion p f _ N hc i) ≫ cylinderUnaryInclusion p f z hz)
        (rightCommaCone (targetProperty f) z) = e := by
  let x := baseVertex f z
  let c := (toBase f).app (op ⦋0⦌) z
  let J := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let T := targetProperty f
  have s₀ : simplicialLeftConePoint.app (Δ[0] : SSet.{u}) ≫ J.hom ≫ e = SSet.const z :=
    ((reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u}) e).trans hS
  have s₁ : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ J.hom ≫ e =
      (y ≫ (targetIso f).inv) ≫ (fullSubcategory (cylinder f) T).ι := by
    have ht : (y ≫ (targetIso f).inv) ≫ (fullSubcategory (cylinder f) T).ι =
        y ≫ (correspondence f).targetInclusion := by
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ y ≫ (targetIso f).inv ≫ k) (targetIso_hom_targetInclusion f).symm).trans
          (congrArg (y ≫ ·) ((targetIso f).inv_hom_id_assoc (correspondence f).targetInclusion)))
    exact ((reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u}) e).trans
      (hT.trans ht.symm)
  obtain ⟨s, hs, hsT⟩ := exists_map_comp_rightCommaCone (Y := (Δ[0] : SSet.{u}))
    (J.hom ≫ e) _ s₀ s₁
  let v := s ≫ rightCommaToUnder f z
  have hv : (simplicialUndercategoryHomEquiv x _ v).val = J.hom ≫ e ≫ toBase f := by
    exact (rightCommaToUnder_val f z s).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toBase f) hs)).trans (Category.assoc _ _ _))
  have hlabel : s ≫ rightCommaTarget T z ≫ (targetIso f).hom = y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (targetIso f).hom) hsT).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (targetIso f).inv_hom_id).trans (Category.comp_id _))))
  have hvs : y ≫ f = v ≫ simplicialUndercategoryProjection x := by
    calc
      y ≫ f = (s ≫ rightCommaTarget T z ≫ (targetIso f).hom) ≫ f := congrArg (· ≫ f) hlabel.symm
      _ = s ≫ (rightCommaTarget T z ≫ (targetIso f).hom) ≫ f := Category.assoc _ _ _
      _ = s ≫ rightCommaToUnder f z ≫ simplicialUndercategoryProjection x :=
        congrArg (s ≫ ·) (rightCommaToUnder_comm f z)
      _ = _ := (Category.assoc _ _ _).symm
  have hy : y ≫ f ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    calc
      _ = (y ≫ (correspondence f).targetInclusion) ≫ toBase f ≫ p :=
        (congrArg (y ≫ ·) (congrArg (· ≫ p) (targetInclusion_sourceCoordinate f).symm)).trans
          ((congrArg (y ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
      _ = (SSet.stdSimplex.δ 0 ≫ e) ≫ toBase f ≫ p := congrArg (· ≫ toBase f ≫ p) hT.symm
      _ = _ := (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.δ 0 ≫ ·) hB).trans
        (δ_zero_nerveEdge _))
  have hI' : ∀ b, inertAr p x (v.app (op ⦋0⦌) b) := by
    intro b
    have H : v.app (op ⦋0⦌) b = SSet.yonedaEquiv v := by
      have hb : b = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        SSet.stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega)
      exact (congrArg (v.app (op ⦋0⦌)) hb).trans
        ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp v)))
    change IsInertEdge p (J.inv ≫ (simplicialUndercategoryVertexEquiv x (v.app _ b)).val)
    rw [H]
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply, hv, Iso.inv_hom_id_assoc]
    exact hI
  obtain ⟨u, huS, huU⟩ := assembleUnit p f x y v hvs hy hI'
  have huB : u ≫ outerArity p f c = SSet.const (projectionVertex p c N hc i) := by
    apply (simplicialUndercategoryHomEquiv (x ≫ p) _).injective
    apply Subtype.ext
    rw [outerArity, ← Category.assoc u, huU, constant_projection_cone,
      show simplicialUndercategoryPostcomp x p =
        simplicialUndercategoryChange x (𝟙 _) p (Category.id_comp _) from rfl]
    erw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, hv, Category.assoc, Category.assoc, hB]
    exact (cancel_epi J.inv).1 ((J.inv_hom_id_assoc (projectionEdge N i)).trans
      (joinStdIso_inv_comp_edgeCone _).symm)
  let sq := isPullback_componentInclusion p f c N hc i
  let a := sq.lift u (𝟙 _) (huB.trans (Category.id_comp _).symm)
  have ha : a ≫ componentInclusion p f c N hc i = u := sq.lift_fst _ _ _
  have hEq : u ≫ cylinderUnaryInclusion p f z hz = s := by
    apply (isPullback_rightCommaTarget f z hz).hom_ext
    · exact ((Category.assoc _ _ _).trans
        ((congrArg (u ≫ ·) (cylinderUnaryInclusion_target p f z hz)).trans huS)).trans
          ((Category.assoc _ _ _).symm.trans hlabel).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (u ≫ ·) (cylinderUnaryInclusion_under p f z hz)).trans huU)
  refine ⟨a, ?_⟩
  rw [ha, hEq]
  change J.inv ≫ simplicialLeftConeFunctor.map s ≫ rightCommaCone T z = _
  exact (congrArg (J.inv ≫ ·) hs).trans (J.inv_hom_id_assoc e)

end CylinderLimit

section CanonicalCrossings

open HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)

private theorem crossBase (b : C _⦋0⦌) :
    (crossEdgeOver f b).left ≫ toBase f = SSet.const (f.app (op ⦋0⦌) b) :=
  (probeEquiv_base_eq_comp_sourceCoordinate f _).symm.trans (crossEdgeOver_base f b)

private theorem sourceColor :
    (correspondence f).sourceInclusion ≫ projection f =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  change ((CartesianIntervalCorrespondence.sourceFiberIso f).hom ≫ pullback.fst _ _) ≫ _ = _
  erw [Category.assoc, pullback.condition, SSet.comp_const]

private theorem crossSource (b : C _⦋0⦌) :
    stdSimplex.δ 1 ≫ (crossEdgeOver f b).left =
      SSet.const (f.app (op ⦋0⦌) b) ≫ (correspondence f).sourceInclusion := by
  refine hom_ext_zero ?_ ?_ ?_
  · erw [Category.assoc, show (crossEdgeOver f b).left ≫ projection f = 𝟙 _ from Over.w _,
      Category.comp_id, SSet.stdSimplex.δ_one_eq_const]
  · erw [Category.assoc, sourceColor, SSet.comp_const]
  · erw [Category.assoc, crossBase, SSet.comp_const, Category.assoc,
      show (correspondence f).sourceInclusion ≫ toBase f = 𝟙 _ from sourceInclusion_sourceCoordinate f,
      Category.comp_id]

private theorem outsideSource (a : O _⦋0⦌) :
    ¬ targetProperty f (vertexAt ((correspondence f).sourceInclusion.app (op ⦋0⦌) a) 0) := by
  have h := ConcreteCategory.congr_hom (congr_app (sourceColor f) (op ⦋0⦌)) a
  change (projection f).app (op ⦋0⦌) ((correspondence f).sourceInclusion.app (op ⦋0⦌) a) =
    stdSimplex.obj₀Equiv.symm 0 at h
  intro he
  have hh : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp [vertexAt, hh] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (h.symm.trans he))

private theorem isEquivalenceEdge_of_cocartesian_const {X S : SSet.{u}} [S.Quasicategory]
    (r : X ⟶ S) [InnerFibration r] (e : (Δ[1] : SSet.{u}) ⟶ X) (s : S _⦋0⦌)
    (h : e ≫ r = SSet.const s) (he : IsCocartesianEdge r e) :
    IsEquivalenceEdge e := by
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration r
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := Equiv.symm_apply_apply _ _
  rw [← ha, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  refine (isIso_homMk_iff_nonempty_invStruct a).2
    (nonempty_invStruct_of_isCocartesianEdge (p := r) a (ha.symm ▸ he) ?_)
  have hm : SSet.yonedaEquiv.symm (a.map r).edge = SSet.const s := by
    change SSet.yonedaEquiv.symm (r.app (op ⦋1⦌) a.edge) = _
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans ((congrArg (· ≫ r) ha).trans h)
  exact (isIso_homMk_iff_nonempty_invStruct (a.map r)).1
    ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (a.map r)).1
      (hm.symm ▸ isEquivalenceEdge_const s))

private theorem cocartesian_iff_of_triangle_left_equiv {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] (r : X ⟶ S) [InnerFibration r] {a b c : (Δ[1] : SSet.{u}) ⟶ X}
    (h : IsTriangle a b c) (ha : IsEquivalenceEdge a) :
    IsCocartesianEdge r b ↔ IsCocartesianEdge r c := by
  obtain ⟨_, _, _, e, g, k, rfl, rfl, rfl, ⟨t⟩⟩ := h.exists_edges
  have := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff e).1 ha
  exact isCocartesianEdge_iff_of_compStruct t (isCocartesianEdge_of_isIso_homMk r e)

private theorem cocartesian_iff_of_triangle_right_equiv {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] (r : X ⟶ S) [InnerFibration r] {a b c : (Δ[1] : SSet.{u}) ⟶ X}
    (h : IsTriangle a b c) (hb : IsEquivalenceEdge b) :
    IsCocartesianEdge r a ↔ IsCocartesianEdge r c := by
  obtain ⟨_, _, _, e, g, k, rfl, rfl, rfl, ⟨t⟩⟩ := h.exists_edges
  have := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff g).1 hb
  exact ⟨fun ha ↦ (isCocartesianEdge_iff_of_compStruct t ha).1
    (isCocartesianEdge_of_isIso_homMk r g), isCocartesianEdge_first t⟩

private theorem invertsCartesian_of_crossings [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (F : cylinder f ⟶ Y) (h : ∀ b, IsEquivalenceEdge ((crossEdgeOver f b).left ≫ F)) :
    ∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ F) := by
  let : InnerFibration (projection f) := (isCartesianFibration_correspondence f).innerFibration
  intro e he
  rcases stdSimplex_one_edge_eq_id_or_const (e ≫ projection f) with h₁ | ⟨i, hi⟩
  · have ht : (stdSimplex.δ 0 ≫ e) ≫ projection f = 𝟙 _ ≫ one := by
      rw [Category.assoc, h₁, Category.comp_id, Category.id_comp, SSet.stdSimplex.δ_zero_eq_const]
    let d := (target_isPullback f).lift (stdSimplex.δ 0 ≫ e) (𝟙 _) ht
    let b := SSet.yonedaEquiv (d ≫ (targetIso f).hom)
    have hb : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C) = d ≫ (targetIso f).hom := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have ht' : stdSimplex.δ 0 ≫ (crossEdgeOver f b).left = stdSimplex.δ 0 ≫ e := by
      refine Eq.trans ?_ ((target_isPullback f).lift_fst (stdSimplex.δ 0 ≫ e) (𝟙 _) ht)
      erw [crossEdgeOver_atTarget, hb, Category.assoc, targetIso_hom_targetInclusion]
    obtain ⟨s, h₀, h₂, hs⟩ := exists_triangle_of_isCartesianEdge (projection f)
      (crossEdgeOver_isCartesian f b) ht' ((Over.w _).trans h₁.symm)
    have hc := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (projection f) s
      (by erw [h₀]; exact crossEdgeOver_isCartesian f b)).2 (by rw [h₂]; exact he)
    have hi : IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) := by
      apply (isCartesianEdge_iff_of_isEquivalenceEdge (projection f) ?_).1 hc
      erw [Category.assoc, hs, h₁, Category.comp_id, δ_two_σ_zero]
      exact isEquivalenceEdge_const _
    have tr : IsTriangle (stdSimplex.δ 2 ≫ s) (crossEdgeOver f b).left e := ⟨s, rfl, h₀, h₂⟩
    exact (tr.map F).isEquivalenceEdge_comp (IsEquivalenceEdge.comp_functor hi F) (h b)
  · exact IsEquivalenceEdge.comp_functor ((isCartesianEdge_iff_of_isEquivalenceEdge (projection f)
      (by rw [hi]; exact isEquivalenceEdge_const _)).1 he) F

end CanonicalCrossings

section AlgebraTransport

open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)

private theorem algebra_of_operadMap [O.Quasicategory]
    (hf : IsCategoricalFibration f) (hl : HasProjectionLifts p f) (G : O ⟶ Y)
    (hG : G ≫ q = p ∧ ∀ e, IsInertEdge p e → IsInertEdge q (e ≫ G)) :
    IsAlgebra p f q (f ≫ G) := by
  refine ⟨by rw [Category.assoc, hG.1], ?_⟩
  intro c N hc i α hs hw hα
  obtain ⟨e, he, w, he', h⟩ := hl c N hc i
  rw [← Category.assoc]
  exact hG.2 _ ⟨⟨_, _, _, (Category.assoc _ _ _).trans hw, FinitePointed.isInert_ρ N i⟩,
    cocartesianImage_of_local_lifts hf (he.trans hs.symm)
      (w.trans hw.symm) he' hα h.2⟩

private theorem locallyConstant_of_unaryKan [Y.Quasicategory]
    (hk : (nerveFiber p (FinitePointed.obj 1)).KanComplex) (G : O ⟶ Y)
    (α : (Δ[1] : SSet.{u}) ⟶ C)
    (hα : α ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1))) :
    IsEquivalenceEdge (α ≫ f ≫ G) := by
  let M := FinitePointed.obj.{u} 1
  let v₁ : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (nerveVertex M)
  have hw : (α ≫ f) ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ v₁ := by
    dsimp only [v₁]
    erw [Category.assoc, hα, SSet.comp_const]
    exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm
  let a : (Δ[1] : SSet.{u}) ⟶ nerveFiber p M := pullback.lift (α ≫ f) _ hw
  let : (nerveFiber p M).KanComplex := hk
  have := ((LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid
    (nerveFiber p M)).1 hk).2
  let d := Edge.mk' (SSet.yonedaEquiv a)
  have hd : IsEquivalenceEdge a := inferInstanceAs (IsIso (SSet.HomotopyCategory.homMk d))
  have H := IsEquivalenceEdge.comp_functor hd (nerveFiberι p M ≫ G)
  have h : a ≫ nerveFiberι p M ≫ G = α ≫ f ≫ G :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))
  exact h ▸ H

private theorem algebra_transport [O.Quasicategory] [Y.Quasicategory]
    (hf : IsCategoricalFibration f) (hl : HasProjectionLifts p f)
    (F : cylinder f ⟶ Y) (hF : F ≫ q = toBase f ≫ p)
    (hC : ∀ b, IsEquivalenceEdge ((crossEdgeOver f b).left ≫ F))
    (hO : ∀ e, IsInertEdge p e → IsInertEdge q (e ≫ (correspondence f).sourceInclusion ≫ F)) :
    IsAlgebra p f q ((correspondence f).targetInclusion ≫ F) ∧
      ((nerveFiber p (FinitePointed.obj 1)).KanComplex →
        ∀ α : (Δ[1] : SSet.{u}) ⟶ C, α ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) →
          IsEquivalenceEdge (α ≫ (correspondence f).targetInclusion ≫ F)) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let G := (correspondence f).sourceInclusion ≫ F
  let A := (correspondence f).targetInclusion ≫ F
  have hG : G ≫ q = p := by
    exact (Category.assoc _ F q).trans ((congrArg ((correspondence f).sourceInclusion ≫ ·) hF).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ p) (sourceInclusion_sourceCoordinate f)).trans (Category.id_comp _))))
  have hA : A ≫ q = f ≫ p := by
    exact (Category.assoc _ F q).trans ((congrArg ((correspondence f).targetInclusion ≫ ·) hF).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (targetInclusion_sourceCoordinate f))))
  let H : SSet.Homotopy (f ≫ G) A :=
    { h := (associatedRightCylinder f).hom ≫ F
      h₀ := by
        change _ = f ≫ (correspondence f).sourceInclusion ≫ F
        exact (Category.assoc _ _ _).symm.trans
          ((reassoc_of% (associatedRightCylinder f).atSource) F)
      h₁ := (Category.assoc _ _ _).symm.trans ((reassoc_of% (associatedRightCylinder f).atTarget) F)
      rel := by
        ext n ⟨v, _⟩
        exact v.property.elim }
  have hH (x : C _⦋0⦌) :
      IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ H.h) := by
    change IsEquivalenceEdge (IntervalCorrespondence.intervalEdge x ≫
      (associatedRightCylinder f).hom ≫ F)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F) (associatedRightCylinder_edge f x))).symm ▸ hC x
  have hH' (x : C _⦋0⦌) : IsIso (SSet.HomotopyCategory.homMk (homEdge H x)) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1
      ((HigherToposTheory.SliceClassification.homEdge_yoneda H x).symm ▸ hH x)
  refine ⟨⟨hA, ?_⟩, ?_⟩
  · intro c N hc i e hs hb hl'
    have hi := (algebra_of_operadMap p f q hf hl G ⟨hG, hO⟩).2 c N hc i e hs hb hl'
    exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) hA).trans hb), FinitePointed.isInert_ρ N i⟩,
      (isCocartesianEdge_comp_iff_of_homotopy H hH' e).1 hi.2⟩
  · intro hk e he
    have H' : AreHomotopic (f ≫ G) A :=
      areHomotopic_of_pointwise_isIso H.h H.h₀ H.h₁ hH
    exact (isEquivalenceEdge_iff_of_areHomotopic (H'.comp_left e)).1
      ((Category.assoc e f G).symm ▸ locallyConstant_of_unaryKan p f hk G e he)

end AlgebraTransport

section CrossingTriangles

open HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)

/-- In the nerve, a triangle with a constant last leg has equal first and
long legs. -/
private theorem lastDegenerate {B : Type u} [SmallCategory B] (s : (Δ[2] : SSet.{u}) ⟶ nerve B)
    (v : (nerve B) _⦋0⦌) (h : stdSimplex.δ 0 ≫ s = SSet.const v) :
    stdSimplex.δ 2 ≫ s = stdSimplex.δ 1 ≫ s := by
  obtain ⟨M, N, U, i, g, w⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv s)
  obtain ⟨A, hA⟩ := ComposableArrows.mk₀_surjective v
  change v = nerveVertex A at hA
  subst v
  have hh := congrArg SSet.yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, w, CategoryTheory.nerve.δ₀_mk₂_eq] at hh
  rw [show SSet.yonedaEquiv (SSet.const (nerveVertex A) : (Δ[1] : SSet.{u}) ⟶ _) =
    ComposableArrows.mk₁ (𝟙 A) from CategoryTheory.nerve.σ₀_mk₀_eq A] at hh
  change ComposableArrows.mk₁ g = ComposableArrows.mk₁ (𝟙 A) at hh
  obtain rfl : N = A := congrArg (fun z ↦ z.obj 0) hh
  obtain rfl : U = N := congrArg (fun z ↦ z.obj 1) hh
  have hi := mk₁_injective hh
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, w,
    CategoryTheory.nerve.δ₂_mk₂_eq, CategoryTheory.nerve.δ₁_mk₂_eq, hi, Category.comp_id]

private theorem firstDegenerate {B : Type u} [SmallCategory B] (s : (Δ[2] : SSet.{u}) ⟶ nerve B)
    (v : (nerve B) _⦋0⦌) (h : stdSimplex.δ 2 ≫ s = SSet.const v) :
    stdSimplex.δ 0 ≫ s = stdSimplex.δ 1 ≫ s := by
  obtain ⟨M, N, U, i, g, w⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv s)
  obtain ⟨A, hA⟩ := ComposableArrows.mk₀_surjective v
  change v = nerveVertex A at hA
  subst v
  have hh := congrArg SSet.yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, w, CategoryTheory.nerve.δ₂_mk₂_eq] at hh
  rw [show SSet.yonedaEquiv (SSet.const (nerveVertex A) : (Δ[1] : SSet.{u}) ⟶ _) =
    ComposableArrows.mk₁ (𝟙 A) from CategoryTheory.nerve.σ₀_mk₀_eq A] at hh
  change ComposableArrows.mk₁ i = ComposableArrows.mk₁ (𝟙 A) at hh
  obtain rfl : M = A := congrArg (fun z ↦ z.obj 0) hh
  obtain rfl : N = M := congrArg (fun z ↦ z.obj 1) hh
  have hi := mk₁_injective hh
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, w,
    CategoryTheory.nerve.δ₀_mk₂_eq, CategoryTheory.nerve.δ₁_mk₂_eq, hi, Category.id_comp]

private theorem factor_crossing [O.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ cylinder f)
    (hb : e ≫ projection f = 𝟙 _) (b : C _⦋0⦌)
    (ht : stdSimplex.δ 0 ≫ e = SSet.const b ≫ (correspondence f).targetInclusion) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ O,
      IsTriangle (d ≫ (correspondence f).sourceInclusion) (crossEdgeOver f b).left e := by
  have ht' := (crossEdgeOver_atTarget f b).trans ht.symm
  obtain ⟨s, h₀, h₂, hs⟩ := exists_triangle_of_isCartesianEdge (projection f)
    (crossEdgeOver_isCartesian f b) ht' ((Over.w _).trans hb.symm)
  let d := (stdSimplex.δ 2 ≫ s) ≫ toBase f
  have hcolor : (stdSimplex.δ 2 ≫ s) ≫ projection f = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    erw [Category.assoc, hs, hb, Category.comp_id, δ_two_σ_zero]
  have hd : stdSimplex.δ 2 ≫ s = d ≫ (correspondence f).sourceInclusion := by
    refine hom_ext_zero hcolor ?_ ?_
    · exact (Category.assoc d _ _).trans ((congrArg (d ≫ ·) (sourceColor f)).trans (SSet.comp_const _ _))
    · exact ((Category.assoc d _ _).trans ((congrArg (d ≫ ·)
        (sourceInclusion_sourceCoordinate f)).trans (Category.comp_id _))).symm
  exact ⟨d, s, hd, h₀, h₂⟩

private theorem crossing_contains_source_projection [O.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ cylinder f) (b : C _⦋0⦌)
    (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity))
    (hI : IsInertEdge p (e ≫ toBase f)) (hB : e ≫ toBase f ≫ p = projectionEdge N i)
    (hb : e ≫ projection f = 𝟙 _)
    (ht : stdSimplex.δ 0 ≫ e = SSet.const b ≫ (correspondence f).targetInclusion) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ O,
      IsTriangle (d ≫ (correspondence f).sourceInclusion) (crossEdgeOver f b).left e ∧
      d ≫ p = projectionEdge N i ∧ IsInertEdge p d ∧
      stdSimplex.δ 1 ≫ d = stdSimplex.δ 1 ≫ e ≫ toBase f := by
  obtain ⟨d, h⟩ := factor_crossing f e hb b ht
  have T : IsTriangle d (SSet.const (f.app (op ⦋0⦌) b)) (e ≫ toBase f) := by
    have hD : (d ≫ (correspondence f).sourceInclusion) ≫ toBase f = d :=
      (Category.assoc _ _ _).trans ((congrArg (d ≫ ·)
        (sourceInclusion_sourceCoordinate f)).trans (Category.comp_id _))
    exact hD ▸ crossBase f b ▸ h.map (toBase f)
  obtain ⟨s, h₂, h₀, h₁⟩ := T
  have hbase : d ≫ p = projectionEdge N i := by
    have H := lastDegenerate (s ≫ p) (p.app (op ⦋0⦌) (f.app (op ⦋0⦌) b))
      (by rw [← Category.assoc, h₀, SSet.const_comp])
    rw [← Category.assoc, ← Category.assoc, h₂, h₁] at H
    exact H.trans ((Category.assoc _ _ _).trans hB)
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine ⟨d, h, hbase, ⟨⟨_, _, _, hbase, FinitePointed.isInert_ρ N i⟩,
    (cocartesian_iff_of_triangle_right_equiv p ⟨s, h₂, h₀, h₁⟩ (isEquivalenceEdge_const _)).2 hI.2⟩, ?_⟩
  obtain ⟨x, y, w, d', k', g', hd', hk', hg', _⟩ :=
    (show IsTriangle d (SSet.const (f.app (op ⦋0⦌) b)) (e ≫ toBase f) from ⟨s, h₂, h₀, h₁⟩).exists_edges
  rw [← hd', ← hg']
  exact d'.δ_one_yonedaEquiv_symm.trans g'.δ_one_yonedaEquiv_symm.symm

end CrossingTriangles

section ChosenCrossingTest

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories

private abbrev UnaryCase (A : C ⟶ Y) :=
  categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∨
    ((nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
      simplicialGeometricWeakEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
        e ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (e ≫ A))

private theorem component_nonempty [O.Quasicategory]
    (hp : IsInfinityOperad p) (hf : IsCategoricalFibration f)
    (hmode : UnaryCase p f A) (c : O _⦋0⦌) (N : FinitePointed.{u})
    (hc : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ N) (i : ULift.{u} (Fin N.arity)) :
    Nonempty ((Component p f c N hc i) _⦋0⦌) := by
  have hfc : categoricalFibrations f :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).1 hf
  rcases hmode with he | ⟨hk, hw, _⟩
  · obtain ⟨b, _⟩ := exists_initial_component p f c N hc hp.1 hfc he i
    exact ⟨b⟩
  · exact IsWeaklyContractible.nonempty
      (initial_and_weaklyContractible p f c N hc i hp.1 hfc hk hw).2

private theorem inert_of_rightKan_crossing [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hf : IsCategoricalFibration f)
    (hproj : HasProjectionLifts p f) (hA : IsAlgebra p f q A) (hmode : UnaryCase p f A)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (F : cylinder f ⟶ Y)
    (hr : IsPointwiseRelativeRightKanExtension
      (targetProperty f) ((targetIso f).hom ≫ A) q (toBase f ≫ p) F)
    (hz : ¬ targetProperty f (vertexAt z 0)) (N : FinitePointed.{u})
    (hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N)
    (i : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ cylinder f)
    (hS : stdSimplex.δ 1 ≫ e = SSet.const z)
    (y : (Δ[0] : SSet.{u}) ⟶ C)
    (hT : stdSimplex.δ 0 ≫ e = y ≫ (correspondence f).targetInclusion)
    (hI : IsInertEdge p (e ≫ toBase f))
    (hB : e ≫ toBase f ≫ p = projectionEdge N i) :
    IsInertEdge q (e ≫ F) := by
  classical
  let c := (toBase f).app (op ⦋0⦌) z
  obtain ⟨a, ha⟩ := exists_component_for_crossing p f z hz N hc i e hS y hT hI hB
  let b (j : ULift.{u} (Fin N.arity)) : (Δ[0] : SSet.{u}) ⟶ Component p f c N hc j :=
    if hj : i = j then hj ▸ a else SSet.const (component_nonempty p f A hp hf hmode c N hc j).some
  have hb : b i = a := dite_eq_left rfl
  have H := (cylinder_rightKan_iff_inert p f q A hp hq hf hproj hA hco hmode F hr.prefix_eq hr.base_eq).1
    hr z hz N hc b i
  rw [hb, ← coneLeg_postcomp, ha] at H
  exact H

end ChosenCrossingTest

section CrossingData

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence

private theorem cylinderUnaryInclusion_base (hz : ¬ targetProperty f (vertexAt z 0)) :
    simplicialLeftConeFunctor.map (cylinderUnaryInclusion p f z hz) ≫
      rightCommaCone (targetProperty f) z ≫ toBase f ≫ p =
        outerBaseCone p f ((toBase f).app (op ⦋0⦌) z) := by
  let j := (unaryInertComma p f (baseVertex f z)).ι
  let U := inertCylinderComma p f z hz
  let e := cylinderInertIso p f z hz
  change simplicialLeftConeFunctor.map (j ≫ e.inv ≫ U.ι) ≫ _ = _
  rw [simplicialLeftConeFunctor.map_comp_assoc, simplicialLeftConeFunctor.map_comp_assoc,
    cylinderInertIso_base p f z hz, ← simplicialLeftConeFunctor.map_comp_assoc e.inv,
    e.inv_hom_id, simplicialLeftConeFunctor.map_id, Category.id_comp]
  exact inertBaseCone_restrict p f _

private theorem crossing_data [O.Quasicategory] (hz : ¬ targetProperty f (vertexAt z 0))
    (N : FinitePointed.{u})
    (hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N)
    (i : ULift.{u} (Fin N.arity))
    (a : (Δ[0] : SSet.{u}) ⟶ Component p f ((toBase f).app (op ⦋0⦌) z) N hc i) :
    let u := a ≫ componentInclusion p f _ N hc i
    let e := coneLeg (u ≫ cylinderUnaryInclusion p f z hz) (rightCommaCone (targetProperty f) z)
    stdSimplex.δ 1 ≫ e = SSet.const z ∧
      stdSimplex.δ 0 ≫ e = (u ≫ unaryInertCommaToSource p f (baseVertex f z)) ≫
        (correspondence f).targetInclusion ∧
      e ≫ projection f = 𝟙 _ ∧
      IsInertEdge p (e ≫ toBase f) ∧ e ≫ toBase f ≫ p = projectionEdge N i := by
  let x := baseVertex f z
  let T := targetProperty f
  let j := cylinderUnaryInclusion p f z hz
  let u := a ≫ componentInclusion p f _ N hc i
  let v := u ≫ j
  let Rcone := rightCommaCone T z
  let e := coneLeg v Rcone
  have hS : stdSimplex.δ 1 ≫ e = SSet.const z := (coneLeg_source v Rcone).trans (point_rightCommaCone _ _)
  let t : C ⟶ cylinder f := (correspondence f).targetInclusion
  have hT : stdSimplex.δ 0 ≫ e =
      (u ≫ unaryInertCommaToSource p f x) ≫ t := by
    have h := cylinderUnaryInclusion_target p f z hz
    calc
      _ = v ≫ rightCommaTarget T z ≫ (fullSubcategory (cylinder f) T).ι :=
        (coneLeg_target v Rcone).trans (congrArg (v ≫ ·) (diagram_rightCommaCone _ _))
      _ = v ≫ rightCommaTarget T z ≫ (targetIso f).hom ≫ t :=
        congrArg (v ≫ rightCommaTarget T z ≫ ·) (targetIso_hom_targetInclusion f).symm
      _ = u ≫ j ≫ rightCommaTarget T z ≫ (targetIso f).hom ≫ t := Category.assoc _ _ _
      _ = u ≫ unaryInertCommaToSource p f x ≫ t :=
        congrArg (u ≫ ·) ((reassoc_of% h) t)
      _ = _ := (Category.assoc _ _ _).symm
  refine ⟨hS, hT, ?_, ?_, ?_⟩
  · rcases stdSimplex_one_edge_eq_id_or_const (e ≫ projection f) with h | ⟨k, hk⟩
    · exact h
    · exfalso
      have h₁ : (stdSimplex.δ 1 ≫ e) ≫ projection f = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        rw [hS, SSet.const_comp, projection_eq_zero f z hz]
      have h₀ : (stdSimplex.δ 0 ≫ e) ≫ projection f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        have hcol : t ≫ projection f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          change ((CartesianIntervalCorrespondence.targetFiberIso f).hom ≫ pullback.fst _ _) ≫ _ = _
          erw [Category.assoc, pullback.condition, SSet.comp_const]
        rw [hT, Category.assoc, hcol, SSet.comp_const]
      rw [Category.assoc, hk, SSet.comp_const] at h₁ h₀
      exact stdSimplex_δ_zero_ne_δ_one
        (SSet.stdSimplex.δ_zero_eq_const.trans (h₀.symm.trans (h₁.trans SSet.stdSimplex.δ_one_eq_const.symm)))
  · have hu := inertProj p f x (SSet.yonedaEquiv u)
    have huv := cylinderUnaryInclusion_under p f z hz
    rw [← SSet.yonedaEquiv_comp] at hu
    change IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv x (SSet.yonedaEquiv (u ≫ unaryInertCommaToUnder p f x))).val) at hu
    have w : v ≫ rightCommaToUnder f z = u ≫ unaryInertCommaToUnder p f x :=
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) huv)
    rw [← w, simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      rightCommaToUnder_val] at hu
    exact (coneLeg_postcomp v Rcone (toBase f)).symm ▸ hu
  · calc
      _ = coneLeg v (Rcone ≫ toBase f ≫ p) :=
        (Category.assoc _ _ _).symm.trans (coneLeg_postcomp v Rcone (toBase f ≫ p))
      _ = coneLeg u (outerBaseCone p f _) :=
        (coneLeg_restrict j u _).symm.trans
          (congrArg (coneLeg u) (cylinderUnaryInclusion_base p f z hz))
      _ = coneLeg a (edgeCone (projectionEdge N i) _) :=
        (coneLeg_restrict (componentInclusion p f _ N hc i) a _).symm.trans
          (congrArg (coneLeg a) (component_baseCone p f _ N hc i))
      _ = _ := (congrArg (_ ≫ ·) (map_comp_edgeCone _ _)).trans (joinStdIso_inv_comp_edgeCone _)

end CrossingData

section LeftToRight

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories

private abbrev InvertsCartesian (F : cylinder f ⟶ Y) :=
  ∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ F)

private abbrev PreservesSourceInert (F : cylinder f ⟶ Y) :=
  ∀ e, IsInertEdge p e → IsInertEdge q (e ≫ (correspondence f).sourceInclusion ≫ F)

private theorem leftToRight [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hf : IsCategoricalFibration f)
    (hproj : HasProjectionLifts p f)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (F : cylinder f ⟶ Y) (hF : F ≫ q = toBase f ≫ p)
    (hC : InvertsCartesian f F) (hO : PreservesSourceInert p f q F) :
    let A := (correspondence f).targetInclusion ≫ F
    IsAlgebra p f q A ∧
      ((nerveFiber p (FinitePointed.obj 1)).KanComplex →
        ∀ α : (Δ[1] : SSet.{u}) ⟶ C, α ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) →
          IsEquivalenceEdge (α ≫ A)) ∧
      (UnaryCase p f A → IsPointwiseRelativeRightKanExtension
        (targetProperty f) ((targetIso f).hom ≫ A) q (toBase f ≫ p) F) := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let A := (correspondence f).targetInclusion ≫ F
  have hcross (b : C _⦋0⦌) : IsEquivalenceEdge ((crossEdgeOver f b).left ≫ F) :=
    hC _ (crossEdgeOver_isCartesian f b)
  obtain ⟨hA, hloc⟩ := algebra_transport p f q hf hproj F hF hcross hO
  refine ⟨hA, hloc, fun hmode ↦ ?_⟩
  have hres : (fullSubcategory (cylinder f) (targetProperty f)).ι ≫ F =
      (targetIso f).hom ≫ A :=
    (targetIso_hom_targetInclusion_assoc f F).symm
  refine (cylinder_rightKan_iff_inert p f q A hp hq hf hproj hA hco hmode F hres hF).2 ?_
  intro z hz N hc a i
  let u := a i ≫ componentInclusion p f _ N hc i
  let e := coneLeg (u ≫ cylinderUnaryInclusion p f z hz) (rightCommaCone (targetProperty f) z)
  obtain ⟨_, ht, hc, hi, hb⟩ := crossing_data p f z hz N hc i (a i)
  obtain ⟨b, hb'⟩ := exists_eq_const (u ≫ unaryInertCommaToSource p f (baseVertex f z))
  have ht' : stdSimplex.δ 0 ≫ e = SSet.const b ≫ (correspondence f).targetInclusion :=
    ht.trans (congrArg (· ≫ (correspondence f).targetInclusion) hb')
  obtain ⟨d, htri, _, hdi, _⟩ := crossing_contains_source_projection p f e b N i hi hb hc ht'
  have H := htri.map F
  have hinert : IsInertEdge q (e ≫ F) := by
    refine ⟨⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hF).trans hb),
      FinitePointed.isInert_ρ N i⟩, ?_⟩
    exact (cocartesian_iff_of_triangle_right_equiv q H (hcross b)).1
      ((Category.assoc d ((correspondence f).sourceInclusion : O ⟶ cylinder f) F).symm ▸ (hO d hdi).2)
  exact (congrArg (IsInertEdge q) (coneLeg_postcomp (u ≫ cylinderUnaryInclusion p f z hz) _ F)) ▸ hinert

end LeftToRight

section RightToLeft

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (homMk)

private def cross (b : C _⦋0⦌) :
    Edge ((f ≫ (correspondence f).sourceInclusion).app (op ⦋0⦌) b)
      ((correspondence f).targetInclusion.app (op ⦋0⦌) b) :=
  Edge.mk (SSet.yonedaEquiv (crossEdgeOver f b).left)
    (by erw [← SSet.stdSimplex.yonedaEquiv_δ_comp, crossSource, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
    (by erw [← SSet.stdSimplex.yonedaEquiv_δ_comp, crossEdgeOver_atTarget, SSet.const_comp,
      SSet.yonedaEquiv_const]; rfl)

private theorem crossEdge (b : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (cross f b).edge = (crossEdgeOver f b).left :=
  Equiv.symm_apply_apply _ _

private theorem edgeMap_toSimplex {X W : SSet.{u}} {x y : X _⦋0⦌}
    (e : Edge x y) (F : X ⟶ W) :
    SSet.yonedaEquiv.symm (e.map F).edge = SSet.yonedaEquiv.symm e.edge ≫ F := by
  change SSet.yonedaEquiv.symm (F.app (op ⦋1⦌) e.edge) = _
  exact (SSet.yonedaEquiv_symm_comp _ _).symm

private theorem invert_crossing_of_rightKan [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hf : IsCategoricalFibration f)
    (hproj : HasProjectionLifts p f)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (F : cylinder f ⟶ Y)
    (hA : IsAlgebra p f q ((correspondence f).targetInclusion ≫ F))
    (hmode : UnaryCase p f ((correspondence f).targetInclusion ≫ F))
    (hr : IsPointwiseRelativeRightKanExtension (targetProperty f)
      ((targetIso f).hom ≫ (correspondence f).targetInclusion ≫ F) q (toBase f ≫ p) F)
    (b : C _⦋0⦌) :
    IsEquivalenceEdge ((crossEdgeOver f b).left ≫ F) := by
  let : InnerFibration f := hf.innerFibration
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration f
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let t := (correspondence f).targetInclusion
  let A := t ≫ F
  let a := f.app (op ⦋0⦌) b
  let z := (correspondence f).sourceInclusion.app (op ⦋0⦌) a
  have hz : ¬ targetProperty f (vertexAt z 0) := outsideSource f a
  have hza : (toBase f).app (op ⦋0⦌) z = a :=
    ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate f) (op ⦋0⦌)) a
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) a)
  have hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N :=
    (congrArg (p.app (op ⦋0⦌)) hza).trans hN
  choose e hs hb hloc hI using hproj b N hN
  let y (i : ULift.{u} (Fin N.arity)) := C.δ 0 (SSet.yonedaEquiv (e i))
  let k (i : ULift.{u} (Fin N.arity)) : Edge b (y i) :=
    Edge.mk (SSet.yonedaEquiv (e i))
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]) rfl
  have hk (i : ULift.{u} (Fin N.arity)) : SSet.yonedaEquiv.symm (k i).edge = e i :=
    Equiv.symm_apply_apply _ _
  let : (correspondence f).total.Quasicategory := inferInstanceAs ((cylinder f).Quasicategory)
  choose l hl using fun i ↦ exists_compStruct (cross f b) ((k i).map t)
  have hinert (i : ULift.{u} (Fin N.arity)) :
      IsInertEdge q (SSet.yonedaEquiv.symm (l i).edge ≫ F) := by
    let s := SSet.yonedaEquiv.symm (l i).edge
    have ht : IsTriangle (crossEdgeOver f b).left (e i ≫ t) s := by
      have H := (isTriangle_iff_nonempty_compStruct.2 (hl i))
      rw [crossEdge, edgeMap_toSimplex, hk] at H
      exact H
    have h₀ : stdSimplex.δ 1 ≫ s = SSet.const z :=
      (l i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    have h₁ : stdSimplex.δ 0 ≫ s = SSet.const (y i) ≫ t :=
      ((l i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).trans (SSet.const_comp _ _).symm
    have ht' : IsTriangle (SSet.const a) (e i ≫ f) (s ≫ toBase f) := by
      have H := ht.map (toBase f)
      have hē : (e i ≫ t) ≫ toBase f = e i ≫ f :=
        (Category.assoc _ _ _).trans (congrArg (e i ≫ ·) (targetInclusion_sourceCoordinate f))
      exact crossBase f b ▸ hē ▸ H
    have hsB : s ≫ toBase f ≫ p = projectionEdge N i := by
      obtain ⟨σ, h₂, h₀, h₁⟩ := ht'
      have H := firstDegenerate (σ ≫ p) (p.app (op ⦋0⦌) a)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) h₂).trans (SSet.const_comp _ _)))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ p) h₁.symm).trans
          ((Category.assoc _ _ _).trans (H.symm.trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) h₀).trans
              ((Category.assoc _ _ _).trans (hb i)))))))
    have hsI : IsInertEdge p (s ≫ toBase f) :=
      ⟨⟨_, _, _, (Category.assoc _ _ _).trans hsB, FinitePointed.isInert_ρ N i⟩,
        (cocartesian_iff_of_triangle_left_equiv p ht' (isEquivalenceEdge_const a)).1 (hI i).2⟩
    exact inert_of_rightKan_crossing p f z q A hp hq hf hproj hA hmode hco F hr hz N hc i
      s h₀ (SSet.const (y i)) h₁ hsI hsB
  have hcross : ((crossEdgeOver f b).left ≫ F) ≫ q = SSet.const (nerveVertex N) := by
    calc
      _ = ((crossEdgeOver f b).left ≫ toBase f) ≫ p :=
        (Category.assoc _ _ _).trans ((congrArg ((crossEdgeOver f b).left ≫ ·) hr.base_eq).trans
          (Category.assoc _ _ _).symm)
      _ = _ := (congrArg (· ≫ p) (crossBase f b)).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const hN))
  have hm : SSet.yonedaEquiv.symm ((cross f b).map F).edge = (crossEdgeOver f b).left ≫ F :=
    (edgeMap_toSimplex (cross f b) F).trans (congrArg (· ≫ F) (crossEdge f b))
  have hbase : SSet.yonedaEquiv.symm ((cross f b).map F).edge ≫ q = nerveEdge (𝟙 N) :=
    (congrArg (· ≫ q) hm).trans (hcross.trans
      (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq N).symm).symm)
  have hK (i : ULift.{u} (Fin N.arity)) :
      IsCocartesianLift q (((k i).map t).map F) (FinitePointed.ρ N i) := by
    have H := hA.2 b N hN i (e i) (hs i) (hb i) (hloc i)
    have hh : SSet.yonedaEquiv.symm (((k i).map t).map F).edge = e i ≫ A :=
      (edgeMap_toSimplex ((k i).map t) F).trans
        ((congrArg (· ≫ F) ((edgeMap_toSimplex (k i) t).trans
          (congrArg (· ≫ t) (hk i)))).trans (Category.assoc _ _ _))
    exact ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1
      ((congrArg (· ≫ q) hh).trans ((Category.assoc _ _ _).trans
        ((congrArg (e i ≫ ·) hA.1).trans (hb i)))),
      hh.symm ▸ H.2⟩
  have hcc := (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1
    (MorphismProperty.id_mem FinitePointed.inert N) ((symm_edge_comp_eq_nerveEdge_iff _ _).1 hbase)
    hK (fun i ↦ (hl i).some.map F)).2 fun i ↦
      (edgeMap_toSimplex (l i) F).symm ▸ (hinert i).2
  exact isEquivalenceEdge_of_cocartesian_const q _ _ hcross (hm ▸ hcc)

end RightToLeft

section SourceOperad

open UnaryInertComponent HigherToposTheory.CartesianIntervalCorrespondence
open HigherAlgebra.Quasicategories

private theorem source_preserves_inert_of_rightKan [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hf : IsCategoricalFibration f)
    (hproj : HasProjectionLifts p f)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (F : cylinder f ⟶ Y)
    (hA : IsAlgebra p f q ((correspondence f).targetInclusion ≫ F))
    (hmode : UnaryCase p f ((correspondence f).targetInclusion ≫ F))
    (hr : IsPointwiseRelativeRightKanExtension (targetProperty f)
      ((targetIso f).hom ≫ (correspondence f).targetInclusion ≫ F) q (toBase f ≫ p) F)
    (hC : ∀ b, IsEquivalenceEdge ((crossEdgeOver f b).left ≫ F)) :
    PreservesSourceInert p f q F := by
  let : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let G := (correspondence f).sourceInclusion ≫ F
  let A := (correspondence f).targetInclusion ≫ F
  have hG : G ≫ q = p :=
    (Category.assoc _ F q).trans ((congrArg ((correspondence f).sourceInclusion ≫ ·) hr.base_eq).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ p) (sourceInclusion_sourceCoordinate f)).trans (Category.id_comp _))))
  have hl := (forall_isInertEdge_iff_forall_ρ hp.1 hq.1 hq.2.1 hG).2
  apply hl
  intro N i e hb hI
  let a := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)
  let z := (correspondence f).sourceInclusion.app (op ⦋0⦌) a
  have hz : ¬ targetProperty f (vertexAt z 0) := outsideSource f a
  have hza : (toBase f).app (op ⦋0⦌) z = a :=
    ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate f) (op ⦋0⦌)) a
  have ha : stdSimplex.δ 1 ≫ e = SSet.const a :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hN : p.app (op ⦋0⦌) a = ComposableArrows.mk₀ N := by
    dsimp only [a]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hb, δ_one_nerveEdge]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  have hc : p.app (op ⦋0⦌) ((toBase f).app (op ⦋0⦌) z) = ComposableArrows.mk₀ N :=
    (congrArg (p.app (op ⦋0⦌)) hza).trans hN
  let v : (Δ[0] : SSet.{u}) ⟶ Component p f ((toBase f).app (op ⦋0⦌) z) N hc i :=
    SSet.const (component_nonempty p f A hp hf hmode _ N hc i).some
  let u := v ≫ componentInclusion p f _ N hc i
  let g := coneLeg (u ≫ cylinderUnaryInclusion p f z hz) (rightCommaCone (targetProperty f) z)
  obtain ⟨hs, ht, hg, hi, hb₀⟩ := crossing_data p f z hz N hc i v
  obtain ⟨b, hb'⟩ := exists_eq_const (u ≫ unaryInertCommaToSource p f (baseVertex f z))
  have ht' : stdSimplex.δ 0 ≫ g = SSet.const b ≫ (correspondence f).targetInclusion :=
    ht.trans (congrArg (· ≫ (correspondence f).targetInclusion) hb')
  have hIg := inert_of_rightKan_crossing p f z q A hp hq hf hproj hA hmode hco F hr hz N hc i g hs
    (SSet.const b) ht' hi hb₀
  obtain ⟨d, htri, hd, hId, hds⟩ := crossing_contains_source_projection p f g b N i hi hb₀ hg ht'
  have hgd : IsCocartesianEdge q (d ≫ G) :=
    (Category.assoc d ((correspondence f).sourceInclusion : O ⟶ cylinder f) F) ▸
      (cocartesian_iff_of_triangle_right_equiv q (htri.map F) (hC b)).2 hIg.2
  have hsd : stdSimplex.δ 1 ≫ d = stdSimplex.δ 1 ≫ e :=
    hds.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toBase f) hs).trans ((SSet.const_comp _ _).trans
        ((congrArg SSet.const hza).trans ha.symm))))
  refine ⟨⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hG).trans hb),
    FinitePointed.isInert_ρ N i⟩, ?_⟩
  exact isCocartesianEdge_comp_of_comp_eq G hsd (hd.trans hb.symm) hId.2 hI.2 hgd

end SourceOperad

section RightRestriction

open HomotopicalAlgebra MonoidalClosed
open HigherToposTheory.FiniteLimitCompletion (functionSpaceOpIso functionSpaceOpIso_pre
  functionSpaceOpIso_vertex opOpIso)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

variable {B D E : SSet.{u}}

private theorem trivialKanFibrations_rightKanRestriction [B.Quasicategory]
    [D.Quasicategory] [E.Quasicategory] {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E}
    (hp : categoricalFibrations p) {G : B ⟶ E}
    {Q₀ : ((fullSubcategory B T : SSet.{u}) ⟶ D) → Prop}
    (hT : ∀ F₀, F₀ ≫ p = (fullSubcategory B T).ι ≫ G → Q₀ F₀ →
      HasRelativeCommaLimits T F₀ p G)
    {restriction : (mapsOverSubcomplex G p (fun F ↦ IsPointwiseRelativeRightKanExtension T
      ((fullSubcategory B T).ι ≫ F) p G F) : SSet.{u}) ⟶
      (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p Q₀ : SSet.{u})}
    (hR : restriction ≫ mapsOverInclusion _ _ _ =
      mapsOverInclusion G p _ ≫ (pre (fullSubcategory B T).ι).app D) :
    trivialKanFibrations restriction := by
  let : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have hp' : categoricalFibrations (opFunctor.map p) := by
    intro A₁ B₁ i hi
    have : Mono i := hi.1
    exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hp _ ⟨inferInstanceAs (Mono (opEquivalence.functor.map i)),
        (categoricalEquivalences_op_iff i).2 hi.2⟩)
  let T' := oppositeObjectProperty T
  let i := (fullSubcategory B T).ι
  let i' := (fullSubcategory B.op T').ι
  let e := fullSubcategoryOppositeIso T
  have he : e.inv ≫ opFunctor.map i = i' := by
    rw [← fullSubcategoryOppositeIso_hom_ι T, Iso.inv_hom_id_assoc]
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_leftKanExtension T' (opFunctor.map p)
    (opFunctor.map G) hp'
  obtain ⟨l, m, hlm, hl, hm⟩ := exists_op_mapsOverSubcomplex (a := G) (p := p) (Q := fun F ↦ IsPointwiseRelativeRightKanExtension T (i ≫ F) p G F)
    (Q' := fun F ↦ IsPointwiseRelativeLeftKanExtension T' (i' ≫ F) (opFunctor.map p)
      (opFunctor.map G) F) fun F _hF ↦ by
    rw [isPointwiseRelativeRightKanExtension_iff_opposite,
      oppositeFullSubcategoryDiagram_eq, Functor.map_comp, ← Category.assoc, he]
  -- The maps `A ⟶ D` over `E` are among the maps on the opposites that have relative colimits.
  let f := mapsOverInclusion (i ≫ G) p Q₀
  have hf : f ≫ (ihom _).map p = stdSimplex.isTerminalObj₀.from _ ≫
      functionSpaceDiagramPoint (i ≫ G) := mapsOverInclusion_comp_map _ _ _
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
    have h := (hasRelativeCommaLimits_iff_opposite T _ p G).1 (hT _ (symm_app_comp hf t) (prop_of_mapsOverSubcomplex t))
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
  change restriction ≫ f = _ at hR
  have sq : l ≫ r = opFunctor.map restriction ≫ b := by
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

/-- Restrict the right Kan comparison to an object predicate on the target.
Its source predicate is the pointwise right Kan criterion together with
membership of the restricted diagram in the given domain. -/
private theorem trivialKanFibrations_rightKanRestriction_filtered [B.Quasicategory]
    [D.Quasicategory] [E.Quasicategory]
    {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E} (hp : categoricalFibrations p)
    {G : B ⟶ E} {Q₀ : ((fullSubcategory B T : SSet.{u}) ⟶ D) → Prop}
    (hT : ∀ F₀, F₀ ≫ p = (fullSubcategory B T).ι ≫ G → Q₀ F₀ →
      HasRelativeCommaLimits T F₀ p G)
    {Q : (B ⟶ D) → Prop}
    (hQ : ∀ F, F ≫ p = G → (Q F ↔
      IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F ∧
        Q₀ ((fullSubcategory B T).ι ≫ F)))
    {restriction : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p Q₀ : SSet.{u})}
    (hR : restriction ≫ mapsOverInclusion _ _ _ = mapsOverInclusion G p _ ≫ (pre (fullSubcategory B T).ι).app D) :
    trivialKanFibrations restriction := by
  let i := (fullSubcategory B T).ι
  let holds (F : B ⟶ D) := IsPointwiseRelativeRightKanExtension T (i ≫ F) p G F
  let admits (F : (fullSubcategory B T : SSet.{u}) ⟶ D) := HasRelativeCommaLimits T F p G
  obtain ⟨r, hr⟩ := exists_mapsOverSubcomplex_precomp (p := p) i (a := i ≫ G) rfl
    (Q := holds) (Q' := admits) (fun F _ h ↦ h.hasRelativeCommaLimits T (i ≫ F) p G)
  have ht := trivialKanFibrations_rightKanRestriction hp (fun _ _ h ↦ h) hr
  obtain ⟨sx, hsx⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 B) (Category.id_comp G)
    (Q := Q) (Q' := holds) (fun F h hF ↦ (Category.id_comp F).symm ▸ ((hQ F h).1 hF).1)
  rw [pre_id, NatTrans.id_app, Category.comp_id] at hsx
  obtain ⟨sy, hsy⟩ := exists_mapsOverSubcomplex_precomp (p := p) (𝟙 _) (Category.id_comp (i ≫ G))
    (Q := Q₀) (Q' := admits) (fun F h hF ↦ (Category.id_comp F).symm ▸ hT F h hF)
  rw [pre_id, NatTrans.id_app, Category.comp_id] at hsy
  have w : restriction ≫ sy = sx ≫ r := by
    apply (cancel_mono (mapsOverInclusion _ _ _)).1
    rw [Category.assoc, Category.assoc, hsy, hR, hr, ← Category.assoc, hsx]
  let : Mono (sx ≫ mapsOverInclusion G p holds) := hsx.symm ▸ inferInstance
  let : Mono sx := mono_of_mono sx (mapsOverInclusion G p holds)
  let : Mono (sy ≫ mapsOverInclusion (i ≫ G) p admits) := hsy.symm ▸ inferInstance
  let : Mono sy := mono_of_mono sy (mapsOverInclusion (i ≫ G) p admits)
  have hpb : IsPullback restriction sx sy r := by
    refine IsPullback.mk' w (fun _ _ _ _ h ↦ (cancel_mono sx).1 h) ?_
    intro K a b hb
    let g := b ≫ mapsOverInclusion G p holds
    let j := a ≫ mapsOverInclusion (i ≫ G) p Q₀
    have hg : g ≫ (ihom B).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
      rw [Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hgj : g ≫ (pre i).app D = j := by
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hr.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapsOverInclusion _ _ _) hb.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) hsy)))))
    obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (Q := Q) g hg fun v ↦ by
      let F := (functionSpaceVertexEquiv B D).symm (g.app (op ⦋0⦌) v)
      have hF : F ≫ p = G := symm_app_comp hg v
      have h₁ : holds F := prop_of_mapsOverSubcomplex (b.app (op ⦋0⦌) v)
      have hv : (functionSpaceVertexEquiv (fullSubcategory B T : SSet.{u}) D).symm
            (j.app (op ⦋0⦌) v) = i ≫ F := by
        rw [← hgj, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
        rfl
      have h₂ := prop_of_mapsOverSubcomplex (a.app (op ⦋0⦌) v)
      change Q₀ ((functionSpaceVertexEquiv _ _).symm (j.app (op ⦋0⦌) v)) at h₂
      rw [hv] at h₂
      exact (hQ F hF).2 ⟨h₁, h₂⟩
    refine ⟨l, ?_, ?_⟩
    · apply (cancel_mono (mapsOverInclusion _ _ _)).1
      rw [Category.assoc, hR, ← Category.assoc, hl]
      exact hgj
    · apply (cancel_mono (mapsOverInclusion _ _ _)).1
      rw [Category.assoc, hsx, hl]
  exact trivialKanFibrations.of_isPullback hpb.flip ht

end RightRestriction

section RelativeFiberRestriction

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed SSet HigherToposTheory
open HigherToposTheory.MarkedSSet
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.PointwiseKanExtension

variable {M O Y S : SSet.{u}}

private abbrev CartesianInverters {J : SSet.{u}} (r : M ⟶ J) (Y : SSet.{u}) :=
  functorSubcategory M Y (fun F ↦ ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ F))

private theorem categoricalFibrations_cartesianInverters_ι {J : SSet.{u}} {r : M ⟶ J}
    (hr : IsCartesianFibration r) [Y.Quasicategory] :
    categoricalFibrations (CartesianInverters r Y).ι := by
  let U := overPointFunctor.obj (natural r hr)
  let V := MarkedSSetOver.mk (naturalQuasicategory Y) (stdSimplex.isTerminalObj₀.from Y)
  let P := IsMapOver U V
  have hP : (fun F : M ⟶ Y ↦ ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ F)) = P := by
    funext F
    refine propext ⟨fun hF ↦ ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun e he ↦ ?_⟩,
      fun hF e he ↦ ?_⟩
    · exact (mem_naturalQuasicategory_marked_iff _).2
        ((HigherAlgebra.isEquivalenceEdge_iff_nonempty_invStruct _).1 (hF e he))
    · exact (HigherAlgebra.isEquivalenceEdge_iff_nonempty_invStruct _).2
        ((mem_naturalQuasicategory_marked_iff _).1 (hF.2 e he))
  change categoricalFibrations (functorSubcategory M Y _).ι
  rw [hP]
  let restriction : ObjectProperty ((ihom M).obj Y).HomotopyCategory := fun z ↦
    P ((functionSpaceVertexEquiv M Y).symm (HomotopyCategory.objEquiv z))
  let : ((ihom M).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : restriction.IsClosedUnderIsomorphisms := by
    constructor
    intro x y j hx
    induction x using HomotopyCategory.rec with
    | mk x =>
      induction y using HomotopyCategory.rec with
      | mk y =>
        obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv M Y).surjective x
        obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv M Y).surjective y
        change P ((functionSpaceVertexEquiv M Y).symm (functionSpaceVertexEquiv M Y F)) at hx
        change P ((functionSpaceVertexEquiv M Y).symm (functionSpaceVertexEquiv M Y G))
        rw [Equiv.symm_apply_apply] at hx ⊢
        exact isMapOver_of_isomorphic_functions U (isCartesianFibration_toPoint Y) j.symm hx
  exact categoricalFibrations_fullSubcategory_ι restriction

private theorem exists_trivialKanFibrations_cartesianFiberComparison {J : SSet.{u}}
    {r : M ⟶ J} {s : O ⟶ M} {v : (Δ[0] : SSet.{u}) ⟶ J}
    {w : O ⟶ (Δ[0] : SSet.{u})} (hs : IsPullback s w r v)
    (hr : IsCartesianFibration r) (hv : LeanFormalizations.Quasicategories.IsLeftCofinal v)
    [Y.Quasicategory] [S.Quasicategory] (q : Y ⟶ S) (hq : categoricalFibrations q) :
    let X := (CartesianInverters r Y : SSet.{u})
    let y := (CartesianInverters r Y).ι
    let z := (CartesianInverters r S).ι
    let W := pullback ((ihom O).map q) (z ≫ (pre s).app S)
    ∃ k : X ⟶ W, trivialKanFibrations k ∧
      k ≫ pullback.fst _ _ = y ≫ (pre s).app Y ∧
      k ≫ pullback.snd _ _ ≫ z = y ≫ (ihom M).map q := by
  let X := (CartesianInverters r Y : SSet.{u})
  let Z := (CartesianInverters r S : SSet.{u})
  let y := (CartesianInverters r Y).ι
  let z := (CartesianInverters r S).ι
  let res := (pre s).app S
  let W := pullback ((ihom O).map q) (z ≫ res)
  let cmp := boundaryFamilyComparison s q
  let post : X ⟶ Z := liftFunctors (y ≫ (ihom M).map q) fun t ↦ by
    have H := property_of_hom («R» := fun F ↦ ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ F))
      (𝟙 X) t
    intro e he
    let v := y.app (op ⦋0⦌) t
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv M Y).surjective v
    have hf : (functionSpaceVertexEquiv M S).symm
        ((y ≫ (ihom M).map q).app (op ⦋0⦌) t) = F ≫ q := by
      change (functionSpaceVertexEquiv M S).symm (((ihom M).map q).app _ v) = _
      rw [← hF, functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
    rw [hf]
    have H' : ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ F) := by
      change ∀ e, IsCartesianEdge r e → IsEquivalenceEdge
        (e ≫ (functionSpaceVertexEquiv M Y).symm (((𝟙 X) ≫ y).app _ t)) at H
      rw [Category.id_comp] at H
      change ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ (functionSpaceVertexEquiv M Y).symm v) at H
      rwa [← hF, Equiv.symm_apply_apply] at H
    exact (Category.assoc e F q) ▸
      HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor (H' e he) q
  have hp : post ≫ z = y ≫ (ihom M).map q := liftFunctors_ι _ _
  have w₀ : (y ≫ (pre s).app Y) ≫ (ihom O).map q = post ≫ z ≫ res := by
    rw [Category.assoc, ← (pre s).naturality q, ← Category.assoc post, hp, Category.assoc]
  let k : X ⟶ W := pullback.lift (y ≫ (pre s).app Y) post w₀
  have hk₁ : k ≫ pullback.fst _ _ = y ≫ (pre s).app Y := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd _ _ ≫ z = y ≫ (ihom M).map q := (pullback.lift_snd_assoc _ _ _ _).trans hp
  let m : W ⟶ cmp.pt := cmp.isPullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ z)
    ((pullback.condition (f := (ihom O).map q) (g := z ≫ res)).trans (Category.assoc _ _ _).symm)
  have hm₀ : m ≫ cmp.fst = pullback.fst ((ihom O).map q) (z ≫ res) := cmp.isPullback.lift_fst _ _ _
  have hm₁ : m ≫ cmp.snd = pullback.snd ((ihom O).map q) (z ≫ res) ≫ z := cmp.isPullback.lift_snd _ _ _
  let : Mono m := by
    constructor
    intro K a b h
    apply pullback.hom_ext
    · exact (congrArg (a ≫ ·) hm₀.symm).trans ((Category.assoc a m cmp.fst).symm.trans
        ((congrArg (· ≫ cmp.fst) h).trans ((Category.assoc b m cmp.fst).trans (congrArg (b ≫ ·) hm₀))))
    · apply (cancel_mono z).1
      exact (Category.assoc a _ z).trans ((congrArg (a ≫ ·) hm₁.symm).trans
        ((Category.assoc a m cmp.snd).symm.trans
          ((congrArg (· ≫ cmp.snd) h).trans ((Category.assoc b m cmp.snd).trans
            ((congrArg (b ≫ ·) hm₁).trans (Category.assoc b _ z).symm)))))
  have hk : k ≫ m = y ≫ cmp.π := by
    apply cmp.isPullback.hom_ext
    · exact ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hm₀).trans hk₁)).trans
        ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) cmp.π_fst)).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hm₁).trans hk₂)).trans
        ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) cmp.π_snd)).symm
  have hpull : IsPullback k (𝟙 X) m (y ≫ cmp.π) := by
    refine IsPullback.mk' (hk.trans (Category.id_comp _).symm)
      (fun _ _ _ _ h ↦ (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))) ?_
    intro K a b h
    exact ⟨b, (cancel_mono m).1 ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) hk).trans h.symm)), Category.comp_id _⟩
  let : Mono s := hs.mono_fst_of_mono (stdSimplex.isTerminalObj₀.mono_from v)
  have hfib : categoricalFibrations k :=
    categoricalFibrations.of_isPullback hpull.flip
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations_cartesianInverters_ι hr)
        (categoricalFibrations_boundaryFamilyComparison s q hq))
  have htriv : trivialKanFibrations (pullback.fst ((ihom O).map q) (z ≫ res)) :=
    trivialKanFibrations.pullback_fst _ _ (unrestricted_cartesianFiber hs hr hv S)
  have hEq {K L : SSet.{u}} {g : K ⟶ L} (hg : trivialKanFibrations g) :
      categoricalEquivalences g := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences] at hg
    exact hg.2
  have he : categoricalEquivalences k := categoricalEquivalences.of_postcomp _ _
    (hEq htriv) (hk₁.symm ▸ hEq (unrestricted_cartesianFiber hs hr hv Y))
  refine ⟨k, ?_, hk₁, hk₂⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hfib, he⟩

end RelativeFiberRestriction

section SourceRestriction
open HigherToposTheory

open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open MonoidalClosed HigherAlgebra.Quasicategory

variable {M Y S O J : SSet.{u}}

/-- Restricting Cartesian-inverting maps to the initial fiber with both the base
diagram and the predicate on that fiber fixed. -/
private theorem trivialKanFibrations_mapsOverCartesianFiber [Y.Quasicategory] [S.Quasicategory]
    {r : M ⟶ J} {s : O ⟶ M} {v : (Δ[0] : SSet.{u}) ⟶ J}
    {w : O ⟶ (Δ[0] : SSet.{u})} (hs : IsPullback s w r v)
    (hr : IsCartesianFibration r) (hv : LeanFormalizations.Quasicategories.IsLeftCofinal v)
    (q : Y ⟶ S) (hq : categoricalFibrations q) (G : M ⟶ S)
    {B : O ⟶ S} (hB : s ≫ G = B)
    (hG : ∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ G))
    (P : (O ⟶ Y) → Prop) {Q : (M ⟶ Y) → Prop}
    (hQ : ∀ F, F ≫ q = G →
      (Q F ↔ (∀ e, IsCartesianEdge r e → IsEquivalenceEdge (e ≫ F)) ∧ P (s ≫ F)))
    {restriction : (mapsOverSubcomplex G q Q : SSet.{u}) ⟶
      (mapsOverSubcomplex B q P : SSet.{u})}
    (hR : restriction ≫ mapsOverInclusion B q P =
      mapsOverInclusion G q _ ≫ (pre s).app Y) :
    trivialKanFibrations restriction := by
  let X := (CartesianInverters r Y : SSet.{u})
  let Z := (CartesianInverters r S : SSet.{u})
  let y := (CartesianInverters r Y).ι
  let z := (CartesianInverters r S).ι
  let U := mapsOverInclusion G q Q
  let I := mapsOverInclusion B q P
  let W := pullback ((ihom O).map q) (z ≫ (pre s).app S)
  obtain ⟨k, hk, hk₁, hk₂⟩ := exists_trivialKanFibrations_cartesianFiberComparison hs hr hv q hq
  let i : (mapsOverSubcomplex G q Q : SSet.{u}) ⟶ X := liftFunctors U fun t ↦ by
    exact ((hQ _ (symm_app_comp (mapsOverInclusion_comp_map _ _ _) t)).1
      (prop_of_mapsOverSubcomplex t)).1
  have hi : i ≫ y = U := liftFunctors_ι _ _
  let t : (Δ[0] : SSet.{u}) ⟶ Z := liftFunctors (functionSpaceDiagramPoint G) fun b ↦ by
    have h : b = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      SSet.stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega)
    rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp, functionSpaceDiagramPoint,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact hG
  have ht : t ≫ z = functionSpaceDiagramPoint G := liftFunctors_ι _ _
  let u : (mapsOverSubcomplex B q P : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.from _
  have wt : I ≫ (ihom O).map q = (u ≫ t) ≫ z ≫ (pre s).app S := by
    change mapsOverInclusion B q P ≫ (ihom O).map q = _
    rw [mapsOverInclusion_comp_map, Category.assoc, ← Category.assoc t, ht,
      functionSpaceDiagramPoint_comp_pre]
    exact congrArg (SSet.stdSimplex.isTerminalObj₀.from (mapsOverSubcomplex B q P : SSet.{u}) ≫
      functionSpaceDiagramPoint ·) hB.symm
  let j : (mapsOverSubcomplex B q P : SSet.{u}) ⟶ W := pullback.lift I (u ≫ t) wt
  have hg₁ : j ≫ pullback.fst ((ihom O).map q) (z ≫ (pre s).app S) = I := pullback.lift_fst _ _ _
  have hg₂ : j ≫ pullback.snd ((ihom O).map q) (z ≫ (pre s).app S) = u ≫ t := pullback.lift_snd _ _ _
  have hjb : j ≫ pullback.snd ((ihom O).map q) (z ≫ (pre s).app S) ≫ z =
      u ≫ functionSpaceDiagramPoint G :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) hg₂).trans
      ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) ht)))
  have hconst {K : SSet.{u}} (a : K ⟶ (mapsOverSubcomplex B q P : SSet.{u})) :
      a ≫ j ≫ pullback.snd ((ihom O).map q) (z ≫ (pre s).app S) ≫ z =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G :=
    (congrArg (a ≫ ·) hjb).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ functionSpaceDiagramPoint G) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  have wj : i ≫ k = restriction ≫ j := by
    apply pullback.hom_ext
    · calc
        _ = i ≫ y ≫ (pre s).app Y := (Category.assoc _ _ _).trans (congrArg (i ≫ ·) hk₁)
        _ = restriction ≫ I := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pre s).app Y) hi)).trans hR.symm
        _ = _ := ((Category.assoc _ _ _).trans (congrArg (restriction ≫ ·) hg₁)).symm
    · apply (cancel_mono z).1
      have wL : ((i ≫ k) ≫ pullback.snd _ _) ≫ z = U ≫ (ihom M).map q := by
        rw [Category.assoc, Category.assoc, hk₂, ← Category.assoc, hi]
      have wR : ((restriction ≫ j) ≫ pullback.snd _ _) ≫ z =
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
        exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (hconst restriction))
      exact wL.trans ((mapsOverInclusion_comp_map _ _ _).trans wR.symm)
  apply (trivialKanFibrations_iff _).2
  intro n
  let : HasLiftingProperty (SSet.boundary n).ι k := (trivialKanFibrations_iff _).1 hk n
  constructor
  intro a b s₀
  have s₁ : CommSq (a ≫ i) (SSet.boundary n).ι k (b ≫ j) :=
    ⟨by rw [Category.assoc, wj, ← Category.assoc, s₀.w, Category.assoc]⟩
  let L := s₁.lift ≫ y
  have hL : L ≫ (ihom M).map q =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint G := by
    calc
      _ = s₁.lift ≫ k ≫ pullback.snd _ _ ≫ z :=
        (Category.assoc _ _ _).trans (congrArg (s₁.lift ≫ ·) hk₂.symm)
      _ = b ≫ j ≫ pullback.snd _ _ ≫ z := by rw [← Category.assoc, s₁.fac_right, Category.assoc]
      _ = _ := hconst b
  have hL' : L ≫ (pre s).app Y = b ≫ I := by
    exact ((Category.assoc _ _ _).trans (congrArg (s₁.lift ≫ ·) hk₁.symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) s₁.fac_right).trans
        ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) hg₁))))
  obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (Q := Q) L hL fun x ↦ by
    refine (hQ _ (symm_app_comp hL x)).2 ⟨property_of_hom s₁.lift x, ?_⟩
    have h := prop_of_mapsOverSubcomplex (b.app (op ⦋0⦌) x)
    change P ((functionSpaceVertexEquiv _ _).symm ((b ≫ I).app _ x)) at h
    rw [← hL'] at h
    have he : (functionSpaceVertexEquiv O Y).symm ((L ≫ (pre s).app Y).app _ x) =
        s ≫ (functionSpaceVertexEquiv M Y).symm (L.app _ x) := by
      rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      rfl
    rwa [he] at h
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (cancel_mono U).1
    rw [Category.assoc, hl, ← Category.assoc, s₁.fac_left, Category.assoc, hi]
  · apply (cancel_mono I).1
    rw [Category.assoc, hR, ← Category.assoc, hl]
    exact hL'

end SourceRestriction


section AlgebraEquivalence

open HigherAlgebra.Quasicategory HigherToposTheory.CartesianIntervalCorrespondence
open MonoidalClosed

private theorem precomp_app {X X' X'' W : SSet.{u}} (a : X ⟶ X') (b : X' ⟶ X'') :
    (pre b).app W ≫ (pre a).app W = (pre (a ≫ b)).app W :=
  (congrArg (fun t ↦ t.app W) (pre_map a b)).symm

private theorem categoricalEquivalence_of_trivKan {K L : SSet.{u}} {g : K ⟶ L}
    (h : trivialKanFibrations g) : categoricalEquivalences g := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences] at h
  exact h.2

private theorem source_over_base (F : cylinder f ⟶ Y) (hF : F ≫ q = toBase f ≫ p) :
    ((correspondence f).sourceInclusion ≫ F) ≫ q = p :=
  (Category.assoc _ F q).trans ((congrArg ((correspondence f).sourceInclusion ≫ ·) hF).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) (sourceInclusion_sourceCoordinate f)).trans (Category.id_comp _))))

private theorem target_over_base :
    (correspondence f).targetInclusion ≫ toBase f ≫ p = f ≫ p :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (targetInclusion_sourceCoordinate f))

private abbrev GoodCylinder (F : cylinder f ⟶ Y) :=
  InvertsCartesian f F ∧ PreservesSourceInert p f q F

/-- The two cylinder restrictions give the actual algebra precomposition map
over the prescribed base. The target predicate selects one of the two cases. -/
private theorem exists_algebra_restriction_equiv [O.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hf : IsCategoricalFibration f)
    (hproj : HasProjectionLifts p f)
    (hco : ∀ z (hz : ¬ targetProperty f (vertexAt z 0)),
      IsLeftCofinal (inertCylinderComma p f z hz).ι)
    (P : (C ⟶ Y) → Prop)
    (hP : ∀ A, P A → IsAlgebra p f q A ∧ UnaryCase p f A)
    (hqual : ∀ F, F ≫ q = toBase f ≫ p → GoodCylinder p f q F →
      P ((correspondence f).targetInclusion ≫ F)) :
    ∃ θ : (mapsOverSubcomplex p q (IsOperadMap p q) : SSet.{u}) ⟶
          (mapsOverSubcomplex (f ≫ p) q P : SSet.{u}),
      θ ≫ mapsOverInclusion (f ≫ p) q P =
        mapsOverInclusion p q (IsOperadMap p q) ≫ (pre f).app Y ∧ categoricalEquivalences θ := by
  let : InnerFibration f := hf.innerFibration
  let : C.Quasicategory := SSet.quasicategory_of_innerFibration f
  let M := cylinder f
  let s : O ⟶ M := (correspondence f).sourceInclusion
  let t : C ⟶ M := (correspondence f).targetInclusion
  let r := toBase f
  let G := r ≫ p
  let T := targetProperty f
  let i := (fullSubcategory M T).ι
  let e := targetIso f
  let P₀ (A : (fullSubcategory M T : SSet.{u}) ⟶ Y) := P (e.inv ≫ A)
  let Q := GoodCylinder p f q
  let I := mapsOverInclusion G q Q
  let S := mapsOverInclusion p q (IsOperadMap p q)
  let U := mapsOverInclusion (f ≫ p) q P
  let V := mapsOverInclusion (i ≫ G) q P₀
  have hs : s ≫ r = 𝟙 O := sourceInclusion_sourceCoordinate f
  have hsG : s ≫ G = p :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hs)).trans (Category.id_comp _)
  have ht : t ≫ r = f := targetInclusion_sourceCoordinate f
  have hi : i = e.hom ≫ t := (targetIso_hom_targetInclusion f).symm
  have hi' : e.inv ≫ i = t :=
    (congrArg (e.inv ≫ ·) hi).trans (e.inv_hom_id_assoc _)
  have hT (A₀ : (fullSubcategory M T : SSet.{u}) ⟶ Y)
      (_ : A₀ ≫ q = i ≫ G) (hA₀ : P₀ A₀) :
      HasRelativeCommaLimits T A₀ q G := by
    let A := e.inv ≫ A₀
    obtain ⟨ha, hcase⟩ := hP A hA₀
    obtain ⟨F, hF⟩ := exists_cylinder_rightKan p f q A hp hq hf hproj ha hco hcase
    have h : e.hom ≫ A = A₀ := e.hom_inv_id_assoc _
    exact h ▸ hF.hasRelativeCommaLimits T (e.hom ≫ A) q G
  have hRel (F : M ⟶ Y) (hF : F ≫ q = G) :
      Q F ↔ IsPointwiseRelativeRightKanExtension T (i ≫ F) q G F ∧ P₀ (i ≫ F) := by
    have hE : e.hom ≫ t ≫ F = i ≫ F :=
      ((reassoc_of% (targetIso_hom_targetInclusion f)) F)
    have hE' : e.inv ≫ i ≫ F = t ≫ F := ((reassoc_of% hi') F)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hP' : P (t ≫ F) := hqual F hF h
      have hcase := (hP _ hP').2
      refine ⟨hE ▸ (leftToRight p f q hp hq hf hproj hco F hF h.1 h.2).2.2 hcase, ?_⟩
      change P (e.inv ≫ i ≫ F)
      exact hE'.symm ▸ hP'
    · have hP' : P (t ≫ F) := hE' ▸ (show P (e.inv ≫ i ≫ F) from h.2)
      obtain ⟨hA, hcase⟩ := hP _ hP'
      have hRK : IsPointwiseRelativeRightKanExtension T (e.hom ≫ t ≫ F) q G F := hE.symm ▸ h.1
      have hcross := invert_crossing_of_rightKan p f q hp hq hf hproj hco F hA hcase hRK
      exact ⟨invertsCartesian_of_crossings f F hcross,
        source_preserves_inert_of_rightKan p f q hp hq hf hproj hco F hA hcase hRK hcross⟩
  obtain ⟨res, hR⟩ := exists_mapsOverSubcomplex_precomp (p := q) i (a := i ≫ G) rfl
    (Q := Q) (Q' := P₀) (fun F hF h ↦ ((hRel F hF).1 h).2)
  have hRtriv := trivialKanFibrations_rightKanRestriction_filtered hq.categoricalFibrations hT hRel hR
  have hb : e.inv ≫ i ≫ G = f ≫ p :=
    ((reassoc_of% hi') G).trans (target_over_base p f)
  obtain ⟨T₀, hT₀⟩ := exists_mapsOverSubcomplex_precomp (p := q) e.inv hb
    (Q := P₀) (Q' := P) (fun _ _ h ↦ h)
  have hb' : e.hom ≫ f ≫ p = i ≫ G :=
    (congrArg (e.hom ≫ ·) (target_over_base p f).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) hi.symm))
  obtain ⟨T₁, hT₁⟩ := exists_mapsOverSubcomplex_precomp (p := q) e.hom hb'
    (Q := P) (Q' := P₀) fun F _ h ↦ by
      change P (e.inv ≫ e.hom ≫ F)
      exact (e.inv_hom_id_assoc F).symm ▸ h
  have j₀ : T₀ ≫ T₁ = 𝟙 _ := by
    apply (cancel_mono V).1
    calc
      _ = T₀ ≫ U ≫ (pre e.hom).app Y :=
        (Category.assoc _ _ _).trans (congrArg (T₀ ≫ ·) hT₁)
      _ = V ≫ (pre e.inv).app Y ≫ (pre e.hom).app Y :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre e.hom).app Y) hT₀).trans
          (Category.assoc _ _ _))
      _ = _ := by
        rw [precomp_app, Iso.hom_inv_id, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have j₁ : T₁ ≫ T₀ = 𝟙 _ := by
    apply (cancel_mono U).1
    calc
      _ = T₁ ≫ V ≫ (pre e.inv).app Y :=
        (Category.assoc _ _ _).trans (congrArg (T₁ ≫ ·) hT₀)
      _ = U ≫ (pre e.hom).app Y ≫ (pre e.inv).app Y :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre e.inv).app Y) hT₁).trans
          (Category.assoc _ _ _))
      _ = _ := by
        rw [precomp_app, Iso.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  let : IsIso T₀ := ⟨T₁, j₀, j₁⟩
  obtain ⟨φ, hφ⟩ := exists_mapsOverSubcomplex_precomp (p := q) s (a := p) (b := G) hsG
    (Q := Q) (Q' := IsOperadMap p q) (fun F hF h ↦
      ⟨source_over_base p f q F hF, fun a h' ↦ (Category.assoc a s F).symm ▸ h.2 a h'⟩)
  have hG : ∀ a, IsCartesianEdge (projection f) a → IsEquivalenceEdge (a ≫ G) :=
    invertsCartesian_of_crossings f G fun b ↦ by
      change IsEquivalenceEdge ((crossEdgeOver f b).left ≫ toBase f ≫ p)
      exact (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ p) (crossBase f b))).trans (SSet.const_comp _ _)).symm ▸
        isEquivalenceEdge_const _
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hPB : IsPullback s ((sourceFiberIso f).hom ≫ pullback.snd _ _) (projection f) v :=
    (IsPullback.of_hasPullback (projection f) v).of_iso (sourceFiberIso f).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
        erw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        exact ((sourceFiberIso f).inv_hom_id_assoc _).symm) (by simp; rfl) (by simp) (by simp)
  have hv : IsLeftCofinal v := by
    unfold v
    rw [← SSet.stdSimplex.δ_one_eq_const]
    exact isLeftCofinal_of_leftAnodyne LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
  have hQ (F : M ⟶ Y) (hF : F ≫ q = G) :
      Q F ↔ InvertsCartesian f F ∧ IsOperadMap p q (s ≫ F) := by
    refine ⟨fun h ↦ ⟨h.1, source_over_base p f q F hF, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    · intro a ha
      exact (Category.assoc a s F).symm ▸ h.2 a ha
    · intro a ha
      exact (Category.assoc a s F) ▸ h.2.2 a ha
  have hφtriv := trivialKanFibrations_mapsOverCartesianFiber hPB
    (isCartesianFibration_correspondence f) hv q hq.categoricalFibrations G hsG hG
    (IsOperadMap p q) hQ hφ
  obtain ⟨σ, hσ⟩ := exists_mapsOverSubcomplex_precomp (p := q) r (a := G) (b := p) rfl
    (Q := IsOperadMap p q) (Q' := Q) fun F _ h ↦ by
      refine ⟨invertsCartesian_of_crossings f (r ≫ F) fun b ↦ ?_, fun a ha ↦ ?_⟩
      · rw [← Category.assoc, crossBase, SSet.const_comp]
        exact isEquivalenceEdge_const _
      · change IsInertEdge q (a ≫ s ≫ r ≫ F)
        rw [← Category.assoc s, hs, Category.id_comp]
        exact h.2 a ha
  have hσφ : σ ≫ φ = 𝟙 _ := by
    apply (cancel_mono S).1
    rw [Category.assoc, hφ, ← Category.assoc, hσ, Category.assoc, precomp_app, hs,
      pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hσeq : categoricalEquivalences σ := categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalence_of_trivKan hφtriv) (hσφ.symm ▸ categoricalEquivalences.id_mem _)
  refine ⟨σ ≫ res ≫ T₀, ?_, categoricalEquivalences.comp_mem _ _ hσeq
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_of_trivKan hRtriv)
      (categoricalEquivalences.of_isIso _))⟩
  calc
    _ = σ ≫ res ≫ mapsOverInclusion (i ≫ G) q P₀ ≫ (pre e.inv).app Y :=
      (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (fun k ↦ σ ≫ res ≫ k) hT₀))
    _ = σ ≫ I ≫ (pre t).app Y := by
      rw [← Category.assoc res, hR, Category.assoc, precomp_app, hi']
    _ = _ := by rw [← Category.assoc, hσ, Category.assoc, precomp_app, ht]

end AlgebraEquivalence

section Direct

open HigherAlgebra.Quasicategory HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.SimplicialMap
open MonoidalClosed

private def firstClause (res : Prop) {P Q : Prop} (_ : (P ∧ Q) = res) : Prop := P

private abbrev Direct : Prop := firstClause HASpec.weakApproximationAlgebraEquivalence.{u} rfl

private theorem direct : Direct.{u} := by
  intro O Y hO hY p q hp hq C f hf hproj hw
  have hco (z : (cylinder f) _⦋0⦌) (hz : ¬ targetProperty f (vertexAt z 0)) :
      IsLeftCofinal (inertCylinderComma p f z hz).ι :=
    isLeftCofinal_inertCylinderComma p f z hz hf hw
  obtain ⟨θ, hθ⟩ := exists_mapsOverSubcomplex_precomp (p := q) f (a := f ≫ p) rfl
    (Q := IsOperadMap p q) (Q' := IsAlgebra p f q) (fun A _ h ↦ algebra_of_operadMap p f q hf hproj A h)
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro he
    obtain ⟨ψ, hψ, hψe⟩ := exists_algebra_restriction_equiv p f q hp hq hf hproj hco
      (IsAlgebra p f q) (fun _ h ↦ ⟨h, Or.inl he.categoricalEquivalences⟩)
      (fun F hF h ↦ (algebra_transport p f q hf hproj F hF
        (fun b ↦ h.1 _ (crossEdgeOver_isCartesian f b)) h.2).1)
    have h : ψ = θ := (cancel_mono (mapsOverInclusion (f ≫ p) q (IsAlgebra p f q))).1 (hψ.trans hθ.symm)
    exact IsCategoricalEquivalence.of_categoricalEquivalences _ (h ▸ hψe)
  · intro hk he
    let P (A : C ⟶ Y) := IsAlgebra p f q A ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ C, α ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) →
        IsEquivalenceEdge (α ≫ A)
    obtain ⟨ψ, hψ, hψe⟩ := exists_algebra_restriction_equiv p f q hp hq hf hproj hco P
      (fun _ h ↦ ⟨h.1, Or.inr ⟨hk, he, h.2⟩⟩)
      (fun F hF h ↦
        let hl := algebra_transport p f q hf hproj F hF
          (fun b ↦ h.1 _ (crossEdgeOver_isCartesian f b)) h.2
        ⟨hl.1, hl.2 hk⟩)
    exact ⟨ψ, hψ, IsCategoricalEquivalence.of_categoricalEquivalences _ hψe⟩


end Direct

end
end WeakApproximationAlgebra

open MonoidalClosed HigherToposTheory.SimplicialMap in
/-- Higher Algebra, Theorem 2.3.3.23. Restriction along a weak approximation
is an equivalence under the respective hypotheses on the unary fibers. -/
public theorem weakApproximationAlgebraEquivalence : HASpec.weakApproximationAlgebraEquivalence.{u} := by
  have h := WeakApproximationAlgebra.direct.{u}
  refine ⟨h, ?_⟩
  intro O O' hO hO' p q hp hq C hC f D i g w hi hg h₁ h₂
  subst f
  have : InnerFibration g := hg.innerFibration
  have : D.Quasicategory := quasicategory_of_innerFibration g
  have hq' : categoricalFibrations q := Operad.HasInertLifts.categoricalFibrations hq.1
  obtain ⟨θ, wθ, he, hl⟩ := h O O' p q hp hq D g hg h₁ h₂
  intro O₁ C₁ f₁ AlgO AlgD AlgDloc res AlgC AlgCloc
  let F := toEssentialImage (AlgD.ι ≫ res)
  have hf : IsCategoricalEquivalence F :=
    isCategoricalEquivalence_toEssentialImage_sectionSpaceRestrictTo
      hq' (Category.assoc i g p).symm hi _
  refine ⟨θ ≫ F, ?_, ?_, ?_⟩
  · exact toEssentialImage_sectionSpaceRestrictTo_comp_fst i g AlgO.ι AlgD θ wθ
  · intro heq
    exact (he (IsCategoricalEquivalence.of_categoricalEquivalences _
      ((FinitePointed.categoricalEquivalences_nerveFiberMap_one_comp_iff p
        (i := i) (g := g) rfl hi.categoricalEquivalences).mp heq.categoricalEquivalences))).comp hf
  · intro hk hw
    have ht := FinitePointed.categoricalEquivalences_nerveFiberMap_one
      (Category.assoc i g p).symm hi.categoricalEquivalences
    let g₁ := nerveFiberMap g (p := p) rfl (FinitePointed.obj 1)
    have eq : f₁ = nerveFiberMap i (Category.assoc i g p).symm
        (FinitePointed.obj 1) ≫ g₁ := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [f₁, g₁, nerveFiberMap, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
    rw [eq] at hw
    have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    obtain ⟨ψ, wψ, hψ⟩ := hl hk (simplicialGeometricWeakEquivalences.of_precomp _ g₁
      (simplicialGeometricWeakEquivalences_of_categoricalEquivalences ht) hw)
    let G := toEssentialImage (AlgDloc.ι ≫ res)
    have hG : IsCategoricalEquivalence G :=
      isCategoricalEquivalence_toEssentialImage_sectionSpaceRestrictTo
        hq' (Category.assoc i g p).symm hi _
    refine ⟨ψ ≫ G, ?_, hψ.comp hG⟩
    exact toEssentialImage_sectionSpaceRestrictTo_comp_fst i g AlgO.ι AlgDloc ψ wψ

end HABook
