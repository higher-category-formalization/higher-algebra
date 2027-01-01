module

public import HASpec.Ch03.S01.S01.I002
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherToposTheory.Chapter6.EssentialImageClosure
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Operad.ActiveNullaryProjectionCylinder
import all HABook.Ch03.S01.S01.I015
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import HigherToposTheory.Chapter1.NerveHornFillers
import HigherToposTheory.Chapter4.Idempotents

universe u

namespace HABook

section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

/-- The inclusion of an ambient subcomplex is monic on the corresponding undercategories,
including after restricting the endpoint to the same fiber on both sides. -/
private theorem mono_underOneAct_to_underOne {K X T : SSet.{u}}
    (A : X.Subcomplex) (p : K ⟶ (A : SSet.{u})) (a : T ⟶ (A : SSet.{u}))
    (b : T ⟶ X) (ha : a ≫ A.ι = b) :
    Mono (pullback.lift (pullback.fst a (simplicialUndercategoryProjection p))
      (pullback.snd a (simplicialUndercategoryProjection p) ≫
        simplicialUndercategoryChange p (𝟙 K) A.ι (by simp))
      (by
        rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
          ← pullback.condition, Category.assoc, ha]) :
      pullback a (simplicialUndercategoryProjection p) ⟶
        pullback b (simplicialUndercategoryProjection (p ≫ A.ι))) := by
  let m := simplicialUndercategoryChange (r := p ≫ A.ι) p (𝟙 K) A.ι (by simp)
  have hm : Mono m := by
    constructor
    intro Y g h hgh
    apply (simplicialUndercategoryHomEquiv p Y).injective
    apply Subtype.ext
    apply (cancel_mono A.ι).1
    have hchange (f : Y ⟶ simplicialUndercategory p) :
        (simplicialUndercategoryHomEquiv (p ≫ A.ι) Y (f ≫ m)).val =
          (simplicialUndercategoryHomEquiv p Y f).val ≫ A.ι := by
      rw [simplicialUndercategoryHomEquiv_change,
        show (𝟙 K ×ₘ 𝟙 Y) = 𝟙 (K, Y) from rfl,
        simplicialJoinBifunctor.map_id, Category.id_comp]
    rw [← hchange g, ← hchange h, hgh]
  constructor
  intro Y g h hgh
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) hgh
  · have hpost := congrArg (· ≫ pullback.snd _ _) hgh
    simp only [Category.assoc, pullback.lift_snd] at hpost
    exact (cancel_mono m).1 (by simpa only [m, Category.assoc] using hpost)

/-- Two relative limit cones in the functor category over the same diagram and base cone
have homotopic cone points, viewed as maps out of the parameter simplicial set. -/
private theorem areHomotopic_of_relativeLimitConePoints
    {K L X Y : SSet.{u}} [X.Quasicategory]
    (q : (ihom K).obj X ⟶ Y) [InnerFibration q]
    {c d : simplicialLeftCone L ⟶ (ihom K).obj X}
    (hc : PointwiseKanExtension.IsRelativeLimitDiagram q c)
    (hd : PointwiseKanExtension.IsRelativeLimitDiagram q d)
    (hDiagram : simplicialLeftConeDiagram.app L ≫ c = simplicialLeftConeDiagram.app L ≫ d)
    (hBase : c ≫ q = d ≫ q)
    {f g : K ⟶ X}
    (hf : simplicialLeftConePoint.app L ≫ c = SSet.const (functionSpaceVertexEquiv K X f))
    (hg : simplicialLeftConePoint.app L ≫ d = SSet.const (functionSpaceVertexEquiv K X g)) :
    AreHomotopic f g := by
  have h := (HigherAlgebra.Quasicategory.areHomotopic_of_isRelativeLimitDiagram
    q hc hd hDiagram hBase).comp_left (simplicialLeftConePoint.app L)
  rw [hf, hg] at h
  obtain ⟨i⟩ := h.iso_app_zero (stdSimplex.obj₀Equiv.symm 0)
  have constAt (a : ((ihom K).obj X) _⦋0⦌) :
      (SSet.const (X := (Δ[0] : SSet.{u})) a).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    simp
  rw [constAt, constAt] at i
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Operad.StrictConcatenation
open HigherAlgebra.Operad.SmashPattern (shape SpecifiedCone)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)
open HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open CartesianMonoidalCategory (lift fst snd)
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace OperadicComparison

noncomputable section

private abbrev D := nerve (Discrete (ULift.{u} (Fin 2)))
private abbrev W := shape (ULift.{u} (Fin 2))
private abbrev tip := simplicialLeftConePoint.app D.{u}
private abbrev legs := discreteConeLeg (J := ULift.{u} (Fin 2))

set_option maxHeartbeats 1500000 in
/-- Glue the two projection cylinders and test the relative limit at each parameter vertex. -/
private theorem strictRelativeLimitCone {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsInfinityOperad p)
    (F : (∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u}))
    (hF : IsConcat 2 p F) :
    let A := (actSub p : SSet.{u})
    let K := ∏ᶜ fun _ : Fin 2 ↦ A
    let a := Limits.Pi.map (fun _ : Fin 2 ↦ (actSub p).ι ≫ p)
    ∃ c : W.{u} ⟶ (ihom K).obj X,
      IsRelativeLimitDiagram ((ihom K).map p) c ∧
      tip ≫ c = SSet.const (functionSpaceVertexEquiv K X (F ≫ (actSub p).ι)) ∧
      (∀ i : ULift.{u} (Fin 2),
        discreteVertex i ≫ simplicialLeftConeDiagram.app D.{u} ≫ c =
          SSet.const (functionSpaceVertexEquiv K X (Pi.π _ i.down ≫ (actSub p).ι))) ∧
      (∀ i : ULift.{u} (Fin 2), legs i ≫ c ≫ (ihom K).map p =
        curry ((a ▷ Δ[1]) ≫ finProjNerve 2 i.down)) := by
  intro A K a
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  choose H hH₀ hH₁ hHp hHco using hF.2
  obtain ⟨l, ht, hl⟩ := exists_coneOfCylinders (J := ULift.{u} (Fin 2)) (F ≫ (actSub p).ι)
    (fun i ↦ H i.down) (fun i ↦ hH₀ i.down)
  have hleg (i : ULift.{u} (Fin 2)) :
      (legs i ▷ K) ≫ l = (β_ Δ[1] K).hom ≫ H i.down := by
    have e := congrArg ((β_ Δ[1] K).hom ≫ ·) (hl i)
    change (β_ Δ[1] K).hom ≫ (β_ K Δ[1]).hom ≫ (legs i ▷ K) ≫ l = _ at e
    rw [SymmetricCategory.symmetry_assoc] at e
    exact e
  have source (v : K _⦋0⦌) {T : SSet.{u}} (f : T ⟶ W.{u}) :
      f ≫ sliceLeft l v = lift (𝟙 T) (SSet.const v) ≫ (f ▷ K) ≫ l := by
    rw [sliceLeft, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, SSet.comp_const, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
  have slice (v : K _⦋0⦌) (i : ULift.{u} (Fin 2)) :
      legs i ≫ sliceLeft l v = lift (SSet.const v) (𝟙 _) ≫ H i.down := by
    rw [source, hleg, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
  have atTip (v : K _⦋0⦌) :
      tip ≫ sliceLeft l v = SSet.const ((F ≫ (actSub p).ι).app (op ⦋0⦌) v) := by
    rw [source, ht, ← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
  have atBase (v : K _⦋0⦌) (i : ULift.{u} (Fin 2)) :
      legs i ≫ sliceLeft l v ≫ p =
        nerveEdge (orderedBlockProjection
          (fun j ↦ ((Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app _ (a.app _ v)).obj 0)
          i.down) := by
    rw [← Category.assoc, slice, Category.assoc, hHp]
    change lift (SSet.const v) (𝟙 Δ[1]) ≫ (a ▷ Δ[1]) ≫ finProjNerve 2 i.down = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact finProjNerve_slice (a.app _ v) i.down
  let Z := HigherAlgebra.Operad.naturalPreoperad p
  let t := (HigherAlgebra.MarkedOver.isTerminalBase
    HigherAlgebra.Operad.const_mem_inertEdges).from Z
  have htp : t.hom.left.hom = p := HigherAlgebra.MarkedOver.hom_base _ _
  have pointwise (v : K _⦋0⦌) : IsRelativeLimitDiagram p (sliceLeft l v) := by
    let y := a.app (op ⦋0⦌) v
    let M (j : Fin 2) := ((Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) j).app _ y).obj 0
    have hsp : SpecifiedCone (sliceLeft l v ≫ p) := by
      refine ⟨finConcatObj M, fun i ↦ M i.down, fun i ↦ orderedBlockProjection M i.down,
        orderedBlockDecomposition M, ?_, atBase v⟩
      rw [← Category.assoc, atTip, SSet.const_comp]
      have hv : (F ≫ (actSub p).ι ≫ p).app (op ⦋0⦌) v =
          ComposableArrows.mk₀ (finConcatObj M) := by
        rw [hF.1]
        exact finConcatNerve_vertex y
      exact congrArg (SSet.const (X := (Δ[0] : SSet.{u}))) hv
    have hlim := (hsp.tests (HigherAlgebra.Operad.isMarkedOperad_naturalPreoperad hp)).1
      (sliceLeft l v) (by
        refine ⟨(congrArg (sliceLeft l v ≫ ·) htp), fun i ↦ ?_⟩
        apply (HigherAlgebra.Operad.marked_naturalPreoperad p).ge
        refine ⟨⟨_, _, _, atBase v i, (orderedBlockDecomposition M).1 i⟩, ?_⟩
        change IsCocartesianEdge p (legs i ≫ sliceLeft l v)
        rw [slice]
        exact hHco i.down v)
    exact (congrArg (fun k : X ⟶ FinitePointed.nerve.{u} =>
      IsRelativeLimitDiagram k (sliceLeft l v)) htp) ▸ hlim
  refine ⟨transpose l, isRelativeLimitDiagram_ihom_of_pointwise p _ (fun v ↦ ?_), ?_, ?_, ?_⟩
  · rw [transpose_evalAtVertex]
    exact pointwise v
  · rw [comp_transpose, ht, transpose, ← Category.assoc,
      CartesianMonoidalCategory.braiding_hom_snd]
    exact HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.uncurry_const_functionSpaceVertexEquiv
      (F ≫ (actSub p).ι) |>.symm |> congrArg curry |>.trans (curry_uncurry _)
  · intro i
    rw [← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, comp_transpose, hleg]
    rw [transpose, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    rw [← curry_natural_left]
    have eq : K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd,
          stdSimplex.δ_zero_eq_const]
        simp only [SSet.comp_const]
    rw [eq, Category.assoc, hH₁]
    rw [← HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.uncurry_const_functionSpaceVertexEquiv,
      curry_uncurry]
  · intro i
    rw [← Category.assoc, comp_transpose, hleg, transpose, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp, ← curry_natural_right, hHp]
    rfl

end

end OperadicComparison

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Operad.StrictConcatenation
open HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace OperadicComparison

set_option maxHeartbeats 1200000 in
private theorem strictAmbientUnique {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsInfinityOperad p)
    {F G : (∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat 2 p F) (hG : IsConcat 2 p G) :
    AreHomotopic (F ≫ (actSub p).ι) (G ≫ (actSub p).ι) := by
  let K := ∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{u})
  let P := (ihom K).map p
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : InnerFibration ((ihom K).map p) := inferInstance
  have : ((ihom K).obj X).Quasicategory := inferInstance
  obtain ⟨c, hc, hcTip, hcLeg, hcOver⟩ := strictRelativeLimitCone hp F hF
  obtain ⟨d, hd, hdTip, hdLeg, hdOver⟩ := strictRelativeLimitCone hp G hG
  have diagrams : simplicialLeftConeDiagram.app D.{u} ≫ c =
      simplicialLeftConeDiagram.app D.{u} ≫ d := by
    obtain ⟨χ⟩ := nonempty_isColimit_discreteVertex (ULift.{u} (Fin 2))
    apply Cofan.IsColimit.hom_ext χ
    intro i
    change discreteVertex i ≫ simplicialLeftConeDiagram.app D.{u} ≫ c =
      discreteVertex i ≫ simplicialLeftConeDiagram.app D.{u} ≫ d
    exact (hcLeg i).trans (hdLeg i).symm
  have commonLegs (i : ULift.{u} (Fin 2)) : legs i ≫ (c ≫ P) = legs i ≫ (d ≫ P) :=
    (hcOver i).trans (hdOver i).symm
  have commonTip : tip ≫ (c ≫ P) = tip ≫ (d ≫ P) := by
    have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) (commonLegs ⟨0⟩)
    simpa only [← Category.assoc, δ_one_discreteConeLeg] using h
  let x := SSet.yonedaEquiv (tip ≫ (c ≫ P))
  have hx : tip ≫ (c ≫ P) = SSet.const x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨e, _, he⟩ := existsUnique_discreteCone x (fun i ↦ legs i ≫ (c ≫ P))
    (fun i ↦ by rw [← Category.assoc, δ_one_discreteConeLeg, hx])
  have base : c ≫ P = d ≫ P :=
    (he _ ⟨hx, fun _ ↦ rfl⟩).trans (he _ ⟨commonTip.symm.trans hx, fun i ↦ (commonLegs i).symm⟩).symm
  exact HABook.areHomotopic_of_relativeLimitConePoints P hc hd diagrams base hcTip hdTip

end OperadicComparison

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Opposite SSet
open HigherToposTheory
open HigherToposTheory.SliceClassification (areHomotopic_of_homotopy homEdge homEdge_yoneda)
open HigherAlgebra.Quasicategory (homotopyOfCylinder)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open CartesianMonoidalCategory (lift)
open MonoidalCategory
open scoped Simplicial

namespace OperadicComparison

open StrictConcatenation

private theorem activeEquivalenceCylinder {D X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u})
    {f g : D ⟶ (actSub p : SSet.{u})} (h : AreHomotopic (f ≫ (actSub p).ι) (g ≫ (actSub p).ι)) :
    ∃ H : SSet.Homotopy f g, ∀ x : D _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h ≫ (actSub p).ι) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  have e (x : D _⦋0⦌) : IsEquivalenceEdge (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) := by
    rw [← homEdge_yoneda, isEquivalenceEdge_edge_iff]
    exact hH x
  have act (x : D _⦋0⦌) :
      StrictConcatenation.activeOver p (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) := by
    obtain ⟨M, N, k, hk⟩ := NerveSimplices.edge_exists ((lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) ≫ p)
    have eq := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor (e x) p
    change nerveEdge k = _ at hk
    have : IsIso k := FactorizationSystems.isIso_of_isEquivalenceEdge (hk ▸ eq)
    exact ⟨_, _, k, hk.symm, FinitePointed.active_iso _ _ (asIso k)⟩
  obtain ⟨J, hJ⟩ := StrictConcatenation.cylinder_lifts_active p H.h (actSub p) (fun _ _ ↦ Iff.rfl)
    f g H.h₀ H.h₁ act
  refine ⟨homotopyOfCylinder J ?_ ?_, fun x ↦ ?_⟩
  · apply (cancel_mono (actSub p).ι).1
    rw [Category.assoc, hJ, H.h₀]
  · apply (cancel_mono (actSub p).ι).1
    rw [Category.assoc, hJ, H.h₁]
  · change IsEquivalenceEdge (lift (SSet.const x) (𝟙 Δ[1]) ≫ J ≫ (actSub p).ι)
    rw [hJ]
    exact e x

private theorem activeSub_eq {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    actSub p = HABook.activeSub p := by
  ext n s
  exact (HABook.mem_activeSub_iff p s).symm

private theorem activeAreHomotopic {D X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) {f g : D ⟶ (actSub p : SSet.{u})}
    (h : AreHomotopic (f ≫ (actSub p).ι) (g ≫ (actSub p).ι)) : AreHomotopic f g := by
  have : InnerFibration (actSub p).ι := by
    rw [activeSub_eq p]
    exact HABook.innerFibration_activeSub p
  let : (actSub p : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (actSub p).ι
  have reflect (A : X.Subcomplex) (ha : A = HABook.activeSub p) (e : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}))
      (he : IsEquivalenceEdge (e ≫ A.ι)) : IsEquivalenceEdge e := by
    subst A
    exact HABook.isEquivalenceEdge_activeSub p e he
  obtain ⟨H, hH⟩ := activeEquivalenceCylinder p h
  apply areHomotopic_of_homotopy H
  intro x
  rw [← isEquivalenceEdge_edge_iff, homEdge_yoneda]
  simpa only [Category.assoc] using
    reflect (actSub p) (activeSub_eq p) (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h) (hH x)

end OperadicComparison

end

section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge nerveEdge
  simplicialRightCone simplicialRightConeDiagram simplicialUndercategory
  simplicialUndercategoryChange simplicialUndercategoryChange_projection
  simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped CategoryTheory.Prod Simplicial

open HigherToposTheory (IsEquivalenceEdge simplicialRightConeVertex)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk)

set_option maxHeartbeats 2000000 in
/-- Apply the weak clause of 3.1.1.15 to the original comparison map. -/
private theorem exactWeakTransfer :
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let fiberOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let fiberOneToAct {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      fiberOne p ⟶ (actSub p : SSet.{u}) :=
    let fst₁ : fiberOne p ⟶ X := pullback.fst _ _
    SSet.Subcomplex.lift fst₁ (by
      intro n s hs α
      obtain ⟨t, rfl⟩ := hs
      refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, by ext x; rfl⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      have hcond : p.app n (fst₁.app n t) =
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n
              ((pullback.snd p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).app n t) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p)
            (g := (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) n) t
      have hmap : p.app (op ⦋1⦌) (X.map α.op (fst₁.app n t)) =
          FinitePointed.nerve.map α.op (p.app n (fst₁.app n t)) :=
        ConcreteCategory.congr_hom (p.naturality α.op) (fst₁.app n t)
      rw [hmap, hcond]
      change FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) = _
      have hcomp : FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) =
          FinitePointed.nerve.map (α ≫ SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
        rw [op_comp, FinitePointed.nerve.map_comp]; rfl
      rw [hcomp]
      have hα : α ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext k; exact congrArg Fin.val (Fin.eq_zero _)
      rw [hα]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [nerveEdge]
        exact (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0)
  let underOneAct {X K : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (f : K ⟶ (actSub p : SSet.{u})) : SSet.{u} :=
    pullback (fiberOneToAct p) (simplicialUndercategoryProjection f)
  let IsWeakOperadicColimit {O C K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        intro n s hs α
        obtain ⟨⟨t, ht⟩, rfl⟩ := hs
        obtain ⟨M, N, f, hf, hact⟩ := ht α
        refine ⟨M, N, f, ?_, hact⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp [SSet.yonedaEquiv_comp])
    let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
      apply (cancel_mono (actSub r).ι).1
      have hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q :=
        SSet.Subcomplex.lift_ι _ _
      rw [Category.assoc, Category.assoc, hqAct, ← Category.assoc (fiberOneToAct (q ≫ r))]
      change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
      exact pullback.lift_fst _ _ _
    let i := simplicialRightConeDiagram.app K
    let p := i ≫ pbar
    let resC : underOneAct (q ≫ r) pbar ⟶ underOneAct (q ≫ r) p :=
      pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))
        (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
          pullback.condition])
    let postC : underOneAct (q ≫ r) p ⟶ underOneAct r (p ≫ qAct) :=
      pullback.lift (pullback.fst _ _ ≫ qOne)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp))
        (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
          ← Category.assoc, pullback.condition, Category.assoc])
    let postCbar : underOneAct (q ≫ r) pbar ⟶ underOneAct r (pbar ≫ qAct) :=
      pullback.lift (pullback.fst _ _ ≫ qOne)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))
        (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
          ← Category.assoc, pullback.condition, Category.assoc])
    let resO : underOneAct r (pbar ≫ qAct) ⟶ underOneAct r (p ≫ qAct) :=
      pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]))
        (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
          pullback.condition])
    let ψ : underOneAct (q ≫ r) pbar ⟶ pullback postC resO :=
      pullback.lift resC postCbar (by
        apply pullback.hom_ext
        · simp [resC, postC, postCbar, resO]
        · calc (resC ≫ postC) ≫ pullback.snd _ _
              = resC ≫ (postC ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = resC ≫ (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := by
                  rw [pullback.lift_snd]
            _ = (resC ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp) :=
                  (Category.assoc _ _ _).symm
            _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p])) ≫
                  simplicialUndercategoryChange p (𝟙 _) qAct (by simp) := by
                  rw [pullback.lift_snd]
            _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]) ≫
                  simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := Category.assoc _ _ _
            _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := by
                  congr 1
                  apply (HigherToposTheory.simplicialUndercategoryHomEquiv (p ≫ qAct) _).injective
                  apply Subtype.ext
                  let U := HigherToposTheory.simplicialUndercategory pbar
                  have hc1 : (HigherToposTheory.simplicialUndercategoryHomEquiv p U
                      (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))).val =
                      HigherToposTheory.simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫
                        (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                        𝟙 _ := by
                    simpa only [Category.id_comp] using
                      HigherToposTheory.simplicialUndercategoryHomEquiv_change
                        pbar i (𝟙 _) (by simp [p]) (𝟙 U)
                  have hc2 : (HigherToposTheory.simplicialUndercategoryHomEquiv (pbar ≫ qAct) U
                      (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))).val =
                      HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 U) ≫
                        (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                        qAct := by
                    simpa only [Category.id_comp] using
                      HigherToposTheory.simplicialUndercategoryHomEquiv_change
                        pbar (𝟙 _) qAct (by simp) (𝟙 U)
                  simp only [HigherToposTheory.simplicialUndercategoryHomEquiv_change]
                  rw [hc1, hc2]
                  simp only [U, ← Category.assoc, ← Functor.map_comp, prod_comp,
                    Category.id_comp, Category.comp_id]
            _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp)) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) :=
                  (Category.assoc _ _ _).symm
            _ = (postCbar ≫ pullback.snd _ _) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) := by
                  rw [pullback.lift_snd]
            _ = postCbar ≫ (pullback.snd _ _ ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := Category.assoc _ _ _
            _ = postCbar ≫ (resO ≫ pullback.snd _ _) := by rw [pullback.lift_snd]
            _ = (postCbar ≫ resO) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm)
    trivialKanFibrations ψ
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    ∀ (K : SSet.{u})
      (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})),
      let e (x : (simplicialRightCone K) _⦋0⦌) :=
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H ≫ (actSub (q ≫ r)).ι
      (∀ x, IsEquivalenceEdge (e x)) →
      (IsWeakOperadicColimit r q (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ↔
        IsWeakOperadicColimit r q (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H)) := by
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct IsWeakOperadicColimit O C _ _ r q hO hC hq K H e he
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hqco (x : (simplicialRightCone K) _⦋0⦌) : IsCocartesianEdge q (e x) := by
    let a := Edge.mk' (SSet.yonedaEquiv (e x))
    have : IsIso (homMk a) := he x
    have h := HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk q a
    change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e x))) at h
    rwa [Equiv.symm_apply_apply] at h
  have hOe (x : (simplicialRightCone K) _⦋0⦌) : IsEquivalenceEdge (e x ≫ q) := by
    let a := Edge.mk' (SSet.yonedaEquiv (e x))
    have : IsIso (homMk a) := he x
    have hmap : IsIso ((mapHomotopyCategory q).map (homMk a)) := inferInstance
    rw [mapHomotopyCategory_map_homMk] at hmap
    have h := (isEquivalenceEdge_edge_iff (a.map q)).2 hmap
    change IsEquivalenceEdge
      (SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (SSet.yonedaEquiv (e x)))) at h
    simpa only [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply] using h
  exact (HABook.operadicColimitCocartesianInvariance O C r q hO hC hq K H hqco
    (hOe (simplicialRightConeVertex K))).1

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeFunctor simplicialUndercategoryChange
  simplicialUndercategoryChange_projection simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)

open HigherAlgebra.Operad.OrderedBinary

namespace OrderedComparison

/-- Identify the literal base maps in the reviewed target with the ordered block maps. -/
private theorem orderedBaseLiteral :
  let binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (M.arity + N.arity)
  let binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩
  let binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩
  let binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩
  let binConcatHomotopy (which : Fin 2) :
      ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down, which with
        | 0, _ => binConcatObj p.1.1 p.1.2
        | 1, 0 => p.1.1
        | 1, 1 => p.1.2
      map {p q} f :=
        match p, q, f, which with
        | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
        fin_cases i <;> fin_cases which <;> dsimp only
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · rfl
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
        rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
        rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj1]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              rw [f.1.1.map_point]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj2]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              rw [f.1.2.map_point]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply] }
  let binProjNerve (which : Fin 2) :
      (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app n := TypeCat.ofHom fun x ↦
        let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
        let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
        let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
      naturality {n m} g := by
        ext x; rfl }
  let binConcatNerve :
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    ι₀ ≫ binProjNerve 0
  binConcatNerve = OrderedBinary.binConcatNerve.{u} ∧ ∀ i, binProjNerve i = OrderedBinary.binProjNerve i := by
  intro binConcatObj binConcatMap binProj1 binProj2 binConcatHomotopy binProjNerve binConcatNerve
  have hmap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatMap f g = OrderedBinary.binConcatMap f g := by
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    · rcases x with ⟨k⟩
      dsimp only [binConcatMap, OrderedBinary.binConcatMap]
      cases (finSumFinEquiv (m := M.arity) (n := N.arity)).symm k with
      | inl a =>
        cases f.toFun (some ⟨a⟩) with
        | none => rfl
        | some b => rcases b with ⟨b⟩; rfl
      | inr a =>
        cases g.toFun (some ⟨a⟩) with
        | none => rfl
        | some b => rcases b with ⟨b⟩; rfl
  have hleft (M N : FinitePointed.{u}) : binProj1 M N = OrderedBinary.binProj1 M N := by
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    · rcases x with ⟨k⟩
      dsimp only [binProj1, OrderedBinary.binProj1]
      cases (finSumFinEquiv (m := M.arity) (n := N.arity)).symm k <;> rfl
  have hright (M N : FinitePointed.{u}) : binProj2 M N = OrderedBinary.binProj2 M N := by
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    · rcases x with ⟨k⟩
      dsimp only [binProj2, OrderedBinary.binProj2]
      cases (finSumFinEquiv (m := M.arity) (n := N.arity)).symm k <;> rfl
  have hhom (i : Fin 2) : binConcatHomotopy i = OrderedBinary.binConcatHomotopy.{u} i := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    rcases X with ⟨M, ⟨j⟩⟩
    rcases Y with ⟨N, ⟨k⟩⟩
    fin_cases j <;> fin_cases k
    · fin_cases i <;>
        change binConcatMap f.1.1 f.1.2 = 𝟙 _ ≫ OrderedBinary.binConcatMap f.1.1 f.1.2 ≫ 𝟙 _ <;>
        rw [Category.id_comp, Category.comp_id, hmap]
    · fin_cases i
      · change binProj1 M.1 M.2 ≫ f.1.1 = 𝟙 _ ≫ (OrderedBinary.binProj1 M.1 M.2 ≫ f.1.1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, hleft]
      · change binProj2 M.1 M.2 ≫ f.1.2 = 𝟙 _ ≫ (OrderedBinary.binProj2 M.1 M.2 ≫ f.1.2) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, hright]
    · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
    · fin_cases i
      · change f.1.1 = 𝟙 _ ≫ f.1.1 ≫ 𝟙 _
        simp
      · change f.1.2 = 𝟙 _ ≫ f.1.2 ≫ 𝟙 _
        simp
  have hproj (i : Fin 2) : binProjNerve i = OrderedBinary.binProjNerve i := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change _ ⋙ binConcatHomotopy i = _ ⋙ OrderedBinary.binConcatHomotopy i
    rw [hhom]
  exact ⟨congrArg (fun k ↦ ι₀ ≫ k) (hproj 0), hproj⟩

set_option maxHeartbeats 2000000 in
/-- Transport a strict indexed witness to the ordered pair in the definition. -/
private theorem exactBinaryExistence :
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (M.arity + N.arity)
  let binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩
  let binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩
  let binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩
  let binConcatHomotopy (which : Fin 2) :
      ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down, which with
        | 0, _ => binConcatObj p.1.1 p.1.2
        | 1, 0 => p.1.1
        | 1, 1 => p.1.2
      map {p q} f :=
        match p, q, f, which with
        | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
        fin_cases i <;> fin_cases which <;> dsimp only
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · rfl
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
        rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
        rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj1]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              rw [f.1.1.map_point]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj2]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              rw [f.1.2.map_point]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply] }
  let binProjNerve (which : Fin 2) :
      (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app n := TypeCat.ofHom fun x ↦
        let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
        let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
        let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
      naturality {n m} g := by
        ext x; rfl }
  let binConcatNerve :
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    ι₀ ≫ binProjNerve 0
  let IsBinConcat {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = (pAct ⊗ₘ pAct) ≫ binConcatNerve ∧
    (∃ H₁ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₁ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₁ = fst _ _ ≫ (actSub p).ι ∧
      H₁ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 0 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₁)) ∧
    (∃ H₂ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₂ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₂ = snd _ _ ≫ (actSub p).ι ∧
      H₂ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 1 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₂))
  ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}),
    (∃ F, StrictConcatenation.IsConcat 2 r F) → ∃ F, IsBinConcat r F := by
  intro active activeEdge actSub binConcatObj binConcatMap binProj1
    binProj2 binConcatHomotopy binProjNerve binConcatNerve IsBinConcat O _ r h
  obtain ⟨F, hF⟩ := h
  obtain ⟨hb, hlegs⟩ := strictlyOrdered r F hF
  refine ⟨pairToFinTwo (StrictConcatenation.actSub r : SSet.{u}) ≫ F, ?_, ?_, ?_⟩
  · exact hb.trans (congrArg (_ ≫ ·) orderedBaseLiteral.1.symm)
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 0
    exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 0).symm), hco⟩
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 1
    exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 1).symm), hco⟩

end OrderedComparison

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

open HigherToposTheory (AreHomotopic IsCocartesianEdge nerveEdge simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeFunctor simplicialUndercategoryChange
  simplicialUndercategoryChange_projection simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)

open HigherAlgebra.Operad.OrderedBinary

namespace OrderedComparison

set_option maxHeartbeats 2000000 in
/-- Compare the indexed cones, then reflect the homotopy into the active subcomplex. -/
private theorem exactBinaryUniqueness :
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (M.arity + N.arity)
  let binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩
  let binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩
  let binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩
  let binConcatHomotopy (which : Fin 2) :
      ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down, which with
        | 0, _ => binConcatObj p.1.1 p.1.2
        | 1, 0 => p.1.1
        | 1, 1 => p.1.2
      map {p q} f :=
        match p, q, f, which with
        | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
        fin_cases i <;> fin_cases which <;> dsimp only
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · rfl
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
        rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
        rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj1]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              rw [f.1.1.map_point]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj2]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              rw [f.1.2.map_point]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply] }
  let binProjNerve (which : Fin 2) :
      (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app n := TypeCat.ofHom fun x ↦
        let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
        let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
        let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
      naturality {n m} g := by
        ext x; rfl }
  let binConcatNerve :
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    ι₀ ≫ binProjNerve 0
  let IsBinConcat {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = (pAct ⊗ₘ pAct) ≫ binConcatNerve ∧
    (∃ H₁ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₁ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₁ = fst _ _ ≫ (actSub p).ι ∧
      H₁ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 0 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₁)) ∧
    (∃ H₂ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₂ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₂ = snd _ _ ≫ (actSub p).ι ∧
      H₂ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 1 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₂))
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad X p → ∀ F G, IsBinConcat p F → IsBinConcat p G → AreHomotopic F G := by
  intro inert active ρ isInfinityOperad activeEdge actSub binConcatObj binConcatMap binProj1
    binProj2 binConcatHomotopy binProjNerve binConcatNerve IsBinConcat X _ p hp F G hF hG
  let A := (actSub p : SSet.{u})
  let j := (actSub p).ι
  let a := j ≫ p
  have hBase : OrderedBinary.pairToFinTwo FinitePointed.nerve.{u} ≫
      StrictConcatenation.finConcatNerve 2 = binConcatNerve :=
    orderedConcatNerve.trans orderedBaseLiteral.1.symm
  have hProj (i : Fin 2) : (OrderedBinary.pairToFinTwo FinitePointed.nerve.{u} ▷ Δ[1]) ≫
      StrictConcatenation.finProjNerve 2 i = binProjNerve i :=
    (orderedProjNerve i).trans (orderedBaseLiteral.2 i).symm
  have toIndexed (T : A ⊗ A ⟶ A) (hT : IsBinConcat p T) :
      StrictConcatenation.IsConcat 2 p (OrderedBinary.finTwoToPair A ≫ T) := by
    apply OrderedBinary.strictFinTwo_of_ordered p binConcatNerve binProjNerve hBase hProj T hT.1
    intro i
    change ∃ H : (A ⊗ A) ⊗ Δ[1] ⟶ X, ι₀ ≫ H = T ≫ j ∧
      ι₁ ≫ H = (if i = 0 then fst A A else snd A A) ≫ j ∧
      H ≫ p = ((a ⊗ₘ a) ⊗ₘ 𝟙 _) ≫ binProjNerve i ∧
      ∀ x, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)
    by_cases h : i = 0
    · subst i
      simpa only [ite_true] using hT.2.1
    · have h' : i = 1 := by fin_cases i <;> simp_all
      subst i
      simpa only [ite_false, show (1 : Fin 2) ≠ 0 by decide] using hT.2.2
  have h := OperadicComparison.strictAmbientUnique (show HigherAlgebra.Operad.IsInfinityOperad p from hp)
    (toIndexed F hF) (toIndexed G hG)
  have h' := h.comp_left (OrderedBinary.pairToFinTwo A)
  have eq (S : A ⊗ A ⟶ A) :
      OrderedBinary.pairToFinTwo A ≫ (OrderedBinary.finTwoToPair A ≫ S) ≫ j = S ≫ j := by
    simp only [← Category.assoc, OrderedBinary.pairToFinTwo_finTwoToPair, Category.id_comp]
  change AreHomotopic
    (OrderedBinary.pairToFinTwo A ≫ (OrderedBinary.finTwoToPair A ≫ F) ≫ j)
    (OrderedBinary.pairToFinTwo A ≫ (OrderedBinary.finTwoToPair A ≫ G) ≫ j) at h'
  rw [eq, eq] at h'
  exact OperadicComparison.activeAreHomotopic p h'

end OrderedComparison

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeFunctor simplicialUndercategoryChange
  simplicialUndercategoryChange_projection simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)

open HigherAlgebra.Operad.OrderedBinary

namespace OrderedComparison

private theorem vertexInActive {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (x : C _⦋0⦌) : x ∈ (HigherAlgebra.Operad.StrictConcatenation.actSub p).obj (op ⦋0⦌) := by
  intro α
  have hα : α = SimplexCategory.σ (0 : Fin 1) := by
    ext j
    exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) _)
  let z := (p.app (op ⦋0⦌) x).obj 0
  refine ⟨z, z, 𝟙 _, ?_, by rfl⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, HigherToposTheory.yonedaEquiv_nerveEdge,
    hα, NatTrans.naturality_apply]
  have hz : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ z := ComposableArrows.ext₀ rfl
  rw [hz]
  exact nerve.σ₀_mk₀_eq z

set_option maxHeartbeats 2000000 in
/-- Test at a nullary object and transfer along the first projection. -/
private theorem exactRemoveNullary :
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let fiberOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let fiberOneToAct {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      fiberOne p ⟶ (actSub p : SSet.{u}) :=
    let fst₁ : fiberOne p ⟶ X := pullback.fst _ _
    SSet.Subcomplex.lift fst₁ (by
      intro n s hs α
      obtain ⟨t, rfl⟩ := hs
      refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, by ext x; rfl⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      have hcond : p.app n (fst₁.app n t) =
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n
              ((pullback.snd p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).app n t) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p)
            (g := (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) n) t
      have hmap : p.app (op ⦋1⦌) (X.map α.op (fst₁.app n t)) =
          FinitePointed.nerve.map α.op (p.app n (fst₁.app n t)) :=
        ConcreteCategory.congr_hom (p.naturality α.op) (fst₁.app n t)
      rw [hmap, hcond]
      change FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) = _
      have hcomp : FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) =
          FinitePointed.nerve.map (α ≫ SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
        rw [op_comp, FinitePointed.nerve.map_comp]; rfl
      rw [hcomp]
      have hα : α ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext k; exact congrArg Fin.val (Fin.eq_zero _)
      rw [hα]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [nerveEdge]
        exact (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0)
  let underOneAct {X K : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (f : K ⟶ (actSub p : SSet.{u})) : SSet.{u} :=
    pullback (fiberOneToAct p) (simplicialUndercategoryProjection f)
  let binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (M.arity + N.arity)
  let binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩
  let binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩
  let binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩
  let binConcatHomotopy (which : Fin 2) :
      ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down, which with
        | 0, _ => binConcatObj p.1.1 p.1.2
        | 1, 0 => p.1.1
        | 1, 1 => p.1.2
      map {p q} f :=
        match p, q, f, which with
        | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
        fin_cases i <;> fin_cases which <;> dsimp only
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · rfl
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
        rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
        rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj1]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              rw [f.1.1.map_point]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj2]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              rw [f.1.2.map_point]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply] }
  let binProjNerve (which : Fin 2) :
      (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app n := TypeCat.ofHom fun x ↦
        let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
        let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
        let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
      naturality {n m} g := by
        ext x; rfl }
  let binConcatNerve :
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    ι₀ ≫ binProjNerve 0
  let IsBinConcat {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = (pAct ⊗ₘ pAct) ≫ binConcatNerve ∧
    (∃ H₁ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₁ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₁ = fst _ _ ≫ (actSub p).ι ∧
      H₁ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 0 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₁)) ∧
    (∃ H₂ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₂ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₂ = snd _ _ ≫ (actSub p).ι ∧
      H₂ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 1 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₂))
  let IsWeakOperadicColimit {O C K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        intro n s hs α
        obtain ⟨⟨t, ht⟩, rfl⟩ := hs
        obtain ⟨M, N, f, hf, hact⟩ := ht α
        refine ⟨M, N, f, ?_, hact⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp [SSet.yonedaEquiv_comp])
    let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
      pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
      apply (cancel_mono (actSub r).ι).1
      have hqAct : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q :=
        SSet.Subcomplex.lift_ι _ _
      rw [Category.assoc, Category.assoc, hqAct, ← Category.assoc (fiberOneToAct (q ≫ r))]
      change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
      exact pullback.lift_fst _ _ _
    let i := simplicialRightConeDiagram.app K
    let p := i ≫ pbar
    let resC : underOneAct (q ≫ r) pbar ⟶ underOneAct (q ≫ r) p :=
      pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))
        (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
          pullback.condition])
    let postC : underOneAct (q ≫ r) p ⟶ underOneAct r (p ≫ qAct) :=
      pullback.lift (pullback.fst _ _ ≫ qOne)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp))
        (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
          ← Category.assoc, pullback.condition, Category.assoc])
    let postCbar : underOneAct (q ≫ r) pbar ⟶ underOneAct r (pbar ≫ qAct) :=
      pullback.lift (pullback.fst _ _ ≫ qOne)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))
        (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
          ← Category.assoc, pullback.condition, Category.assoc])
    let resO : underOneAct r (pbar ≫ qAct) ⟶ underOneAct r (p ≫ qAct) :=
      pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]))
        (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
          pullback.condition])
    let ψ : underOneAct (q ≫ r) pbar ⟶ pullback postC resO :=
      pullback.lift resC postCbar (by
        apply pullback.hom_ext
        · simp [resC, postC, postCbar, resO]
        · calc (resC ≫ postC) ≫ pullback.snd _ _
              = resC ≫ (postC ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = resC ≫ (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := by
                  rw [pullback.lift_snd]
            _ = (resC ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp) :=
                  (Category.assoc _ _ _).symm
            _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p])) ≫
                  simplicialUndercategoryChange p (𝟙 _) qAct (by simp) := by
                  rw [pullback.lift_snd]
            _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]) ≫
                  simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := Category.assoc _ _ _
            _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := by
                  congr 1
                  apply (HigherToposTheory.simplicialUndercategoryHomEquiv (p ≫ qAct) _).injective
                  apply Subtype.ext
                  let U := HigherToposTheory.simplicialUndercategory pbar
                  have hc1 : (HigherToposTheory.simplicialUndercategoryHomEquiv p U
                      (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))).val =
                      HigherToposTheory.simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫
                        (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                        𝟙 _ := by
                    simpa only [Category.id_comp] using
                      HigherToposTheory.simplicialUndercategoryHomEquiv_change
                        pbar i (𝟙 _) (by simp [p]) (𝟙 U)
                  have hc2 : (HigherToposTheory.simplicialUndercategoryHomEquiv (pbar ≫ qAct) U
                      (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))).val =
                      HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 U) ≫
                        (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                        qAct := by
                    simpa only [Category.id_comp] using
                      HigherToposTheory.simplicialUndercategoryHomEquiv_change
                        pbar (𝟙 _) qAct (by simp) (𝟙 U)
                  simp only [HigherToposTheory.simplicialUndercategoryHomEquiv_change]
                  rw [hc1, hc2]
                  simp only [U, ← Category.assoc, ← Functor.map_comp, prod_comp,
                    Category.id_comp, Category.comp_id]
            _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp)) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) :=
                  (Category.assoc _ _ _).symm
            _ = (postCbar ≫ pullback.snd _ _) ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) := by
                  rw [pullback.lift_snd]
            _ = postCbar ≫ (pullback.snd _ _ ≫
                  simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := Category.assoc _ _ _
            _ = postCbar ≫ (resO ≫ pullback.snd _ _) := by rw [pullback.lift_snd]
            _ = (postCbar ≫ resO) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm)
    trivialKanFibrations ψ
  let IsOperadicColimitFor {O C K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (F : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}))
      (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    ∀ c : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
      IsWeakOperadicColimit r q (pbar ≫ lift (𝟙 _) (SSet.const c) ≫ F)
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    ∀ (K : SSet.{u}) (c : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})),
      (∃ F, IsBinConcat (q ≫ r) F ∧ IsOperadicColimitFor r q F c) →
      IsWeakOperadicColimit r q c := by
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct binConcatObj binConcatMap binProj1 binProj2
    binConcatHomotopy binProjNerve binConcatNerve IsBinConcat IsWeakOperadicColimit
    IsOperadicColimitFor O C _ _ r q hO hC hq K c hc
  let p := q ≫ r
  let A := actSub p
  let a := A.ι ≫ p
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨F, hF, hw⟩ := hc
  let family : ULift.{u} (Fin 0) → C _⦋0⦌ := fun i ↦ Fin.elim0 i.down
  obtain ⟨z₀, _, hz, _⟩ := hC.2.2 (FinitePointed.obj 0) family (fun i ↦ Fin.elim0 i.down)
  let z : (A : SSet.{u}) _⦋0⦌ := ⟨z₀, vertexInActive p z₀⟩
  have hBase : OrderedBinary.pairToFinTwo FinitePointed.nerve.{u} ≫
      StrictConcatenation.finConcatNerve 2 = binConcatNerve :=
    orderedConcatNerve.trans orderedBaseLiteral.1.symm
  have hProj (i : Fin 2) : (OrderedBinary.pairToFinTwo FinitePointed.nerve.{u} ▷ Δ[1]) ≫
      StrictConcatenation.finProjNerve 2 i = binProjNerve i :=
    (orderedProjNerve i).trans (orderedBaseLiteral.2 i).symm
  have hLegs (i : Fin 2) : ∃ H : ((A : SSet.{u}) ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ C,
      ι₀ ≫ H = F ≫ A.ι ∧ ι₁ ≫ H = (if i = 0 then fst _ _ else snd _ _) ≫ A.ι ∧
      H ≫ p = ((a ⊗ₘ a) ⊗ₘ 𝟙 _) ≫ binProjNerve i ∧
      ∀ x, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
    by_cases h : i = 0
    · subst i
      simpa only [ite_true] using hF.2.1
    · have h' : i = 1 := by
        fin_cases i <;> simp_all
      subst i
      simpa only [ite_false, show (1 : Fin 2) ≠ 0 by decide] using hF.2.2
  let G := OrderedBinary.finTwoToPair (A : SSet.{u}) ≫ F
  have hG : StrictConcatenation.IsConcat 2 p G :=
    OrderedBinary.strictFinTwo_of_ordered p binConcatNerve binProjNerve hBase hProj F hF.1 hLegs
  obtain ⟨H, h₀, h₁, hEdge⟩ := StrictConcatenation.nullaryProjectionCylinder r q c z hz G hG
  have eq : StrictConcatenation.nullaryTuple c z ≫ G = c ≫ lift (𝟙 _) (SSet.const z) ≫ F := by
    dsimp only [G]
    rw [← Category.assoc, ← Category.assoc c]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · have hπ : OrderedBinary.finTwoToPair (A : SSet.{u}) ≫ fst _ _ =
          Pi.π (fun _ : Fin 2 ↦ (A : SSet.{u})) 0 := CartesianMonoidalCategory.lift_fst _ _
      rw [Category.assoc (StrictConcatenation.nullaryTuple c z), hπ, Category.assoc c, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      exact (Limits.Pi.lift_comp_π (fun i : Fin 2 ↦ if i = 0 then c else SSet.const z) 0).trans
        (ite_eq_left rfl)
    · have hπ : OrderedBinary.finTwoToPair (A : SSet.{u}) ≫ snd _ _ =
          Pi.π (fun _ : Fin 2 ↦ (A : SSet.{u})) 1 := CartesianMonoidalCategory.lift_snd _ _
      rw [Category.assoc (StrictConcatenation.nullaryTuple c z), hπ, Category.assoc c, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      exact (Limits.Pi.lift_comp_π (fun i : Fin 2 ↦ if i = 0 then c else SSet.const z) 1).trans
        (ite_eq_right (by decide))
  obtain ⟨H', hH'⟩ := StrictConcatenation.cylinder_lifts_active p H A (fun _ _ ↦ Iff.rfl)
    (StrictConcatenation.nullaryTuple c z ≫ G) c h₀ h₁ (fun x ↦ (hEdge x).2)
  let J : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ (A : SSet.{u}) :=
    (β_ Δ[1] (simplicialRightCone K)).hom ≫ H'
  have hJ : J ≫ A.ι = (β_ Δ[1] (simplicialRightCone K)).hom ≫ H :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hH')
  have hJ₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ J =
      StrictConcatenation.nullaryTuple c z ≫ G := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hJ, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact h₀
  have hJ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ J = c := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hJ, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact h₁
  have hEJ (x : (simplicialRightCone K) _⦋0⦌) :
      HigherToposTheory.IsEquivalenceEdge (lift (𝟙 Δ[1]) (SSet.const x) ≫ J ≫ A.ι) := by
    rw [hJ, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact (hEdge x).1
  have h := exactWeakTransfer O C r q hO hC hq K J hEJ
  change IsWeakOperadicColimit r q _ ↔ IsWeakOperadicColimit r q _ at h
  rw [hJ₀, eq, hJ₁] at h
  exact h.mp (hw z)

end OrderedComparison

end

section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (AreHomotopic IsEquivalenceEdge simplicialRightCone)
open CartesianMonoidalCategory (lift)
open scoped Simplicial

private theorem flipCylinder {D X : SSet.{u}} (A : X.Subcomplex)
    {f g : D ⟶ (A : SSet.{u})} (H : SSet.Homotopy f g)
    (he : ∀ x : D _⦋0⦌, IsEquivalenceEdge (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h ≫ A.ι)) :
    ∃ J : (Δ[1] : SSet.{u}) ⊗ D ⟶ (A : SSet.{u}),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ J = f ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ J = g ∧
      ∀ x : D _⦋0⦌, IsEquivalenceEdge (lift (𝟙 Δ[1]) (SSet.const x) ≫ J ≫ A.ι) := by
  refine ⟨(β_ Δ[1] D).hom ≫ H.h, ?_, ?_, fun x ↦ ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact H.h₀
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact H.h₁
  · rw [Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
    exact he x

set_option maxHeartbeats 1800000 in
public theorem operadicColimitDiagram : HASpec.operadicColimitDiagram.{u} := by
  unfold HASpec.operadicColimitDiagram
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOne underOneAct binConcatObj binConcatMap binProj1
    binProj2 binConcatHomotopy binProjNerve binConcatNerve IsBinConcat IsWeakOperadicColimit
    IsOperadicColimitFor
  constructor
  · intro O _ r hO
    refine ⟨OrderedComparison.exactBinaryExistence O r
      (Operad.StrictConcatenation.exists_isConcat hO 2),
      OrderedComparison.exactBinaryUniqueness O r hO, ?_⟩
    intro K p
    exact HABook.mono_underOneAct_to_underOne (actSub r) p _ _ (Subcomplex.lift_ι _ _)
  · intro O C _ _ r q hO hC hq K d
    refine ⟨⟨?_, ?_⟩, OrderedComparison.exactRemoveNullary O C r q hO hC hq K d⟩
    · rintro ⟨F, hF, hw⟩ G hG x
      let A := actSub (q ≫ r)
      let v : simplicialRightCone K ⟶ (A : SSet.{u}) ⊗ (A : SSet.{u}) :=
        d ≫ lift (𝟙 _) (SSet.const x)
      have hFG : AreHomotopic F G := OrderedComparison.exactBinaryUniqueness C (q ≫ r) hC F G hF hG
      have h := ((hFG.comp_left v).comp_right A.ι)
      obtain ⟨H, hH⟩ := OperadicComparison.activeEquivalenceCylinder (q ≫ r) h
      obtain ⟨J, hJ₀, hJ₁, hEJ⟩ := flipCylinder A (f := v ≫ F) (g := v ≫ G) H hH
      have hWeak := exactWeakTransfer O C r q hO hC hq K J hEJ
      change IsWeakOperadicColimit r q _ ↔ IsWeakOperadicColimit r q _ at hWeak
      rw [hJ₀, hJ₁] at hWeak
      exact hWeak.mp (by simpa only [v, Category.assoc] using hw x)
    · intro h
      obtain ⟨F, hF⟩ := OrderedComparison.exactBinaryExistence C (q ≫ r)
        (Operad.StrictConcatenation.exists_isConcat hC 2)
      exact ⟨F, hF, h F hF⟩

end

end HABook
