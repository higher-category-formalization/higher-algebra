module

public import HASpec.Ch03.S04.S03.I004
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.ModuleGeneralizedOperad
import HigherAlgebra.Module.ModuleInertEdges
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.Criterion
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Quasicategory.PointConeLimits
import HigherAlgebra.Quasicategory.RelativeLimitArrows
import HigherAlgebra.Quasicategory.RelativeLimitProductCones
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherAlgebra.Module.OperadicModuleLimits
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherAlgebra.Operad.Generalized.FamilyFibers
import HigherAlgebra.Operad.Generalized.FamilyEdges
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter5.ArrowMappingSquareShapes
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Quasicategory
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)
open HigherAlgebra.Operad HigherToposTheory HigherToposTheory.SimplicialMap
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

-- Compare the two bases by pasting relative limits with the operadic product in O.
private theorem isRelativeLimitDiagram_moduleInertCone
    {E A O : SSet.{u}} [A.Quasicategory] [O.Quasicategory]
    (ψ : E ⟶ A ⊗ O) (hψ : IsCategoricalFibration ψ)
    (r : O ⟶ FinitePointed.nerve.{u}) (hr : IsInfinityOperad r)
    (hE : IsOperadFamily (ψ ≫ (A ◁ r)))
    (N : FinitePointed.{u}) (a : A _⦋0⦌) (x : E _⦋0⦌)
    (hx : (ψ ≫ fst A O).app (op ⦋0⦌) x = a)
    (hN : (ψ ≫ snd A O ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ E)
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hA : ∀ i, (discreteConeLeg i ≫ c) ≫ ψ ≫ fst A O = SSet.const a)
    (hF : ∀ i, IsFamilyInertEdge (ψ ≫ (A ◁ r)) (discreteConeLeg i ≫ c))
    (hO : ∀ i, ∃ (y : O _⦋0⦌) (e : Edge ((snd A O).app _ (ψ.app _ x)) y),
      SSet.yonedaEquiv.symm e.edge = (discreteConeLeg i ≫ c) ≫ ψ ≫ snd A O ∧
        IsCocartesianLift r e (FinitePointed.ρ N i)) : IsRelativeLimitDiagram ψ c := by
  let : InnerFibration ψ := hψ.innerFibration
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 inferInstance
  let π := snd A O
  have sq : IsPullback π (A ◁ r) r (snd A FinitePointed.nerve) := by
    refine IsPullback.of_bot ?_ (whiskerLeft_snd _ _).symm
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct A _) terminalIsTerminal).flip
    rw [whiskerLeft_fst,
      terminalIsTerminal.hom_ext (r ≫ terminalIsTerminal.from _) (terminalIsTerminal.from O)]
    exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct A O) terminalIsTerminal).flip
  let : InnerFibration (A ◁ r) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations r))
  have hfst : (ψ ≫ (A ◁ r)) ≫ fst A FinitePointed.nerve = ψ ≫ fst A O := by
    rw [Category.assoc, whiskerLeft_fst]
  have hsnd : (ψ ≫ (A ◁ r)) ≫ snd A FinitePointed.nerve = ψ ≫ π ≫ r := by
    rw [Category.assoc, whiskerLeft_snd]
  choose y e he hLift using hO
  have hBase : IsRelativeLimitDiagram r ((c ≫ ψ) ≫ π) := by
    refine (isRelativeProduct_iff (x := (snd A O).app _ (ψ.app _ x)) ?_ (f := fun i ↦
      SSet.yonedaEquiv.symm (e i).edge) (fun i ↦ ?_)).1
      (hasInertProducts_iff_hasSegalMappingSpaces.2 hr.2.1 N _ hN y e hLift)
    · rw [← Category.assoc, ← Category.assoc, hc, SSet.const_comp, SSet.const_comp]
    · simpa only [Category.assoc] using (he i).symm
  apply (isRelativeLimitDiagram_iff_comp ψ (A ◁ r)
    (isRelativeLimitDiagram_of_isPullback sq hBase)).2
  exact (hE.2.2.1 a N x (fun i ↦ discreteConeLeg i ≫ c) (hfst.symm ▸ hx) (hsnd.symm ▸ hN)
    (fun i ↦ ⟨by rw [← Category.assoc, δ_one_discreteConeLeg, hc],
      by simpa only [Category.assoc, whiskerLeft_fst] using hA i,
      by simpa only [he i, Category.assoc, whiskerLeft_snd] using
           (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hLift i).1,
      hF i⟩)).2 c ⟨hc, fun _ ↦ rfl⟩

private theorem cartesianOfEquivalence {C O : SSet.{u}} [O.Quasicategory]
    (q : C ⟶ O) [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ C}
    (h : IsEquivalenceEdge e) : IsCartesianEdge q e := by
  have he := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q
    (Edge.mk' (SSet.yonedaEquiv e))).1 h).1
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at he
  exact he

-- The point case is taken over the full base, before any restriction to an O-fiber.
private theorem unaryModuleCartesianLifts {E A C O : SSet.{u}} [O.Quasicategory]
    (ψ : E ⟶ A ⊗ O) (q : C ⟶ O) [InnerFibration q] (δ : E ⟶ C)
    (hδ : δ ≫ q = ψ ≫ snd A O) (x : O _⦋0⦌)
    (limits : ∀ (p : (Δ[0] : SSet.{u}) ⟶ E) (b : simplicialLeftCone Δ[0] ⟶ A ⊗ O),
      simplicialLeftConeDiagram.app Δ[0] ≫ b = p ≫ ψ → b ≫ snd A O = SSet.const x →
      (∃ c : simplicialLeftCone Δ[0] ⟶ C, simplicialLeftConeDiagram.app Δ[0] ≫ c = p ≫ δ ∧
        c ≫ q = b ≫ snd A O ∧ IsRelativeLimitDiagram q c) →
      (∃ g : simplicialLeftCone Δ[0] ⟶ E, simplicialLeftConeDiagram.app Δ[0] ≫ g = p ∧
        g ≫ ψ = b ∧ IsRelativeLimitDiagram q (g ≫ δ)) ∧
      ∀ g : simplicialLeftCone Δ[0] ⟶ E, simplicialLeftConeDiagram.app Δ[0] ≫ g = p →
        g ≫ ψ = b → (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ))) :
    ∀ (b : (Δ[1] : SSet.{u}) ⟶ A ⊗ O) (p : (Δ[0] : SSet.{u}) ⟶ E),
      stdSimplex.δ 0 ≫ b = p ≫ ψ → b ≫ snd A O = SSet.const x →
      (∃ g : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ g = p ∧ g ≫ ψ = b ∧
        IsCartesianEdge ψ g ∧ IsEquivalenceEdge (g ≫ δ)) ∧
      ∀ g : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ g = p →
        g ≫ ψ = b → (IsCartesianEdge ψ g ↔ IsEquivalenceEdge (g ≫ δ)) := by
  intro b p hp hb
  let : C.Quasicategory := quasicategory_of_innerFibration q
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] := simplicialJoinStdIso.{u} 0 0
  have hJ : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ J.hom = stdSimplex.δ (0 : Fin 2) :=
    (Iso.eq_comp_inv _).1 stdSimplex_δ_zero_joinStdIso_inv.symm
  have hb' : (J.hom ≫ b) ≫ snd A O = SSet.const x := by
    rw [Category.assoc, hb, SSet.comp_const]
  have hconst : (p ≫ δ) = SSet.const (SSet.yonedaEquiv (p ≫ δ)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have htarget : (p ≫ δ) ≫ q = (SSet.const x : Δ[0] ⟶ O) := by
    rw [Category.assoc, hδ, ← Category.assoc, ← hp, Category.assoc, hb, SSet.comp_const]
  obtain ⟨⟨g, hg, hgb, hgδ⟩, test⟩ := limits p (J.hom ≫ b)
    (by rw [← Category.assoc, hJ, hp]) hb' ⟨J.hom ≫ SSet.const (SSet.yonedaEquiv (p ≫ δ)),
      by rw [SSet.comp_const, SSet.comp_const, ← hconst],
      by rw [hb', SSet.comp_const, SSet.const_comp]
         rw [hconst, SSet.const_comp] at htarget
         exact congrArg (stdSimplex.isTerminalObj₀.from (simplicialLeftCone Δ[0]) ≫ ·) htarget,
      (isRelativeLimitDiagram_iff_isCartesianEdge _ _).2 (cartesianOfEquivalence q
        (UniversalToposSheafMorphisms.isEquivalenceEdge_const _))⟩
  have assess (f : (Δ[1] : SSet.{u}) ⟶ E) (hf : stdSimplex.δ 0 ≫ f = p) (hfb : f ≫ ψ = b) :
      IsCartesianEdge ψ f ↔ IsEquivalenceEdge (f ≫ δ) := by
    have hqf : (f ≫ δ) ≫ q = SSet.const x := by
      rw [Category.assoc, hδ, ← Category.assoc, hfb, hb]
    have hEq : IsEquivalenceEdge ((f ≫ δ) ≫ q) :=
      hqf.symm ▸ UniversalToposSheafMorphisms.isEquivalenceEdge_const x
    have hqCart : IsCartesianEdge q (f ≫ δ) ↔ IsEquivalenceEdge (f ≫ δ) := by
      refine ⟨fun hf' ↦ ?_, cartesianOfEquivalence q⟩
      let e := Edge.mk' (SSet.yonedaEquiv (f ≫ δ))
      have he : SSet.yonedaEquiv.symm e.edge = f ≫ δ := Equiv.symm_apply_apply _ _
      refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q e).2 ⟨he.symm ▸ hf', ?_⟩
      rw [← he, SSet.yonedaEquiv_symm_comp] at hEq
      apply (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (e.map q)).1
      simpa only [Edge.map_edge] using hEq
    rw [← isRelativeLimitDiagram_iff_isCartesianEdge ψ f]
    refine (test (J.hom ≫ f) (by rwa [← Category.assoc, hJ])
      (by rw [Category.assoc, hfb])).trans ?_
    rw [Category.assoc]
    change IsRelativeLimitDiagram q ((simplicialJoinStdIso 0 0).hom ≫ (f ≫ δ)) ↔ _
    rw [isRelativeLimitDiagram_iff_isCartesianEdge]
    exact hqCart
  have ht : stdSimplex.δ 0 ≫ J.inv ≫ g = p := by
    rw [← hJ, Category.assoc, Iso.hom_inv_id_assoc, hg]
  have hp' : (J.inv ≫ g) ≫ ψ = b := by
    rw [Category.assoc, hgb, Iso.inv_hom_id_assoc]
  have hcart : IsCartesianEdge ψ (J.inv ≫ g) := by
    rw [← isRelativeLimitDiagram_iff_isCartesianEdge]
    change IsRelativeLimitDiagram ψ (J.hom ≫ (J.inv ≫ g))
    rw [Iso.hom_inv_id_assoc]
    exact (test g hg hgb).2 hgδ
  exact ⟨⟨J.inv ≫ g, ht, hp', hcart, (assess _ ht hp').1 hcart⟩, assess⟩

private noncomputable abbrev cylinderEdge {L X : SSet.{u}} (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (v : L _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (SSet.const v) (𝟙 _) ≫ H

private theorem cylinderEdge_comp {L X Y : SSet.{u}} (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (v : L _⦋0⦌) (f : X ⟶ Y) : cylinderEdge (H ≫ f) v = cylinderEdge H v ≫ f :=
  (Category.assoc _ _ _).symm

private theorem cylinderEdge_whisker {K L X : SSet.{u}} (k : K ⟶ L)
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ X) (v : K _⦋0⦌) :
    cylinderEdge (k ▷ Δ[1] ≫ H) v = cylinderEdge H (k.app _ v) := by
  change lift (SSet.const v) (𝟙 _) ≫ (k ▷ Δ[1]) ≫ H = _
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]

private theorem cylinderEdge_endpoint {L X : SSet.{u}} (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (v : L _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i ≫ cylinderEdge H v = SSet.const v ≫
      lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H := by
  simp only [cylinderEdge, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  congr 2
  fin_cases i
  · exact stdSimplex.δ_zero_eq_const
  · exact stdSimplex.δ_one_eq_const

private theorem lift_braid {K L T : SSet.{u}} (f : T ⟶ K) (g : T ⟶ L) :
    lift f g ≫ (β_ K L).hom = lift g f := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, braiding_hom_fst, braiding_hom_snd, lift_fst, lift_snd]

private theorem pointLimit_interchange {J : Type u} {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] (p : X ⟶ S) (hp : IsCategoricalFibration p)
    (H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h₀ : IsRelativeLimitDiagram p (ι₀ ≫ H)) (h₁ : IsRelativeLimitDiagram p (ι₁ ≫ H))
    (h : ∀ j : J, IsCartesianEdge p
      (cylinderEdge H (leftConeBaseVertex (ComposableArrows.mk₀ (Discrete.mk j))))) :
    IsCartesianEdge p (cylinderEdge H (simplicialLeftConeVertex (nerve (Discrete J)))) := by
  let L := simplicialLeftCone (nerve (Discrete J))
  let T := simplicialLeftCone (Δ[0] : SSet.{u})
  let α : T ≅ Δ[1] := simplicialJoinStdIso 0 0
  let P : T ⊗ L ⟶ X := (β_ T L).hom ≫ (L ◁ α.hom) ≫ H
  have slice (v : T _⦋0⦌) :
      lift (SSet.const v) (𝟙 L) ≫ P = lift (𝟙 L) (SSet.const (α.hom.app _ v)) ≫ H := by
    simp only [P, ← Category.assoc, lift_braid, lift_whiskerLeft, SSet.const_comp]
  have vertical (v : L _⦋0⦌) :
      lift (𝟙 T) (SSet.const v) ≫ P = α.hom ≫ cylinderEdge H v := by
    simp only [P, cylinderEdge, ← Category.assoc, lift_braid, lift_whiskerLeft,
      comp_lift, SSet.comp_const, Category.comp_id, Category.id_comp]
  apply (isRelativeLimitDiagram_iff_isCartesianEdge _ _).1
  change IsRelativeLimitDiagram p (α.hom ≫ _)
  rw [← vertical]
  apply isRelativeLimitDiagram_productLeftCones p hp P
  · intro v
    rw [slice]
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (α.hom.app _ v)
    rw [← hi]
    fin_cases i
    · exact h₀
    · exact h₁
  · intro y
    rw [vertical]
    have hy : y = ComposableArrows.mk₀ (Discrete.mk (y.obj 0).as) :=
      ComposableArrows.ext₀ rfl
    rw [hy]
    exact (isRelativeLimitDiagram_iff_isCartesianEdge _ _).2 (h _)

private abbrev discretePoint {J : Type u} (j : J) : (nerve (Discrete J)) _⦋0⦌ :=
  ComposableArrows.mk₀ (Discrete.mk j)

-- Discreteness lets the leaf arrows determine the entire diagram of arrows.
private theorem discreteCylinder {J : Type u} {X : SSet.{u}}
    (f : J → ((Δ[1] : SSet.{u}) ⟶ X)) :
    ∃ F : nerve (Discrete J) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      ∀ j, cylinderEdge F (discretePoint j) = f j := by
  obtain ⟨colim⟩ := nonempty_isColimit_discreteVertex J
  let d (j : J) := transpose (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ f j)
  obtain ⟨F, hF⟩ := transpose_bijective.surjective (Cofan.IsColimit.desc colim d)
  refine ⟨F, fun j ↦ ?_⟩
  have h := Cofan.IsColimit.fac colim d j
  change discreteVertex j ≫ Cofan.IsColimit.desc colim d = d j at h
  rw [← hF, comp_transpose] at h
  have h' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·)
    (transpose_bijective.injective h)
  simp only [lift_whiskerRight_assoc, lift_snd_assoc] at h'
  exact h'

private theorem discreteCylinder_ext {J : Type u} {X : SSet.{u}}
    {F G : nerve (Discrete J) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ j, cylinderEdge F (discretePoint j) =
      cylinderEdge G (discretePoint j)) : F = G := by
  obtain ⟨colim⟩ := nonempty_isColimit_discreteVertex J
  apply transpose_bijective.injective
  apply Cofan.IsColimit.hom_ext colim
  intro j
  change discreteVertex j ≫ transpose F = discreteVertex j ≫ transpose G
  rw [comp_transpose, comp_transpose]
  congr 1
  have h' (U : nerve (Discrete J) ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
      discreteVertex j ▷ Δ[1] ≫ U =
        snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
          cylinderEdge U (discretePoint j) := by
    change _ = _ ≫ lift (SSet.const (discretePoint j)) (𝟙 _) ≫ U
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    congr 1
  rw [h', h', h]

private theorem coneCylinder {J : Type u} {X S : SSet.{u}}
    (p : X ⟶ S) (hp : IsCategoricalFibration p)
    {c₀ c₁ : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (h₀ : IsRelativeLimitDiagram p c₀) (h₁ : IsRelativeLimitDiagram p c₁)
    (f : J → ((Δ[1] : SSet.{u}) ⟶ X))
    (hf₀ : ∀ j, stdSimplex.δ 1 ≫ f j =
      discreteVertex j ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ c₀)
    (hf₁ : ∀ j, stdSimplex.δ 0 ≫ f j =
      discreteVertex j ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ c₁)
    (b : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ S)
    (hf : ∀ j, f j ≫ p = cylinderEdge b (leftConeBaseVertex (discretePoint j)))
    (hb₀ : c₀ ≫ p = ι₀ ≫ b) (hb₁ : c₁ ≫ p = ι₁ ≫ b) :
    ∃ H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      H ≫ p = b ∧ ι₀ ≫ H = c₀ ∧ ι₁ ≫ H = c₁ ∧
      ∀ j, cylinderEdge H (leftConeBaseVertex (discretePoint j)) = f j := by
  obtain ⟨F, hF⟩ := discreteCylinder f
  have hb : F ≫ p = simplicialLeftConeDiagram.app _ ▷ Δ[1] ≫ b := by
    apply discreteCylinder_ext
    intro j
    rw [cylinderEdge_comp, hF, cylinderEdge_whisker]
    exact hf j
  obtain ⟨colim⟩ := nonempty_isColimit_discreteVertex J
  have hF₀ : ι₀ ≫ F = simplicialLeftConeDiagram.app _ ≫ c₀ := by
    apply Cofan.IsColimit.hom_ext colim
    intro j
    change discreteVertex j ≫ ι₀ ≫ F = discreteVertex j ≫ _ ≫ c₀
    rw [← hf₀, ← hF, cylinderEdge_endpoint]
    rfl
  have hF₁ : ι₁ ≫ F = simplicialLeftConeDiagram.app _ ≫ c₁ := by
    apply Cofan.IsColimit.hom_ext colim
    intro j
    change discreteVertex j ≫ ι₁ ≫ F = discreteVertex j ≫ _ ≫ c₁
    rw [← hf₁, ← hF, cylinderEdge_endpoint]
    rfl
  obtain ⟨H, hH, hpH, hH₀, hH₁, -⟩ := exists_isArrowLimitDiagram hp h₀ h₁ F b hb hF₀ hF₁ hb₀ hb₁
  refine ⟨H, hpH, hH₀, hH₁, fun j ↦ ?_⟩
  rw [← hF, ← hH, cylinderEdge_whisker]
  rfl

private theorem equivalenceOfCartesian {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsCartesianEdge p f)
    (hb : IsEquivalenceEdge (f ≫ p)) : IsEquivalenceEdge f := by
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p e).2 ⟨he.symm ▸ hf, ?_⟩
  rw [← he, SSet.yonedaEquiv_symm_comp] at hb
  apply (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (e.map p)).1
  simpa only [Edge.map_edge] using hb

private theorem isCartesianEdge_const_of_isTerminal {X S : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ S) (hS : IsTerminal S) (x : X _⦋0⦌) :
    IsCartesianEdge p (SSet.const (X := (Δ[1] : SSet.{u})) x) := by
  have h : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const (X := (Δ[1] : SSet.{u})) x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [← h, isCartesianEdge_iff_isIso_homMk_of_isTerminal p hS, HomotopyCategory.homMk_id]
  infer_instance

private theorem isPullback_whiskerLeft {A O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) :
    IsPullback (snd A O) (A ◁ r) r (snd A FinitePointed.nerve) := by
  refine IsPullback.of_bot ?_ (whiskerLeft_snd _ _).symm
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct A _) terminalIsTerminal).flip
  rw [whiskerLeft_fst,
    terminalIsTerminal.hom_ext (r ≫ terminalIsTerminal.from _) (terminalIsTerminal.from O)]
  exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct A O) terminalIsTerminal).flip

-- An edge of `A × O` that is constant in `O` is Cartesian over `A × N(Fin∗)`.
private theorem isCartesianEdge_whiskerLeft {A O : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) {b : (Δ[1] : SSet.{u}) ⟶ A ⊗ O} {x : O _⦋0⦌}
    (hb : b ≫ snd A O = SSet.const x) : IsCartesianEdge (A ◁ r) b := by
  let : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 inferInstance
  refine isCartesianEdge_of_isPullback (isPullback_whiskerLeft r) b ?_
  rw [hb]
  exact isPCartesianEdge_const r x

-- An edge of a product that is constant in the second factor is Cartesian for the first projection.
private theorem isCartesianEdge_fst_of_const {A B : SSet.{u}} [B.Quasicategory]
    {b : (Δ[1] : SSet.{u}) ⟶ A ⊗ B} {x : B _⦋0⦌} (hb : b ≫ snd A B = SSet.const x) :
    IsCartesianEdge (fst A B) b := by
  refine isCartesianEdge_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct A B) terminalIsTerminal).flip b ?_
  rw [hb]
  exact isCartesianEdge_const_of_isTerminal _ terminalIsTerminal x

private theorem const_simplicialLeftConeVertex (K : SSet.{u}) :
    SSet.const (simplicialLeftConeVertex K) = simplicialLeftConePoint.app K := by
  rw [← SSet.yonedaEquiv_symm_zero, simplicialLeftConeVertex, Equiv.symm_apply_apply]

private theorem const_leftConeBaseVertex {K : SSet.{u}} (k : K _⦋0⦌) :
    (SSet.const (leftConeBaseVertex k) : (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.const k ≫ simplicialLeftConeDiagram.app K := by
  rw [SSet.const_comp]
  rfl

private noncomputable abbrev familyFiberι {C O : SSet.{u}} (p : O ⟶ C ⊗ FinitePointed.nerve.{u})
    (c : C _⦋0⦌) : familyFiber p c ⟶ O :=
  pullback.fst (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

section FamilyFiber

variable {C O : SSet.{u}} {p : O ⟶ C ⊗ FinitePointed.nerve.{u}} {c : C _⦋0⦌}

private theorem familyFiberι_comp_fst : familyFiberι p c ≫ p ≫ fst C FinitePointed.nerve.{u} =
    SSet.const c :=
  pullback.condition.trans (SSet.comp_const _ _)

private theorem familyFiberι_over (x : (familyFiber p c) _⦋0⦌) :
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) ((familyFiberι p c).app _ x) = c := by
  apply const_vertex_injective
  rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, familyFiberι_comp_fst,
    SSet.comp_const]

private theorem exists_familyFiber_vertex {x : O _⦋0⦌}
    (hx : (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c) :
    ∃ z : (familyFiber p c) _⦋0⦌, (familyFiberι p c).app _ z = x := by
  obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback ((isPullback_familyFiber p c).app (op ⦋0⦌)) x
    ((p ≫ snd C FinitePointed.nerve.{u}).app _ x) (by
      apply const_vertex_injective
      rw [← SSet.const_comp, ← SSet.const_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.const_comp, hx, Category.assoc, lift_fst, SSet.comp_const]
      · rw [Category.assoc, SSet.const_comp, Category.assoc, lift_snd, Category.comp_id])
  exact ⟨z, hz⟩

private theorem exists_familyFiber_edge {x y : (familyFiber p c) _⦋0⦌}
    (e : Edge ((familyFiberι p c).app _ x) ((familyFiberι p c).app _ y))
    (he : SSet.yonedaEquiv.symm e.edge ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c) :
    ∃ l : Edge x y, l.map (familyFiberι p c) = e := by
  obtain ⟨l, hl, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback
    (isPullback_familyFiber p c) e
    (e.map (p ≫ snd C FinitePointed.nerve.{u})) (by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, he, Category.assoc, lift_fst, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id])
  exact ⟨l, hl⟩

variable [C.Quasicategory] [InnerFibration p]

private theorem exists_familyFiber_lift (h : HasFiberwiseInertLifts p) {M N : FinitePointed.{u}}
    {α : M ⟶ N} (hα : FinitePointed.IsInert α) {x : (familyFiber p c) _⦋0⦌}
    (hx : (familyFiberMap p c).app _ x = ComposableArrows.mk₀ M) :
    ∃ (y : (familyFiber p c) _⦋0⦌) (l : Edge x y), IsCocartesianLift (familyFiberMap p c) l α ∧
      IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (familyFiberι p c)) α := by
  obtain ⟨y, e, he, he', heC⟩ := h.exists_edge hα (x := (familyFiberι p c).app _ x) hx
  rw [familyFiberι_over] at heC
  obtain ⟨y, rfl⟩ := exists_familyFiber_vertex (p := p) (c := c) (x := y) (by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, ← e.δ_zero_yonedaEquiv_symm,
      Category.assoc, heC, SSet.comp_const])
  obtain ⟨l, rfl⟩ := exists_familyFiber_edge e heC
  exact ⟨y, l, ⟨he.1, isCocartesianEdge_of_isPullback (isPullback_familyFiber p c) _ (by
    rwa [SSet.yonedaEquiv_symm_comp])⟩, he⟩

-- CoCartesian lifts of inert morphisms in a fiber stay coCartesian in the total space.
private theorem isCocartesianLift_map_familyFiberι [O.Quasicategory]
    (h : HasFiberwiseInertLifts p)
    {x y : (familyFiber p c) _⦋0⦌} {l : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) (hl : IsCocartesianLift (familyFiberMap p c) l f) :
    IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (familyFiberι p c)) f := by
  have := quasicategory_familyFiber p c
  have : InnerFibration (p ≫ snd C FinitePointed.nerve.{u}) :=
    (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨y', l', hl₁, hl₂⟩ := exists_familyFiber_lift h hf hl.1.source
  obtain ⟨k, hk, ⟨τ⟩, -⟩ := hl₁.exists_invStruct hl
  refine ⟨hl.1, (isCocartesianEdge_iff_of_compStruct (τ.map (familyFiberι p c)) hl₂.2).1 ?_⟩
  have := (isIso_homMk_iff_nonempty_invStruct (k.map (familyFiberι p c))).2
    (hk.map fun I ↦ I.map _)
  exact isCocartesianEdge_of_isIso_homMk _ _

end FamilyFiber

private theorem discreteCone_ext {J : Type u} {X : SSet.{u}}
    {c c' : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hpt : simplicialLeftConePoint.app _ ≫ c = simplicialLeftConePoint.app _ ≫ c')
    (hleg : ∀ j, discreteConeLeg j ≫ c = discreteConeLeg j ≫ c') : c = c' := by
  let x := SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c)
  have hx : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact (existsUnique_discreteCone x (fun j ↦ discreteConeLeg j ≫ c) (fun j ↦ by
    rw [← Category.assoc, δ_one_discreteConeLeg, hx])).unique ⟨hx, fun _ ↦ rfl⟩
      ⟨hpt ▸ hx, fun j ↦ (hleg j).symm⟩

-- A cone over the inert cone of `n`, constant in the first factor.
private theorem eq_lift_inertCone {A : SSet.{u}} {n : FinitePointed.{u}}
    {c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n.arity)))) ⟶
      A ⊗ FinitePointed.nerve.{u}} {a : A _⦋0⦌}
    (h₁ : simplicialLeftConePoint.app _ ≫ c ≫ fst _ _ = SSet.const a)
    (h₂ : ∀ i, discreteConeLeg i ≫ c ≫ fst _ _ = SSet.const a)
    (h₃ : simplicialLeftConePoint.app _ ≫ c ≫ snd _ _ = SSet.const (ComposableArrows.mk₀ n))
    (h₄ : ∀ i, discreteConeLeg i ≫ c ≫ snd _ _ = nerveEdge (FinitePointed.ρ n i)) :
    c = lift (SSet.const a) (inertCone n) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact discreteCone_ext (by rw [h₁, SSet.comp_const]) fun i ↦ by rw [h₂, SSet.comp_const]
  · rw [lift_snd]
    exact discreteCone_ext (by rw [h₃, point_inertCone]) fun i ↦ by rw [h₄, leg_inertCone]

-- Part 3. Cartesian lifts along algebra edges, by the printed argument for the family map.
private theorem moduleCartesianLifts {E A O C : SSet.{u}} [A.Quasicategory] [O.Quasicategory]
    [C.Quasicategory] (ψ : E ⟶ A ⊗ O) (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (δ : E ⟶ C) (hδ : δ ≫ q = ψ ≫ snd A O) (hs : IsInfinityOperad (q ≫ r))
    (hE : IsOperadFamily (ψ ≫ (A ◁ r)))
    (hInert : ∀ e, IsFamilyInertEdge (ψ ≫ (A ◁ r)) e → IsInertEdge (q ≫ r) (e ≫ δ))
    (unary : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∀ (b : (Δ[1] : SSet.{u}) ⟶ A ⊗ O) (m : (Δ[0] : SSet.{u}) ⟶ E),
        stdSimplex.δ 0 ≫ b = m ≫ ψ → b ≫ snd A O = SSet.const x →
        ∃ g : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ g = m ∧ g ≫ ψ = b ∧
          IsCartesianEdge ψ g ∧ IsEquivalenceEdge (g ≫ δ))
    (a : (Δ[1] : SSet.{u}) ⟶ A) (m : (Δ[0] : SSet.{u}) ⟶ E)
    (hm : m ≫ ψ ≫ fst A O = stdSimplex.δ 0 ≫ a) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ f = m ∧ f ≫ ψ ≫ fst A O = a ∧
      IsCartesianEdge (ψ ≫ fst A O) f ∧ IsEquivalenceEdge (f ≫ δ) := by
  let P := ψ ≫ (A ◁ r)
  have hP : IsCategoricalFibration P := hE.1
  let : InnerFibration P := hP.innerFibration
  let : E.Quasicategory := hE.quasicategory
  let : (A ⊗ FinitePointed.nerve.{u}).Quasicategory := quasicategory_of_innerFibration (snd A FinitePointed.nerve.{u})
  have hsc : IsCategoricalFibration (q ≫ r) :=
    (isCategoricalFibration_iff_categoricalFibrations _).2 (IsInfinityOperad.categoricalFibrations hs)
  have hPfst : P ≫ fst A FinitePointed.nerve.{u} = ψ ≫ fst A O := by
    simp only [P, Category.assoc, whiskerLeft_fst]
  have hPsnd : P ≫ snd A FinitePointed.nerve.{u} = ψ ≫ snd A O ≫ r := by
    simp only [P, Category.assoc, whiskerLeft_snd]
  have hδs : δ ≫ q ≫ r = P ≫ snd A FinitePointed.nerve.{u} := by rw [hPsnd, ← Category.assoc, hδ, Category.assoc]
  obtain ⟨-, hm'⟩ := (hasFiberwiseInertLifts_iff hP).1 hE.2.1
  have hProd : HasInertProducts P (P ≫ snd A FinitePointed.nerve.{u}) :=
    (hasInertRelativeProducts_iff_hasInertProducts hE.2.1 hm').1 hE.2.2.1
  -- Inert lifts are family inert, and the diagonal evaluation sends them to inert edges.
  have inert {v w : E _⦋0⦌} {l : Edge v w} {k : FinitePointed.{u}}
      (i : ULift.{u} (Fin k.arity)) (hl : IsCocartesianLift (P ≫ snd A FinitePointed.nerve.{u}) l (FinitePointed.ρ k i)) :
      IsInertEdge (q ≫ r) (SSet.yonedaEquiv.symm l.edge ≫ δ) ∧
        SSet.yonedaEquiv.symm l.edge ≫ P ≫ snd A FinitePointed.nerve.{u} = nerveEdge (FinitePointed.ρ k i) :=
    ⟨hInert _ ((isFamilyInertEdge_iff hm').2
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ k i, hl⟩)),
      (symm_edge_comp_eq_nerveEdge_iff _ _).2 hl.1⟩
  -- Cones of such lifts map to relative limits in `C`.
  have coneLimit {n : FinitePointed.{u}} {v : E _⦋0⦌} {w : ULift.{u} (Fin n.arity) → E _⦋0⦌}
      {l : ∀ i, Edge v (w i)} (hv : (P ≫ snd A FinitePointed.nerve.{u}).app _ v = ComposableArrows.mk₀ n)
      (hl : ∀ i, IsCocartesianLift (P ≫ snd A FinitePointed.nerve.{u}) (l i) (FinitePointed.ρ n i))
      {c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n.arity)))) ⟶ E}
      (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const v)
      (hcl : ∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm (l i).edge) :
      IsRelativeLimitDiagram (q ≫ r) (c ≫ δ) := by
    refine Operad.isRelativeLimitDiagram_of_isInertEdge (g := FinitePointed.ρ n) hs.1 hs.2.1
      (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1)))
      (fun t ↦ (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 n) t.1 t.2 _).2 rfl)
      (x := δ.app _ v) ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    · change (δ ≫ q ≫ r).app _ v = _
      rw [hδs]
      exact hv
    · rw [← Category.assoc, hc, SSet.const_comp]
    · rw [← Category.assoc, hcl]
      exact (inert i (hl i)).1
    · simp only [Category.assoc]
      rw [hδs, ← Category.assoc, hcl]
      exact (inert i (hl i)).2
  -- The module `M`, the ends of `a` and the arity of `M`.
  let x : E _⦋0⦌ := SSet.yonedaEquiv m
  have hmx : m = SSet.const x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let a₀ : A _⦋0⦌ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  let a₁ : A _⦋0⦌ := a.app _ (stdSimplex.obj₀Equiv.symm 1)
  have ha₀ : stdSimplex.δ 1 ≫ a = SSet.const a₀ := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
  have ha₁ : stdSimplex.δ 0 ≫ a = SSet.const a₁ := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
  have hxA : (P ≫ fst A FinitePointed.nerve.{u}).app _ x = a₁ := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← hmx, hPfst, hm, ha₁]
  let n : FinitePointed.{u} := ((P ≫ snd A FinitePointed.nerve.{u}).app _ x).obj 0
  have hn : (P ≫ snd A FinitePointed.nerve.{u}).app _ x = ComposableArrows.mk₀ n := ComposableArrows.ext₀ rfl
  -- Inert lifts at `M` and the cone `c₁` with cone point `M`.
  choose y e he _ heC using fun i : ULift.{u} (Fin n.arity) ↦
    hE.2.1.exists_edge (FinitePointed.isInert_ρ n i) hn
  obtain ⟨c₁, hc₁pt, hc₁leg, hc₁lim⟩ := hProd n x hn y e he
  have hc₁leg' (i) : discreteConeLeg i ≫ c₁ = SSet.yonedaEquiv.symm (e i).edge := hc₁leg i
  have hyA (i) : (P ≫ fst A FinitePointed.nerve.{u}).app _ (y i) = a₁ := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero (y i), ← (e i).δ_zero_yonedaEquiv_symm,
      Category.assoc, heC i, SSet.comp_const, hxA]
  let X (i : ULift.{u} (Fin n.arity)) : O _⦋0⦌ := (ψ ≫ snd A O).app _ (y i)
  have hX (i) : r.app _ (X i) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    change (ψ ≫ snd A O ≫ r).app _ (y i) = _
    rw [← hPsnd]
    exact (he i).1.target
  -- Unary Cartesian lifts `Mᵢ' ⟶ Mᵢ` over `a`.
  have hb (i) : stdSimplex.δ 0 ≫ lift a (SSet.const (X i)) = SSet.const (y i) ≫ ψ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ha₁, Category.assoc, ← hPfst, SSet.const_comp, hyA i]
    · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, SSet.const_comp]
  choose g hg₀ hgψ hgc hgδ using fun i ↦ unary (X i) (hX i) _ _ (hb i) (lift_snd _ _)
  have hgP (i) : IsCartesianEdge P (g i) :=
    isCartesianEdge_comp ψ (A ◁ r) (g i) (hgc i)
      (by rw [hgψ i]; exact isCartesianEdge_whiskerLeft r (lift_snd _ _))
  -- A cone `c₀` of inert lifts in the fiber over the source of `a`, with the sources of the
  -- unary lifts as its base.
  obtain ⟨_, hF⟩ := hE.2.2.2 a₀
  have hw (i) : (P ≫ fst A FinitePointed.nerve.{u}).app _ (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ g i)) = a₀ := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, Category.assoc,
      hPfst, ← Category.assoc (g i), hgψ i, lift_fst, ha₀]
  choose z hz using fun i ↦ exists_familyFiber_vertex (hw i)
  have hz' (i) : (familyFiberMap P a₀).app _ (z i) =
      ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    change (P ≫ snd A FinitePointed.nerve.{u}).app _ ((familyFiberι P a₀).app _ (z i)) = _
    rw [hz i]
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, Category.assoc,
      hPsnd, ← Category.assoc (g i), hgψ i, lift_snd_assoc, SSet.const_comp, SSet.comp_const, hX i]
  obtain ⟨y', e', hy', he'⟩ := hF.2.2 n z hz'
  have he'' (i) := isCocartesianLift_map_familyFiberι hE.2.1 (FinitePointed.isInert_ρ n i) (he' i)
  obtain ⟨c₀, hc₀pt, hc₀leg, hc₀lim⟩ := hProd n ((familyFiberι P a₀).app _ y') hy' _ _ he''
  have hc₀leg' (i) : discreteConeLeg i ≫ c₀ =
      SSet.yonedaEquiv.symm ((e' i).map (familyFiberι P a₀)).edge := hc₀leg i
  -- The cylinder of cones over `a`.
  let b : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n.arity)))) ⊗ (Δ[1] : SSet.{u}) ⟶
      A ⊗ FinitePointed.nerve.{u} := lift (snd _ _ ≫ a) (fst _ _ ≫ inertCone n)
  have hb₀ : c₀ ≫ P = ι₀ ≫ b := by
    rw [show ι₀ ≫ b = lift (SSet.const a₀) (inertCone n) by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₀_snd_assoc, lift_fst, SSet.const_comp]
      · rw [Category.assoc, lift_snd, ι₀_fst_assoc, lift_snd]]
    refine eq_lift_inertCone ?_ (fun i ↦ ?_) ?_ (fun i ↦ ?_) <;> simp only [Category.assoc]
    · rw [← Category.assoc, hc₀pt, SSet.const_comp, familyFiberι_over]
    · rw [← Category.assoc, hc₀leg', Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        familyFiberι_comp_fst, SSet.comp_const]
    · rw [← Category.assoc, hc₀pt, SSet.const_comp]
      exact congrArg SSet.const hy'
    · rw [← Category.assoc, hc₀leg']
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he'' i).1
  have hb₁ : c₁ ≫ P = ι₁ ≫ b := by
    rw [show ι₁ ≫ b = lift (SSet.const a₁) (inertCone n) by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ι₁_snd_assoc, lift_fst, SSet.const_comp]
      · rw [Category.assoc, lift_snd, ι₁_fst_assoc, lift_snd]]
    refine eq_lift_inertCone ?_ (fun i ↦ ?_) ?_ (fun i ↦ ?_) <;> simp only [Category.assoc]
    · rw [← Category.assoc, hc₁pt, SSet.const_comp, hxA]
    · rw [← Category.assoc, hc₁leg', heC i, hxA]
    · rw [← Category.assoc, hc₁pt, SSet.const_comp, hn]
    · rw [← Category.assoc, hc₁leg']
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1
  have hf₀ (j) : stdSimplex.δ 1 ≫ g j = discreteVertex j ≫
      simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u} (Fin n.arity)))) ≫ c₀ := by
    rw [← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, hc₀leg', Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, (e' j).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp, hz j, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have hf₁ (j) : stdSimplex.δ 0 ≫ g j = discreteVertex j ≫
      simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u} (Fin n.arity)))) ≫ c₁ := by
    rw [hg₀ j, ← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, hc₁leg',
      (e j).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hbase (j : ULift.{u} (Fin n.arity)) :
      (SSet.const (leftConeBaseVertex (discretePoint j)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ inertCone n =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
    rw [const_leftConeBaseVertex, Category.assoc]
    change discreteVertex j ≫ _ ≫ _ = _
    rw [← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, leg_inertCone,
      δ_zero_nerveEdge]
    rfl
  have hIC₁ (j : ULift.{u} (Fin n.arity)) : (inertCone n).app _ (leftConeBaseVertex (discretePoint j)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    const_vertex_injective (by rw [← SSet.const_comp]; exact hbase j)
  have hIC₀ : (inertCone n).app _ (simplicialLeftConeVertex _) = ComposableArrows.mk₀ n :=
    const_vertex_injective (by rw [← SSet.const_comp, const_simplicialLeftConeVertex, point_inertCone])
  have hf (j) : g j ≫ P = cylinderEdge b (leftConeBaseVertex (discretePoint j)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [P, b, cylinderEdge, Category.assoc, whiskerLeft_fst, lift_fst, lift_snd_assoc,
        Category.id_comp]
      rw [← Category.assoc, hgψ j, lift_fst]
    · simp only [P, b, cylinderEdge, Category.assoc, whiskerLeft_snd, lift_snd, lift_fst_assoc]
      rw [← Category.assoc, hgψ j, lift_snd_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((hX j).trans (hIC₁ j).symm)
  obtain ⟨H, hHP, hH₀, hH₁, hHleg⟩ := coneCylinder P hP hc₀lim hc₁lim g hf₀ hf₁ b hf hb₀ hb₁
  let f := cylinderEdge H (simplicialLeftConeVertex (nerve (Discrete (ULift.{u} (Fin n.arity)))))
  have hfP : IsCartesianEdge P f :=
    pointLimit_interchange P hP H (hH₀ ▸ hc₀lim) (hH₁ ▸ hc₁lim) fun j ↦ by
      simpa only [hHleg j] using hgP j
  have hfb : f ≫ P = cylinderEdge b (simplicialLeftConeVertex _) := by
    rw [← cylinderEdge_comp, hHP]
  have hfbfst : f ≫ P ≫ fst A FinitePointed.nerve.{u} = a := by
    rw [← Category.assoc, hfb]
    simp only [b, cylinderEdge, Category.assoc, lift_fst, lift_snd_assoc, Category.id_comp]
  have hfbsnd : f ≫ P ≫ snd A FinitePointed.nerve.{u} = SSet.const (ComposableArrows.mk₀ n) := by
    rw [← Category.assoc, hfb]
    simp only [b, cylinderEdge, Category.assoc, lift_snd, lift_fst_assoc]
    rw [SSet.const_comp]
    exact congrArg SSet.const hIC₀
  have : InnerFibration (q ≫ r) := hsc.innerFibration
  refine ⟨f, ?_, by rw [← hPfst]; exact hfbfst, ?_, ?_⟩
  · rw [cylinderEdge_endpoint]
    change SSet.const _ ≫ ι₁ ≫ H = m
    rw [hH₁, const_simplicialLeftConeVertex, hc₁pt, hmx]
  · rw [← hPfst]
    exact isCartesianEdge_comp P (fst A FinitePointed.nerve.{u}) f hfP
      (isCartesianEdge_fst_of_const (by rw [Category.assoc]; exact hfbsnd))
  · have hδH : IsCartesianEdge (q ≫ r) (f ≫ δ) := by
      rw [← cylinderEdge_comp]
      refine pointLimit_interchange (q ≫ r) hsc (H ≫ δ) ?_ ?_ fun j ↦ ?_
      · rw [← Category.assoc, hH₀]
        exact coneLimit hy' he'' hc₀pt hc₀leg'
      · rw [← Category.assoc, hH₁]
        exact coneLimit hn he hc₁pt hc₁leg'
      · rw [cylinderEdge_comp]
        simpa only [hHleg j] using cartesianOfEquivalence (q ≫ r) (hgδ j)
    refine equivalenceOfCartesian (q ≫ r) hδH ?_
    rw [Category.assoc, hδs, hfbsnd]
    exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _

private theorem isEquivalenceEdge_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsEquivalenceEdge e) :
    IsEquivalenceEdge (e ≫ F) := by
  have he' : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1
      (by rwa [Edge.mk'_edge, Equiv.symm_apply_apply])
  have hF : IsIso (HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv e)).map F)) :=
    (SSet.mapHomotopyCategory F).map_isIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))
  have h := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff
    ((Edge.mk' (SSet.yonedaEquiv e)).map F)).2 hF
  rwa [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at h

-- Part 4. Given Cartesian lifts with invertible image in `C` and conservativity of the
-- diagonal evaluation over identities, the Cartesian edges are detected in `C`.
private theorem isCartesianEdge_iff_of_lifts {E A C : SSet.{u}} [A.Quasicategory]
    [C.Quasicategory] (φ : E ⟶ A) [InnerFibration φ] (δ : E ⟶ C)
    (lifts : ∀ (a : (Δ[1] : SSet.{u}) ⟶ A) (m : (Δ[0] : SSet.{u}) ⟶ E),
      m ≫ φ = stdSimplex.δ 0 ≫ a → ∃ f : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ f = m ∧
        f ≫ φ = a ∧ IsCartesianEdge φ f ∧ IsEquivalenceEdge (f ≫ δ))
    (conservative : ∀ (h : (Δ[1] : SSet.{u}) ⟶ E) (x : A _⦋0⦌), h ≫ φ = SSet.const x →
      IsEquivalenceEdge (h ≫ δ) → IsEquivalenceEdge h)
    (f : (Δ[1] : SSet.{u}) ⟶ E) : IsCartesianEdge φ f ↔ IsEquivalenceEdge (f ≫ δ) := by
  have : E.Quasicategory := quasicategory_of_innerFibration φ
  obtain ⟨c, hc₀, hcφ, hcc, hcδ⟩ := lifts (f ≫ φ) (stdSimplex.δ 0 ≫ f) (by rw [Category.assoc])
  obtain ⟨t, ht₀, ht₁, htφ⟩ := exists_triangle_of_isCartesianEdge φ hcc hc₀ (hcφ.trans rfl)
  let x : A _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f ≫ φ)
  have hφh : (stdSimplex.δ 2 ≫ t) ≫ φ = SSet.const x := by
    rw [Category.assoc, htφ, ← Category.assoc, show stdSimplex.δ (2 : Fin 3) ≫
      stdSimplex.σ (0 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from
      CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc]
    have hx : stdSimplex.δ 1 ≫ f ≫ φ = SSet.const x := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hx, SSet.comp_const]
  have htri : Quasicategories.IsTriangle ((stdSimplex.δ 2 ≫ t) ≫ δ) (c ≫ δ) (f ≫ δ) :=
    ⟨t ≫ δ, (Category.assoc _ _ _).symm, by rw [← Category.assoc, ht₀],
      by rw [← Category.assoc, ht₁]⟩
  have hcart := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last φ t (ht₀ ▸ hcc)
  rw [ht₁] at hcart
  constructor
  · intro hf
    have hh := equivalenceOfCartesian φ (hcart.2 hf)
      (by rw [hφh]; exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _)
    exact htri.isEquivalenceEdge_comp (isEquivalenceEdge_map δ hh) hcδ
  · intro hf
    exact hcart.1 (cartesianOfEquivalence φ
      (conservative _ x hφh (htri.isEquivalenceEdge_left hcδ hf)))

private theorem isCocartesianEdge_triangle {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ 0 ≫ σ) ↔ IsCocartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  rw [isCocartesianEdge_iff_shared] at h
  rw [isCocartesianEdge_iff_shared, isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    p σ h

private theorem firstOuterHornInitialEdge_zero' :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁.{u} := by
  rw [← cancel_mono (horn 2 0).ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  exact congrArg stdSimplex.map (by decide)

-- A triangle of the base with a coCartesian first edge lifts with a given long edge.
private theorem exists_triangle_of_cocartesian {X S : SSet.{u}} (p : X ⟶ S)
    {e h : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e)
    (hs : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ h)
    (τ : (Δ[2] : SSet.{u}) ⟶ S) (h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = e ≫ p)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = h ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧ σ ≫ p = τ := by
  let d := horn₂₀.isPushout.desc e h hs
  have d₂ : horn₂₀.ι₀₁ ≫ d = e := horn₂₀.isPushout.inl_desc _ _ _
  have d₁ : horn₂₀.ι₀₂ ≫ d = h := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, d₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, d₁, ← Category.assoc, horn.ι_ι, h₁]⟩
  have hd : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ d = e := by
    rw [firstOuterHornInitialEdge_zero']
    exact d₂
  obtain ⟨⟨σ, hσ, hσ'⟩⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he 0 sq hd)
  have hσ₀ : (horn 2 (0 : Fin 3)).ι ≫ σ = d := hσ
  refine ⟨σ, ?_, ?_, hσ'⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hσ₀]
    exact d₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hσ₀]
    exact d₁

-- Inner horns of dimension two lift over a given triangle of the base.
private theorem exists_triangle_of_inner {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    {e f : (Δ[1] : SSet.{u}) ⟶ X} (hs : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f)
    (τ : (Δ[2] : SSet.{u}) ⟶ S) (h₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = e ≫ p)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = f ∧ σ ≫ p = τ := by
  let d := horn₂₁.isPushout.desc e f hs
  have d₂ : horn₂₁.ι₀₁ ≫ d = e := horn₂₁.isPushout.inl_desc _ _ _
  have d₀ : horn₂₁.ι₁₂ ≫ d = f := horn₂₁.isPushout.inr_desc _ _ _
  have sq : CommSq d (horn 2 1).ι p τ := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, d₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, d₀, ← Category.assoc, horn.ι_ι, h₀]⟩
  have hlp : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p :=
    mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  obtain ⟨⟨l⟩⟩ := hlp.sq_hasLift sq
  have hl : (horn 2 (1 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact d₂
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hl]
    exact d₀

-- An edge of a product with invertible components is invertible.
private theorem isEquivalenceEdge_of_fst_snd {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ A ⊗ B} (h₁ : IsEquivalenceEdge (e ≫ fst A B))
    (h₂ : IsEquivalenceEdge (e ≫ snd A B)) : IsEquivalenceEdge e := by
  have : InnerFibration (terminal.from A) := (quasicategory_iff_innerFibration A).1 inferInstance
  have : InnerFibration (snd A B) := (innerFibration_iff _).2 (innerFibrations.of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct A B) terminalIsTerminal)
    (mem_innerFibrations (terminal.from A)))
  have : (A ⊗ B).Quasicategory := quasicategory_of_innerFibration (snd A B)
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  rw [HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff, isIso_homMk_iff_nonempty_invStruct]
  refine nonempty_invStruct_of_isCocartesianEdge (p := snd A B) (Edge.mk' d)
    ((isCocartesianEdge_snd_iff _).2 h₁) ?_
  rw [SSet.yonedaEquiv_symm_comp] at h₂
  exact (isIso_homMk_iff_nonempty_invStruct _).1
    ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff ((Edge.mk' d).map (snd A B))).1
      (by simpa only [Edge.map_edge] using h₂))

private theorem σ_comp_vertex {S : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ S) :
    stdSimplex.σ (0 : Fin 1) ≫ v = SSet.const (SSet.yonedaEquiv v) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv v, SSet.yonedaEquiv_symm_zero]
  rw [SSet.comp_const]

-- Reduce an edge over an invertible edge of the base to an edge over a degenerate edge.
private theorem equivalence_of_reduction {X S C : SSet.{u}} [S.Quasicategory] [C.Quasicategory]
    (p : X ⟶ S) (hp : IsCategoricalFibration p) (δ : X ⟶ C) {h : (Δ[1] : SSet.{u}) ⟶ X}
    (hb : IsEquivalenceEdge (h ≫ p)) (hδ : IsEquivalenceEdge (h ≫ δ))
    (H : ∀ k : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ k = stdSimplex.δ 0 ≫ h →
      k ≫ p = SSet.const (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ h ≫ p)) →
      IsEquivalenceEdge (k ≫ δ) → IsEquivalenceEdge k) :
    IsEquivalenceEdge h := by
  have : InnerFibration p := hp.innerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let x₀ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ h)
  let e : Edge (p.app _ x₀) (S.δ 0 (SSet.yonedaEquiv (h ≫ p))) :=
    Edge.mk (SSet.yonedaEquiv (h ≫ p)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]) rfl
  obtain ⟨x', l, hl, hlp⟩ := ((isCategoricalFibration_iff_exists_edge p).1 hp).2 x₀ _ e
    (by change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (h ≫ p)))
        rwa [Equiv.symm_apply_apply])
  have hlp' : SSet.yonedaEquiv.symm l.edge ≫ p = h ≫ p := by
    rw [SSet.yonedaEquiv_symm_comp, hlp]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := exists_triangle_of_cocartesian p (h := h)
    (HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge hl)
    (by rw [l.δ_one_yonedaEquiv_symm]; exact Equiv.symm_apply_apply _ _)
    (stdSimplex.σ (1 : Fin 2) ≫ h ≫ p)
    (by rw [← Category.assoc, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1), Category.id_comp, hlp'])
    (by rw [← Category.assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_self stdSimplex (i := 1), Category.id_comp])
  have hk := H (stdSimplex.δ 0 ≫ σ) (by
      rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) (by decide)).symm,
        Category.assoc, hσ₁])
    (by
      rw [Category.assoc, hσp, ← Category.assoc, show stdSimplex.δ (0 : Fin 3) ≫
        stdSimplex.σ (1 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) from
          CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide),
        Category.assoc]
      exact σ_comp_vertex _)
    (Quasicategories.IsTriangle.isEquivalenceEdge_right
      ⟨σ ≫ δ, by rw [← Category.assoc, hσ₂], rfl, by rw [← Category.assoc, hσ₁]⟩
      (isEquivalenceEdge_map δ hl) hδ)
  exact Quasicategories.IsTriangle.isEquivalenceEdge_comp ⟨σ, hσ₂, rfl, hσ₁⟩ hl hk

-- Squares on the legs of a discrete cone with a common first column form a cylinder of cones.
private theorem exists_cylinder_of_squares {J : Type u} {X : SSet.{u}}
    (k : (Δ[1] : SSet.{u}) ⟶ X) (Q : J → ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X))
    (hQ : ∀ j, mappingSquareColumn 0 ≫ Q j = k) :
    ∃ H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      simplicialLeftConePoint.app _ ▷ (Δ[1] : SSet.{u}) ≫ H =
        snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k ∧
        ∀ j, discreteConeLeg j ▷ (Δ[1] : SSet.{u}) ≫ H = Q j := by
  let v := SSet.yonedaEquiv (transpose (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k))
  have hv : SSet.const v = transpose (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hδ : stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u}) =
      snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ mappingSquareColumn 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const,
        stdSimplex.δ_one_eq_const]
    · simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  obtain ⟨c, ⟨hcpt, hcleg⟩, -⟩ := existsUnique_discreteCone v (fun j ↦ transpose (Q j)) fun j ↦ by
    rw [comp_transpose, hδ, Category.assoc, hQ j, hv]
  obtain ⟨H, rfl⟩ := transpose_bijective.surjective c
  refine ⟨H, transpose_bijective.injective ?_, fun j ↦ transpose_bijective.injective ?_⟩
  · rw [← comp_transpose, hcpt, hv]
  · rw [← comp_transpose, hcleg]

private theorem cylinderEdge_vertex_of_point {J : Type u} {X : SSet.{u}}
    {H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    {k : (Δ[1] : SSet.{u}) ⟶ X}
    (h : simplicialLeftConePoint.app _ ▷ (Δ[1] : SSet.{u}) ≫ H =
        snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k) :
    cylinderEdge H (simplicialLeftConeVertex _) = k := by
  have e : lift (SSet.const (simplicialLeftConeVertex (nerve (Discrete J))))
      (𝟙 (Δ[1] : SSet.{u})) = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        simplicialLeftConePoint.app _ ▷ (Δ[1] : SSet.{u}) := by
    rw [lift_whiskerRight, ← const_simplicialLeftConeVertex, SSet.comp_const]
  rw [cylinderEdge, e, Category.assoc, h, lift_snd_assoc, Category.id_comp]

private theorem cylinderEdge_base_of_leg {J : Type u} {X : SSet.{u}}
    {H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    {Q : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X} (j : J)
    (h : discreteConeLeg j ▷ (Δ[1] : SSet.{u}) ≫ H = Q) :
    cylinderEdge H (leftConeBaseVertex (discretePoint j)) = mappingSquareColumn 1 ≫ Q := by
  have hv : (discreteConeLeg j).app _ (stdSimplex.obj₀Equiv.symm 1) =
      leftConeBaseVertex (discretePoint j) := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, δ_zero_discreteConeLeg,
      const_leftConeBaseVertex]
  rw [cylinderEdge, ← hv, ← SSet.const_comp, ← lift_whiskerRight, Category.assoc, h]

private theorem ι₀_cylinder {J : Type u} {X : SSet.{u}}
    {H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    {k : (Δ[1] : SSet.{u}) ⟶ X} {Q : J → ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hpt : simplicialLeftConePoint.app _ ▷ (Δ[1] : SSet.{u}) ≫ H =
        snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k)
    (hleg : ∀ j, discreteConeLeg j ▷ (Δ[1] : SSet.{u}) ≫ H = Q j)
    (hc₁ : simplicialLeftConePoint.app _ ≫ c = stdSimplex.δ 1 ≫ k)
    (hc₂ : ∀ j, discreteConeLeg j ≫ c = mappingSquareRow 0 ≫ Q j) : ι₀ ≫ H = c := by
  refine discreteCone_ext ?_ fun j ↦ ?_
  · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hpt, hc₁, stdSimplex.δ_one_eq_const]
    rfl
  · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hleg, hc₂]
    rfl

private theorem ι₁_cylinder {J : Type u} {X : SSet.{u}}
    {H : simplicialLeftCone (nerve (Discrete J)) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    {k : (Δ[1] : SSet.{u}) ⟶ X} {Q : J → ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hpt : simplicialLeftConePoint.app _ ▷ (Δ[1] : SSet.{u}) ≫ H =
        snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ k)
    (hleg : ∀ j, discreteConeLeg j ▷ (Δ[1] : SSet.{u}) ≫ H = Q j)
    (hc₁ : simplicialLeftConePoint.app _ ≫ c = stdSimplex.δ 0 ≫ k)
    (hc₂ : ∀ j, discreteConeLeg j ≫ c = mappingSquareRow 1 ≫ Q j) : ι₁ ≫ H = c := by
  refine discreteCone_ext ?_ fun j ↦ ?_
  · rw [← Category.assoc, ← ι₁_comp, Category.assoc, hpt, hc₁, stdSimplex.δ_zero_eq_const]
    rfl
  · rw [← Category.assoc, ← ι₁_comp, Category.assoc, hleg, hc₂]
    rfl

private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory := by
  have : InnerFibration (terminal.from A) := (quasicategory_iff_innerFibration A).1 inferInstance
  have : InnerFibration (snd A B) := (innerFibration_iff _).2 (innerFibrations.of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct A B) terminalIsTerminal)
    (mem_innerFibrations (terminal.from A)))
  exact quasicategory_of_innerFibration (snd A B)

-- Over a degenerate algebra edge, an edge into an object over a unary object with invertible image
-- in `C` is invertible: the unary case of 3.4.3.3, after moving along an equivalence of `O`.
private theorem unaryConservative {E A O C : SSet.{u}} [A.Quasicategory] [O.Quasicategory]
    [C.Quasicategory] (ψ : E ⟶ A ⊗ O) (hψ : IsCategoricalFibration ψ)
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (δ : E ⟶ C) (hδ : δ ≫ q = ψ ≫ snd A O)
    (detect : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∀ (b : (Δ[1] : SSet.{u}) ⟶ A ⊗ O) (m : (Δ[0] : SSet.{u}) ⟶ E),
        stdSimplex.δ 0 ≫ b = m ≫ ψ → b ≫ snd A O = SSet.const x →
        ∀ g : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ 0 ≫ g = m → g ≫ ψ = b →
          (IsCartesianEdge ψ g ↔ IsEquivalenceEdge (g ≫ δ)))
    {g : (Δ[1] : SSet.{u}) ⟶ E} {a : A _⦋0⦌} (hg : g ≫ ψ ≫ fst A O = SSet.const a)
    (hX : r.app (op ⦋0⦌) ((ψ ≫ snd A O).app _ (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ g))) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hgδ : IsEquivalenceEdge (g ≫ δ)) : IsEquivalenceEdge g := by
  have : InnerFibration ψ := hψ.innerFibration
  have := quasicategory_tensor A O
  have : E.Quasicategory := quasicategory_of_innerFibration ψ
  refine equivalence_of_reduction ψ hψ δ ?_ hgδ fun k hk₀ hkψ hkδ ↦ ?_
  · refine isEquivalenceEdge_of_fst_snd ?_ ?_
    · rw [Category.assoc, hg]
      exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
    · rw [Category.assoc, ← hδ, ← Category.assoc]
      exact isEquivalenceEdge_map q hgδ
  · have hd := detect _ hX (k ≫ ψ) (stdSimplex.δ 0 ≫ k) (Category.assoc _ _ _).symm (by
      rw [hkψ, SSet.const_comp]
      congr 1) k rfl rfl
    exact equivalenceOfCartesian ψ (hd.2 hkδ)
      (by rw [hkψ]; exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _)

-- The conservativity step of part 4. Over a degenerate algebra edge, an edge with invertible image in
-- `C` is invertible. As in the printed proof this reduces to the unary case along inert edges.
private theorem moduleConservative {E A O C : SSet.{u}} [A.Quasicategory] [O.Quasicategory]
    [C.Quasicategory] (ψ : E ⟶ A ⊗ O) (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (δ : E ⟶ C) (hδ : δ ≫ q = ψ ≫ snd A O) (hs : IsInfinityOperad (q ≫ r))
    (hE : IsOperadFamily (ψ ≫ (A ◁ r)))
    (hInert : ∀ e, IsFamilyInertEdge (ψ ≫ (A ◁ r)) e → IsInertEdge (q ≫ r) (e ≫ δ))
    (unaryC : ∀ (g : (Δ[1] : SSet.{u}) ⟶ E) (a : A _⦋0⦌), g ≫ ψ ≫ fst A O = SSet.const a →
      r.app (op ⦋0⦌) ((ψ ≫ snd A O).app _ (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ g))) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsEquivalenceEdge (g ≫ δ) → IsEquivalenceEdge g)
    (h : (Δ[1] : SSet.{u}) ⟶ E) (a : A _⦋0⦌) (ha : h ≫ ψ ≫ fst A O = SSet.const a)
    (hδh : IsEquivalenceEdge (h ≫ δ)) : IsEquivalenceEdge h := by
  let P := ψ ≫ (A ◁ r)
  have hP : IsCategoricalFibration P := hE.1
  let : InnerFibration P := hP.innerFibration
  let : E.Quasicategory := hE.quasicategory
  let : (A ⊗ FinitePointed.nerve.{u}).Quasicategory := quasicategory_tensor _ _
  have hsc : IsCategoricalFibration (q ≫ r) :=
    (isCategoricalFibration_iff_categoricalFibrations _).2 (IsInfinityOperad.categoricalFibrations hs)
  have : InnerFibration (q ≫ r) := hsc.innerFibration
  have hPfst : P ≫ fst A FinitePointed.nerve.{u} = ψ ≫ fst A O := by
    simp only [P, Category.assoc, whiskerLeft_fst]
  have hPsnd : P ≫ snd A FinitePointed.nerve.{u} = ψ ≫ snd A O ≫ r := by
    simp only [P, Category.assoc, whiskerLeft_snd]
  have hδs : δ ≫ q ≫ r = P ≫ snd A FinitePointed.nerve.{u} := by
    rw [hPsnd, ← Category.assoc, hδ, Category.assoc]
  obtain ⟨-, hm'⟩ := (hasFiberwiseInertLifts_iff hP).1 hE.2.1
  have hProd : HasInertProducts P (P ≫ snd A FinitePointed.nerve.{u}) :=
    (hasInertRelativeProducts_iff_hasInertProducts hE.2.1 hm').1 hE.2.2.1
  have inertC {v w : E _⦋0⦌} {l : Edge v w} {k : FinitePointed.{u}} (i : ULift.{u} (Fin k.arity))
      (hl : IsCocartesianLift (P ≫ snd A FinitePointed.nerve.{u}) l (FinitePointed.ρ k i)) :
      IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm l.edge ≫ δ) :=
    (hInert _ ((isFamilyInertEdge_iff hm').2
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ k i, hl⟩))).2
  refine equivalence_of_reduction P hP δ ?_ hδh fun k hk₀ hkP hkδ ↦ ?_
  · refine isEquivalenceEdge_of_fst_snd ?_ ?_
    · rw [Category.assoc, hPfst, ha]
      exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
    · rw [Category.assoc, ← hδs, ← Category.assoc]
      exact isEquivalenceEdge_map (q ≫ r) hδh
  -- The edge `k` lies over a degenerate edge of `A × N(Fin∗)`.
  let y₀ := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ h ≫ P)
  let K₀ := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ k)
  let K₁ := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ k)
  have hK₀ : stdSimplex.δ 1 ≫ k = SSet.const K₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hK₁ : stdSimplex.δ 0 ≫ k = SSet.const K₁ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hPK₀ : P.app _ K₀ = y₀ := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← hK₀, Category.assoc, hkP, SSet.comp_const]
  have hPK₁ : P.app _ K₁ = y₀ := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← hK₁, Category.assoc, hkP, SSet.comp_const]
  let n : FinitePointed.{u} := ((P ≫ snd A FinitePointed.nerve.{u}).app _ K₁).obj 0
  have hn₁ : (P ≫ snd A FinitePointed.nerve.{u}).app _ K₁ = ComposableArrows.mk₀ n :=
    ComposableArrows.ext₀ rfl
  have hn₀ : (P ≫ snd A FinitePointed.nerve.{u}).app _ K₀ = ComposableArrows.mk₀ n := by
    change (snd A _).app _ (P.app _ K₀) = _
    rw [hPK₀, ← hPK₁]
    exact hn₁
  have hA₀₁ : (P ≫ fst A FinitePointed.nerve.{u}).app _ K₀ =
      (P ≫ fst A FinitePointed.nerve.{u}).app _ K₁ := by
    change (fst A _).app _ (P.app _ K₀) = (fst A _).app _ (P.app _ K₁)
    rw [hPK₀, hPK₁]
  -- Inert decompositions at both ends.
  choose yB eB heB _ heCB using fun i ↦ hE.2.1.exists_edge (FinitePointed.isInert_ρ n i) hn₁
  obtain ⟨c₁, hc₁pt, hc₁leg, hc₁lim⟩ := hProd n K₁ hn₁ yB eB heB
  choose yA eA heA hePA heCA using fun i ↦ hE.2.1.exists_edge (FinitePointed.isInert_ρ n i) hn₀
  obtain ⟨c₀, hc₀pt, hc₀leg, hc₀lim⟩ := hProd n K₀ hn₀ yA eA heA
  have hℓ (i) : SSet.yonedaEquiv.symm (eA i).edge ≫ P = SSet.yonedaEquiv.symm (eB i).edge ≫ P := by
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans (((heCA i).trans ?_).trans
        ((heCB i).symm.trans (Category.assoc _ _ _).symm))
      rw [hA₀₁]
    · exact (Category.assoc _ _ _).trans
        (((symm_edge_comp_eq_nerveEdge_iff _ _).2 (heA i).1).trans
          (((symm_edge_comp_eq_nerveEdge_iff _ _).2 (heB i).1).symm.trans
            (Category.assoc _ _ _).symm))
  have δ2σ0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  have δ0σ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)
  have δ1σ0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
  have δ2σ1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1)
  have δ1σ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := 1)
  have δ0σ1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)
  have δ0δ0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
    (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) (by decide)).symm
  have δ1δ1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
    (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) (by decide)).symm
  -- The upper triangles: a composite of `k` with the legs at the target.
  have hup (i) : ∃ τ : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ 2 ≫ τ = k ∧
      stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm (eB i).edge ∧
      τ ≫ P = stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm (eB i).edge ≫ P :=
    exists_triangle_of_inner P
      (by rw [hK₁, (eB i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) _
      (by rw [← Category.assoc, δ2σ0, Category.assoc, σ_comp_vertex, hkP, ← Category.assoc,
            (eB i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hPK₁])
      (by rw [← Category.assoc, δ0σ0, Category.id_comp])
  choose τ₁ hτ₁₂ hτ₁₀ hτ₁P using hup
  -- The lower triangles, from the coCartesian legs at the source.
  have hlow (i) : ∃ τ : (Δ[2] : SSet.{u}) ⟶ E,
      stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm (eA i).edge ∧
      stdSimplex.δ 1 ≫ τ = stdSimplex.δ 1 ≫ τ₁ i ∧
      τ ≫ P = stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm (eA i).edge ≫ P :=
    exists_triangle_of_cocartesian P (hePA i)
      (by rw [(eA i).δ_one_yonedaEquiv_symm, ← Category.assoc, δ1δ1, Category.assoc, hτ₁₂ i, hK₀,
            SSet.yonedaEquiv_symm_zero]) _
      (by rw [← Category.assoc, δ2σ1, Category.id_comp])
      (by rw [← Category.assoc, δ1σ1, Category.id_comp, Category.assoc, hτ₁P i,
            ← Category.assoc (stdSimplex.δ 1), δ1σ0, Category.id_comp]
          exact hℓ i)
  choose τ₂ hτ₂₂ hτ₂₁ hτ₂P using hlow
  -- The components `kᵢ` are invertible.
  have hkiP (i) : (stdSimplex.δ 0 ≫ τ₂ i) ≫ P =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (eA i).edge ≫ P)) := by
    rw [Category.assoc, hτ₂P i, ← Category.assoc, δ0σ1, Category.assoc, σ_comp_vertex]
  have hki (i) : IsEquivalenceEdge (stdSimplex.δ 0 ≫ τ₂ i) := by
    have hd : IsCocartesianEdge (q ≫ r) ((stdSimplex.δ 1 ≫ τ₁ i) ≫ δ) := by
      have := (isCocartesianEdge_triangle (q ≫ r) (τ₁ i ≫ δ) (by
        rw [← Category.assoc, hτ₁₂ i]
        exact HigherAlgebra.Module.OperadicModuleTildeAlgebras.isCocartesianEdge_of_isEquivalenceEdge
          hkδ)).1 (by rw [← Category.assoc, hτ₁₀ i]; exact inertC i (heB i))
      rwa [← Category.assoc] at this
    have hc : IsCocartesianEdge (q ≫ r) ((stdSimplex.δ 0 ≫ τ₂ i) ≫ δ) := by
      have := (isCocartesianEdge_triangle (q ≫ r) (τ₂ i ≫ δ) (by
        rw [← Category.assoc, hτ₂₂ i]; exact inertC i (heA i))).2
        (by rw [← Category.assoc, hτ₂₁ i]; exact hd)
      rwa [← Category.assoc] at this
    refine unaryC _ ((P ≫ fst A _).app _ (yA i)) ?_ ?_
      (HigherAlgebra.Module.OperadicModuleTildeAlgebras.isEquivalenceEdge_of_isCocartesianEdge_const
        hc (by rw [Category.assoc, hδs, ← Category.assoc, hkiP i, SSet.const_comp]))
    · rw [← hPfst, ← Category.assoc, hkiP i, SSet.const_comp, ← Category.assoc,
        (eA i).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    · have ht : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ τ₂ i) = yB i := by
        rw [← Category.assoc, δ0δ0, Category.assoc, hτ₂₁ i, ← Category.assoc, ← δ0δ0,
          Category.assoc, hτ₁₀ i, (eB i).δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
      rw [ht]
      change (ψ ≫ snd A O ≫ r).app _ (yB i) = _
      rw [← hPsnd]
      exact (heB i).1.target
  -- The squares of the cylinder.
  let Q (i : ULift.{u} (Fin n.arity)) := isPushout_mappingSquareTriangles.desc (τ₁ i) (τ₂ i)
    (hτ₂₁ i).symm
  have hQu (i) : prismSimplex (m := 1) 0 ≫ Q i = τ₁ i := isPushout_mappingSquareTriangles.inl_desc _ _ _
  have hQl (i) : prismSimplex (m := 1) 1 ≫ Q i = τ₂ i := isPushout_mappingSquareTriangles.inr_desc _ _ _
  have hcol₀ (i) : mappingSquareColumn 0 ≫ Q i = k := by
    rw [← mappingSquareTriangle_upper_start, Category.assoc, hQu, hτ₁₂]
  have hrow₁ (i) : mappingSquareRow 1 ≫ Q i = SSet.yonedaEquiv.symm (eB i).edge := by
    rw [← mappingSquareTriangle_upper_finish, Category.assoc, hQu, hτ₁₀]
  have hrow₀ (i) : mappingSquareRow 0 ≫ Q i = SSet.yonedaEquiv.symm (eA i).edge := by
    rw [← mappingSquareTriangle_lower_start, Category.assoc, hQl, hτ₂₂]
  have hcol₁ (i) : mappingSquareColumn 1 ≫ Q i = stdSimplex.δ 0 ≫ τ₂ i := by
    rw [← mappingSquareTriangle_lower_finish, Category.assoc, hQl]
  obtain ⟨H, hpt, hleg⟩ := exists_cylinder_of_squares k Q hcol₀
  have hH₀ : ι₀ ≫ H = c₀ := ι₀_cylinder hpt hleg (by rw [hc₀pt, hK₀])
    fun i ↦ (hc₀leg i).trans (hrow₀ i).symm
  have hH₁ : ι₁ ≫ H = c₁ := ι₁_cylinder hpt hleg (by rw [hc₁pt, hK₁])
    fun i ↦ (hc₁leg i).trans (hrow₁ i).symm
  have hkc : IsCartesianEdge P k := by
    have := pointLimit_interchange P hP H (hH₀ ▸ hc₀lim) (hH₁ ▸ hc₁lim) fun i ↦ by
      have e := (cylinderEdge_base_of_leg i (hleg i)).trans (hcol₁ i)
      simpa only [e] using cartesianOfEquivalence P (hki i)
    rwa [cylinderEdge_vertex_of_point hpt] at this
  exact equivalenceOfCartesian P hkc
    (by rw [hkP]; exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _)

section DiagonalInert

open HigherAlgebra.Module HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open LeanFormalizations.Quasicategories (IsPointed)
open MonoidalClosed

private def diagFactorCoord (a : Fin 2) (b : Fin 3) : Fin 2 :=
  if a = 0 then (if b = 2 then 1 else 0) else (if b = 0 then 0 else 1)

private theorem diagFactorCoord_mono {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : diagFactorCoord a₁ b₁ ≤ diagFactorCoord a₂ b₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp_all [diagFactorCoord]

private def diagFactorMap : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ Δ[1] where
  app m := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦
          diagFactorCoord (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
        fun _ _ h ↦ diagFactorCoord_mono ((stdSimplex.asOrderHom p.1).monotone h)
          ((stdSimplex.asOrderHom p.2).monotone h)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply stdSimplex.ext; intro i; rfl

private theorem diagFactorMap_δ1 :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ diagFactorMap = snd (Δ[1] : SSet.{u}) Δ[1] := by
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change diagFactorCoord (stdSimplex.asOrderHom x.1 i)
    ((1 : Fin 3).succAbove (stdSimplex.asOrderHom x.2 i)) = stdSimplex.asOrderHom x.2 i
  generalize stdSimplex.asOrderHom x.1 i = a
  generalize stdSimplex.asOrderHom x.2 i = b
  fin_cases a <;> fin_cases b <;> decide

private theorem diagFactorMap_v0 :
    lift (SSet.const v0) (𝟙 (Δ[2] : SSet.{u})) ≫ diagFactorMap = stdSimplex.σ (0 : Fin 2) := by
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change diagFactorCoord 0 (stdSimplex.asOrderHom x i) =
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x i)
  generalize stdSimplex.asOrderHom x i = b
  fin_cases b <;> decide

private theorem diagFactorMap_v1 :
    lift (SSet.const v1) (𝟙 (Δ[2] : SSet.{u})) ≫ diagFactorMap = stdSimplex.σ (1 : Fin 2) := by
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change diagFactorCoord 1 (stdSimplex.asOrderHom x i) =
    (SimplexCategory.σ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x i)
  generalize stdSimplex.asOrderHom x i = b
  fin_cases b <;> decide

private theorem semiInertEdgeMap_of_isInertEdge {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {e : (Δ[1] : SSet.{u}) ⟶ O} (he : IsInertEdge r e) :
    SemiInertEdgeMap r e := by
  obtain ⟨M, N, f, hf, hfi⟩ := he.1
  exact ⟨⟨M, N, f, hf, fun i a b ha hb ↦ (hfi i).unique ha hb⟩,
    fun σ h₂ h₀ _ ↦ isInertEdge_of_simplex σ (h₂.symm ▸ he) h₀⟩

private theorem exists_diagonal_factor_KO {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {d : O ⟶ (KO r : SSet.{u})}
    (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    {f : (Δ[1] : SSet.{u}) ⟶ O} (hf : IsInertEdge r f) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ 1 ≫ τ = f ≫ d ∧
      τ ≫ e₀ r = stdSimplex.σ 0 ≫ f ∧
      τ ≫ e₁ r = stdSimplex.σ 1 ≫ f := by
  let τRaw : (Δ[2] : SSet.{u}) ⟶ Arr O := curry (diagFactorMap ≫ f)
  have hmem : Subcomplex.range τRaw ≤ KO r := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ τRaw fun v ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hev : (functionSpaceVertexEquiv Δ[1] O).symm
        (τRaw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          diagFactorMap ≫ f := by
      rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      dsimp only [τRaw]
      rw [uncurry_curry]
    change SemiInertEdgeMap r
      ((functionSpaceVertexEquiv Δ[1] O).symm (τRaw.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
    rw [hev]
    fin_cases j
    · have h0 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨0, by decide⟩)) ≫
          diagFactorMap = SSet.const v0 := by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i
        change diagFactorCoord (stdSimplex.asOrderHom x i) 0 = 0
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      change SemiInertEdgeMap r
        ((lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨0, by decide⟩)) ≫
          diagFactorMap) ≫ f)
      rw [h0, SSet.const_comp]
      exact semiInertEdgeMap_of_isInertEdge
        (isInertEdge_of_isEquivalenceEdge (UniversalToposSheafMorphisms.isEquivalenceEdge_const _))
    · have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨1, by decide⟩)) ≫
          diagFactorMap = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i
        change diagFactorCoord (stdSimplex.asOrderHom x i) 1 = stdSimplex.asOrderHom x i
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      change SemiInertEdgeMap r
        ((lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨1, by decide⟩)) ≫
          diagFactorMap) ≫ f)
      rw [h1, Category.id_comp]
      exact semiInertEdgeMap_of_isInertEdge hf
    · have h2 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨2, by decide⟩)) ≫
          diagFactorMap = SSet.const v1 := by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i
        change diagFactorCoord (stdSimplex.asOrderHom x i) 2 = 1
        generalize stdSimplex.asOrderHom x i = a; fin_cases a <;> decide
      change SemiInertEdgeMap r
        ((lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm ⟨2, by decide⟩)) ≫
          diagFactorMap) ≫ f)
      rw [h2, SSet.const_comp]
      exact semiInertEdgeMap_of_isInertEdge
        (isInertEdge_of_isEquivalenceEdge (UniversalToposSheafMorphisms.isEquivalenceEdge_const _))
  let τ : (Δ[2] : SSet.{u}) ⟶ (KO r : SSet.{u}) := Subcomplex.lift τRaw hmem
  have hτ_ι : τ ≫ (KO r).ι = τRaw := Subcomplex.lift_ι _ _
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [← cancel_mono (KO r).ι, Category.assoc, hτ_ι, Category.assoc, hd,
      ← curry_uncurry (stdSimplex.δ 1 ≫ τRaw),
      ← curry_uncurry (f ≫ curry (snd (Δ[1] : SSet.{u}) O))]
    congr 1
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      whiskerLeft_snd, ← Category.assoc, diagFactorMap_δ1]
  · change τ ≫ (KO r).ι ≫ evalAtVertex v0 O = _
    rw [← Category.assoc, hτ_ι, comp_evalAtVertex, uncurry_curry, ← Category.assoc, diagFactorMap_v0]
  · change τ ≫ (KO r).ι ≫ evalAtVertex v1 O = _
    rw [← Category.assoc, hτ_ι, comp_evalAtVertex, uncurry_curry, ← Category.assoc, diagFactorMap_v1]

-- Diagonal evaluation on `ModTilde` sends inert edges to inert edges of `C`.
private theorem inertEdge_diagonal_modTilde {O C MMod : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : MMod ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {d : O ⟶ (KO r : SSet.{u})} (hd : d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O))
    (hd₀ : d ≫ e₀ r = 𝟙 O) {e : (Δ[1] : SSet.{u}) ⟶ (ModTilde r q πM evM : SSet.{u})}
    (he : InertEdgeModTilde r q πM evM e) :
    IsInertEdge (q ≫ r) (e ≫ (ModTilde r q πM evM).ι ≫
      (pullback.lift (𝟙 MMod) (πM ≫ d) (by simp [Category.assoc, hd₀]) ≫ evM)) := by
  let MT := ModTilde r q πM evM
  let δMMod : MMod ⟶ C := pullback.lift (𝟙 MMod) (πM ≫ d) (by simp [Category.assoc, hd₀]) ≫ evM
  let m : (Δ[1] : SSet.{u}) ⟶ MMod := e ≫ MT.ι
  let f : (Δ[1] : SSet.{u}) ⟶ O := m ≫ πM
  have hf : IsInertEdge r f := by simpa only [m, f, Category.assoc] using he.1
  have δ0σ0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)
  have δ1σ0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
  have δ2σ0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  have δ2σ1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1)
  have δ0σ1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)
  obtain ⟨τ, hτ₁, hτe₀, hτe₁⟩ := exists_diagonal_factor_KO hd hf
  let σ : (Δ[2] : SSet.{u}) ⟶ pullback πM (e₀ r) :=
    pullback.lift (stdSimplex.σ (0 : Fin 2) ≫ m) τ (by rw [Category.assoc, hτe₀])
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ (σ ≫ evM) = m ≫ δMMod := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, δ1σ0, Category.id_comp,
        Category.assoc m, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, hτ₁, Category.assoc m (pullback.lift _ _ _),
        pullback.lift_snd, Category.assoc]
  change IsInertEdge (q ≫ r) (e ≫ MT.ι ≫ δMMod)
  rw [← Category.assoc e MT.ι, ← h₁]
  refine isInertEdge_of_simplex (σ ≫ evM) ?_ ?_
  · let w : (MT : SSet.{u}) _⦋0⦌ := e.app (op ⦋0⦌) v0
    have hw : FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM w.1 :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ w.1).1 w.2
    let vx : (Δ[0] : SSet.{u}) ⟶ MMod := SSet.yonedaEquiv.symm w.1
    have hvx : stdSimplex.δ (1 : Fin 2) ≫ m = vx := by
      dsimp only [vx]
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      rfl
    let eFib : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ πM) (e₀ r) :=
      pullback.lift (stdSimplex.σ (0 : Fin 1)) (stdSimplex.δ 2 ≫ τ) (by
        rw [Category.assoc (stdSimplex.δ 2), hτe₀, ← Category.assoc (stdSimplex.δ 2), δ2σ0,
          Category.assoc, ← Category.assoc (stdSimplex.δ 1), hvx])
    have heFib : eFib ≫ pullback.map (vx ≫ πM) (e₀ r) πM (e₀ r) vx (𝟙 _) (𝟙 O)
        (by simp) (by simp) = stdSimplex.δ 2 ≫ σ := by
      apply pullback.hom_ext
      · simp only [eFib, σ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        rw [← hvx, ← Category.assoc (stdSimplex.σ 0), ← δ2σ0, Category.assoc]
      · simp [eFib, σ]
    rw [← Category.assoc, ← heFib, Category.assoc]
    refine hw eFib ?_ ?_
    · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hτe₀, ← Category.assoc,
        δ2σ0, Category.assoc, σ_comp_vertex]
      exact isInertEdge_of_isEquivalenceEdge (UniversalToposSheafMorphisms.isEquivalenceEdge_const _)
    · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hτe₁, ← Category.assoc,
        δ2σ1, Category.id_comp]
      exact hf
  · have hMT := he.2 (stdSimplex.δ 0 ≫ τ)
      (by rw [Category.assoc, hτe₀, ← Category.assoc, δ0σ0, Category.id_comp]
          exact Category.assoc _ _ _)
      (by rw [Category.assoc, hτe₁, ← Category.assoc, δ0σ1, Category.assoc, σ_comp_vertex]
          exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _)
    have heq : pullback.lift (e ≫ MT.ι) (stdSimplex.δ 0 ≫ τ)
        (by rw [Category.assoc (stdSimplex.δ 0), hτe₀, ← Category.assoc (stdSimplex.δ 0), δ0σ0,
              Category.id_comp]) = stdSimplex.δ 0 ≫ σ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc (stdSimplex.δ 0), δ0σ0, Category.id_comp]
      · simp [σ]
    rw [← Category.assoc, ← heq]
    exact hMT

-- Family-inert edges of `ModOC` map under `δ` to inert edges of `C`.
private theorem isInertEdge_diagonal_of_familyInert
    {O C MMod AAlg : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    {πM : MMod ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
    {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
    {πA : AAlg ⟶ O} {evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA ((nullArrows r).ι ≫ e₀ r) ≫ (nullArrows r).ι ≫ e₁ r}
    (hr : IsInfinityOperad r) (hO : IsPointed O)
    (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA) :
    let D := ModTilde r q πM evM
    let a₀ := (nullArrows r).ι ≫ e₀ r
    let a₁ := (nullArrows r).ι ≫ e₁ r
    let Q := fullSubcategory AAlg fun v ↦ FiberPreservesInert r q
      (nullArrows r : SSet.{u}) a₀ a₁ AAlg πA evA (HomotopyCategory.objEquiv v)
    let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let Alg := fullSubcategory F fun v ↦ IsOperadMap r (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) (HomotopyCategory.objEquiv v)).left
    let evAlg := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    ∀ (θ : (D : SSet.{u}) ⟶ (Q : SSet.{u})) (hθ : θ ≫ Q.ι ≫ πA = D.ι ≫ πM),
      (pullback.map (D.ι ≫ πM) a₀ πA a₀ (θ ≫ Q.ι) (𝟙 _) (𝟙 O)
          (by simpa [Category.assoc] using hθ.symm) (by simp) ≫ evA =
        pullback.map (D.ι ≫ πM) a₀ πM (e₀ r) D.ι (nullArrows r).ι (𝟙 O)
          (by simp) (by simp [a₀]) ≫ evM) →
    ∀ (φAlg : (Alg : SSet.{u}) ⊗ O ⟶ (Q : SSet.{u}))
      (hφ : φAlg ≫ Q.ι ≫ πA = snd (Alg : SSet.{u}) O),
      (pullback.map (snd (Alg : SSet.{u}) O) a₀ πA a₀ (φAlg ≫ Q.ι) (𝟙 _) (𝟙 O)
          (by simpa [Category.assoc] using hφ.symm) (by simp) ≫ evA =
        lift (pullback.snd _ _ ≫ a₁) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫ evAlg) →
    ∀ (d : O ⟶ (KO r : SSet.{u})), d ≫ (KO r).ι = curry (snd (Δ[1] : SSet.{u}) O) →
      ∀ (hd₀ : d ≫ e₀ r = 𝟙 O),
      let δMMod := pullback.lift (𝟙 MMod) (πM ≫ d) (by simp [Category.assoc, hd₀]) ≫ evM
      let B := pullback θ φAlg
      let i := pullback.fst θ φAlg
      let ψ := pullback.snd θ φAlg
      let δ := i ≫ D.ι ≫ δMMod
      IsOperadFamily (ψ ≫ ((Alg : SSet.{u}) ◁ r)) →
      categoricalFibrations (ψ ≫ snd (Alg : SSet.{u}) O ≫ r) →
      ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
        IsFamilyInertEdge (ψ ≫ ((Alg : SSet.{u}) ◁ r)) e → IsInertEdge (q ≫ r) (e ≫ δ) := by
  intro D a₀ a₁ Q F Alg evAlg θ hθ hθev φAlg hφ hφev d hd hd₀ δMMod B i ψ δ hE hBcat e he
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hN := isCartesianFibration_nullArrows_source hr
  have hq' := (isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hπA := categoricalFibrations_of_isPushforward hN.categoricalFibrations
    (isFlat_of_isCartesianFibration hN) hq' hA
  let : InnerFibration πA := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hπA)
  let : AAlg.Quasicategory := quasicategory_of_innerFibration πA
  let : (Q : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let : F.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 O)
  let : (Alg : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let : ((Alg : SSet.{u}) ⊗ O).Quasicategory := quasicategory_tensor (Alg : SSet.{u}) O
  have hθf := categoricalFibrations_nullArrowRestriction hr ha hflat hq' hM hA Q θ hθ hθev
  let : InnerFibration θ := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hθf)
  let : (D : SSet.{u}).Quasicategory := quasicategory_of_innerFibration θ
  have sq : IsPullback i ψ θ φAlg := IsPullback.of_hasPullback θ φAlg
  have hφe : categoricalEquivalences φAlg :=
    categoricalEquivalences_nullArrowAlgebraComparison (trivialKanFibrations_nullArrowEvaluation hr hO)
      hN.categoricalFibrations hA φAlg hφ hφev
  have hie : categoricalEquivalences i := by
    have hθ' := (categoricalFibrations_iff_quasicategoryIsofibrations θ).1 hθf
    exact categoricalEquivalences_of_pullbackMap sq.flip (IsPullback.id_horiz θ).flip hθ' hθ'
      (r := φAlg) (p := 𝟙 _) (q := 𝟙 _) rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
      hφe (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) sq.w rfl
  let p := D.ι ≫ πM
  have hi : i ≫ p = ψ ≫ snd (Alg : SSet.{u}) O := by
    change i ≫ D.ι ≫ πM = _
    rw [← hθ, ← Category.assoc, sq.w, Category.assoc, hφ]
  have heq : i ≫ p ≫ r = ψ ≫ snd (Alg : SSet.{u}) O ≫ r := by
    rw [← Category.assoc i, hi, Category.assoc ψ]
  have hp' : IsGeneralizedOperad (p ≫ r) := by
    rw [Category.assoc]
    exact isGeneralizedOperad_modTilde hr ha hflat hq
      (isInfinityOperad_iff_isGeneralizedOperad.1 hs).1 hM
  let : B.Quasicategory := hE.quasicategory
  let : InnerFibration (ψ ≫ ((Alg : SSet.{u}) ◁ r)) := IsCategoricalFibration.innerFibration hE.1
  obtain ⟨-, hm'⟩ := (hasFiberwiseInertLifts_iff hE.1).1 hE.2.1
  have he₁ : IsInertEdge (ψ ≫ snd (Alg : SSet.{u}) O ≫ r) e := by
    have h := (isFamilyInertEdge_iff hm').1 he
    rwa [Category.assoc, whiskerLeft_snd] at h
  have he' : IsInertEdge (p ≫ r) (e ≫ i) :=
    ⟨by rw [Category.assoc, heq]; exact he₁.1,
      (isCocartesianEdge_iff_of_equivalence_over i (p ≫ r) hp'.1.categoricalFibrations
        (heq.symm ▸ hBcat) hie e).1 (heq.symm ▸ he₁.2)⟩
  have hMT : InertEdgeModTilde r q πM evM (e ≫ i) :=
    ((modTilde_inert_edges hr ha hflat hq hs.1 hM).2 (e ≫ i)).1 he'
  simpa only [δ, Category.assoc] using inertEdge_diagonal_modTilde hd hd₀ hMT

/-- Higher Algebra 3.4.3.4. The projection from operadic modules to algebras is a Cartesian
fibration, and an edge of operadic modules is Cartesian if and only if its diagonal evaluation is an
equivalence. -/
public theorem operadicModuleCartesianFibration :
    HASpec.operadicModuleCartesianFibration.{u} := by
  delta HASpec.operadicModuleCartesianFibration
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ hφev diagO hdiag hdiag0 δMMod ModOC ψ φ δ
  have hflat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  have ha : categoricalFibrations (OperadicModuleTildeAlgebras.e₀ r) :=
    (isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : FunOver.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : (Alg : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let : ((Alg : SSet.{u}) ⊗ O).Quasicategory := quasicategory_tensor (Alg : SSet.{u}) O
  obtain ⟨⟨_, hGen⟩, hψOp, hφCat, hFam⟩ :=
    HigherAlgebra.Module.moduleOperadFamily (hevM := hevM) (hevA := hevA)
      hr hcoh.1 ha hflat hq (isInfinityOperad_iff_isGeneralizedOperad.1 hs).1 hM hA
      θ hθπ hθev φAlg hφπ hφev (IsPullback.of_hasPullback θ φAlg)
  have hInert : ∀ e : (Δ[1] : SSet.{u}) ⟶ ModOC,
      IsFamilyInertEdge (ψ ≫ ((Alg : SSet.{u}) ◁ r)) e → IsInertEdge s (e ≫ δ) :=
    isInertEdge_diagonal_of_familyInert (hevM := hevM) (hevA := hevA)
      hr hcoh.1 ha hflat hs hq hM hA θ hθπ hθev φAlg hφπ hφev diagO hdiag hdiag0
      hFam hGen.1.categoricalFibrations
  have hdiag1 : diagO ≫ e₁ = 𝟙 O := by
    change diagO ≫ KO.ι ≫ evalAtVertex v1 O = 𝟙 O
    rw [← Category.assoc, hdiag, comp_evalAtVertex, uncurry_curry]
    simp
  have hδM : δMMod ≫ q = πM := by
    change (pullback.lift (𝟙 MMod) (πM ≫ diagO) _ ≫ evM) ≫ q = πM
    rw [Category.assoc, hevM, pullback.lift_snd_assoc, Category.assoc, hdiag1, Category.comp_id]
  have hδ : δ ≫ q = ψ ≫ snd (Alg : SSet.{u}) O := by
    change (pullback.fst θ φAlg ≫ ModTilde.ι ≫ δMMod) ≫ q = _
    rw [Category.assoc, Category.assoc, hδM, ← hθπ,
      ← Category.assoc, pullback.condition, Category.assoc, hφπ]
  have hUnary (X : O _⦋0⦌) (hX : r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1)) :=
    unaryModuleCartesianLifts ψ q δ hδ X fun p b hp hb ↦
      HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
        hr hs hq hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O) hφπ
        diagO hdiag p b hp X hX hb
  have lifts := moduleCartesianLifts ψ r q δ hδ hs hFam hInert
    fun X hX b m hp hb ↦ (hUnary X hX b m hp hb).1
  let : InnerFibration φ := IsCategoricalFibration.innerFibration hφCat
  refine ⟨⟨‹InnerFibration φ›, fun a m hm ↦ ?_⟩,
    isCartesianEdge_iff_of_lifts φ δ lifts (moduleConservative ψ r q δ hδ hs hFam hInert
      fun g a hg hX hgδ ↦ unaryConservative ψ hψOp.2 r q δ hδ
        (fun X hX' b m hp hb ↦ (hUnary X hX' b m hp hb).2) hg hX hgδ)⟩
  obtain ⟨f, hf₀, hfφ, hfc, -⟩ := lifts a m hm
  exact ⟨f, hf₀, hfφ, hfc⟩

end DiagonalInert

end HABook
