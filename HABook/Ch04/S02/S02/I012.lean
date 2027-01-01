module

public import HASpec.Ch04.S02.S02.I012
import HABook.Ch02.S03.S03.I007
import HABook.Ch02.S03.S03.I010
import HABook.Ch02.S03.S03.I023
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S02.S02.I008
import all HABook.Ch04.S02.S02.I020
import HASpec.Ch02.S03.S03.I023
import all HASpec.Ch04.S05.S01.I003
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import HigherAlgebra.Quasicategory.MapsOverRestrictionFibers
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherAlgebra.Quasicategory.NerveFiberMap
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.NerveProductComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import all HigherToposTheory.Chapter5.FactorizationSystems

section

open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet
open HASpec.Ch04S05S01 HABook HABook.GammaProof HigherAlgebra.Quasicategory
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private abbrev unary := FinitePointed.obj.{u} 1
private abbrev sourceBase := Γ.{u} ⋙ inertBase
private abbrev modulePoint : ΓSource.{u} := (standardSimplex 0, ⟨0⟩)
private abbrev algebraPoint : ΓSource.{u} := (standardSimplex 1, ⟨1⟩)

private theorem source_color (x : ΓSource.{u}) (hx : sourceBase.obj x = unary) :
    x = modulePoint ∨ x = algebraPoint := by
  rcases inertTarget ((replacementInclusion Γ).obj x) hx with hm | ha
  · exact .inl (congrArg (fun z : Replacement Γ ↦ z.source) hm)
  · exact .inr (congrArg (fun z : Replacement Γ ↦ z.source) ha)

private theorem target_color (x : LMOperad.{u}) (hx : inertBase.obj x = unary) :
    x = Γ.obj modulePoint ∨ x = Γ.obj algebraPoint := by
  obtain ⟨X, s⟩ := x
  change X = unary at hx
  subst X
  by_cases h : (⟨0⟩ : ULift.{u} (Fin 1)) ∈ s
  · left
    congr 1
    apply Set.Subset.antisymm
    · intro i _
      exact Subsingleton.elim i _
    · intro i _
      rw [Subsingleton.elim i (⟨0⟩ : ULift.{u} (Fin 1))]
      exact h
  · right
    congr 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h ((Subsingleton.elim i (⟨0⟩ : ULift.{u} (Fin 1))) ▸ hi)

private theorem colors_ne : Γ.{u}.obj modulePoint ≠ Γ.obj algebraPoint := by
  intro h
  have hs : (Γ.{u}.obj modulePoint).marked.Nonempty := ⟨⟨Fin.last 0⟩, rfl⟩
  rw [h] at hs
  obtain ⟨i, hi⟩ := hs
  exact hi

private theorem fiber_arrow {C : Type u} [SmallCategory C] (F : C ⥤ FinitePointed.{u})
    {x y : F.Fiber unary} (f : x ⟶ y) : Arrow.mk (F.map f.1) = Arrow.mk (𝟙 unary) := by
  let := f.2
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨x.2, y.2, IsHomLift.fac' F (𝟙 unary) f.1⟩

private theorem source_vertical {x y : sourceBase.{u}.Fiber unary} (f : x ⟶ y) :
    Arrow.mk f.1 = Arrow.mk (𝟙 x.1) := by
  let a := (replacementInclusion Γ).obj x.1
  let b := (replacementInclusion Γ).obj y.1
  let g : a ⟶ b := (replacementInclusion Γ).map f.1
  have hx : Arrow.mk (𝟙 (P.obj a)) = Arrow.mk (𝟙 unary) := by
    cases x with
    | mk z hz =>
      change sourceBase.obj z = unary at hz
      change Arrow.mk (𝟙 (sourceBase.obj z)) = Arrow.mk (𝟙 unary)
      rw [hz]
  have hpoint : P.obj a = unary := x.2
  have hr (N : FinitePointed.{u}) (hN : N = unary) :
      ∃ j, Arrow.mk (𝟙 N) = Arrow.mk (finStarRho N j) := by
    subst N
    exact ⟨⟨0⟩, congrArg Arrow.mk rhoOne.symm⟩
  obtain ⟨j, hρ⟩ := hr (P.obj a) hpoint
  obtain ⟨c, k, _, hu⟩ := inertChoice a j
  have hg : Arrow.mk (P.map g) = Arrow.mk (𝟙 unary) := by
    have hcomp : replacementInclusion Γ.{u} ⋙ P = sourceBase := by
      rw [← Functor.assoc, ← Functor.assoc, replacementInclusion_comp_projection]
      rfl
    have he := congrArg (fun F : ΓSource.{u} ⥤ FinitePointed.{u} ↦
      F.mapArrow.obj (Arrow.mk f.1)) hcomp
    exact he.trans (fiber_arrow sourceBase f)
  have h := (hu g (hg.trans (hx.symm.trans hρ))).trans
    (hu (𝟙 a) ((congrArg Arrow.mk (P.map_id a)).trans hρ)).symm
  exact congrArg (replacementForget Γ).mapArrow.obj h

private theorem target_vertical {x y : inertBase.{u}.Fiber unary} (f : x ⟶ y) :
    Arrow.mk f.1 = Arrow.mk (𝟙 x.1) := by
  rcases x with ⟨⟨X, s⟩, hx⟩
  rcases y with ⟨⟨Y, t⟩, hy⟩
  change X = unary at hx
  change Y = unary at hy
  subst X Y
  have hm : (LMHom.toAssoc f.1).toFinStar = 𝟙 unary :=
    (Arrow.mk_inj _ _).1 (fiber_arrow inertBase f)
  have hst : s = t := by
    ext i
    constructor
    · intro hi
      exact LMHom.maps_marked f.1 hi (congrArg (fun k : unary.{u} ⟶ unary ↦ k.toFun (some i)) hm)
    · intro hi
      obtain ⟨j, hj, _⟩ := LMHom.unique_marked f.1 hi
      exact (Subsingleton.elim j i) ▸ hj.1
  subst t
  apply congrArg Arrow.mk
  apply LMHom.ext
  refine AssocHom.ext hm ?_
  intro i j
  obtain rfl := Subsingleton.elim i j
  exact iff_of_false (f.1.toAssoc.irrefl i) ((LMHom.id _).toAssoc.irrefl i)

private abbrev unaryFunctor : sourceBase.{u}.Fiber unary ⥤ inertBase.{u}.Fiber unary :=
  Functor.Fiber.inducedFunctor (show (Functor.Fiber.fiberInclusion ⋙ Γ.{u}) ⋙ inertBase =
    (Functor.const (sourceBase.{u}.Fiber unary)).obj unary by
    rw [Functor.assoc]
    exact Functor.Fiber.fiberInclusion_comp_eq_const)

private theorem unaryFunctor_bijective : Function.Bijective unaryFunctor.{u}.obj := by
  constructor
  · intro x y h
    apply Subtype.ext
    have he := congrArg (fun z : inertBase.Fiber unary ↦ z.1) h
    change Γ.obj x.1 = Γ.obj y.1 at he
    rcases source_color x.1 x.2 with hx | hx <;> rcases source_color y.1 y.2 with hy | hy
    · exact hx.trans hy.symm
    · rw [hx, hy] at he
      exact (colors_ne he).elim
    · rw [hx, hy] at he
      exact (colors_ne he.symm).elim
    · exact hx.trans hy.symm
  · intro y
    rcases target_color y.1 y.2 with h | h
    · exact ⟨⟨modulePoint, rfl⟩, Subtype.ext h.symm⟩
    · exact ⟨⟨algebraPoint, rfl⟩, Subtype.ext h.symm⟩

private instance : unaryFunctor.{u}.Faithful where
  map_injective {x y} f g _ := by
    apply Subtype.ext
    exact (Arrow.mk_inj _ _).1 ((source_vertical f).trans (source_vertical g).symm)

private noncomputable instance : unaryFunctor.{u}.Full where
  map_surjective {x y} f := by
    have h : unaryFunctor.obj y = unaryFunctor.obj x := Subtype.ext
      (congrArg Arrow.right (target_vertical f))
    have hy := unaryFunctor_bijective.1 h
    subst y
    refine ⟨𝟙 x, ?_⟩
    exact (unaryFunctor.map_id x).trans (Subtype.ext ((Arrow.mk_inj _ _).1 (target_vertical f)).symm)

private theorem gammaOrdinary : compareSource.{u} ≫ nerveMap Γ = γMap := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [compareSource, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  rfl

private theorem unaryNerve : IsIso
    (nerveFiberMap (nerveMap Γ.{u}) (nerveComposition Γ inertBase) unary) := by
  obtain ⟨e, he⟩ := Quasicategory.exists_iso_nerveFiber
    (𝟭 (sourceBase.{u}.Fiber unary)) Function.bijective_id
  obtain ⟨d, hd⟩ := Quasicategory.exists_iso_nerveFiber unaryFunctor.{u} unaryFunctor_bijective
  have eq : e.hom ≫ nerveFiberMap (nerveMap Γ.{u}) (nerveComposition Γ inertBase) unary = d.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, he, hd]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (e.hom ≫ nerveFiberMap (nerveMap Γ.{u}) (nerveComposition Γ inertBase) unary) :=
    eq.symm ▸ d.isIso_hom
  exact IsIso.of_isIso_comp_left e.hom _

private theorem gammaUnary : IsCategoricalEquivalence
    (nerveFiberMap γMap.{u} rfl unary : nerveFiber (γMap ≫ lmProj) unary ⟶ nerveFiber lmProj unary) := by
  have base : compareSource.{u} ≫ nerveMap.{u,u} sourceBase.{u} = γMap ≫ lmProj := by
    rw [← nerveComposition, ← Category.assoc, gammaOrdinary]
    rfl
  have : IsIso compareSource.{u} := by unfold compareSource; infer_instance
  have : IsIso (nerveFiberMap compareSource.{u} base unary) := by
    let point : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (ComposableArrows.mk₀ unary)
    let f := pullback.map (γMap.{u} ≫ lmProj) point (nerveMap.{u,u} sourceBase.{u}) point
      compareSource (𝟙 _) (𝟙 _) ((Category.comp_id _).trans base.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hf : nerveFiberMap compareSource.{u} base unary = f := by
      apply pullback.hom_ext
      · rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hf]
    dsimp only [f]
    infer_instance
  let m := nerveFiberMap compareSource.{u} base unary
  let k : nerveFiber (nerveMap.{u,u} sourceBase.{u}) unary ⟶ nerveFiber lmProj unary :=
    nerveFiberMap (nerveMap Γ.{u}) (nerveComposition Γ inertBase) unary
  have eq : nerveFiberMap γMap.{u} rfl unary = m ≫ k := by
    apply pullback.hom_ext
    · have hm : m ≫ nerveFiberι (nerveMap.{u,u} sourceBase.{u}) unary =
          nerveFiberι (γMap ≫ lmProj) unary ≫ compareSource := pullback.lift_fst _ _ _
      have hk : k ≫ nerveFiberι lmProj unary = nerveFiberι (nerveMap.{u,u} sourceBase.{u}) unary ≫ nerveMap Γ :=
        pullback.lift_fst _ _ _
      change _ ≫ nerveFiberι lmProj unary = (m ≫ k) ≫ nerveFiberι lmProj unary
      exact (pullback.lift_fst _ _ _).trans <| Eq.symm <| (Category.assoc _ _ _).trans <|
        (congrArg (m ≫ ·) hk).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ nerveMap Γ.{u}) hm).trans <| (Category.assoc _ _ _).trans <|
        congrArg (nerveFiberι (γMap ≫ lmProj) unary ≫ ·) gammaOrdinary
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [eq]
  have hm : IsIso m := ‹IsIso (nerveFiberMap compareSource base unary)›
  have hk : IsIso k := unaryNerve.{u}
  exact IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso m)
      (categoricalEquivalences.of_isIso k))

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory (nerveEdge)
open scoped Simplicial
universe u
namespace HABook.GammaRestriction

private theorem restrictSection {O : SSet.{u}} (q : O ⟶ lmNerve.{u}) (F : lmNerve.{u} ⟶ O)
    (hs : F ≫ q = 𝟙 _) (hF : isOperadMap lmProj (q ≫ lmProj) F) :
    γMap ≫ F ≫ q = γMap ∧ IsAInfModule q (γMap ≫ F) := by
  obtain ⟨ht, hl, hc, _⟩ := gammaIsApproximation.{u}
  refine ⟨by rw [hs, Category.comp_id], ?_, ?_, ?_⟩
  · intro e he
    rw [← Category.assoc, ← Category.assoc, Category.assoc e, hc]
    apply hF.2
    rcases he with ⟨m, n, α, rfl, hα⟩
    have eq : nerveEdge (AsSmall.up.map α.op) ≫ cutMap.{u} ≫ assocToLMMap =
        nerveEdge (assocToLM.map (cutHom.{u} α)) := by
      dsimp [cutMap, assocToLMMap]
      rw [← Category.assoc, nerveEdge_comp_nerveMap cutFunctor.{u},
        nerveEdge_comp_nerveMap assocToLM.{u}]
      rfl
    rw [eq]
    exact ModuleFamilyProof.inertOperator _ (isInertFinStar_cutHom α hα)
  · intro m n α hα hlast
    rw [← Category.assoc]
    apply hF.2
    have eq := hl m n α
    rw [← Category.assoc] at eq
    change isInertEdge lmProj ((nerveEdge (AsSmall.up.map α.op) ≫ ι₀) ≫ γMap.{u})
    rw [eq]
    apply ModuleFamilyProof.inertOperator
    change isInertFinStar (LMHom.toAssoc (lcutHom.{u} α)).toFinStar
    rw [← cutHom_joinLast]
    exact isInertFinStar_cutHom _ (isInertSimplexHom_joinLast α hα hlast)
  · intro n
    rw [← Category.assoc]
    apply hF.2
    erw [(ht n).2.2.2]
    apply ModuleFamilyProof.inertOperator
    change isInertFinStar (LMHom.toAssoc (thetaLMHom.{u} n)).toFinStar
    rw [← cutHom_castSuccHom]
    exact isInertFinStar_cutHom _ (isInertSimplexHom_castSuccHom n)

private theorem restriction {O : SSet.{u}} (q : O ⟶ lmNerve.{u}) :
    ∃ θ : (HASpec.WeaklyEnriched.leftModules q : SSet.{u}) ⟶
        (HASpec.WeaklyEnriched.aInfLeftModules q : SSet.{u}),
      θ ≫ aInfLeftModulesInclusion q = leftModulesInclusion q ≫ (pre γMap.{u}).app O :=
  Quasicategory.exists_mapsOverSubcomplex_precomp (p := q) (Q := isOperadMap lmProj (q ≫ lmProj))
    (Q' := IsAInfModule q) γMap (Category.comp_id _) fun F hs hF ↦
      (restrictSection q F hs hF).2

open HASpec.Ch02S03S03
private theorem approximation : isApproximation lmProj.{u} γMap := by
  obtain ⟨_, _, _, D, hD, i, g, w, hi, hg, h₁, h₂⟩ := gammaIsApproximation.{u}
  refine ⟨D, hD, i, g, w, hi, hg, ?_, ?_⟩
  · intro c N hc j
    obtain ⟨d, e, he, hloc, hin⟩ := h₁ c N hc j
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, hloc, hin⟩
    · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
      exact (Equiv.apply_symm_apply _ _).symm
  · intro c α hα ha
    let a : Edge _ (g.app (op ⦋0⦌) c) :=
      Edge.mk (SSet.yonedaEquiv α) rfl (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, hα, yonedaEquiv_const])
    obtain ⟨d, e, he, hcart⟩ := h₂ c _ a (by
      change (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), SSet.yonedaEquiv.symm (SSet.yonedaEquiv α) ≫ lmProj =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none})
      rw [Equiv.symm_apply_apply]
      exact ha)
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, hcart⟩
    · rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact he

private instance gammaSource : (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})).Quasicategory :=
  quasicategory_of_innerFibration (CartesianMonoidalCategory.snd deltaOpNerve.{u} (Δ[1] : SSet.{u}))

private theorem weak : isWeakApproximation lmProj.{u} γMap :=
  approximationImpliesWeakApproximation _ _ ModuleFamilyProof.lmOperad _ _ approximation


end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet MonoidalCategory
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HASpec.Ch02S03S03
open HABook HABook.GammaProof
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private abbrev GammaShape := deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})
private abbrev Replaced := Replacement Γ.{u}
private abbrev incl : GammaShape.{u} ⟶ nerve Replaced.{u} := compareSource ≫ nerveMap (replacementInclusion Γ)
private abbrev gammaReplacement : nerve Replaced.{u} ⟶ lmNerve.{u} := nerveMap Q

private theorem incl_comp : incl.{u} ≫ gammaReplacement = γMap := by
  rw [Category.assoc, nerveComposition]
  unfold Q
  rw [replacementInclusion_comp_projection, gammaOrdinary]

private theorem inclEquivalence : IsCategoricalEquivalence incl.{u} := by
  have : IsIso compareSource.{u} := by unfold compareSource; infer_instance
  exact (IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences.of_isIso _)).comp (replacementInclusion_nerveEquivalence Γ)

private theorem replacementFibration : IsCategoricalFibration gammaReplacement.{u} :=
  replacementProjection_nerveFibration Γ

private theorem replacementWeak : weakApproximationConditions lmProj.{u} gammaReplacement :=
  ((approximationFactorizationIndependence lmNerve lmProj ModuleFamilyProof.lmOperad
    GammaShape γMap (nerve Replaced) incl gammaReplacement incl_comp inclEquivalence
    replacementFibration).2).1 weak

private theorem replacementUnary : IsCategoricalEquivalence
    (nerveFiberMap gammaReplacement.{u} rfl (FinitePointed.obj 1) :
      nerveFiber (gammaReplacement ≫ lmProj) (FinitePointed.obj 1) ⟶
      nerveFiber lmProj (FinitePointed.obj 1)) := by
  apply IsCategoricalEquivalence.of_categoricalEquivalences
  exact (FinitePointed.categoricalEquivalences_nerveFiberMap_one_comp_iff lmProj.{u}
    (i := incl) (g := gammaReplacement) incl_comp inclEquivalence.categoricalEquivalences).mp
    gammaUnary.categoricalEquivalences

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet MonoidalCategory
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HABook HABook.GammaProof HigherToposTheory.NerveSimplices
open Ch04S08S04I010Helpers (deltaHom deltaObj cutMapFun)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private abbrev p₀ : nerve Replaced.{u} ⟶ FinitePointed.nerve := nerveMap P

/-- The projection condition for the actual replacement in 4.2.2.8. -/
private def ProjectionTest {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) : Prop :=
  ∀ {a b : Replaced.{u}} (f : a ⟶ b) (j : ULift.{u} (Fin a.target.obj.arity)),
    Arrow.mk (P.map f) = Arrow.mk (finStarRho a.target.obj j) →
    IsCocartesianEdge p (nerveEdge f ≫ A)

/-- The locally coCartesian projection arrows of 2.3.3.23 include every arrow of this
replacement over a projection, since the source and the projection specify the arrow uniquely. -/
private theorem projectionTest_iff {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) (hA : A ≫ p = p₀) :
    ProjectionTest p A ↔
    ∀ (c : (nerve Replaced.{u}) _⦋0⦌) (N : FinitePointed.{u}),
      p₀.app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ (j : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ nerve Replaced.{u}),
        stdSimplex.δ 1 ≫ e = SSet.const c → e ≫ p₀ = nerveEdge (finStarRho N j) →
        IsLocallyCocartesianEdge p₀ e → isInertEdge p (e ≫ A) := by
  constructor
  · intro h c N hc j e he hp _
    obtain ⟨a, b, f, rfl⟩ := edge_exists e
    have ha := arrow_eq_of_edge_eq ((edge_map P f).symm.trans hp)
    obtain rfl : N = P.obj a := (congrArg Arrow.left ha).symm
    exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (edge f ≫ ·) hA).trans hp),
      FinitePointed.isInert_ρ _ j⟩, h f j ha⟩
  · intro h a b f j hf
    obtain ⟨d, g, hg, hloc⟩ := inertLift a j
    obtain ⟨_, k, _, hu⟩ := inertChoice a j
    have eq := (hu f hf).trans (hu g hg).symm
    have he : nerveEdge f = nerveEdge g := congrArg edgeEquiv eq
    rw [he]
    exact (h (ComposableArrows.mk₀ a) (P.obj a) (nerveMap_app_mk₀ P a) j _
      (edge_source g) ((edge_map P g).trans (congrArg edgeEquiv hg)) hloc).2

private theorem map_isInert_of_projectionTest {O : SSet.{u}} [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad O p)
    {A : nerve Replaced.{u} ⟶ O} (hA : A ≫ p = p₀) (h : ProjectionTest p A)
    {a b : Replaced.{u}} (f : a ⟶ b) (hf : FinitePointed.IsInert (P.map f)) :
    isInertEdge p (nerveEdge f ≫ A) := by
  have ne {x y : Replaced.{u}} (k : x ⟶ y) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map A).edge = nerveEdge k ≫ A :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  let e := (nerve.edgeMk f).map A
  have he : EdgeOver p e (P.map f) :=
    (Operad.symm_edge_comp_eq_nerveEdge_iff _ _).1 (by
      change SSet.yonedaEquiv.symm ((nerve.edgeMk f).map A).edge ≫ p = _
      rw [ne, Category.assoc, hA]
      exact edge_map P f)
  choose d g hg hloc using fun (j : ULift.{u} (Fin b.target.obj.arity)) ↦ inertLift b j
  let σ (j : ULift.{u} (Fin b.target.obj.arity)) :=
    ((nerve.nonempty_compStruct_iff f (g j) (f ≫ g j)).2 rfl).some.map A
  have hg' (j : ULift.{u} (Fin b.target.obj.arity)) :
      IsCocartesianLift p ((nerve.edgeMk (g j)).map A) (FinitePointed.ρ (P.obj b) j) := by
    refine ⟨(Operad.symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, (ne (g j)).symm ▸ h (g j) j (hg j)⟩
    rw [ne, Category.assoc, hA]
    exact (edge_map P (g j)).trans (congrArg edgeEquiv (hg j))
  have he' : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) :=
    (Operad.isCocartesianEdge_iff_forall_ρ hp.1 hp.2.1 hf he hg' σ).2 fun j ↦ by
      obtain ⟨k, hk⟩ := Operad.exists_comp_ρ_eq hf j
      rw [ne]
      apply h (f ≫ g j) k
      have hD : P.obj (d j) = FinitePointed.obj 1 := congrArg Arrow.right (hg j)
      obtain ⟨_, _, hEq⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hg j)
      have hEq' : P.map (g j) = FinitePointed.ρ (P.obj b) j ≫ eqToHom hD.symm :=
        hEq.trans (Category.id_comp _)
      have liftEq : Arrow.mk (P.map (f ≫ g j)) = Arrow.mk (P.map f ≫ FinitePointed.ρ (P.obj b) j) := by
        refine (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, hD, ?_⟩
        exact (P.map_comp f (g j)).trans ((congrArg (P.map f ≫ ·) hEq').trans
          ((Category.assoc _ _ _).symm.trans (Category.id_comp _).symm))
      exact liftEq.trans (congrArg Arrow.mk hk)
  exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (nerveEdge f ≫ ·) hA).trans (edge_map P f)), hf⟩,
    (ne f) ▸ he'⟩

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra Opposite SSet MonoidalClosed
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

/-- The strict fibers of postcomposition by the given operadic fibration. -/
private theorem comparisonOnSections {C O : SSet.{u}} [O.Quasicategory]
    (q : O ⟶ lmNerve.{u}) (hq : IsOperadFibration lmProj q)
    (g : C ⟶ lmNerve.{u})
    {Q : (C ⟶ O) → Prop} {R : (C ⟶ lmNerve.{u}) → Prop}
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk (g ≫ lmProj)) (Over.mk (q ≫ lmProj))).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    (hQ : ∀ F, Q F → R (F ≫ q))
    {α : (mapsOver lmProj (q ≫ lmProj) (isOperadMap lmProj (q ≫ lmProj)) : SSet.{u}) ⟶
      (mapsOver (g ≫ lmProj) (q ≫ lmProj) Q : SSet.{u})}
    {β : (mapsOver lmProj lmProj (isOperadMap lmProj lmProj) : SSet.{u}) ⟶
      (mapsOver (g ≫ lmProj) lmProj R : SSet.{u})}
    (hα : α ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre g).app O)
    (hβ : β ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre g).app lmNerve)
    (eα : IsCategoricalEquivalence α) (eβ : IsCategoricalEquivalence β) :
    ∃ θ : (leftModules q : SSet.{u}) ⟶ (mapsOver g q Q : SSet.{u}),
      θ ≫ mapsOverInclusion g q Q = leftModulesInclusion q ≫ (pre g).app O ∧
      IsCategoricalEquivalence θ := by
  have hQ₀ (F : lmNerve.{u} ⟶ O) (hF : isOperadMap lmProj (q ≫ lmProj) F) :
      isOperadMap lmProj lmProj (F ≫ q) := Operad.IsOperadMap.comp hF hq.2.1
  have hId : isOperadMap lmProj lmProj (𝟙 lmNerve.{u}) := Operad.IsOperadMap.id lmProj
  have : InnerFibration lmProj.{u} :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory.{u,u} lmProj.{u}).2 inferInstance
  have compare := @Quasicategory.exists_categoricalEquivalences_mapsOverRestriction
    C lmNerve O lmNerve FinitePointed.nerve q lmProj (𝟙 lmNerve) _ _ _ hq.2.2 g
    (isOperadMap lmProj (q ≫ lmProj)) (isOperadMap lmProj lmProj) Q R
    (by
      rw [Category.id_comp]
      exact Operad.isClosedUnderIsomorphisms_operadMapProperty)
    (by
      rw [Category.comp_id]
      infer_instance)
  obtain ⟨θ, hθ, eθ⟩ := compare hQ₀ hQ hId hα hβ eα.categoricalEquivalences eβ.categoricalEquivalences
  exact ⟨θ, hθ, IsCategoricalEquivalence.of_categoricalEquivalences θ eθ⟩

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet MonoidalClosed
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HASpec.Ch02S03S03
open HABook.GammaProof
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private theorem replacementProj : gammaReplacement.{u} ≫ lmProj = p₀ := nerveComposition Q inertBase

private def replacementAlgebra {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) : Prop :=
  A ≫ p = gammaReplacement ≫ lmProj ∧
    ∀ (c : (nerve Replaced.{u}) _⦋0⦌) (N : FinitePointed.{u}),
      (gammaReplacement ≫ lmProj).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ (j : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ nerve Replaced.{u}),
        stdSimplex.δ 1 ≫ e = SSet.const c → e ≫ gammaReplacement ≫ lmProj = nerveEdge (finStarRho N j) →
        IsLocallyCocartesianEdge (gammaReplacement ≫ lmProj) e → isInertEdge p (e ≫ A)

private theorem replacementAlgebra_iff {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) (hA : A ≫ p = gammaReplacement ≫ lmProj) :
    replacementAlgebra p A ↔ ProjectionTest p A := by
  refine ⟨fun h ↦ (projectionTest_iff p A (hA.trans replacementProj)).2 ?_, fun h ↦ ⟨hA, ?_⟩⟩
  · simpa only [replacementProj] using h.2
  · rw [replacementProj]
    exact (projectionTest_iff p A (hA.trans replacementProj)).1 h

private instance repleteReplacementAlgebra {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) : ObjectProperty.IsClosedUnderIsomorphisms
    fun F : (overMappingSpace (Over.mk (gammaReplacement ≫ lmProj)) (Over.mk p)).HomotopyCategory ↦
      replacementAlgebra p (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory.{u,u} p).2 inferInstance
  have : (Over.mk p).left.Quasicategory := ‹O.Quasicategory›
  refine ⟨fun {A B} i hA ↦ ?_⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
    (G := HomotopyCategory.objEquiv B) i
  have hB := Over.w (overMappingSpaceVertexEquiv (Over.mk (gammaReplacement ≫ lmProj))
    (Over.mk p) (HomotopyCategory.objEquiv B))
  refine (replacementAlgebra_iff _ _ hB).2 fun f j hf ↦ ?_
  exact (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH (nerveEdge f)).1
    ((replacementAlgebra_iff _ _ hA.1).1 hA f j hf)

set_option maxHeartbeats 1600000 in
private theorem relativeReplacement (provider : HASpec.weakApproximationAlgebraEquivalence.{u})
    {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ lmNerve.{u}) (hq : IsOperadFibration lmProj q) :
    ∃ θ : (leftModules q : SSet.{u}) ⟶ (mapsOver gammaReplacement q
      (replacementAlgebra (q ≫ lmProj)) : SSet.{u}),
      θ ≫ HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ = leftModulesInclusion q ≫ (pre gammaReplacement).app O ∧
      IsCategoricalEquivalence θ := by
  obtain ⟨α, hα, eα, _⟩ := provider.1 lmNerve O lmProj (q ≫ lmProj)
    ModuleFamilyProof.lmOperad hq.1 (nerve Replaced) gammaReplacement replacementFibration
    replacementWeak.1 replacementWeak.2
  obtain ⟨β, hβ, eβ, _⟩ := provider.1 lmNerve lmNerve lmProj lmProj
    ModuleFamilyProof.lmOperad ModuleFamilyProof.lmOperad (nerve Replaced) gammaReplacement
    replacementFibration replacementWeak.1 replacementWeak.2
  refine comparisonOnSections q hq gammaReplacement
    (Q := replacementAlgebra (q ≫ lmProj)) (R := replacementAlgebra lmProj.{u})
    (α := α) (β := β) ?_ hα hβ (eα replacementUnary) (eβ replacementUnary)
  intro A hA
  refine ⟨(Category.assoc _ _ _).trans hA.1, ?_⟩
  intro c N hc j e hs he hl
  rw [← Category.assoc]
  exact hq.2.1.2 (e ≫ A) (hA.2 c N hc j e hs he hl)

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet MonoidalCategory
open CartesianMonoidalCategory (lift lift_whiskerLeft)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HABook HABook.GammaProof
open HigherAlgebra.Quasicategory HigherToposTheory.NerveSimplices
open Ch04S08S04I010Helpers (DeltaOp deltaHom deltaObj cutMapFun)
open Ch04S08S04I001Helpers (AssocOperators)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private abbrev atLeft (n : ℕ) := HABook.GammaProof.point.{u} n 0
private abbrev atRight (n : ℕ) := HABook.GammaProof.point.{u} n 1
private abbrev lab (x : ΓSource.{u}) := (replacementInclusion Γ).obj x
private abbrev jump : (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ :=
  homOfLE (show (0 : Fin 2) ≤ 1 by decide)

private theorem includeEdge {x y : DeltaOp.{u}} (f : x ⟶ y)
    {k l : ULift.{u} (Fin 2)} (j : k ⟶ l)
    (v : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (hv : v ≫ (stdSimplex.isoNerve 1).hom = nerveEdge j) :
    lift (nerveEdge f) v ≫ incl.{u} = nerveEdge ((replacementInclusion Γ).map (show (x,k) ⟶ (y,l) from (f, j))) := by
  rw [← Category.assoc, compareSource, ← Category.assoc, lift_whiskerLeft, hv]
  change _ = edge ((replacementInclusion Γ).map (show (x,k) ⟶ (y,l) from (f,j)))
  rw [← edge_map]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveProdComparison_app]
  -- The pair of `mk₁` diagrams is the `mk₁` diagram of the product arrow.
  have ha : ((SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge j))).1 :
      ComposableArrows DeltaOp.{u} 1) = ComposableArrows.mk₁ f := by
    have h := congrArg SSet.yonedaEquiv (CartesianMonoidalCategory.lift_fst (nerveEdge f) (nerveEdge j))
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  have hb : ((SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge j))).2 :
      ComposableArrows (ULift.{u} (Fin 2)) 1) = ComposableArrows.mk₁ j := by
    have h := congrArg SSet.yonedaEquiv (CartesianMonoidalCategory.lift_snd (nerveEdge f) (nerveEdge j))
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  rw [ha, hb]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (show (x,k) ⟶ (y,l) from (f,j)) = 𝟙 _ ≫ (show (x,k) ⟶ (y,l) from (f,j)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem intervalConstant (k : Fin 2) :
    (stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const
      (ULift.up (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫
      (stdSimplex.isoNerve 1).hom = nerveEdge (𝟙 (ULift.up k : ULift.{u} (Fin 2))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem intervalIdentity : (𝟙 (Δ[1] : SSet.{u})) ≫ (stdSimplex.isoNerve 1).hom =
    nerveEdge jump.{u} := by
  rw [Category.id_comp]
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

private theorem constantSimplex (n : ℕ) :
    stdSimplex.isTerminalObj₀.from Δ[1] ≫
      SSet.const (ComposableArrows.mk₀ (standardSimplex.{u} n) : deltaOpNerve.{u} _⦋0⦌) =
        nerveEdge (𝟙 (standardSimplex.{u} n)) := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact ComposableArrows.ext₁ rfl rfl rfl

private theorem includeHorizOne {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveEdge (AsSmall.up.map α.op) ≫ deltaOpInclOne.{u} ≫ incl =
      nerveEdge ((replacementInclusion Γ).map (show atRight n ⟶ atRight m from
        (AsSmall.up.map α.op, 𝟙 _))) := by
  rw [← Category.assoc]
  change (nerveEdge (AsSmall.up.map α.op) ≫ lift (𝟙 deltaOpNerve.{u})
    (stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫ SSet.const delta1VertexOne.{u})) ≫ incl = _
  rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const, SSet.comp_const]
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]) delta1VertexOne.{u}]
  exact includeEdge _ _ _ (intervalConstant 1)

private theorem includeHorizZero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    lift (nerveEdge (AsSmall.up.map α.op))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const delta1VertexZero.{u}) ≫ incl =
      nerveEdge ((replacementInclusion Γ).map (show atLeft n ⟶ atLeft m from
        (AsSmall.up.map α.op, 𝟙 _))) :=
  includeEdge _ _ _ (intervalConstant 0)

private theorem includeVertical (n : ℕ) :
    lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
      SSet.const (ComposableArrows.mk₀ (standardSimplex.{u} n) : deltaOpNerve.{u} _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ incl =
      nerveEdge ((replacementInclusion Γ).map (show atLeft n ⟶ atRight n from (𝟙 _, jump.{u}))) := by
  rw [constantSimplex]
  exact includeEdge _ _ _ intervalIdentity

private theorem adjacentInert {n : ℕ} (j : Fin n) : isInertSimplexHom (adjacent j) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change j.val + 1 = (j.val + 0) + 1
  rfl

private theorem projectionOfIncluded {x y : ΓSource.{u}} (f : x ⟶ y) :
    P.map ((replacementInclusion Γ).map f) = inertBase.map (Γ.map f) :=
  (inertProj ((replacementInclusion Γ).map f)).trans (Category.id_comp _)

private theorem prefixedProjections {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ lmNerve.{u})
    (A : nerve Replaced.{u} ⟶ O) (h : IsAInfModule q (incl ≫ A))
    (x : ΓSource.{u}) (j : ULift.{u} (Fin (Γ.obj x).obj.arity)) :
    ∃ (b : Replaced.{u}) (f : lab x ⟶ b),
      Arrow.mk (P.map f) = Arrow.mk (finStarRho (Γ.obj x).obj j) ∧
      IsCocartesianEdge (q ≫ lmProj) (nerveEdge f ≫ A) := by
  rcases x with ⟨x, ⟨k⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = x := ⟨_, standardSimplex_eq x⟩
  -- The two endpoints have respectively `n + 1` and `n` inputs.
  fin_cases k
  · rcases j with ⟨j⟩
    induction j using Fin.lastCases with
    | last =>
      let f : lab (atLeft n) ⟶ inertM := (AsSmall.up.map (inertLast n).op, 𝟙 _)
      have hf : P.map f = finStarRho (FinitePointed.obj (n + 1)) ⟨Fin.last n⟩ := by
        refine (projectionOfIncluded (show atLeft n ⟶ atLeft 0 from
          (AsSmall.up.map (inertLast n).op, 𝟙 _))).trans ?_
        exact (congrArg AssocOperators.projection.map (U00 (inertLast n))).trans
          ((congrArg cutMapFun (inertJoin n)).trans (cutAdjacent (Fin.last n)))
      have he := h.2.1 0 n (inertLast n) (fun i ↦ Fin.elim0 i) rfl
      rw [← Category.assoc, includeHorizZero] at he
      exact ⟨inertM, f, congrArg Arrow.mk hf, he.2⟩
    | cast j =>
      let t : lab (atLeft n) ⟶ lab (atRight n) := (𝟙 _, jump.{u})
      let g : lab (atRight n) ⟶ inertA := (AsSmall.up.map (adjacent j).op, 𝟙 _)
      let f : lab (atLeft n) ⟶ inertA := t ≫ g
      have hf : P.map f = finStarRho (FinitePointed.obj (n + 1)) ⟨j.castSucc⟩ := by
        let f' : atLeft n ⟶ atRight 1 := (AsSmall.up.map (adjacent j).op, jump.{u})
        have w : f = (replacementInclusion Γ).map f' :=
          Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
        exact (congrArg P.map w).trans ((projectionOfIncluded f').trans
          ((congrArg AssocOperators.projection.map (U01 (adjacent j))).trans
            ((congrArg cutMapFun (inertCast j)).trans (cutAdjacent j.castSucc))))
      have ht := (h.2.2 n).2
      rw [← Category.assoc, includeVertical] at ht
      have hg := (h.1 (nerveEdge (AsSmall.up.map (adjacent j).op))
        ⟨1, n, adjacent j, rfl, adjacentInert j⟩).2
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ deltaOpInclOne, includeHorizOne] at hg
      have : InnerFibration (q ≫ lmProj.{u}) :=
        (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
      let τ := ((nerve.nonempty_compStruct_iff t g f).2 rfl).some.map A
      have ht' : IsCocartesianEdge (q ≫ lmProj)
          (SSet.yonedaEquiv.symm ((nerve.edgeMk t).map A).edge) :=
        (SSet.yonedaEquiv_symm_comp _ _).symm ▸ ht
      have hg' : IsCocartesianEdge (q ≫ lmProj)
          (SSet.yonedaEquiv.symm ((nerve.edgeMk g).map A).edge) :=
        (SSet.yonedaEquiv_symm_comp _ _).symm ▸ hg
      have hh := (isCocartesianEdge_iff_of_compStruct τ ht').1 hg'
      exact ⟨inertA, f, congrArg Arrow.mk hf, (SSet.yonedaEquiv_symm_comp _ _) ▸ hh⟩
  · let f : lab (atRight n) ⟶ inertA := (AsSmall.up.map (adjacent j.down).op, 𝟙 _)
    have hf : P.map f = finStarRho (FinitePointed.obj n) j := by
      refine (projectionOfIncluded (show atRight n ⟶ atRight 1 from
        (AsSmall.up.map (adjacent j.down).op, 𝟙 _))).trans ?_
      exact (congrArg AssocOperators.projection.map (U11 (adjacent j.down))).trans (cutAdjacent j.down)
    have he := (h.1 (nerveEdge (AsSmall.up.map (adjacent j.down).op))
      ⟨1, n, adjacent j.down, rfl, adjacentInert j.down⟩).2
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ deltaOpInclOne, includeHorizOne] at he
    exact ⟨inertA, f, congrArg Arrow.mk hf, he⟩

end HABook.GammaRestriction

namespace HABook.GammaRestriction

private theorem projectionTest_of_aInf {O : SSet.{u}} [O.Quasicategory]
    (q : O ⟶ lmNerve.{u}) (A : nerve Replaced.{u} ⟶ O) (h : IsAInfModule q (incl ≫ A)) :
    ProjectionTest (q ≫ lmProj) A := by
  intro a b f j hf
  let d : lab a.source ≅ a := (replacementEquivalence Γ).counitIso.app a
  obtain ⟨k, hrel⟩ := inertRelabel (P.mapIso d) j
  have hk : P.map d.hom ≫ finStarRho (P.obj a) j = finStarRho (P.obj (lab a.source)) k := by
    exact (congrArg (P.map d.hom ≫ ·) hrel).symm.trans ((P.mapIso d).hom_inv_id_assoc _)
  have hb : P.obj b = FinitePointed.obj 1 := congrArg Arrow.right hf
  obtain ⟨_, _, hEq⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  have hEq' : P.map f = finStarRho (P.obj a) j ≫ eqToHom hb.symm := hEq.trans (Category.id_comp _)
  have hpre : Arrow.mk (P.map (d.hom ≫ f)) = Arrow.mk (finStarRho (P.obj (lab a.source)) k) := by
    refine (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, hb, ?_⟩
    exact (P.map_comp d.hom f).trans ((congrArg (P.map d.hom ≫ ·) hEq').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom hb.symm) hk).trans
        (Category.id_comp _).symm)))
  obtain ⟨c, g, hg, hAg⟩ := prefixedProjections q A h a.source k
  obtain ⟨_, _, _, hu⟩ := inertChoice (lab a.source) k
  have he := congrArg edgeEquiv ((hu (d.hom ≫ f) hpre).trans (hu g hg).symm)
  have hcomp : IsCocartesianEdge (q ≫ lmProj) (nerveEdge (d.hom ≫ f) ≫ A) :=
    (congrArg (fun e ↦ IsCocartesianEdge (q ≫ lmProj) (e ≫ A)) he).mpr hAg
  have : InnerFibration (q ≫ lmProj.{u}) :=
    (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
  let τ := ((nerve.nonempty_compStruct_iff d.hom f (d.hom ≫ f)).2 rfl).some.map A
  have : IsIso (HomotopyCategory.homMk ((nerve.edgeMk d.hom).map A)) :=
    isIso_homMk_edgeMk_map A d.hom
  have hi := isCocartesianEdge_of_isIso_homMk (q ≫ lmProj) ((nerve.edgeMk d.hom).map A)
  have hc := (isCocartesianEdge_iff_of_compStruct τ hi).2
    ((SSet.yonedaEquiv_symm_comp _ _).symm ▸ hcomp)
  exact (SSet.yonedaEquiv_symm_comp _ _) ▸ hc

private theorem preserves_inert_gamma {O : SSet.{u}} [O.Quasicategory]
    (q : O ⟶ lmNerve.{u}) (hq : IsOperadFibration lmProj q)
    (A : nerve Replaced.{u} ⟶ O) (w : A ≫ q = gammaReplacement)
    (h : ProjectionTest (q ≫ lmProj) A) (e : (Δ[1] : SSet.{u}) ⟶ GammaShape.{u})
    (he : isInertEdge lmProj (e ≫ γMap)) : isInertEdge (q ≫ lmProj) (e ≫ incl ≫ A) := by
  have hA : A ≫ q ≫ lmProj = p₀ := by
    rw [← Category.assoc, w]
    exact nerveComposition Q inertBase
  obtain ⟨a, b, f, hf⟩ := edge_exists (e ≫ incl)
  have hp : nerveEdge (P.map f) = (e ≫ γMap) ≫ lmProj := by
    change edge (P.map f) = _
    exact ((edge_map P f).symm.trans (congrArg (· ≫ p₀) hf)).trans
      ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) ((congrArg (incl ≫ ·)
        (nerveComposition Q inertBase).symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ lmProj) incl_comp)))).trans (Category.assoc _ _ _).symm))
  obtain ⟨⟨M, N, k, hk, hk'⟩, _⟩ := he
  have arrowEq := arrow_eq_of_edge_eq (hp.trans hk)
  obtain rfl : M = P.obj a := (congrArg Arrow.left arrowEq).symm
  obtain rfl : N = P.obj b := (congrArg Arrow.right arrowEq).symm
  obtain rfl := (Arrow.mk_inj _ _).1 arrowEq
  rw [← Category.assoc, ← hf]
  exact map_isInert_of_projectionTest hq.1 hA h f hk'

private theorem aInf_of_projectionTest {O : SSet.{u}} [O.Quasicategory]
    (q : O ⟶ lmNerve.{u}) (hq : IsOperadFibration lmProj q)
    (A : nerve Replaced.{u} ⟶ O) (w : A ≫ q = gammaReplacement)
    (h : ProjectionTest (q ≫ lmProj) A) : IsAInfModule q (incl ≫ A) := by
  have hG := (restrictSection (𝟙 lmNerve.{u}) (𝟙 lmNerve.{u}) (Category.id_comp _)
    (by
      refine ⟨by rw [Category.id_comp, Category.id_comp], fun e he ↦ ?_⟩
      simpa only [Category.id_comp, Category.comp_id] using he)).2
  rw [Category.comp_id] at hG
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [← Category.assoc e]
    have he' := hG.1 e he
    rw [← Category.assoc e, Category.id_comp] at he'
    exact preserves_inert_gamma q hq A w h _ he'
  · intro m n α hα hl
    have he := hG.2.1 m n α hα hl
    rw [Category.id_comp] at he
    exact preserves_inert_gamma q hq A w h _ he
  · intro n
    have he := hG.2.2 n
    rw [Category.id_comp] at he
    exact preserves_inert_gamma q hq A w h _ he

end HABook.GammaRestriction

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet MonoidalClosed
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HABook.GammaProof
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration
  isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u
namespace HABook.GammaRestriction

private theorem aInf_of_equivalent {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ lmNerve.{u})
    (hq : IsOperadFibration lmProj q)
    {F G : (overMappingSpace (Over.mk γMap.{u}) (Over.mk q)).HomotopyCategory} (J : F ≅ G)
    (h : IsAInfModule q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) :
    IsAInfModule q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv G)).left := by
  have : InnerFibration (Over.mk q).hom := IsCategoricalFibration.innerFibration hq.2.2
  have : (Over.mk q).left.Quasicategory := ‹O.Quasicategory›
  have : (overMappingSpace (Over.mk γMap.{u}) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : InnerFibration (q ≫ lmProj) := (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv F)
    (G := HomotopyCategory.objEquiv G) J
  let f := (overMappingSpaceVertexEquiv (Over.mk γMap.{u}) (Over.mk q) (HomotopyCategory.objEquiv F))
  let g := (overMappingSpaceVertexEquiv (Over.mk γMap.{u}) (Over.mk q) (HomotopyCategory.objEquiv G))
  have test (e : (Δ[1] : SSet.{u}) ⟶ GammaShape.{u}) (he : isInertEdge (q ≫ lmProj) (e ≫ f.left)) :
      isInertEdge (q ≫ lmProj) (e ≫ g.left) := by
    have hf : f.left ≫ q = γMap := Over.w f
    have hg : g.left ≫ q = γMap := Over.w g
    have hw : (e ≫ g.left) ≫ q ≫ lmProj = (e ≫ f.left) ≫ q ≫ lmProj := calc
      (e ≫ g.left) ≫ q ≫ lmProj = e ≫ (g.left ≫ q) ≫ lmProj := by rw [Category.assoc, Category.assoc]
      _ = e ≫ (f.left ≫ q) ≫ lmProj := by rw [hg, hf]
      _ = (e ≫ f.left) ≫ q ≫ lmProj := by rw [Category.assoc, Category.assoc e f.left]
    exact ⟨hw.symm ▸ he.1,
      (isCocartesianEdge_comp_iff_of_homotopy (q := q ≫ lmProj) H hH e).1 he.2⟩
  refine ⟨?_, fun m n α ha hb ↦ test _ (h.2.1 m n α ha hb), fun n ↦ test _ (h.2.2 n)⟩
  intro e he
  rw [← Category.assoc]
  apply test
  rw [Category.assoc]
  exact h.1 e he

/-- The actual restriction to the un-replaced shape over the fixed map `γ`. -/
private theorem restrictReplacement {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ lmNerve.{u})
    (hq : IsOperadFibration lmProj q)
    (ei : IsCategoricalEquivalence (sectionSpaceRestrictTo q incl incl_comp)) :
    ∃ θ : (mapsOver gammaReplacement q (replacementAlgebra (q ≫ lmProj)) : SSet.{u}) ⟶
        (aInfLeftModules q : SSet.{u}),
      θ ≫ aInfLeftModulesInclusion q = HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ ≫ (pre incl).app O ∧
        IsCategoricalEquivalence θ := by
  let V := overMappingSpace (Over.mk gammaReplacement.{u}) (Over.mk q)
  let W := overMappingSpace (Over.mk γMap.{u}) (Over.mk q)
  let P : ObjectProperty V.HomotopyCategory := fun F ↦ replacementAlgebra (q ≫ lmProj)
    (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  let R : ObjectProperty W.HomotopyCategory := fun F ↦ IsAInfModule q
    (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  let r : V ⟶ W := sectionSpaceRestrictTo q incl incl_comp
  have hr := sectionSpaceRestrictTo_fst q incl.{u} incl_comp
  have h (x : V _⦋0⦌) : P (HomotopyCategory.mk x) ↔ R (HomotopyCategory.mk (r.app (op ⦋0⦌) x)) := by
    let F := overMappingSpaceVertexEquiv (Over.mk gammaReplacement.{u}) (Over.mk q) x
    have hw : (overMappingSpaceVertexEquiv (Over.mk γMap.{u}) (Over.mk q)
        (r.app (op ⦋0⦌) x)).left = incl ≫ F.left := by
      rw [overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left, Equiv.symm_apply_eq,
        ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        hr]
    change replacementAlgebra (q ≫ lmProj) F.left ↔ IsAInfModule q
      (overMappingSpaceVertexEquiv (Over.mk γMap.{u}) (Over.mk q) (r.app (op ⦋0⦌) x)).left
    rw [hw]
    have hF : F.left ≫ q = gammaReplacement := Over.w F
    have hF' : F.left ≫ q ≫ lmProj = gammaReplacement ≫ lmProj :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ lmProj) hF)
    exact (replacementAlgebra_iff _ _ hF').trans
      ⟨aInf_of_projectionTest q hq F.left hF, projectionTest_of_aInf q F.left⟩
  have : InnerFibration (Over.mk q).hom := IsCategoricalFibration.innerFibration hq.2.2
  have : V.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : W.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let hsub := AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    P R r ei.categoricalEquivalences h fun ⟨i⟩ ↦
      ⟨aInf_of_equivalent q hq i, aInf_of_equivalent q hq i.symm⟩
  let θ : (fullSubcategory V P : SSet.{u}) ⟶ (fullSubcategory W R : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory V P).ι ≫ r)
      (range_le_fullSubcategory_of_vertices R _ fun x ↦ (h x.val).1 (prop_fullSubcategory x))
  refine ⟨θ, ?_, IsCategoricalEquivalence.of_categoricalEquivalences θ hsub⟩
  change θ ≫ (fullSubcategory W R).ι ≫ pullback.fst _ _ = _
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact (Category.assoc _ _ _).trans ((congrArg ((fullSubcategory V P).ι ≫ ·) hr).trans
    (Category.assoc _ _ _).symm)

end HABook.GammaRestriction

open HABook.GammaRestriction in
/-- Higher Algebra, Proposition 4.2.2.12. Restrict actual operadic sections along the
left-cut approximation, over the fixed LM diagram. -/
public theorem HABook.leftModulesAInfinityComparison : HASpec.leftModulesAInfinityComparison.{u} := by
  intro O hO q hq
  obtain ⟨r, hr, er⟩ := relativeReplacement HABook.weakApproximationAlgebraEquivalence q hq
  have ei := HigherAlgebra.Quasicategory.isCategoricalEquivalence_sectionSpaceRestrictTo
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hq.2.2) incl_comp inclEquivalence
  obtain ⟨t, ht, et⟩ := restrictReplacement q hq ei
  have hrt : (r ≫ t) ≫ aInfLeftModulesInclusion q =
      leftModulesInclusion q ≫ (pre γMap.{u}).app O := by
    rw [Category.assoc, ht, ← Category.assoc, hr, Category.assoc, ← NatTrans.comp_app,
      ← pre_map, incl_comp]
  obtain ⟨θ, hθ⟩ := restriction q
  have : Mono (aInfLeftModulesInclusion q) :=
    HigherAlgebra.Quasicategory.mono_mapsOverInclusion γMap q (IsAInfModule q)
  have eq : r ≫ t = θ := (cancel_mono (aInfLeftModulesInclusion q)).1 (hrt.trans hθ.symm)
  exact ⟨θ, hθ, eq ▸ er.comp et⟩

end
