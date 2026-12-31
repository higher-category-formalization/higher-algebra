module

public import HASpec.Ch04.S02.S01.I007
import HABook.Ch04.S02.S01.I001
import HigherAlgebra.Operad.OfColoredOperad
import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import LeanFormalizations.Quasicategories.CocartesianComposition
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Nerve.HomotopyDiagram
import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter5.FactorizationSystems

open CategoryTheory HigherAlgebra HigherAlgebra.ColoredOperad Limits Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory
open scoped Simplicial
universe u

namespace HABook

/-- The color condition at each ordered fiber is exactly the condition on the two
subsets of module inputs in Notation 4.2.1.6. -/
private theorem leftModuleFiberConditions {S T : FinitePointed.{u}} (f : S ⟶ T)
    (X : ULift.{u} (Fin S.arity) → Bool) (Y : ULift.{u} (Fin T.arity) → Bool)
    (r : ∀ j, FinitePointed.Fiber f j → FinitePointed.Fiber f j → Prop) :
    (∀ j, (Y j = false → ∀ i : FinitePointed.Fiber f j, X i.1 = false) ∧
      (Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a)) ↔
    (∀ i, X i = true → ∀ j, f.toFun (some i) = some j → Y j = true) ∧
      (∀ j, Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a) := by
  constructor
  · intro h
    refine ⟨fun i hi j hij ↦ ?_, fun j ↦ (h j).2⟩
    cases hj : Y j
    · exact Bool.noConfusion (hi.symm.trans ((h j).1 hj ⟨i, hij⟩))
    · rfl
  · intro h j
    refine ⟨fun hj i ↦ ?_, h.2 j⟩
    cases hi : X i.1
    · rfl
    · exact Bool.noConfusion (hj.symm.trans (h.1 i.1 hi j i.2))

private theorem infinityOperad_comp_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (i : X ⟶ Y) [IsIso i] {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q) :
    IsInfinityOperad (i ≫ q) := by
  have hi := (HigherToposTheory.isCocartesianFibration_iff_shared i).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso i)
  have ht (y : Y _⦋0⦌) : IsTerminal (strictFiber i y) := by
    let g : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    letI := (IsPullback.of_hasPullback i g).isIso_snd_of_isIso
    exact stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd i g)).symm
  refine hq.comp_of_categoricalEquivalences hi fun N y hy ↦ ?_
  obtain ⟨z, e, _, he⟩ := hq.1.exists_isDirectSum hy
  choose F H hH using fun j ↦ exists_isEdgeTransport hi (e j)
  refine ⟨z, e, F, he, fun j ↦ ⟨H j, hH j⟩, ?_⟩
  let P := ∏ᶜ fun j ↦ strictFiber i (z j)
  have hP : IsTerminal P :=
    IsTerminal.ofUniqueHom (fun A ↦ Limits.Pi.lift (fun j ↦ (ht (z j)).from A))
      (fun _ _ ↦ Limits.Pi.hom_ext _ _ fun j ↦ (ht (z j)).hom_ext _ _)
  let : IsIso (Limits.Pi.lift F) :=
    ⟨(ht y).from P, (ht y).hom_ext _ _, hP.hom_ext _ _⟩
  exact MorphismProperty.of_isIso categoricalEquivalences _

/-- Restriction along a fully faithful functor preserves the universal property of a
strongly coCartesian arrow. -/
private theorem restrictStrong {C D B : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    (F : C ⥤ D) (hF : F.FullyFaithful) (p : D ⥤ B) {a b : C} (f : a ⟶ b)
    (h : p.IsStronglyCocartesian (p.map (F.map f)) (F.map f)) :
    (F ⋙ p).IsStronglyCocartesian ((F ⋙ p).map f) f where
  toIsHomLift := inferInstance
  universal_property' := by
    intro c g ψ hψ
    have hq : p.map (F.map f) ≫ g = p.map (F.map ψ) :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (F ⋙ p) _ _ _ ψ hψ
    let hp : p.IsHomLift (p.map (F.map f) ≫ g) (F.map ψ) := hq.symm ▸ inferInstance
    obtain ⟨χ, ⟨hχ, hcomp⟩, hu⟩ := @Functor.IsStronglyCocartesian.universal_property' _ _ _ _ p _ _ _ _ _ _ h _ g (F.map ψ) hp
    refine ⟨hF.preimage χ, ⟨?_, hF.map_injective (by simpa using hcomp)⟩, ?_⟩
    · have hg : g = (F ⋙ p).map (hF.preimage χ) := by
        simpa using (@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ g χ hχ)
      exact hg.symm ▸ inferInstance
    · rintro τ ⟨hτ, hτcomp⟩
      apply hF.map_injective
      rw [hF.map_preimage]
      have hg : g = p.map (F.map τ) := @IsHomLift.eq_of_isHomLift _ _ _ _ (F ⋙ p) _ _ g τ hτ
      exact hu (F.map τ) ⟨hg.symm ▸ inferInstance, by simpa using congrArg F.map hτcomp⟩

/-- A functor into a category whose arrows over inert maps are strongly coCartesian
induces a map of operads on the nerves. -/
private theorem preservesInertOfStrong {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (q : D ⥤ FinitePointed.{u})
    (h : ∀ {a b : D} (f : a ⟶ b), FinitePointed.IsInert (q.map f) →
      q.IsStronglyCocartesian (q.map f) f) :
    IsOperadMap (nerveMap.{u, u} (F ⋙ q)) (nerveMap.{u, u} q) (nerveMap.{u, u} F) := by
  refine ⟨rfl, fun e he ↦ ?_⟩
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows C 1 from SSet.yonedaEquiv e)
  have hEq : e = nerveEdge f := (SSet.yonedaEquiv.symm_apply_apply e).symm.trans (congrArg SSet.yonedaEquiv.symm hf)
  subst e
  obtain ⟨⟨S, T, g, hg, hgI⟩, _⟩ := he
  have hover : EdgeOver (nerveMap.{u, u} (F ⋙ q)) (nerve.edgeMk.{u, u} f) g := by
    exact SSet.yonedaEquiv.symm.injective (by rwa [← SSet.yonedaEquiv_symm_comp])
  have hh := edgeOver_nerveMap_iff.1 hover
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hover.source
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hover.target
  obtain rfl := @IsHomLift.eq_of_isHomLift _ _ _ _ (F ⋙ q) _ _ g f hh
  let : q.IsStronglyCocartesian (q.map (F.map f)) (F.map f) := h _ hgI
  have hEdge : nerveEdge f ≫ nerveMap.{u, u} F = nerveEdge (F.map f) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F f))
  rw [hEdge]
  refine ⟨⟨_, _, q.map (F.map f), ?_, hgI⟩, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ q (F.map f)))
  · exact (isCocartesianLift_nerveMap (F.map f) (q.map (F.map f))).2

/-- Apply the categorical-fibration edge test to an ordinary functor with lifts of isomorphisms. -/
private theorem nerve_categoricalFibration {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D)
    (lift : ∀ {a : C} {b : D} (f : F.obj a ⟶ b), IsIso f →
      ∃ (a' : C) (hf : F.obj a' = b) (g : a ⟶ a'), IsIso g ∧ F.map g ≫ eqToHom hf = f) :
    IsCategoricalFibration (nerveMap.{u, u} F) := by
  change ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], _ → _
  refine (lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges
    (nerveMap.{u, u} F)).2 ⟨innerFibration_nerveMap F, ?_⟩
  intro x e hx he
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  -- Choose the canonical presentations of the vertex and of the edge.
  obtain ⟨x₀, b, f, hEq⟩ :=
    ComposableArrows.mk₁_surjective (show ComposableArrows D 1 from SSet.yonedaEquiv e)
  have hE : e = nerveEdge f := (SSet.yonedaEquiv.symm_apply_apply e).symm.trans
    (congrArg SSet.yonedaEquiv.symm hEq)
  subst e
  have hx₀ : F.obj a = x₀ := by
    have hh : (nerveMap.{u, u} F).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm x₀ :=
      SSet.yonedaEquiv.symm.injective
        ((SSet.yonedaEquiv_symm_comp (show (nerve C) _⦋0⦌ from nerveEquiv.symm a)
          (nerveMap.{u, u} F)).symm.trans
          (hx.trans (nerve.edgeMk f).δ_one_yonedaEquiv_symm))
    exact congrArg (fun v : ComposableArrows D 0 ↦ v.obj 0) hh
  subst x₀
  have hf : IsIso f := by
    rw [show SSet.yonedaEquiv (nerveEdge f) = (nerve.edgeMk f).edge from
      Equiv.apply_symm_apply _ _] at he
    have he' := (Nerve.isIso_homMk_mk'_iff (nerve.edgeMk f)).1 he
    let : IsIso (SSet.HomotopyCategory.homMk (nerve.edgeMk f)) := he'
    let J := SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj (nerve D)))
    have h := CategoryTheory.Functor.map_isIso J (SSet.HomotopyCategory.homMk (nerve.edgeMk f))
    let φ := 𝟙 ((SSet.truncation 2).obj (nerve D))
    have hm : ((nerve.edgeMk f).toTruncated).map φ = (nerve.edgeMk f).toTruncated := rfl
    have h' := SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk φ
      (nerve.edgeMk f).toTruncated
    rw [hm] at h'
    exact (h'.trans (nerve.homEquiv_edgeMk f)) ▸ h
  obtain ⟨a', ha', g, hg, hgif⟩ := lift f hf
  subst b
  rw [eqToHom_refl, Category.comp_id] at hgif
  subst f
  refine ⟨nerveEdge g, ?_, ?_, ?_⟩
  · exact (nerve.edgeMk g).δ_one_yonedaEquiv_symm
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F g))
  · rw [show SSet.yonedaEquiv (nerveEdge g) = (nerve.edgeMk g).edge from
      Equiv.apply_symm_apply _ _]
    let : IsIso g := hg
    exact (Nerve.isIso_homMk_mk'_iff (nerve.edgeMk g)).2 (by
      change IsIso ((HigherToposTheory.CohomologyProductFunctoriality.homotopyCategoryFunctor
        (𝟙 (nerve C))).map g)
      infer_instance)

/-- The two unary colors give a coproduct of two points. -/
private noncomputable def nerveTwoColors : nerve (Discrete (ULift.{u} Bool)) ≅ (Δ[0] : SSet.{u}) ⨿ Δ[0] := by
  let v := discreteVertex (J := ULift.{u} Bool)
  have hc := (nonempty_isColimit_discreteVertex (ULift.{u} Bool)).some
  let f : nerve (Discrete (ULift.{u} Bool)) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0] :=
    hc.desc (Cofan.mk _ fun j ↦ if j.down then coprod.inr else coprod.inl)
  have hf (j : ULift.{u} Bool) : v j ≫ f = if j.down then coprod.inr else coprod.inl :=
    hc.fac _ ⟨j⟩
  refine ⟨f, coprod.desc (v ⟨false⟩) (v ⟨true⟩), ?_, ?_⟩
  · apply hc.hom_ext
    rintro ⟨⟨_ | _⟩⟩ <;> simp [← Category.assoc _ f, hf, v]
  · apply coprod.hom_ext <;> simp [hf, v]

set_option maxHeartbeats 2000000 in
/-- Higher Algebra, Definition 4.2.1.7 and Remarks 4.2.1.8–10. -/
public theorem leftModuleOperad : HASpec.leftModuleOperad.{u} := by
  unfold HASpec.leftModuleOperad
  intro IsLinOrd LinOrd assocOne assocComp LMColor colA colM lmMul lmOne lmComp fiber split
    compRel hasLift compLinOrd AssocObj toFP assocCat assocProj AssocNerve assocMap LMObj isLMMor
    lmCat lmToAssoc lmProj assocToLM LMNerve lmMap lmToAssocMap assocInc nerveOfOperators
    inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration AssocFull
  -- Apply the ordered colored-operad laws to the definitions in the reviewed statement.
  let laws := (show _ ∧ _ from HABook.leftModuleColoredOperad.{u}).1
  let L : ColoredOperad LMColor lmMul := ⟨lmOne, @lmComp, laws.1, laws.2.1, laws.2.2⟩
  have hj (A : L.Operators) :
      (𝟙 A : A ⟶ A) = ⟨𝟙 A.1, fun j ↦ lmComp
        ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩, fun _ ↦ rfl,
          fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
        (fun _ : PUnit ↦ lmOne (A.2 j)) (lmOne (A.2 j))⟩ := by
    apply Sigma.ext rfl
    apply heq_of_eq
    funext j
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    exact propext ⟨fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩
  have hc (A B D : L.Operators) (f : A ⟶ B) (g : B ⟶ D) :
      f ≫ g = ⟨f.1 ≫ g.1, fun k ↦ lmComp (split f.1 g.1 k) (fun _ _ ↦ rfl)
        (fun j ↦ f.2 j.1) (g.2 k)⟩ := by
    have hs (k : ULift (Fin D.1.arity)) :
        FinitePointed.sigmaFiberComp f.1 g.1 k = split f.1 g.1 k := by
      ext j
      rfl
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    apply Subtype.ext
    change assocComp (FinitePointed.sigmaFiberComp f.1 g.1 k) (X := fun _ ↦ ⟨⟩)
        (W := fun _ _ ↦ ⟨⟩) (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩)
        (fun _ _ ↦ rfl) (fun j ↦ (f.2 j.1).1) (g.2 k).1 =
      assocComp (split f.1 g.1 k) (X := fun _ ↦ ⟨⟩) (W := fun _ _ ↦ ⟨⟩)
        (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩) (fun _ _ ↦ rfl) (fun j ↦ (f.2 j.1).1) (g.2 k).1
    rw [hs]
  -- Forget the subset description in favor of the operation on each ordered fiber.
  let toObj (A : LMObj) : L.Operators := ⟨toFP A.1, fun j ↦ ⟨A.2 j⟩⟩
  let fromObj (A : L.Operators) : LMObj := ⟨⟨A.1.arity⟩, fun j ↦ (A.2 j).down⟩
  let toHom {A B : LMObj} (f : A ⟶ B) : toObj A ⟶ toObj B :=
    ⟨f.1.1, fun j ↦ ⟨f.1.2 j,
      ⟨fun h i ↦ ULift.ext (((leftModuleFiberConditions f.1.1 A.2 B.2
        (fun j ↦ (f.1.2 j).1)).2 f.2 j).1 (congrArg ULift.down h) i),
       fun h ↦ by
         obtain ⟨a, ha, ho, hm⟩ := ((leftModuleFiberConditions f.1.1 A.2 B.2
           (fun j ↦ (f.1.2 j).1)).2 f.2 j).2 (congrArg ULift.down h)
         exact ⟨a, ULift.ext ha, fun b hb ↦ ULift.ext (ho b hb), hm⟩⟩⟩⟩
  have toId (A : LMObj) : toHom (𝟙 A) = 𝟙 (toObj A) := by
    rw [hj]
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    exact propext ⟨fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ ↦ trivial⟩
  have toComp {A B D : LMObj} (f : A ⟶ B) (g : B ⟶ D) :
      toHom (f ≫ g) = toHom f ≫ toHom g := by
    rw [hc]
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro h
      obtain ⟨ja, ha⟩ := hasLift f.1.1 g.1.1 a
      obtain ⟨jb, hb⟩ := hasLift f.1.1 g.1.1 b
      have ea : (split f.1.1 g.1.1 k).symm a = ⟨ja, ⟨a.1, ha⟩⟩ :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      have eb : (split f.1.1 g.1.1 k).symm b = ⟨jb, ⟨b.1, hb⟩⟩ :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      change (g.1.2 k).1 (split f.1.1 g.1.1 k |>.symm a).1
        (split f.1.1 g.1.1 k |>.symm b).1 ∧ _
      rw [ea, eb]
      refine ⟨(h ja jb ha hb).1, fun hEq ↦ ?_⟩
      change ja = jb at hEq
      subst jb
      exact (h ja ja ha hb).2 rfl
    · intro h ja jb ha hb
      have ea : (split f.1.1 g.1.1 k).symm a = ⟨ja, ⟨a.1, ha⟩⟩ :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      have eb : (split f.1.1 g.1.1 k).symm b = ⟨jb, ⟨b.1, hb⟩⟩ :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      have key : (g.1.2 k).1 (split f.1.1 g.1.1 k |>.symm a).1
          (split f.1.1 g.1.1 k |>.symm b).1 ∧ _ := h
      rw [ea, eb] at key
      refine ⟨key.1, fun hEq ↦ ?_⟩
      subst jb
      exact key.2 rfl
  let F : LMObj ⥤ L.Operators := ⟨toObj, @toHom, toId, @toComp⟩
  have hFobj : Function.Bijective F.obj :=
    ⟨fun _ _ h ↦ congrArg fromObj h, fun A ↦ ⟨fromObj A, rfl⟩⟩
  let fromHom {A B : LMObj} (f : F.obj A ⟶ F.obj B) : A ⟶ B :=
    ⟨⟨f.1, fun j ↦ (f.2 j).1⟩, (leftModuleFiberConditions f.1 A.2 B.2
      (fun j ↦ (f.2 j).1.1)).1 fun j ↦
      ⟨fun h i ↦ congrArg ULift.down ((f.2 j).2.1 (ULift.ext h) i),
       fun h ↦ by
         obtain ⟨a, ha, ho, hm⟩ := (f.2 j).2.2 (ULift.ext h)
         exact ⟨a, congrArg ULift.down ha, fun b hb ↦ congrArg ULift.down (ho b hb), hm⟩⟩⟩
  let hF : F.FullyFaithful := ⟨@fromHom, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hInf := ColoredOperad.isInfinityOperad_nerveMap_projection.{u, u, u} L
  let : F.Full := hF.full
  let : F.Faithful := hF.faithful
  let : IsIso (nerveMap.{u, u} F) := HigherAlgebra.Nerve.isIso_nerveMap F hFobj
  let e := asIso (nerveMap.{u, u} F)
  have he : e.hom ≫ nerveMap L.projection = lmMap := rfl
  have hOperators : nerveOfOperators LMColor lmMul lmOne lmComp
      (fun Y _ q ↦ ∃ i : Y ≅ LMNerve, i.hom ≫ lmMap = q) := by
    refine ⟨Operators.category (C := L), fun _ _ ↦ Equiv.refl _, hj, hc, ?_⟩
    exact ⟨e.symm, (Iso.inv_comp_eq e).2 he.symm⟩
  have hInfPrinted : Operad.IsInfinityOperad lmMap := he ▸ infinityOperad_comp_iso e.hom hInf
  have hSecond : isInfinityOperad LMNerve lmMap := hInfPrinted
  -- The associative category includes as the full subcategory with empty module subset.
  let P : ObjectProperty LMNerve.HomotopyCategory :=
    fun x ↦ ∀ i, ((HomotopyCategory.objEquiv x).obj 0).2 i = false
  let G : AssocObj ⥤ (HigherAlgebra.Nerve.objectsOf P).FullSubcategory :=
    (HigherAlgebra.Nerve.objectsOf P).lift assocToLM (fun _ _ ↦ rfl)
  let hG : G.FullyFaithful :=
    ⟨fun f ↦ f.hom.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : G.Full := hG.full
  let : G.Faithful := hG.faithful
  have G_bij : Function.Bijective G.obj := by
    refine ⟨fun _ _ h ↦ congrArg (fun x ↦ x.obj.1) h, ?_⟩
    intro ⟨⟨n, X⟩, hX⟩
    refine ⟨n, ObjectProperty.FullSubcategory.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_)))⟩
    exact (hX j).symm
  let : IsIso (nerveMap.{u, u} G) := HigherAlgebra.Nerve.isIso_nerveMap G G_bij
  let eAssoc := asIso (nerveMap.{u, u} G) ≪≫ asIso (HigherAlgebra.Nerve.nerveToFullSubcategory P)
  have hFull : ∃ i : AssocNerve ≅ (AssocFull : SSet.{u}), i.hom ≫ AssocFull.ι = assocInc := by
    refine ⟨eAssoc, ?_⟩
    change (nerveMap G ≫ HigherAlgebra.Nerve.nerveToFullSubcategory P) ≫
      (HigherToposTheory.fullSubcategory LMNerve P).ι = _
    rw [Category.assoc, HigherAlgebra.Nerve.nerveToFullSubcategory_ι]
    rfl
  -- Over the identity of ⟨1⟩ the single input has the same color as the output.
  let unary (b : Discrete (ULift.{u} Bool)) : lmProj.Fiber (FinitePointed.obj 1) :=
    ⟨⟨⟨1⟩, fun _ ↦ b.as.down⟩, rfl⟩
  let U := Discrete.functor (fun b : ULift.{u} Bool ↦ unary ⟨b⟩)
  have hUObj : Function.Bijective U.obj := by
    refine ⟨fun b c h ↦ ?_, ?_⟩
    · apply Discrete.ext
      apply ULift.ext
      have h' : (unary b).val = (unary c).val := congrArg Subtype.val h
      exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h').2) ⟨0⟩
    rintro ⟨⟨⟨n⟩, X⟩, hn⟩
    obtain rfl : n = 1 := congrArg FinitePointed.arity hn
    refine ⟨⟨⟨X ⟨0⟩⟩⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_)))⟩
    change X ⟨0⟩ = X (show ULift.{u} (Fin 1) from j)
    obtain rfl : j = (⟨0⟩ : ULift.{u} (Fin 1)) := FinitePointed.eq_up_zero j
    rfl
  let : U.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  let : U.Full := ⟨fun {b c} f ↦ by
    let φ : (unary b).val ⟶ (unary c).val := f.val
    have hf : φ.1.1 = 𝟙 (FinitePointed.obj.{u} 1) := by
      change lmProj.map φ = 𝟙 (FinitePointed.obj.{u} 1)
      exact
        (@IsHomLift.eq_of_isHomLift _ _ _ _ lmProj _ _ (𝟙 (FinitePointed.obj 1)) φ f.property).symm
    have hα : φ.1.1.toFun (some ⟨0⟩) = some ⟨0⟩ := by
      rw [hf]
      rfl
    have hbc : b = c := by
      apply Discrete.ext
      apply ULift.ext
      cases hB : b.as.down <;> cases hC : c.as.down
      · rfl
      · obtain ⟨a, ha, -, -⟩ := φ.2.2 ⟨0⟩ hC
        exact Bool.noConfusion (hB.symm.trans ha)
      · exact Bool.noConfusion (hC.symm.trans (φ.2.1 ⟨0⟩ hB ⟨0⟩ hα))
      · rfl
    subst c
    refine ⟨𝟙 _, ?_⟩
    rw [U.map_id]
    obtain ⟨⟨⟨α, r⟩, hColor⟩, hLift⟩ := f
    change α = 𝟙 (FinitePointed.obj 1) at hf
    subst α
    apply Subtype.ext
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    apply Subtype.ext
    funext a b
    exact propext (iff_true_intro (by
      have h : b = a := FinitePointed.fiber_id_eq j b |>.trans (FinitePointed.fiber_id_eq j a).symm
      subst b
      exact (r j).2.1 _)).symm⟩
  obtain ⟨eUnary, _⟩ := exists_iso_nerveFiber U hUObj
  -- On an inert arrow, each one-element fiber carries only its unit.
  have allGenericStrong {A B : L.Operators} (f : A ⟶ B)
      (hf : FinitePointed.IsInert (L.projection.map f)) :
      L.projection.IsStronglyCocartesian (L.projection.map f) f := by
    obtain ⟨T, Y⟩ := B
    obtain ⟨α, m⟩ := f
    change A.1 ⟶ T at α
    have hinert : FinitePointed.IsInert α := hf
    choose s hs using fun j ↦ Nat.card_eq_one_iff_exists.1
      ((FinitePointed.isInert_iff_card_fiber α).1 hinert j)
    have hY : (fun j ↦ A.2 (s j).1) = Y := by
      funext j
      cases hj : (Y j).down
      · have ha : Y j = colA := ULift.ext hj
        exact ((m j).2.1 ha (s j)).trans ha.symm
      · have hm : Y j = colM := ULift.ext hj
        obtain ⟨a, ha, -, -⟩ := (m j).2.2 hm
        rw [hs j a] at ha
        exact ha.trans hm.symm
    subst Y
    have hEq : (⟨α, m⟩ : A ⟶ Operators.of L T (fun j ↦ A.2 (s j).1)) =
        Operators.lift A α s hs := by
      refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      apply Subtype.ext
      apply Subtype.ext
      funext a b
      rw [(hs j b).trans (hs j a).symm]
      exact propext (iff_of_true ((m j).1.2.1 a)
        (((Operators.lift A α s hs).2 j).1.2.1 a))
    rw [hEq]
    exact Operators.isStronglyCocartesian_lift A α s hs
  let iFull : assocToLM.FullyFaithful := ⟨fun f ↦ f.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have exists_liftLM (A : LMObj) (n : AssocObj) (f : A.1 ⟶ n)
      (hf : FinitePointed.IsInert (assocProj.map f)) :
      ∃ (Y : ULift.{u} (Fin n.down) → Bool) (g : A ⟶ (⟨n, Y⟩ : LMObj)), g.1 = f := by
    classical
    choose s hs using fun j ↦ Nat.card_eq_one_iff_exists.1
      ((FinitePointed.isInert_iff_card_fiber (assocProj.map f)).1 hf j)
    refine ⟨fun j ↦ A.2 (s j).1, ⟨f, ?_⟩, rfl⟩
    refine ⟨fun i hi j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := congrArg Subtype.val (hs j ⟨i, hj⟩)
      change A.2 (s j).1 = true
      rw [← h]
      exact hi
    · refine ⟨s j, hj, fun b hb ↦ (hb (hs j b)).elim, fun b ↦ ?_⟩
      rw [hs j b]
      exact (f.2 j).2.1 _
  have allLMStrong {A B : LMObj} (f : A ⟶ B) (hf : FinitePointed.IsInert (lmProj.map f)) :
      lmProj.IsStronglyCocartesian (lmProj.map f) f :=
    restrictStrong F hF L.projection f (allGenericStrong (F.map f) hf)
  have allAssocStrong {A B : AssocObj} (f : A ⟶ B)
      (hf : FinitePointed.IsInert (assocProj.map f)) :
      assocProj.IsStronglyCocartesian (assocProj.map f) f :=
    restrictStrong assocToLM iFull lmProj f (allLMStrong (assocToLM.map f) hf)
  have hForget : Operad.IsOperadMap lmMap assocMap lmToAssocMap :=
    preservesInertOfStrong lmToAssoc assocProj (fun f hf ↦ allAssocStrong f hf)
  have hInc : Operad.IsOperadMap assocMap lmMap assocInc :=
    preservesInertOfStrong assocToLM lmProj (fun f hf ↦ allLMStrong f hf)
  have hCat : HigherToposTheory.SimplicialMap.IsCategoricalFibration lmToAssocMap := by
    apply nerve_categoricalFibration lmToAssoc
    intro A B f hf
    let : IsIso f := hf
    let : IsIso (assocProj.map f) := CategoryTheory.Functor.map_isIso assocProj f
    have hi := FinitePointed.isInert_of_isIso (assocProj.map f)
    obtain ⟨Y, g, hg⟩ := exists_liftLM A B f hi
    let : IsIso (lmProj.map g) := by
      change IsIso (assocProj.map g.1)
      rw [hg]
      infer_instance
    let : lmProj.IsStronglyCocartesian (lmProj.map g) g :=
      allLMStrong g (FinitePointed.isInert_of_isIso _)
    have hgi := Functor.IsStronglyCocartesian.isIso_of_base_isIso (p := lmProj)
      (f := lmProj.map g) g
    refine ⟨⟨B, Y⟩, rfl, g, hgi, ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    exact hg
  exact ⟨hOperators, inferInstanceAs (nerve LMObj).Quasicategory, hSecond,
    ⟨eUnary.symm ≪≫ nerveTwoColors⟩, ⟨hForget, hCat⟩, hInc, hFull⟩

end HABook
