module

public import HASpec.Ch04.S01.S02.I014
import HABook.Ch02.S03.S03.I009
import HABook.Ch04.S01.S02.I009
import HABook.Ch04.S01.S02.I011
import HASpec.Ch04.S08.S04.I010
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.Generalized.Families
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategories.NerveHomotopyCategory
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

open CategoryTheory HigherAlgebra
open Ch04S08S04I010Helpers (cutMapFun cutMapFun_eq_some)
open SemiSimplexCategory (toSimplexCategory)
open scoped Simplicial

universe u

namespace HABook

/-- The preimage of the nonunital operators under Cut is exactly the injective
simplex maps. Each ordinary output corresponds to one consecutive gap. -/
private theorem cutMap_surjective_iff {a b : SimplexCategory} (f : a ⟶ b) :
    Function.Surjective (cutMapFun.{u} f).toFun ↔ StrictMono f.toOrderHom := by
  constructor
  · intro h
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨x, hx⟩ := h (some ⟨j⟩)
    cases x with
    | none => exact nomatch ((cutMapFun.{u} f).map_point.symm.trans hx)
    | some i =>
      obtain ⟨hl, hr⟩ := (cutMapFun_eq_some f i ⟨j⟩).mp hx
      exact Nat.lt_of_le_of_lt hl hr
  · intro h y
    cases y with
    | none => exact ⟨none, (cutMapFun f).map_point⟩
    | some j =>
      have hgap : (f.toOrderHom j.down.castSucc).val < (f.toOrderHom j.down.succ).val :=
        h Fin.castSucc_lt_succ
      let i : Fin b.len := ⟨(f.toOrderHom j.down.castSucc).val, Nat.lt_of_lt_of_le hgap
        (Nat.le_of_lt_succ (f.toOrderHom j.down.succ).isLt)⟩
      exact ⟨some ⟨i⟩, (cutMapFun_eq_some f ⟨i⟩ j).mpr ⟨le_rfl, hgap⟩⟩

private theorem cutMap_surjective {a b : SemiSimplexCategory} (α : a ⟶ b) :
    Function.Surjective (cutMapFun.{u} (toSimplexCategory.map α)).toFun :=
  (cutMap_surjective_iff _).mpr (SemiSimplexCategory.homEquiv α).strictMono


open Ch04S08S04I001Helpers (AssocOperators IsFiberwiseOrder)
open Ch04S08S04I010Helpers (DeltaOp)
open Opposite

private abbrev SemiOp := (AsSmall.{u} SemiSimplexCategory)ᵒᵖ

private def semiInclusion : SemiOp.{u} ⥤ DeltaOp.{u} :=
  (AsSmall.equiv (C := SemiSimplexCategory)).symm.functor.op ⋙
    toSimplexCategory.op ⋙ AsSmall.up

/-- Use the tag and the single subtype of ordered surjections of 4.1.2.14–15. -/
private def Nu := Σ _ : PUnit.{1}, FinitePointed.{u}

private def forgetObj (a : Nu.{u}) := AssocOperators.of a.2

private abbrev NuHom (a b : Nu.{u}) :=
  {f : (a.2 ⟶ b.2) × (ULift.{u} (Fin a.2.arity) → ULift.{u} (Fin a.2.arity) → Prop) //
    Function.Surjective f.1.toFun ∧ IsFiberwiseOrder f.1 f.2}

private def forgetHom {a b : Nu.{u}} (f : NuHom a b) : forgetObj a ⟶ forgetObj b :=
  ⟨f.1, f.2.2⟩

private theorem underlyingEq {a b : AssocOperators.{u}} {f g : a ⟶ b} (h : f = g) :
    f.1 = g.1 := congrArg Subtype.val h

private instance : SmallCategory Nu.{u} where
  Hom := NuHom
  id a :=
    let e : AssocOperators.Hom (forgetObj a) (forgetObj a) := 𝟙 (forgetObj a)
    ⟨e.1, Function.surjective_id, e.2⟩
  comp f g := ⟨(forgetHom f ≫ forgetHom g).1, g.2.1.comp f.2.1, (forgetHom f ≫ forgetHom g).2⟩
  id_comp f := Subtype.ext (underlyingEq (Category.id_comp (forgetHom f)))
  comp_id f := Subtype.ext (underlyingEq (Category.comp_id (forgetHom f)))
  assoc f g h := Subtype.ext (underlyingEq
    (Category.assoc (forgetHom f) (forgetHom g) (forgetHom h)))

private def nuInclusion : Nu.{u} ⥤ AssocOperators.{u} where
  obj := forgetObj
  map := forgetHom
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def restrictedCut : SemiOp.{u} ⥤ Nu.{u} :=
  let F := semiInclusion.{u} ⋙ Ch04S08S04I010Helpers.cutFunctor
  { obj := fun a ↦ ⟨PUnit.unit, (F.obj a).base⟩
    map := fun f ↦ ⟨(F.map f).1, cutMap_surjective (AsSmall.down.map f.unop), (F.map f).2⟩
    map_id := fun a ↦ Subtype.ext (underlyingEq (F.map_id a))
    map_comp := fun f g ↦ Subtype.ext (underlyingEq (F.map_comp f g)) }

private theorem restrictedCut_comp :
    restrictedCut.{u} ⋙ nuInclusion = semiInclusion ⋙ Ch04S08S04I010Helpers.cutFunctor := rfl

/-- Both clauses of the Cut witness used for precomposition in 4.1.2.15. -/
private theorem restrictedCut_map {n m : ℕ} (α : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    let f := restrictedCut.{u}.map (AsSmall.up.map α).op
    let e := SemiSimplexCategory.homEquiv α
    (∀ (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)),
      f.1.1.toFun (some i) = some j ↔
        e j.down.castSucc ≤ i.down.castSucc ∧ i.down.castSucc < e j.down.succ) ∧
    (∀ x y : ULift.{u} (Fin m),
      f.1.2 x y ↔
        (∃ j, f.1.1.toFun (some x) = some j ∧ f.1.1.toFun (some y) = some j) ∧
          x.down ≤ y.down) :=
  ⟨fun i j ↦ cutMapFun_eq_some (toSimplexCategory.map α) i j, fun _ _ ↦ Iff.rfl⟩

open HigherToposTheory SSet NerveSimplices

private theorem surjective_of_section {a b : AssocOperators.{u}} (f : a ⟶ b) (g : b ⟶ a)
    (h : g ≫ f = 𝟙 b) : Function.Surjective f.1.1.toFun :=
  fun y ↦ ⟨g.1.1.toFun y, congrArg (fun k : b ⟶ b ↦ k.1.1.toFun y) h⟩

/-- The nonunital inclusion contains every isomorphism, in both directions. -/
private theorem nuFibration :
    SimplicialMap.IsCategoricalFibration (nerveMap.{u, u} nuInclusion.{u}) := by
  apply SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
  apply (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
  refine ⟨innerFibration_nerveMap _, ?_⟩
  intro a e ha he
  obtain ⟨x, rfl⟩ := point_surjective a
  obtain ⟨v, w, f, rfl⟩ := edge_exists e
  rw [edge_source, point_map] at ha
  have hv := point_injective ha
  subst v
  obtain ⟨i⟩ := he
  let j : (nerve.edgeMk f).InvStruct := i.ofEq (Equiv.apply_symm_apply _ _)
  obtain ⟨g, hg⟩ := nerve.edgeMk_surjective j.inv
  have left : f ≫ g = 𝟙 _ := by
    apply (nerve.nonempty_compStruct_iff _ _ _).1
    rw [hg, nerve.edgeMk_id]
    exact ⟨j.homInvId⟩
  have right : g ≫ f = 𝟙 _ := by
    apply (nerve.nonempty_compStruct_iff _ _ _).1
    rw [hg, nerve.edgeMk_id]
    exact ⟨j.invHomId⟩
  let y : Nu.{u} := ⟨PUnit.unit, w.base⟩
  let l : x ⟶ y := ⟨f.1, surjective_of_section f g right, f.2⟩
  let r : y ⟶ x := ⟨g.1, surjective_of_section g f left, g.2⟩
  have hl : l ≫ r = 𝟙 x := Subtype.ext (underlyingEq left)
  have hr : r ≫ l = 𝟙 y := Subtype.ext (underlyingEq right)
  refine ⟨NerveSimplices.edge l, edge_source _, edge_map nuInclusion l, ?_⟩
  let k : (nerve.edgeMk l).InvStruct :=
    { inv := nerve.edgeMk r
      homInvId := by
        rw [← nerve.edgeMk_id]
        exact ((nerve.nonempty_compStruct_iff _ _ _).2 hl).some
      invHomId := by
        rw [← nerve.edgeMk_id]
        exact ((nerve.nonempty_compStruct_iff _ _ _).2 hr).some }
  exact ⟨k.ofEq (Equiv.apply_symm_apply _ _).symm⟩

/-- In the associative operad the underlying inert map already determines
coCartesianity, so the inclusion preserves inert edges. -/
private theorem nuOperadFibration :
    Operad.IsOperadFibration (nerveMap.{u, u} (nuInclusion.{u} ⋙ AssocOperators.projection))
      (nerveMap AssocOperators.projection) (nerveMap nuInclusion) := by
  have w : nerveMap nuInclusion.{u} ≫ nerveMap AssocOperators.projection =
      nerveMap (nuInclusion ⋙ AssocOperators.projection) :=
    (nerveFunctor.map_comp nuInclusion.toCatHom AssocOperators.projection.toCatHom).symm
  refine ⟨⟨w, ?_⟩, nuFibration⟩
  rintro e ⟨⟨M, N, g, he, hg⟩, _⟩
  rw [← w, ← Category.assoc] at he
  refine ⟨⟨M, N, g, he, hg⟩, ?_⟩
  obtain ⟨a, b, f, hf⟩ := edge_exists (e ≫ nerveMap nuInclusion)
  rw [← hf] at he ⊢
  rw [edge_map] at he
  have h : FinitePointed.IsInert (AssocOperators.projection.map f) := by
    have eq := arrow_eq_of_edge_eq (f := AssocOperators.projection.map f) (f' := g) he
    have hM := congrArg Arrow.left eq
    have hN := congrArg Arrow.right eq
    change _ = M at hM
    change _ = N at hN
    subst M
    subst N
    exact ((Arrow.mk_inj _ _).1 eq).symm ▸ hg
  let hc := AssocOperators.isStronglyCocartesian_of_isInert f h
  exact @HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap _ _ _ _
    AssocOperators.projection _ _ f hc

private instance : semiInclusion.{u}.Faithful where
  map_injective h := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply toSimplexCategory.map_injective
    exact congrArg Ch04S08S04I010Helpers.deltaHom h

private instance : nuInclusion.{u}.Faithful where
  map_injective h := Subtype.ext (underlyingEq h)

private theorem cancelInclusion {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (i : B ⥤ C) [i.Faithful] (hi : Function.Injective i.obj)
    {F G : A ⥤ B} (h : F ⋙ i = G ⋙ i) : F = G := by
  refine CategoryTheory.Functor.ext (fun x ↦ hi (Functor.congr_obj h x)) fun x y f ↦ ?_
  apply i.map_injective
  simpa only [Functor.map_comp, eqToHom_map, Functor.comp_map, Functor.comp_obj] using
    Functor.congr_hom h f

open Ch04S08S04I010Helpers (deltaObj deltaHom)

private theorem strict_of_square {A : Type u} [SmallCategory A] (a : A ⥤ DeltaOp.{u})
    (b : A ⥤ Nu.{u}) (h : a ⋙ Ch04S08S04I010Helpers.cutFunctor = b ⋙ nuInclusion)
    {x y : A} (f : x ⟶ y) : StrictMono (deltaHom (a.map f)).toOrderHom := by
  apply (cutMap_surjective_iff.{u} _).mp
  change Function.Surjective (((a ⋙ Ch04S08S04I010Helpers.cutFunctor).map f).1.1.toFun)
  rw [Functor.congr_hom h f]
  have hs {v w : AssocOperators.{u}} (e : v = w) :
      Function.Surjective (eqToHom e).1.1.toFun := by
    subst w
    exact Function.surjective_id
  exact (hs _).comp ((b.map f).2.1.comp (hs _))

private def semiObj (x : DeltaOp.{u}) : SemiOp.{u} :=
  op (AsSmall.up.obj ⦋(deltaObj x).len⦌ₛ)

private def semiMap {x y : DeltaOp.{u}} (f : x ⟶ y) (h : StrictMono (deltaHom f).toOrderHom) :
    semiObj x ⟶ semiObj y :=
  (AsSmall.up.map (SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (deltaHom f).toOrderHom h))).op

private theorem semiMap_eq {x y : DeltaOp.{u}} (f : x ⟶ y) (h : StrictMono (deltaHom f).toOrderHom) :
    semiInclusion.map (semiMap f h) = f := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  ext i
  rfl

private theorem cutSquare :
    IsPullback semiInclusion.{u}.toCatHom restrictedCut.toCatHom
      Ch04S08S04I010Helpers.cutFunctor.toCatHom nuInclusion.toCatHom := by
  apply IsPullback.mk' (congrArg Functor.toCatHom restrictedCut_comp.symm)
  · intro A a b hab _
    apply congrArg Functor.toCatHom
    apply cancelInclusion semiInclusion _ (congrArg Cat.Hom.toFunctor hab)
    intro x y h
    apply unop_injective
    apply ULift.ext
    exact SemiSimplexCategory.ext (congrArg (fun z ↦ (deltaObj z).len) h)
  · intro A a b hab
    have h := congrArg Cat.Hom.toFunctor hab
    let l : A ⥤ SemiOp.{u} :=
      { obj := fun x ↦ semiObj (a.toFunctor.obj x)
        map := fun f ↦ semiMap (a.toFunctor.map f) (strict_of_square _ _ h f)
        map_id := fun x ↦ by
          apply semiInclusion.map_injective
          rw [semiInclusion.map_id]
          exact (semiMap_eq _ _).trans (a.toFunctor.map_id x)
        map_comp := fun f g ↦ by
          apply semiInclusion.map_injective
          rw [semiInclusion.map_comp]
          exact (semiMap_eq _ _).trans ((a.toFunctor.map_comp f g).trans
            (congrArg₂ (· ≫ ·) (semiMap_eq _ _).symm (semiMap_eq _ _).symm)) }
    have hl : l ⋙ semiInclusion = a.toFunctor := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
      exact (semiMap_eq _ _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine ⟨l.toCatHom, congrArg Functor.toCatHom hl, ?_⟩
    apply congrArg Functor.toCatHom
    apply cancelInclusion nuInclusion
    · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ e
      exact congrArg (fun z ↦ (⟨PUnit.unit, z⟩ : Nu)) (congrArg AssocOperators.base e)
    exact (congrArg (· ⋙ Ch04S08S04I010Helpers.cutFunctor) hl).trans h

private theorem restrictedCut_isPullback :
    IsPullback (nerveMap semiInclusion.{u}) (nerveMap restrictedCut)
      (nerveMap Ch04S08S04I010Helpers.cutFunctor) (nerveMap nuInclusion) := by
  let := nerveAdjunction.{u}.rightAdjoint_preservesLimits
  exact cutSquare.map nerveFunctor

open HigherAlgebra.Operad (HasProjectionLifts HasActiveCartesianLifts IsInertEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)

private def Approx {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (q : D ⟶ O),
    i ≫ q = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration q ∧
    HasProjectionLifts p q ∧ HasActiveCartesianLifts p q

private theorem approx_of_iso {C C' O O' : SSet.{u}} {f : C ⟶ O} {f' : C' ⟶ O'}
    {p : O ⟶ FinitePointed.nerve.{u}} {p' : O' ⟶ FinitePointed.nerve.{u}}
    (a : C' ≅ C) (b : O ≅ O') (w : b.hom ≫ p' = p) (h : a.hom ≫ f ≫ b.hom = f')
    (hf : Approx p f) : Approx p' f' := by
  obtain ⟨D, hD, i, q, fac, hi, hq, hProj, hActive⟩ := hf
  have hp : (q ≫ b.hom) ≫ p' = q ≫ p := by rw [Category.assoc, w]
  have w' : b.inv ≫ p = p' := (Iso.inv_comp_eq b).2 w.symm
  have pb : IsPullback b.inv p' p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨w'.trans (Category.comp_id _).symm⟩
  have pbCart : IsPullback (𝟙 D) (q ≫ b.hom) q b.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨D, hD, a.hom ≫ i, q ≫ b.hom, by simpa only [Category.assoc, ← fac] using h,
    IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hi.categoricalEquivalences),
    IsCategoricalFibration.of_categoricalFibrations
      (categoricalFibrations.comp_mem _ _
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hq)
        (categoricalFibrations.of_isIso _)), ?_, ?_⟩
  · intro d N hd j
    rw [hp] at hd
    obtain ⟨e, hs, he, hl, ⟨M, N', g, hg, hInert⟩, hCo⟩ := hProj d N hd j
    refine ⟨e, hs, ?_, hp.symm ▸ hl, ⟨M, N', g, ?_, hInert⟩, ?_⟩
    · exact (congrArg (e ≫ ·) hp).trans he
    · rw [Category.assoc, Category.assoc, w, ← Category.assoc]
      exact hg
    · apply isCocartesianEdge_of_isPullback pb
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hCo
  · intro d α hd hα
    have ht : stdSimplex.δ 0 ≫ (α ≫ b.inv) = SSet.const (q.app (op ⦋0⦌) d) := by
      rw [← Category.assoc, hd, SSet.const_comp, ← NatTrans.comp_app_apply,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨M, N, g, hg, hAct⟩ := hα
    obtain ⟨e, he, hqα, hc⟩ := hActive d (α ≫ b.inv) ht
      ⟨M, N, g, by rwa [Category.assoc, w'], hAct⟩
    refine ⟨e, he, ?_, isCartesianEdge_of_isPullback pbCart e (by simpa only [Category.comp_id])⟩
    rw [← Category.assoc, hqα, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def BundledApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (q : D ⟶ O),
    i ≫ q = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration q ∧
    (∀ (d : D _⦋0⦌) (N : FinitePointed.{u}),
      (q ≫ p).app (op ⦋0⦌) d = ComposableArrows.mk₀ N →
      ∀ j : ULift.{u} (Fin N.arity), ∃ (d' : D _⦋0⦌) (e : Edge d d'),
        (q ≫ p).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (FinitePointed.ρ N j) ∧
        IsLocallyCocartesianEdge (q ≫ p) (yonedaEquiv.symm e.edge) ∧
        IsInertEdge p (yonedaEquiv.symm e.edge ≫ q)) ∧
    (∀ (d : D _⦋0⦌) (x : O _⦋0⦌) (α : Edge x (q.app (op ⦋0⦌) d)),
      (∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
        yonedaEquiv.symm α.edge ≫ p = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}) →
      ∃ (d' : D _⦋0⦌) (e : Edge d' d),
        q.app (op ⦋1⦌) e.edge = α.edge ∧ IsCartesianEdge q (yonedaEquiv.symm e.edge))

private theorem interval_endpoint {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (j : Fin 2) (x : X _⦋0⦌) :
    stdSimplex.δ j ≫ e = SSet.const x ↔ X.δ j (yonedaEquiv e) = x := by
  rw [← yonedaEquiv_symm_zero, ← stdSimplex.yonedaEquiv_δ_comp]
  constructor
  · intro h
    exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)
  · intro h
    exact SSet.yonedaEquiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)

private theorem bundledApprox_iff {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) :
    BundledApprox p f ↔ Approx p f := by
  constructor
  · rintro ⟨D, hD, i, q, fac, hi, hq, hp, ha⟩
    refine ⟨D, hD, i, q, fac, hi, hq, ?_, ?_⟩
    · intro d N hd j
      obtain ⟨d', e, he, hl, hinert⟩ := hp d N hd j
      refine ⟨yonedaEquiv.symm e.edge, ?_, ?_, hl, hinert⟩
      · exact (interval_endpoint _ _ _).2 (by simpa only [Equiv.apply_symm_apply] using e.src_eq)
      · rw [yonedaEquiv_symm_comp, he]
        rfl
    · intro d α ht hα
      let α' : Edge (O.δ 1 (yonedaEquiv α)) (q.app (op ⦋0⦌) d) :=
        Edge.mk (yonedaEquiv α) rfl ((interval_endpoint _ _ _).1 ht)
      have hα' : yonedaEquiv.symm α'.edge = α := Equiv.symm_apply_apply _ _
      obtain ⟨d', e, he, hc⟩ := ha d _ α' (by rwa [hα'])
      refine ⟨yonedaEquiv.symm e.edge, ?_, ?_, hc⟩
      · exact (interval_endpoint _ _ _).2 (by simpa only [Equiv.apply_symm_apply] using e.tgt_eq)
      · rw [yonedaEquiv_symm_comp, he, hα']
  · rintro ⟨D, hD, i, q, fac, hi, hq, hp, ha⟩
    refine ⟨D, hD, i, q, fac, hi, hq, ?_, ?_⟩
    · intro d N hd j
      obtain ⟨e, hs, he, hl, hinert⟩ := hp d N hd j
      let e' : Edge d (D.δ 0 (yonedaEquiv e)) :=
        Edge.mk (yonedaEquiv e) ((interval_endpoint _ _ _).1 hs) rfl
      have eq : yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
      refine ⟨_, e', ?_, eq.symm ▸ hl, eq.symm ▸ hinert⟩
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, eq]
      exact he
    · intro d x α hα
      have ht : stdSimplex.δ 0 ≫ yonedaEquiv.symm α.edge = SSet.const (q.app (op ⦋0⦌) d) :=
        (interval_endpoint _ _ _).2 (by simpa only [Equiv.apply_symm_apply] using α.tgt_eq)
      obtain ⟨e, he, heq, hc⟩ := ha d _ ht hα
      let e' : Edge (D.δ 1 (yonedaEquiv e)) d :=
        Edge.mk (yonedaEquiv e) rfl ((interval_endpoint _ _ _).1 he)
      have eq : yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
      refine ⟨_, e', ?_, eq.symm ▸ hc⟩
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, eq, heq]


open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (DeltaOp cutFunctor cutMapFun_eq_some)

private def nerveIsoOfInverse {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (G : B ⥤ A) (hFG : F ⋙ G = 𝟭 A) (hGF : G ⋙ F = 𝟭 B) :
    nerve A ≅ nerve B :=
  nerveFunctor.mapIso
    { hom := F.toCatHom
      inv := G.toCatHom
      hom_inv_id := congrArg Functor.toCatHom hFG
      inv_hom_id := congrArg Functor.toCatHom hGF }

private theorem nerveComposition {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

private abbrev codomainCategory {A B : Type u} (a : SmallCategory A) (b : SmallCategory B)
    (_ : @CategoryTheory.Functor A a B b) : SmallCategory B := b

private theorem untaggedCutApprox :
    Approx (nerveMap.{u, u} AssocOperators.projection.{u}) (nerveMap.{u, u} Ch04S08S04I010Helpers.cutFunctor.{u}) := by
  have h := HABook.cutIsApproximation.{u}
  unfold HASpec.cutIsApproximation at h
  dsimp only at h
  obtain ⟨F, hF, hApprox⟩ := h
  let A := Σ _ : PUnit.{1}, FinitePointed.{u}
  let : SmallCategory A := codomainCategory _ _ F
  let K : AssocOperators.{u} ⥤ A :=
    { obj := fun a ↦ ⟨PUnit.unit, a.base⟩
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let U : A ⥤ AssocOperators.{u} :=
    { obj := fun a ↦ AssocOperators.of a.2
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have hUK : U ⋙ K = 𝟭 _ := by
    have ho (a : A) : (U ⋙ K).obj a = a := by rcases a with ⟨⟨⟩, M⟩; rfl
    refine CategoryTheory.Functor.ext ho ?_
    rintro ⟨⟨⟩, X⟩ ⟨⟨⟩, Y⟩ f
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  let deltaEquiv : (AsSmall.{u} SimplexCategory)ᵒᵖ ≌ DeltaOp.{u} :=
    (AsSmall.equiv (C := SimplexCategory)).symm.op.trans (AsSmall.equiv (C := SimplexCategoryᵒᵖ))
  let Cut := deltaEquiv.functor ⋙ Ch04S08S04I010Helpers.cutFunctor ⋙ K
  obtain ⟨_, _, unique, _⟩ := HABook.cutFunctor.{u}.2
  have e : F = Cut := by
    refine (unique F hF).trans (unique Cut ?_).symm
    let hobj : ∀ n, Cut.obj (op (AsSmall.up.obj ⦋n⦌)) = (⟨PUnit.unit, FinitePointed.obj n⟩ : A) :=
      fun _ ↦ rfl
    refine ⟨hobj, ?_⟩
    intro n m α
    have he : eqToHom (hobj m).symm ≫ Cut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n) =
        Cut.map (AsSmall.up.map α).op := by
      change 𝟙 _ ≫ Cut.map (AsSmall.up.map α).op ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (Category.comp_id _)
    dsimp only
    rw [he]
    exact ⟨fun i j ↦ cutMapFun_eq_some α i j, fun _ _ ↦ Iff.rfl⟩
  let a := nerveIsoOfInverse deltaEquiv.inverse deltaEquiv.functor rfl rfl
  let b := nerveIsoOfInverse U K hUK rfl
  have w : b.hom ≫ nerveMap AssocOperators.projection = nerveMap (U ⋙ AssocOperators.projection) :=
    nerveComposition U _
  have hw : a.hom ≫ nerveMap F ≫ b.hom = nerveMap Ch04S08S04I010Helpers.cutFunctor := by
    rw [e]
    change nerveMap deltaEquiv.inverse ≫ nerveMap Cut ≫ nerveMap U = _
    rw [nerveComposition, nerveComposition]
    rfl
  exact approx_of_iso a b w hw ((bundledApprox_iff _ _).1 hApprox)

/-- The two associative operator categories have the same arrows and a unique coloring. -/
private noncomputable def assocToSigma : AssocOperators.{u} ⥤ AssociativeOperators.{u} where
  obj a := AssociativeOperators.of a.base
  map f := ⟨f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def assocFromSigma : AssociativeOperators.{u} ⥤ AssocOperators.{u} where
  obj a := AssocOperators.of a.1
  map f := ⟨f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem assocSigma_inv : assocFromSigma.{u} ⋙ assocToSigma = 𝟭 _ := by
  have ho (A : AssociativeOperators.{u}) : (assocFromSigma ⋙ assocToSigma).obj A = A := by
    rcases A with ⟨M, c⟩
    exact congrArg (fun d ↦ (⟨M, d⟩ : AssociativeOperators)) (Subsingleton.elim _ _)
  refine CategoryTheory.Functor.ext ho ?_
  rintro ⟨M, c⟩ ⟨N, d⟩ f
  have hc : c = fun _ ↦ PUnit.unit := Subsingleton.elim _ _
  have hd : d = fun _ ↦ PUnit.unit := Subsingleton.elim _ _
  subst c d
  change f = 𝟙 _ ≫ f ≫ 𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

open HigherAlgebra.Quasicategory
open HigherAlgebra.Quasicategories (nerveHomotopyCategoryFunctor nerveHomotopyCategoryFunctor_map)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)

private abbrev nuProjection := nuInclusion.{u} ⋙ AssocOperators.projection

private theorem inertSurjective {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : FinitePointed.IsInert f) : Function.Surjective f.toFun := by
  rintro (_ | y)
  · exact ⟨none, f.map_point⟩
  · exact (hf y).exists

private noncomputable def nuInert (a b : Nu.{u}) (f : a.2 ⟶ b.2)
    (hf : FinitePointed.IsInert f) : a ⟶ b :=
  let g := AssociativeOperators.ofInert f hf
  ⟨g.val, inertSurjective hf, g.property⟩

/-- The ordinary coCartesian factorization restricts since a surjective
composite has a surjective second factor. -/
private theorem nuInert_stronglyCocartesian (a b : Nu.{u}) (f : a.2 ⟶ b.2)
    (hf : FinitePointed.IsInert f) : nuProjection.IsStronglyCocartesian f (nuInert a b f hf) where
  toIsHomLift := IsHomLift.map nuProjection (nuInert a b f hf)
  universal_property' {c} g ψ hψ := by
    have eq : nuProjection.map ψ = f ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ nuProjection _ _ _ ψ hψ).symm
    have eq' : AssocOperators.projection.map (forgetHom ψ) = f ≫ g := eq
    have hψ' : AssocOperators.projection.IsHomLift (f ≫ g) (forgetHom ψ) :=
      eq' ▸ IsHomLift.map _ _
    let φ := nuInert a b f hf
    have h := AssocOperators.isStronglyCocartesian_of_isInert (forgetHom φ) hf
    obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ := @Functor.IsStronglyCocartesian.universal_property'
      _ _ _ _ AssocOperators.projection _ _ _ _ f (forgetHom φ) h _ g (forgetHom ψ) hψ'
    have hmap := (@IsHomLift.eq_of_isHomLift _ _ _ _ AssocOperators.projection
      (forgetObj b) (forgetObj c) g χ hχ).symm
    have hsurj : Function.Surjective g.toFun := by
      intro y
      obtain ⟨x, hx⟩ := ψ.2.1 y
      exact ⟨f.toFun x, by change (f ≫ g).toFun x = y; rwa [← eq]⟩
    have hsurjχ : Function.Surjective (AssocOperators.projection.map χ).toFun :=
      hmap.symm ▸ hsurj
    let lift : b ⟶ c := ⟨χ.val, hsurjχ, χ.property⟩
    have hLift : nuProjection.map lift = g := hmap
    refine ⟨lift, ⟨hLift ▸ IsHomLift.map _ _, nuInclusion.map_injective fac⟩, ?_⟩
    intro k ⟨hk, hcomp⟩
    have hkMap : AssocOperators.projection.map (forgetHom k) = g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ nuProjection _ _ g k hk).symm
    exact nuInclusion.map_injective
      (uniq (forgetHom k) ⟨hkMap ▸ IsHomLift.map _ _, congrArg (nuInclusion.map) hcomp⟩)

private theorem nuIsOperad
    (hp : Operad.IsInfinityOperad (nerveMap.{u, u} AssocOperators.projection.{u})) :
    Operad.IsInfinityOperad (nerveMap.{u, u} nuProjection) := by
  refine Operad.isInfinityOperad_nerveMap nuProjection (fun a N f hf ↦ ?_)
    (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · let b : Nu.{u} := ⟨PUnit.unit, N⟩
    exact ⟨b, nuInert a b f hf, nuInert_stronglyCocartesian a b f hf⟩
  · let z : Nu.{u} := ⟨PUnit.unit, FinitePointed.obj 1⟩
    let ρ (i : ULift.{u} (Fin b.2.arity)) := FinitePointed.ρ b.2 i
    let e (i : ULift.{u} (Fin b.2.arity)) := nuInert b z (ρ i) (FinitePointed.isInert_ρ b.2 i)
    refine ⟨fun _ ↦ z, e, fun i ↦ nuInert_stronglyCocartesian b z _ _, ?_⟩
    intro a f g hg
    let p := AssocOperators.projection.{u}
    have hgMap (i) : p.map (forgetHom (g i)) = f ≫ ρ i :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ nuProjection _ _ _ (g i) (hg i)).symm
    have eCart (i) : IsCocartesianLift (nerveMap.{u, u} p) (nerve.edgeMk (forgetHom (e i))) (ρ i) :=
      isCocartesianLift_nerveMap (h := AssocOperators.isStronglyCocartesian_of_isInert
        (forgetHom (e i)) (FinitePointed.isInert_ρ b.2 i)) _ _
    have product := hp.2.1 a.2 b.2 f (nerveEquiv.symm (forgetObj a))
      (nerveEquiv.symm (forgetObj b)) rfl rfl _ _ eCart
    obtain ⟨l, hl, hcomp⟩ := product.exists_edge (fun i ↦ nerve.edgeMk (forgetHom (g i)))
      (fun i ↦ edgeOver_nerveMap_iff.2 (hgMap i ▸ IsHomLift.map _ _))
    obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective l
    have hlMap : p.map l = f :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ f l (edgeOver_nerveMap_iff.1 hl)).symm
    have hsurj : Function.Surjective f.toFun := by
      rintro (_ | i)
      · exact ⟨none, f.map_point⟩
      · obtain ⟨x, hx⟩ := (g i).2.1 (some ⟨0⟩)
        have hρ : (f ≫ ρ i).toFun x = some ⟨0⟩ := by rw [← hgMap i]; exact hx
        exact ⟨x, (FinitePointed.comp_ρ_toFun_eq_some_iff f i _ x).1 hρ⟩
    have hsurjL : Function.Surjective (p.map l).toFun := hlMap.symm ▸ hsurj
    let k : a ⟶ b := ⟨l.val, hsurjL, l.property⟩
    have hkMap : nuProjection.map k = f := hlMap
    refine ⟨k, ⟨hkMap ▸ IsHomLift.map _ _, fun i ↦ nuInclusion.map_injective
      ((nerve.nonempty_compStruct_iff _ _ _).1 (hcomp i))⟩, ?_⟩
    rintro k' ⟨hk', hk'comp⟩
    have hk'Φ : p.map (forgetHom k') = f := (@IsHomLift.eq_of_isHomLift _ _ _ _ nuProjection _ _ f k' hk').symm
    have hk'Over : EdgeOver (nerveMap.{u, u} p) (nerve.edgeMk (forgetHom k')) f :=
      edgeOver_nerveMap_iff.2 (hk'Φ ▸ IsHomLift.map _ _)
    have hc (i) : Nonempty (Edge.CompStruct (nerve.edgeMk (forgetHom k'))
        (nerve.edgeMk (forgetHom (e i))) (nerve.edgeMk (forgetHom (g i)))) :=
      (nerve.nonempty_compStruct_iff _ _ _).2 (congrArg (nuInclusion.map) (hk'comp i))
    have hEq := product.homMk_eq hk'Over hl fun i ↦
      (homMk_comp_homMk (hc i).some).trans (homMk_comp_homMk (hcomp i).some).symm
    apply nuInclusion.map_injective
    change forgetHom k' = l
    exact (nerve.homEquiv_edgeMk _).symm.trans
      ((nerveHomotopyCategoryFunctor_map _ _).symm.trans
        ((congrArg (fun h ↦ (nerveHomotopyCategoryFunctor AssocOperators).map h) hEq).trans
          ((nerveHomotopyCategoryFunctor_map _ _).trans (nerve.homEquiv_edgeMk _))))
  · let b : Nu.{u} := ⟨PUnit.unit, N⟩
    have hz' (i) : (z i).2 = FinitePointed.obj 1 := hz i
    have hzi (i) : z i = (⟨PUnit.unit, FinitePointed.obj 1⟩ : Nu.{u}) := by
      rcases he : z i with ⟨⟨⟩, M⟩
      exact congrArg (fun x ↦ (⟨PUnit.unit, x⟩ : Nu)) ((congrArg Sigma.snd he).symm.trans (hz' i))
    have hz'' : z = fun _ ↦ (⟨PUnit.unit, FinitePointed.obj 1⟩ : Nu.{u}) := funext hzi
    subst z
    exact ⟨b, fun i ↦ nuInert b _ _ (FinitePointed.isInert_ρ N i), rfl,
      fun i ↦ nuInert_stronglyCocartesian b _ _ (FinitePointed.isInert_ρ N i)⟩

/-- Higher Algebra, Proposition 4.1.2.14 (September 2017, p. 464).
Restrict the Cut approximation along the nonunital operad fibration. -/
public theorem cutSemiSimplexIsApproximation : HASpec.cutSemiSimplexIsApproximation.{u} := by
  unfold HASpec.cutSemiSimplexIsApproximation
  intro inert active rho inertEdge activeEdge approxFib approx AssocNuObj mkObj AssocNuHom
    compRel idCompRel compIdRel assocRel pAssocNu deltaOp objS isCut
  let assocIso := nerveIsoOfInverse assocToSigma.{u} assocFromSigma rfl assocSigma_inv
  have hOver : assocIso.hom ≫ nerveMap.{u, u} AssociativeOperators.projection =
      nerveMap.{u, u} AssocOperators.projection :=
    nerveComposition assocToSigma _
  have hp := (Operad.isInfinityOperad_associative.of_isIso assocIso.hom hOver).2
  have hApprox : Approx (nerveMap.{u, u} nuProjection) (nerveMap.{u, u} restrictedCut.{u}) :=
    HABook.operadApproximationBaseChange _ _ _ _ _ _ _ hp (nuIsOperad hp)
      nuOperadFibration untaggedCutApprox _ _ _ restrictedCut_isPullback
  have hobj : ∀ n, restrictedCut.{u}.obj (objS n) = mkObj (FinitePointed.obj n) := fun _ ↦ rfl
  refine ⟨restrictedCut.{u}, ⟨hobj, ?_⟩, (bundledApprox_iff _ _).2 hApprox⟩
  intro n m α
  have hMap : eqToHom (hobj m).symm ≫ restrictedCut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n) =
      restrictedCut.map (AsSmall.up.map α).op := by
    change 𝟙 _ ≫ restrictedCut.map (AsSmall.up.map α).op ≫ 𝟙 _ = _
    exact (Category.id_comp _).trans (Category.comp_id _)
  let e := SemiSimplexCategory.homEquiv α
  let cutClauses (f : restrictedCut.obj (objS m) ⟶ restrictedCut.obj (objS n)) : Prop :=
    (∀ (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)),
      f.1.1.toFun (some i) = some j ↔
        e j.down.castSucc ≤ i.down.castSucc ∧ i.down.castSucc < e j.down.succ) ∧
    (∀ x y : ULift.{u} (Fin m),
      f.1.2 x y ↔
        (∃ j, f.1.1.toFun (some x) = some j ∧ f.1.1.toFun (some y) = some j) ∧
          x.down ≤ y.down)
  change cutClauses (eqToHom (hobj m).symm ≫ restrictedCut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n))
  exact Eq.mpr (congrArg cutClauses hMap) (restrictedCut_map α)

end HABook
