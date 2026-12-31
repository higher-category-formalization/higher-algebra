module

public import HigherAlgebra.FinitePointed.Smash
public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Operad.PreoperadSmash
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# The tensor square of the ∞-operad `𝔼₀`

The lexicographic smash product of finite pointed sets preserves the class of morphisms with at
most one preimage for each ordinary element (`atMostOnePreimage_smash`). It therefore restricts to
a bifunctor `pointedOperadSmash : 𝔼₀ ⊗ 𝔼₀ ⟶ 𝔼₀` on the ∞-operad `𝔼₀` of pointed objects.

We prove that for every ∞-operad `q : X ⟶ N(Fin∗)`, precomposition with `pointedOperadSmash`
induces a categorical equivalence from the ∞-category of `𝔼₀`-algebras in `X` to the ∞-category of
bifunctors `𝔼₀ ⊗ 𝔼₀ ⟶ X` (`exists_categoricalEquivalences_pointedOperadTensorSquare`).

The proof factors the restriction along the unique arrow `α : ⟨0⟩ ⟶ ⟨1⟩` in `𝔼₀`:
* Restriction of `𝔼₀`-algebras along `α` is a trivial Kan fibration to edges of `X` over `α`
  (`exists_trivialKanFibrations_pointedAlgebras`).
* Restriction of bifunctors `𝔼₀ ⊗ 𝔼₀ ⟶ X` along `α × α` is a categorical equivalence to squares in
  `X` over `α ∧ α`, proved by `categoricalEquivalences_restriction_nerveMap` on the product
  category `WideSubcategory atMostOnePreimage × WideSubcategory atMostOnePreimage`.
* Restriction of squares over `α ∧ α` along the diagonal `δ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` is a categorical
  equivalence, because `min : Fin 2 × Fin 2 ⥤ Fin 2` provides a strict section whose composite with
  the restriction is homotopic to the identity through edges over `𝟙 ⟨0⟩`, and every edge over
  `𝟙 ⟨0⟩` in an ∞-operad is an equivalence.

Two-out-of-three for categorical equivalences concludes the proof.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.FinitePointed (IsInert atMostOnePreimage comp_ρ_toFun_eq_some_iff ρ
  smashFunctor smashFunctor_map_pair smashPair)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge nerveProdComparison
  nerveProdComparison_app nerveVertex overMappingSpace simplicialLeftCone simplicialLeftConePoint
  trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- The smash product of two morphisms with at most one preimage for each ordinary element again
has at most one preimage for each ordinary element. -/
theorem atMostOnePreimage_smash {M M' N N' : FinitePointed.{u}} {f : M ⟶ M'} {g : N ⟶ N'}
    (hf : atMostOnePreimage f) (hg : atMostOnePreimage g) :
    atMostOnePreimage (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  intro t x y hx hy
  obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective t
  have hne {z : Option (ULift.{u} (Fin (M.arity * N.arity)))}
      (hz : (smashFunctor.map (CategoryTheory.Prod.mkHom f g)).toFun z = some (smashPair (a, b))) :
      ∃ i j, z = some (smashPair (i, j)) ∧ f.toFun (some i) = some a ∧ g.toFun (some j) = some b := by
    cases z with
    | none =>
      exact absurd ((smashFunctor.map (CategoryTheory.Prod.mkHom f g)).map_point.symm.trans hz)
        (Option.some_ne_none _).symm
    | some k =>
      obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective k
      have hz' := (smashFunctor_map_pair f g i j).symm.trans hz
      obtain ⟨a', ha, h'⟩ := Option.bind_eq_some_iff.mp hz'
      obtain ⟨b', hb, he⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (smashPair.injective he)
      exact ⟨i, j, rfl, ha, hb⟩
  obtain ⟨i₁, j₁, rfl, hf₁, hg₁⟩ := hne hx
  obtain ⟨i₂, j₂, rfl, hf₂, hg₂⟩ := hne hy
  rw [Option.some.inj (hf a _ _ hf₁ hf₂), Option.some.inj (hg b _ _ hg₁ hg₂)]

end FinitePointed

namespace Operad

/-! ### The restricted smash functor on `𝔼₀` -/

/-- The smash functor restricted to the wide subcategory of morphisms with at most one preimage
for each ordinary element. -/
def pointedSmashFunctor :
    (WideSubcategory atMostOnePreimage.{u} × WideSubcategory atMostOnePreimage.{u}) ⥤
      WideSubcategory atMostOnePreimage.{u} where
  obj X := ⟨smashFunctor.obj (X.1.obj, X.2.obj)⟩
  map f := ⟨smashFunctor.map (CategoryTheory.Prod.mkHom f.1.hom f.2.hom),
    FinitePointed.atMostOnePreimage_smash f.1.property f.2.property⟩
  map_id X := WideSubcategory.hom_ext _ (smashFunctor.map_id (X.1.obj, X.2.obj))
  map_comp f g := WideSubcategory.hom_ext _
    (smashFunctor.map_comp (CategoryTheory.Prod.mkHom f.1.hom f.2.hom)
      (CategoryTheory.Prod.mkHom g.1.hom g.2.hom))

/-- The base map `𝔼₀ ⊗ 𝔼₀ ⟶ N(Fin∗)` induced by the smash functor. -/
noncomputable abbrev pointedSmashBase :
    nerve (WideSubcategory atMostOnePreimage.{u}) ⊗
      nerve (WideSubcategory atMostOnePreimage.{u}) ⟶ FinitePointed.nerve.{u} :=
  (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}) ⊗ₘ
    nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) ≫
    nerveProdComparison _ _ ≫ nerveMap smashFunctor.{u}

/-- The smash map `𝔼₀ ⊗ 𝔼₀ ⟶ 𝔼₀`. -/
noncomputable def pointedOperadSmash :
    nerve (WideSubcategory atMostOnePreimage.{u}) ⊗
      nerve (WideSubcategory atMostOnePreimage.{u}) ⟶
      nerve (WideSubcategory atMostOnePreimage.{u}) :=
  nerveProdComparison _ _ ≫ nerveMap pointedSmashFunctor.{u}

/-- A bifunctor `𝔼₀ ⊗ 𝔼₀ ⟶ X` over the smash product. -/
def IsPointedBifunctor {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
    (G : nerve (WideSubcategory atMostOnePreimage.{u}) ⊗
      nerve (WideSubcategory atMostOnePreimage.{u}) ⟶ X) : Prop :=
  G ≫ q = pointedSmashBase ∧
    ∀ α β : (Δ[1] : SSet.{u}) ⟶ nerve (WideSubcategory atMostOnePreimage.{u}),
      IsInertEdge (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) α →
      IsInertEdge (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) β →
      IsInertEdge q (lift α β ≫ G)

/-! ### Auxiliary lemmas on `nerveProdComparison` and `WideSubcategory atMostOnePreimage` -/

private abbrev PointedArity : Type u := WideSubcategory atMostOnePreimage.{u}

private abbrev pointedArityObj (n : ℕ) : PointedArity.{u} := ⟨FinitePointed.obj n⟩

private abbrev pointedIncl : nerve PointedArity.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})

private instance : Mono pointedIncl.{u} :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M N h ↦ by
    cases M; cases N; exact congrArg _ h

private theorem nerveMap_comp {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A ⥤ B) (G : B ⥤ C) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := by
  ext n x
  rfl

private theorem nerveMap_id (A : Type u) [SmallCategory A] : nerveMap (𝟭 A) = 𝟙 (nerve A) := by
  ext n x
  rfl

/-- Naturality of `nerveProdComparison`. -/
private theorem nerveProdComparison_naturality {A B C D : Type u} [SmallCategory A]
    [SmallCategory B] [SmallCategory C] [SmallCategory D] (F : A ⥤ C) (G : B ⥤ D) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ nerveProdComparison C D =
      nerveProdComparison A B ≫ nerveMap (F.prod G) := by
  ext n ⟨x, y⟩
  change (nerveProdComparison C D).app n ((nerveMap F).app n x, (nerveMap G).app n y) =
    (nerveMap (F.prod G)).app n ((nerveProdComparison A B).app n (x, y))
  erw [nerveProdComparison_app, nerveProdComparison_app]
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- `nerveProdComparison` is an isomorphism of simplicial sets. -/
private noncomputable def nerveProdComparisonIso (C E : Type u) [SmallCategory C]
    [SmallCategory E] : nerve C ⊗ nerve E ≅ nerve (C × E) where
  hom := nerveProdComparison C E
  inv := lift (nerveMap (CategoryTheory.Prod.fst C E)) (nerveMap (CategoryTheory.Prod.snd C E))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      ext n ⟨x, y⟩
      change (nerveMap (CategoryTheory.Prod.fst C E)).app n
        ((nerveProdComparison C E).app n (x, y)) = x
      erw [nerveProdComparison_app]
      exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      ext n ⟨x, y⟩
      change (nerveMap (CategoryTheory.Prod.snd C E)).app n
        ((nerveProdComparison C E).app n (x, y)) = y
      erw [nerveProdComparison_app]
      exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := by
    ext n z
    change (nerveProdComparison C E).app n
      ((nerveMap (CategoryTheory.Prod.fst C E)).app n z,
       (nerveMap (CategoryTheory.Prod.snd C E)).app n z) = z
    erw [nerveProdComparison_app]
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- `nerveProdComparison` sends a pair of nerve edges to the nerve edge of the pair. -/
private theorem lift_nerveEdge_comp_nerveProdComparison {C E : Type u} [SmallCategory C]
    [SmallCategory E] {a b : C} {c d : E} (f : a ⟶ b) (g : c ⟶ d) :
    lift (nerveEdge f) (nerveEdge g) ≫ nerveProdComparison C E =
      nerveEdge (CategoryTheory.Prod.mkHom f g) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveProdComparison_app]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change CategoryTheory.Prod.mkHom f g = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f g ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem hom_ext_toFun {M N : PointedArity.{u}} {f g : M ⟶ N}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g :=
  WideSubcategory.hom_ext _ (Pointed.Hom.ext (funext h))

private theorem eq_none_of_arity_zero
    (x : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity))) : x = none :=
  x.casesOn rfl fun i ↦ i.down.elim0

private theorem hom_ext_zero {N : PointedArity.{u}} (f g : N ⟶ pointedArityObj 0) : f = g :=
  hom_ext_toFun fun _ ↦ (eq_none_of_arity_zero _).trans (eq_none_of_arity_zero _).symm

/-- Every edge of `𝔼₀` over an inert morphism is an inert edge of `𝔼₀`. -/
private theorem isInertEdge_pointedIncl_of_isInert {M N : PointedArity.{u}} (f : M ⟶ N)
    (hf : IsInert f.hom) : IsInertEdge pointedIncl (nerveEdge f) := by
  have hE := isInfinityOperad_atMostOnePreimage.{u}
  obtain ⟨K, e, he⟩ := hE.1 _ _ f.hom hf (nerveVertex M) (ComposableArrows.ext₀ rfl)
  have h₁ : SSet.yonedaEquiv.symm e.edge = nerveEdge f := by
    rw [← cancel_mono pointedIncl, nerveEdge_comp_nerveMap]
    exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 he.1
  exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap _ _, hf⟩, h₁ ▸ he.2⟩

/-- `pointedOperadSmash` lies over `pointedSmashBase`. -/
theorem pointedOperadSmash_comp_incl :
    pointedOperadSmash.{u} ≫
      nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}) = pointedSmashBase := by
  unfold pointedOperadSmash pointedSmashBase
  rw [Category.assoc, ← nerveMap_comp,
    show pointedSmashFunctor.{u} ⋙ wideSubcategoryInclusion atMostOnePreimage.{u} =
      (wideSubcategoryInclusion atMostOnePreimage.{u}).prod
        (wideSubcategoryInclusion atMostOnePreimage.{u}) ⋙ smashFunctor from rfl,
    nerveMap_comp, ← Category.assoc, ← nerveProdComparison_naturality]
  rfl

/-- `pointedOperadSmash` is a bifunctor of ∞-operads. -/
theorem isPointedBifunctor_pointedOperadSmash :
    IsPointedBifunctor (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))
      pointedOperadSmash := by
  refine ⟨pointedOperadSmash_comp_incl, fun α β hα hβ ↦ ?_⟩
  obtain ⟨a, ha⟩ := SSet.yonedaEquiv.symm.surjective α
  obtain ⟨b, hb⟩ := SSet.yonedaEquiv.symm.surjective β
  obtain ⟨f, hf⟩ : ∃ f : (a.obj 0) ⟶ (a.obj 1), nerveEdge f = α :=
    ⟨a.hom, (congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_hom a)).trans ha⟩
  obtain ⟨g, hg⟩ : ∃ g : (b.obj 0) ⟶ (b.obj 1), nerveEdge g = β :=
    ⟨b.hom, (congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_hom b)).trans hb⟩
  subst hf hg
  have hf' : IsInert f.hom := by
    obtain ⟨⟨M, N, u, hu, hui⟩, -⟩ := hα
    have h₁ : nerveEdge u = nerveEdge f.hom := hu.symm.trans (nerveEdge_comp_nerveMap _ _)
    have h₂ : Arrow.mk u = Arrow.mk f.hom :=
      ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h₁)
    have key (arr : Arrow FinitePointed.{u}) (h : Arrow.mk u = arr) : IsInert arr.hom := h ▸ hui
    exact key _ h₂
  have hg' : IsInert g.hom := by
    obtain ⟨⟨M, N, v, hv, hvi⟩, -⟩ := hβ
    have h₁ : nerveEdge v = nerveEdge g.hom := hv.symm.trans (nerveEdge_comp_nerveMap _ _)
    have h₂ : Arrow.mk v = Arrow.mk g.hom :=
      ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h₁)
    have key (arr : Arrow FinitePointed.{u}) (h : Arrow.mk v = arr) : IsInert arr.hom := h ▸ hvi
    exact key _ h₂
  rw [pointedOperadSmash, ← Category.assoc, lift_nerveEdge_comp_nerveProdComparison,
    nerveEdge_comp_nerveMap]
  refine isInertEdge_pointedIncl_of_isInert _ ?_
  exact isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
    (fun f g i j ↦ by
      change (𝟙 _ ≫ smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ 𝟙 _).toFun _ = _
      rw [Category.id_comp, Category.comp_id]
      exact smashFunctor_map_pair f g i j) f.hom g.hom hf' hg'

/-! ### Morphisms to `⟨0⟩` and `⟨1⟩` in `PointedArity` -/

/-- The unique arrow `⟨0⟩ ⟶ ⟨1⟩` in `PointedArity`. -/
private def pointedArrow : pointedArityObj.{u} 0 ⟶ pointedArityObj 1 :=
  ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩

/-- The arrow `⟨0⟩ ⟶ ⟨1⟩` as a functor from `ULift (Fin 2)`. -/
private abbrev arrowFunctor : ULift.{u} (Fin 2) ⥤ PointedArity.{u} :=
  ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ pointedArrow.{u}

private abbrev legTarget (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    ULift.{u} (Fin 2) :=
  match j with
  | none => ⟨0⟩
  | some _ => ⟨1⟩

private def leg (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    N ⟶ arrowFunctor.obj (legTarget N j) :=
  match j with
  | none => ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩
  | some i => ⟨ρ N.obj i, fun k _ _ hx hy ↦ (FinitePointed.isInert_ρ N.obj i k).unique hx hy⟩

private theorem isInert_leg (N : PointedArity.{u}) (j) : IsInert (leg N j).hom := by
  rcases j with _ | i
  · exact fun i ↦ i.down.elim0
  · exact FinitePointed.isInert_ρ N.obj i

private theorem leg_none_comp_toFun {N M : PointedArity.{u}}
    (k : arrowFunctor.obj (legTarget N none) ⟶ M) (x) :
    (leg N none ≫ k).hom.toFun x = none :=
  k.hom.map_point

private theorem existsUnique_leg_comp (N : PointedArity.{u})
    (d : ULift.{u} (Fin 2)) (g : N ⟶ arrowFunctor.obj d) :
    ∃! y : Σ j, (legTarget N j ⟶ d), leg N y.1 ≫ arrowFunctor.map y.2 = g := by
  obtain ⟨d⟩ := d
  fin_cases d
  · refine ⟨⟨none, 𝟙 _⟩, hom_ext_zero _ _, ?_⟩
    rintro ⟨_ | i, h⟩ -
    · rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.down.down) (by decide)
  · have hsome (i) (h : legTarget N (some i) ⟶ ⟨1⟩) :
        leg N (some i) ≫ arrowFunctor.map h = leg N (some i) := by
      rw [Subsingleton.elim h (𝟙 _)]
      exact (congrArg (_ ≫ ·) (arrowFunctor.map_id _)).trans (Category.comp_id _)
    by_cases hg : ∃ i, g.hom.toFun (some i) = some ⟨(0 : Fin 1)⟩
    · obtain ⟨i, hi⟩ := hg
      have hg' : leg N (some i) = g := hom_ext_toFun fun x ↦ Option.ext fun a ↦ by
        obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
        refine (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ x).trans ⟨?_, fun hx ↦ ?_⟩
        · rintro rfl
          exact hi
        · exact g.property _ _ _ hx hi
      refine ⟨⟨some i, 𝟙 _⟩, (hsome i _).trans hg', ?_⟩
      rintro ⟨_ | j, h⟩ hj
      · exact absurd ((leg_none_comp_toFun _ (some i)).symm.trans
          ((congrArg (fun k ↦ k.hom.toFun (some i)) hj).trans hi)) (Option.some_ne_none _).symm
      · have h₁ : leg N (some j) = leg N (some i) := (hsome j h).symm.trans (hj.trans hg'.symm)
        have h₂ : (ρ N.obj i).toFun (some j) = some ⟨0⟩ :=
          (congrArg (fun k ↦ k.hom.toFun (some j)) h₁).symm.trans
            ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)
        obtain rfl : j = i :=
          Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ _).1 h₂)
        exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
    · refine ⟨⟨none, ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩⟩, hom_ext_toFun fun x ↦ ?_, ?_⟩
      · refine (leg_none_comp_toFun _ x).trans (Eq.symm ?_)
        rcases x with _ | i
        · exact g.hom.map_point
        · refine Option.eq_none_iff_forall_ne_some.2 fun a ha ↦ hg ⟨i, ha.trans ?_⟩
          exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
      · rintro ⟨_ | j, h⟩ hj
        · exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
        · exact absurd ⟨j, (congrArg (fun k ↦ k.hom.toFun (some j))
            ((hsome j h).symm.trans hj)).symm.trans
              ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)⟩ hg

private theorem exists_leg_comp_eq_id (d : ULift.{u} (Fin 2)) :
    ∃ (j : _) (g : legTarget (arrowFunctor.obj d) j ⟶ d), IsIso g ∧
      leg _ j ≫ arrowFunctor.map g = 𝟙 _ := by
  obtain ⟨d⟩ := d
  fin_cases d
  · exact ⟨none, 𝟙 _, inferInstance, hom_ext_zero _ _⟩
  · refine ⟨some ⟨(0 : Fin 1)⟩, 𝟙 _, inferInstance, ?_⟩
    refine (congrArg (_ ≫ ·) (arrowFunctor.map_id _)).trans ((Category.comp_id _).trans ?_)
    refine hom_ext_toFun fun x ↦ Option.ext fun a ↦ ?_
    obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj 1)) ⟨0⟩ _ x

/-! ### Smash legs on `PointedArity × PointedArity` -/

private def pointedBaseFunctor : (PointedArity.{u} × PointedArity.{u}) ⥤ FinitePointed.{u} where
  obj P := FinitePointed.obj (P.1.obj.arity * P.2.obj.arity)
  map f := smashFunctor.map (CategoryTheory.Prod.mkHom f.1.hom f.2.hom)
  map_id X := smashFunctor.map_id (X.1.obj, X.2.obj)
  map_comp f g := smashFunctor.map_comp (CategoryTheory.Prod.mkHom f.1.hom f.2.hom)
    (CategoryTheory.Prod.mkHom g.1.hom g.2.hom)

private theorem pointedBaseFunctor_eq :
    pointedBaseFunctor.{u} =
      ((wideSubcategoryInclusion atMostOnePreimage.{u}).prod
        (wideSubcategoryInclusion atMostOnePreimage.{u})) ⋙ smashFunctor.{u} :=
  rfl

private abbrev pairLeg (P : PointedArity.{u} × PointedArity.{u})
    (j : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity))) :
    P ⟶ (arrowFunctor.prod arrowFunctor).obj (legTarget P.1 j.1, legTarget P.2 j.2) :=
  CategoryTheory.Prod.mkHom (leg P.1 j.1) (leg P.2 j.2)

private theorem isInert_pointedBaseFunctor_pairLeg (P : PointedArity.{u} × PointedArity.{u}) (j) :
    IsInert (pointedBaseFunctor.map (pairLeg P j)) :=
  isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
    (fun f g a b ↦ by
      change (𝟙 _ ≫ smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ 𝟙 _).toFun _ = _
      rw [Category.id_comp, Category.comp_id]
      exact smashFunctor_map_pair f g a b) (leg P.1 j.1).hom (leg P.2 j.2).hom
    (isInert_leg P.1 j.1) (isInert_leg P.2 j.2)

/-- The smash of `ρ M i₁` and `ρ N i₂` is `ρ (M ∧ N) (smashPair (i₁, i₂))`. -/
private theorem pointedBaseFunctor_pairLeg_some (P : PointedArity.{u} × PointedArity.{u})
    (i₁ : ULift.{u} (Fin P.1.obj.arity)) (i₂ : ULift.{u} (Fin P.2.obj.arity)) :
    pointedBaseFunctor.map (pairLeg P (some i₁, some i₂)) =
      ρ (pointedBaseFunctor.obj P) (smashPair (i₁, i₂)) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  | some k =>
    obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective k
    change (smashFunctor.map (CategoryTheory.Prod.mkHom (ρ P.1.obj i₁) (ρ P.2.obj i₂))).toFun
      (some (smashPair (a, b))) = _
    rw [smashFunctor_map_pair]
    change ((if some a = some i₁ then some ⟨(0 : Fin 1)⟩ else none).bind fun x ↦
      (if some b = some i₂ then some ⟨(0 : Fin 1)⟩ else none).map fun y ↦
        smashPair (x, y)) = if some (smashPair (a, b)) = some (smashPair (i₁, i₂))
      then some ⟨(0 : Fin 1)⟩ else none
    by_cases ha : a = i₁ <;> by_cases hb : b = i₂
    · subst ha hb
      simp only [↓reduceIte, Option.bind_some, Option.map_some]
      exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
    · simp only [ha, hb, Option.some.injEq, ↓reduceIte, Option.bind_some, Option.map_none]
      exact (ite_eq_right_iff.2 fun h ↦ absurd (Prod.mk.inj (smashPair.injective h)).2 hb).symm
    · simp only [ha, Option.some.injEq, ↓reduceIte, Option.bind_none]
      exact (ite_eq_right_iff.2 fun h ↦ absurd (Prod.mk.inj (smashPair.injective h)).1 ha).symm
    · simp only [ha, Option.some.injEq, ↓reduceIte, Option.bind_none]
      exact (ite_eq_right_iff.2 fun h ↦ absurd (Prod.mk.inj (smashPair.injective h)).1 ha).symm

/-- The ordinary elements of the targets of `pairLeg P j` correspond bijectively to the ordinary
elements of `P.1 ∧ P.2`. -/
private def pairLegEquiv (P : PointedArity.{u} × PointedArity.{u}) :
    (Σ j : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity)),
      ULift.{u} (Fin (pointedBaseFunctor.obj
        ((arrowFunctor.prod arrowFunctor).obj (legTarget P.1 j.1, legTarget P.2 j.2))).arity)) ≃
      ULift.{u} (Fin (pointedBaseFunctor.obj P).arity) where
  toFun
    | ⟨(none, none), i⟩ => (show Fin 0 from i.down).elim0
    | ⟨(none, some _), i⟩ => (show Fin 0 from i.down).elim0
    | ⟨(some _, none), i⟩ => (show Fin 0 from i.down).elim0
    | ⟨(some i₁, some i₂), _⟩ => smashPair (i₁, i₂)
  invFun k := ⟨(some (smashPair.symm k).1, some (smashPair.symm k).2), ⟨(0 : Fin 1)⟩⟩
  left_inv := by
    rintro ⟨⟨_ | i₁, _ | i₂⟩, k⟩
    · exact (show Fin 0 from k.down).elim0
    · exact (show Fin 0 from k.down).elim0
    · exact (show Fin 0 from k.down).elim0
    · refine Sigma.ext ?_ (heq_of_eq (ULift.down_injective
        (Subsingleton.elim (α := Fin 1) _ _)))
      simp [smashPair.symm_apply_apply]
  right_inv k := by
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := smashPair.surjective k
    simp only [smashPair.symm_apply_apply]
    rfl

private theorem pointedBaseFunctor_pairLeg_equiv (P : PointedArity.{u} × PointedArity.{u}) (s) :
    (pointedBaseFunctor.map (pairLeg P s.1)).toFun (some (pairLegEquiv P s)) = some s.2 := by
  obtain ⟨⟨_ | i₁, _ | i₂⟩, k⟩ := s
  · exact (show Fin 0 from k.down).elim0
  · exact (show Fin 0 from k.down).elim0
  · exact (show Fin 0 from k.down).elim0
  · rw [pointedBaseFunctor_pairLeg_some]
    exact (comp_ρ_toFun_eq_some_iff (𝟙 _) (smashPair (i₁, i₂)) k _).2 rfl

private theorem existsUnique_pairLeg_comp (P : PointedArity.{u} × PointedArity.{u})
    (d : ULift.{u} (Fin 2) × ULift.{u} (Fin 2))
    (g : P ⟶ (arrowFunctor.prod arrowFunctor).obj d) :
    ∃! y : Σ j : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity)),
      ((legTarget P.1 j.1, legTarget P.2 j.2) ⟶ d),
      pairLeg P y.1 ≫ (arrowFunctor.prod arrowFunctor).map y.2 = g := by
  obtain ⟨⟨j₁, h₁⟩, hh₁, hu₁⟩ := existsUnique_leg_comp P.1 d.1 g.1
  obtain ⟨⟨j₂, h₂⟩, hh₂, hu₂⟩ := existsUnique_leg_comp P.2 d.2 g.2
  refine ⟨⟨(j₁, j₂), (h₁, h₂)⟩, Prod.ext hh₁ hh₂, ?_⟩
  rintro ⟨⟨j₁', j₂'⟩, ⟨h₁', h₂'⟩⟩ h
  have e₁ := hu₁ ⟨j₁', h₁'⟩ (congrArg Prod.fst h)
  have e₂ := hu₂ ⟨j₂', h₂'⟩ (congrArg Prod.snd h)
  cases e₁
  cases e₂
  rfl

private theorem exists_pairLeg_comp_eq_id (d : ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) :
    ∃ (j : _) (g : (legTarget ((arrowFunctor.prod arrowFunctor).obj d).1 j.1,
        legTarget ((arrowFunctor.prod arrowFunctor).obj d).2 j.2) ⟶ d),
      IsIso g ∧ pairLeg _ j ≫ (arrowFunctor.prod arrowFunctor).map g = 𝟙 _ := by
  obtain ⟨j₁, g₁, hg₁, h₁⟩ := exists_leg_comp_eq_id d.1
  obtain ⟨j₂, g₂, hg₂, h₂⟩ := exists_leg_comp_eq_id d.2
  exact ⟨(j₁, j₂), (g₁, g₂), ⟨⟨(inv g₁, inv g₂), Prod.ext (IsIso.hom_inv_id g₁)
    (IsIso.hom_inv_id g₂), Prod.ext (IsIso.inv_hom_id g₁) (IsIso.inv_hom_id g₂)⟩⟩,
    Prod.ext h₁ h₂⟩

/-! ### General facts about ∞-operads -/

section OperadHelpers

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

/-- Every ∞-operad structure map is a categorical fibration. -/
private theorem categoricalFibrations_of_isInfinityOperad (hq : IsInfinityOperad q) :
    categoricalFibrations q := by
  have sq : IsPullback (𝟙 X) q q (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨-, -, ⟨-, hfib⟩, -⟩ := hq.of_isPullback_nerve sq isInfinityOperad_id
  exact (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hfib

/-- Every edge of an ∞-operad lying over `𝟙 ⟨0⟩` is an equivalence edge. -/
private theorem isEquivalenceEdge_of_edgeOver_zero (hq : IsInfinityOperad q)
    {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : e ≫ q = nerveEdge (𝟙 (FinitePointed.obj.{u} 0))) :
    IsEquivalenceEdge e := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let d := Edge.mk' e
  have hd : EdgeOver q d (𝟙 (FinitePointed.obj 0)) :=
    (symm_edge_comp_eq_nerveEdge_iff d (𝟙 _)).1 he
  obtain ⟨k, hk, -, -, huniq⟩ := IsDirectSum.exists_invStruct hq.2.1
    (N := FinitePointed.obj 0) (z := fun i ↦ i.down.elim0) (s := X.δ 1 e) (s' := X.δ 0 e)
    (e := fun i ↦ i.down.elim0) (e' := fun i ↦ i.down.elim0)
    ⟨hd.source, fun i ↦ i.down.elim0⟩ ⟨hd.target, fun i ↦ i.down.elim0⟩
  obtain ⟨τ⟩ := huniq d (fun i ↦ i.down.elim0)
  have hmk : HomotopyCategory.homMk d = HomotopyCategory.homMk k := by
    rw [← HomotopyCategory.homMk_comp_homMk τ, HomotopyCategory.homMk_id, Category.comp_id]
  have : IsIso (HomotopyCategory.homMk k) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk
  have : IsIso (HomotopyCategory.homMk d) := hmk ▸ this
  exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff d).2 this

/-- An edge of the pullback of `q` along a map to `N(Fin∗)` over an inert morphism is cocartesian
with respect to the pullback projection if and only if its image in `X` is `q`-cocartesian. -/
private theorem isCocartesianEdge_pullback_iff {B T : SSet.{u}} [B.Quasicategory]
    {k : T ⟶ X} {t : T ⟶ B} {b : B ⟶ FinitePointed.nerve.{u}} (sq : IsPullback k t q b)
    (hq : IsInfinityOperad q) {e : (Δ[1] : SSet.{u}) ⟶ T}
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (he : e ≫ t ≫ b = nerveEdge f) :
    IsCocartesianEdge t e ↔ IsCocartesianEdge q (e ≫ k) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  have : T.Quasicategory := quasicategory_of_innerFibration t
  refine ⟨fun ht ↦ ?_, fun hq' ↦ HigherToposTheory.isCocartesianEdge_of_isPullback sq e hq'⟩
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let d := Edge.mk' e
  have hd : EdgeOver q (d.map k) f := by
    refine (symm_edge_comp_eq_nerveEdge_iff (d.map k) f).1 ?_
    change SSet.yonedaEquiv.symm (k.app (op ⦋1⦌) e) ≫ q = nerveEdge f
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, sq.w, ← Category.assoc]
    exact he
  obtain ⟨y', c, hc₁, hc₂⟩ := hq.1 M N f hf (k.app (op ⦋0⦌) (T.δ 1 e)) hd.source
  have hcomp : q.app (op ⦋1⦌) c.edge = b.app (op ⦋1⦌) (t.app (op ⦋1⦌) d.edge) := by
    have h₁ : q.app (op ⦋1⦌) (k.app (op ⦋1⦌) d.edge) = b.app (op ⦋1⦌) (t.app (op ⦋1⦌) d.edge) :=
      ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌)) d.edge
    exact hc₁.trans (hd.symm.trans h₁)
  rw [SSet.yonedaEquiv_symm_comp]
  exact isCocartesianEdge_map_of_isPullback sq d ht c hc₂ hcomp

end OperadHelpers

/-! ### Step 1: Restriction of `𝔼₀`-algebras along `α : ⟨0⟩ ⟶ ⟨1⟩` -/

section RestrictionAlgebras

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

/-- For any ∞-operad `q : X ⟶ N(Fin∗)`, restriction of `𝔼₀`-algebras along the arrow
`pointedArrow : ⟨0⟩ ⟶ ⟨1⟩` is a categorical equivalence. -/
private theorem categoricalEquivalences_restriction_pointedAlgebras (hq : IsInfinityOperad q)
    {R₁ : (algebraSubcomplex pointedIncl q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (nerveEdge pointedArrow ≫ pointedIncl)) (Over.mk q)}
    (hR₁ : R₁ ≫ pullback.fst ((ihom _).map q)
        (functionSpaceDiagramPoint (nerveEdge pointedArrow ≫ pointedIncl)) =
      (algebraSubcomplex pointedIncl q).ι ≫
        pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint pointedIncl) ≫
          (pre (nerveEdge pointedArrow)).app X) :
    categoricalEquivalences R₁ := by
  let sq := IsPullback.of_hasPullback q pointedIncl
  obtain ⟨hT, h₁, h₂, h₃⟩ := hq.of_isPullback_nerve sq isInfinityOperad_atMostOnePreimage
  obtain ⟨e, he⟩ := exists_algebraSubcomplex_iso_of_isPullback_nerve sq h₃
  obtain ⟨R, hR, hR'⟩ := exists_trivialKanFibrations_pointedAlgebras h₁ h₂ pointedArrow
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveEdge pointedArrow) rfl
  have heq : R₁ = e.hom ≫ R ≫ c.hom := by
    refine overMappingSpace_hom_ext (hR₁.trans (Eq.symm ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (R ≫ ·) hc).trans (Category.assoc _ _ _).symm))).trans ?_)
    refine (congrArg (e.hom ≫ ·) ((congrArg (· ≫ _) hR).trans ((Category.assoc _ _ _).trans
      (congrArg (mapsOverInclusion _ _ _ ≫ ·)
        ((pre (nerveEdge pointedArrow)).naturality (pullback.fst q pointedIncl)).symm)))).trans ?_
    refine ((congrArg (e.hom ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he))).trans ?_
    exact Category.assoc _ _ _
  rw [heq]
  have hR_eq : categoricalEquivalences R := categoricalEquivalence_of_rlp_monomorphisms
    (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ hR')
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hR_eq (categoricalEquivalences.of_isIso _))

end RestrictionAlgebras

/-! ### Step 2: Restriction of bifunctors `𝔼₀ ⊗ 𝔼₀ ⟶ X` along `α × α` -/

section RestrictionBifunctors

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

private theorem isRelativeLimitDiagram_of_pairLeg (hq : IsInfinityOperad q)
    {T : SSet.{u}} {k : T ⟶ X} {t : T ⟶ nerve (PointedArity.{u} × PointedArity.{u})}
    (sq : IsPullback k t q (nerveMap pointedBaseFunctor))
    (P : PointedArity.{u} × PointedArity.{u})
    (c : simplicialLeftCone (nerve (Discrete
      (Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity))))) ⟶ T)
    (hc : ∀ j, (discreteConeLeg j ≫ c) ≫ t = nerveEdge (pairLeg P j))
    (hc' : ∀ j, IsCocartesianEdge (t ≫ 𝟙 _) (discreteConeLeg j ≫ c)) :
    IsRelativeLimitDiagram t c := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine isRelativeLimitDiagram_of_isPullback sq ?_
  let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c ≫ k)
  have hx : simplicialLeftConePoint.app _ ≫ c ≫ k = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hg (j) : (discreteConeLeg j ≫ c ≫ k) ≫ q =
      nerveEdge (pointedBaseFunctor.map (pairLeg P j)) := by
    simp only [Category.assoc]
    rw [sq.w, ← Category.assoc, ← Category.assoc, hc j, nerveEdge_comp_nerveMap]
  have hcoc (j) : IsCocartesianEdge q (discreteConeLeg j ≫ c ≫ k) := by
    rw [← Category.assoc]
    refine (isCocartesianEdge_pullback_iff sq hq (isInert_pointedBaseFunctor_pairLeg P j) ?_).1 ?_
    · rw [← Category.assoc, hc j, nerveEdge_comp_nerveMap]
    · simpa only [Category.comp_id] using hc' j
  refine isRelativeLimitDiagram_of_isInertEdge hq.1 hq.2.1 (pairLegEquiv P)
    (g := fun j ↦ pointedBaseFunctor.map (pairLeg P j))
    (pointedBaseFunctor_pairLeg_equiv P) (N := pointedBaseFunctor.obj P) (x := x) ?_ hx
    (fun j ↦ ⟨⟨_, _, _, hg j, isInert_pointedBaseFunctor_pairLeg P j⟩, hcoc j⟩) hg
  have h₀ : stdSimplex.δ 1 ≫ discreteConeLeg (none, none) ≫ c ≫ k = SSet.const x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c ≫ k) (δ_one_discreteConeLeg _)).trans hx)
  have h₁ := congrArg (stdSimplex.δ 1 ≫ ·) (hg (none, none))
  rw [δ_one_nerveEdge, ← Category.assoc, h₀, SSet.const_comp] at h₁
  exact const_vertex_injective h₁

private theorem exists_edges_over_pairLeg (hq : IsInfinityOperad q)
    {T : SSet.{u}} {k : T ⟶ X} {t : T ⟶ nerve (PointedArity.{u} × PointedArity.{u})}
    (sq : IsPullback k t q (nerveMap pointedBaseFunctor))
    (P : PointedArity.{u} × PointedArity.{u})
    (z : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity)) → T _⦋0⦌)
    (hz : ∀ j, t.app (op ⦋0⦌) (z j) =
      nerveVertex ((arrowFunctor.prod arrowFunctor).obj (legTarget P.1 j.1, legTarget P.2 j.2))) :
    ∃ (w : T _⦋0⦌)
      (g : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity)) →
        ((Δ[1] : SSet.{u}) ⟶ T)),
      t.app (op ⦋0⦌) w = nerveVertex P ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧ stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ t = nerveEdge (pairLeg P j) ∧ IsCocartesianEdge (t ≫ 𝟙 _) (g j) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hz' (j) : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (z j)) =
      ComposableArrows.mk₀ (pointedBaseFunctor.obj
        ((arrowFunctor.prod arrowFunctor).obj (legTarget P.1 j.1, legTarget P.2 j.2))) := by
    have h₁ : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (z j)) =
        (nerveMap pointedBaseFunctor).app (op ⦋0⦌) (t.app (op ⦋0⦌) (z j)) :=
      ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) (z j)
    exact h₁.trans ((congrArg ((nerveMap pointedBaseFunctor).app (op ⦋0⦌)) (hz j)).trans
      (ComposableArrows.ext₀ rfl))
  obtain ⟨w', e, hw', he⟩ := hq.2.2 (pointedBaseFunctor.obj P)
    (fun s ↦ k.app (op ⦋0⦌) (z (some (smashPair.symm s).1, some (smashPair.symm s).2)))
    fun s ↦ hz' (some (smashPair.symm s).1, some (smashPair.symm s).2)
  have hzero (j : Option (ULift.{u} (Fin P.1.obj.arity)) × Option (ULift.{u} (Fin P.2.obj.arity)))
      (hj : pointedBaseFunctor.obj ((arrowFunctor.prod arrowFunctor).obj
        (legTarget P.1 j.1, legTarget P.2 j.2)) = FinitePointed.obj 0) :
      ∃ d : Edge w' (k.app (op ⦋0⦌) (z j)),
        IsCocartesianLift q d (pointedBaseFunctor.map (pairLeg P j)) := by
    obtain ⟨y, d₀, hd₀⟩ := hq.1 _ _ (pointedBaseFunctor.map (pairLeg P j))
      (isInert_pointedBaseFunctor_pairLeg P j) w' hw'
    obtain ⟨u, hu, hu₁, -, -⟩ := IsDirectSum.exists_invStruct (p := q) hq.2.1
      (N := FinitePointed.obj 0) (z := fun i ↦ (show Fin 0 from i.down).elim0)
      (s := y) (s' := k.app (op ⦋0⦌) (z j))
      (e := fun i ↦ (show Fin 0 from i.down).elim0)
      (e' := fun i ↦ (show Fin 0 from i.down).elim0)
      ⟨hd₀.1.target.trans (congrArg ComposableArrows.mk₀ hj), fun i ↦ (show Fin 0 from i.down).elim0⟩
      ⟨(hz' j).trans (congrArg ComposableArrows.mk₀ hj), fun i ↦ (show Fin 0 from i.down).elim0⟩
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct u).2 hu
    obtain ⟨d', ⟨τ⟩⟩ := exists_compStruct d₀ u
    have hcomp : EdgeOver q d' (pointedBaseFunctor.map (pairLeg P j)) := by
      have h₁ := hd₀.1.comp τ (hj ▸ hu₁ : EdgeOver q u (𝟙 _))
      rwa [Category.comp_id] at h₁
    exact ⟨d', hcomp,
      (isCocartesianEdge_iff_of_compStruct τ hd₀.2).1 (isCocartesianEdge_of_isIso_homMk q u)⟩
  have key (j) : ∃ d : Edge w' (k.app (op ⦋0⦌) (z j)),
      IsCocartesianLift q d (pointedBaseFunctor.map (pairLeg P j)) := by
    rcases j with ⟨_ | i₁, _ | i₂⟩
    · exact hzero (none, none) rfl
    · exact hzero (none, some i₂) rfl
    · exact hzero (some i₁, none) rfl
    · have hs : (smashPair.symm (smashPair (i₁, i₂))) = (i₁, i₂) := Equiv.symm_apply_apply _ _
      let d : Edge w' (k.app (op ⦋0⦌) (z (some i₁, some i₂))) :=
        (e (smashPair (i₁, i₂))).ofEq rfl (by rw [hs])
      have hd : IsCocartesianLift q d (ρ (pointedBaseFunctor.obj P) (smashPair (i₁, i₂))) :=
        ⟨(he (smashPair (i₁, i₂))).1, (he (smashPair (i₁, i₂))).2⟩
      exact ⟨d, (pointedBaseFunctor_pairLeg_some P i₁ i₂).symm ▸ hd⟩
  choose d hd using key
  have hw_sq : (SSet.const w' : (Δ[0] : SSet.{u}) ⟶ X) ≫ q =
      (SSet.const (nerveVertex P) : (Δ[0] : SSet.{u}) ⟶ _) ≫ nerveMap pointedBaseFunctor := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hw'.trans (ComposableArrows.ext₀ rfl))
  let w : T _⦋0⦌ := SSet.yonedaEquiv
    (sq.lift (SSet.const w' : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const (nerveVertex P)) hw_sq)
  have hwk : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ T) ≫ k = SSet.const w' := by
    rw [show (SSet.const w : (Δ[0] : SSet.{u}) ⟶ T) =
        sq.lift (SSet.const w' : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const (nerveVertex P)) hw_sq from
      (SSet.yonedaEquiv_symm_zero w).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)]
    exact sq.lift_fst _ _ _
  have hwt : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ T) ≫ t = SSet.const (nerveVertex P) := by
    rw [show (SSet.const w : (Δ[0] : SSet.{u}) ⟶ T) =
        sq.lift (SSet.const w' : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const (nerveVertex P)) hw_sq from
      (SSet.yonedaEquiv_symm_zero w).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)]
    exact sq.lift_snd _ _ _
  have hg_sq (j) : SSet.yonedaEquiv.symm (d j).edge ≫ q =
      nerveEdge (pairLeg P j) ≫ nerveMap pointedBaseFunctor := by
    rw [nerveEdge_comp_nerveMap]
    exact (symm_edge_comp_eq_nerveEdge_iff (d j) _).2 (hd j).1
  let g (j) : (Δ[1] : SSet.{u}) ⟶ T :=
    sq.lift (SSet.yonedaEquiv.symm (d j).edge) (nerveEdge (pairLeg P j)) (hg_sq j)
  refine ⟨w, g, const_vertex_injective (by rw [← SSet.const_comp, hwt]), fun j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, (d j).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        hwk]
    · rw [Category.assoc, sq.lift_snd, δ_one_nerveEdge, hwt]
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, (d j).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp]
    · rw [Category.assoc, sq.lift_snd, δ_zero_nerveEdge, SSet.const_comp, hz j]
  · exact sq.lift_snd _ _ _
  · rw [Category.comp_id]
    refine HigherToposTheory.isCocartesianEdge_of_isPullback sq (g j) ?_
    rw [sq.lift_fst]
    exact (hd j).2

/-- A map `G : nerve (PointedArity × PointedArity) ⟶ X` over `pointedBaseFunctor` sends all pairs
of inert edges to inert edges if and only if it sends the pair legs `pairLeg P j` to
`q`-cocartesian edges. -/
private theorem isPointedBifunctor_iff_forall_pairLeg (hq : IsInfinityOperad q)
    {G : nerve (PointedArity.{u} × PointedArity.{u}) ⟶ X}
    (hG : G ≫ q = nerveMap pointedBaseFunctor) :
    IsPointedBifunctor q (nerveProdComparison _ _ ≫ G) ↔
      ∀ P j, IsCocartesianEdge q (nerveEdge (pairLeg P j) ≫ G) := by
  have hbase : (nerveProdComparison PointedArity.{u} PointedArity.{u} ≫ G) ≫ q =
      pointedSmashBase := by
    rw [Category.assoc, hG, pointedBaseFunctor_eq, nerveMap_comp, ← Category.assoc,
      ← nerveProdComparison_naturality]
    rfl
  refine ⟨fun h P j ↦ ?_, fun h ↦ ⟨hbase, fun α β hα hβ ↦ ?_⟩⟩
  · have h₁ : IsInertEdge pointedIncl (nerveEdge (leg P.1 j.1)) :=
      isInertEdge_pointedIncl_of_isInert _ (isInert_leg P.1 j.1)
    have h₂ : IsInertEdge pointedIncl (nerveEdge (leg P.2 j.2)) :=
      isInertEdge_pointedIncl_of_isInert _ (isInert_leg P.2 j.2)
    have h₃ := (h.2 _ _ h₁ h₂).2
    rwa [← Category.assoc, lift_nerveEdge_comp_nerveProdComparison] at h₃
  · obtain ⟨a, ha⟩ := SSet.yonedaEquiv.symm.surjective α
    obtain ⟨b, hb⟩ := SSet.yonedaEquiv.symm.surjective β
    obtain ⟨u, hu⟩ : ∃ u : (a.obj 0) ⟶ (a.obj 1), nerveEdge u = α :=
      ⟨a.hom, (congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_hom a)).trans ha⟩
    obtain ⟨v, hv⟩ : ∃ v : (b.obj 0) ⟶ (b.obj 1), nerveEdge v = β :=
      ⟨b.hom, (congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_hom b)).trans hb⟩
    subst hu hv
    have hu' : IsInert u.hom := by
      obtain ⟨⟨M, N, f, hf, hfi⟩, -⟩ := hα
      have h₁ : nerveEdge f = nerveEdge u.hom := hf.symm.trans (nerveEdge_comp_nerveMap _ _)
      have h₂ : Arrow.mk f = Arrow.mk u.hom :=
        ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h₁)
      have key (arr : Arrow FinitePointed.{u}) (heq : Arrow.mk f = arr) : IsInert arr.hom :=
        heq ▸ hfi
      exact key _ h₂
    have hv' : IsInert v.hom := by
      obtain ⟨⟨M, N, f, hf, hfi⟩, -⟩ := hβ
      have h₁ : nerveEdge f = nerveEdge v.hom := hf.symm.trans (nerveEdge_comp_nerveMap _ _)
      have h₂ : Arrow.mk f = Arrow.mk v.hom :=
        ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h₁)
      have key (arr : Arrow FinitePointed.{u}) (heq : Arrow.mk f = arr) : IsInert arr.hom :=
        heq ▸ hfi
      exact key _ h₂
    rw [← Category.assoc, lift_nerveEdge_comp_nerveProdComparison]
    let M₀ : PointedArity.{u} := a.obj 0
    let M₁ : PointedArity.{u} := a.obj 1
    let N₀ : PointedArity.{u} := b.obj 0
    let N₁ : PointedArity.{u} := b.obj 1
    let uv : (M₀, N₀) ⟶ (M₁, N₁) := CategoryTheory.Prod.mkHom u v
    have huv_inert : IsInert (pointedBaseFunctor.map uv) :=
      isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
        (fun f g x y ↦ by
          change (𝟙 _ ≫ smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ 𝟙 _).toFun _ = _
          rw [Category.id_comp, Category.comp_id]
          exact smashFunctor_map_pair f g x y) u.hom v.hom hu' hv'
    have huv_over : (nerveEdge uv ≫ G) ≫ q = nerveEdge (pointedBaseFunctor.map uv) := by
      rw [Category.assoc, hG, nerveEdge_comp_nerveMap]
    refine ⟨⟨_, _, _, huv_over, huv_inert⟩, ?_⟩
    -- Use `isCocartesianEdge_iff_forall_ρ` with the cocartesian legs `pairLeg (M₁, N₁)`.
    let e : Edge _ _ := (nerve.edgeMk uv).map G
    have he_eq : SSet.yonedaEquiv.symm e.edge = nerveEdge uv ≫ G :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    have he_over : EdgeOver q e (pointedBaseFunctor.map uv) :=
      (symm_edge_comp_eq_nerveEdge_iff e _).1 ((congrArg (· ≫ q) he_eq).trans huv_over)
    let c (s : ULift.{u} (Fin (pointedBaseFunctor.obj (M₁, N₁)).arity)) : Edge _ _ :=
      (nerve.edgeMk (pairLeg (M₁, N₁)
        (some (smashPair.symm s).1, some (smashPair.symm s).2))).map G
    have hc_eq (s) : SSet.yonedaEquiv.symm (c s).edge =
        nerveEdge (pairLeg (M₁, N₁)
          (some (smashPair.symm s).1, some (smashPair.symm s).2)) ≫ G :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    have hc (s) : IsCocartesianLift q (c s) (ρ (pointedBaseFunctor.obj (M₁, N₁)) s) := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff (c s) _).1 ?_, hc_eq s ▸ h _ _⟩
      rw [hc_eq s, Category.assoc, hG, nerveEdge_comp_nerveMap, pointedBaseFunctor_pairLeg_some]
      exact congrArg (fun x ↦ nerveEdge (ρ (pointedBaseFunctor.obj (M₁, N₁)) x))
        (smashPair.apply_symm_apply s)
    have hcomp_exists (s : ULift.{u} (Fin (pointedBaseFunctor.obj (M₁, N₁)).arity)) :
        ∃ j₁ j₂, uv ≫ pairLeg (M₁, N₁)
          (some (smashPair.symm s).1, some (smashPair.symm s).2) =
          pairLeg (M₀, N₀) (some j₁, some j₂) := by
      obtain ⟨j₁, hj₁⟩ := exists_comp_ρ_eq hu' (smashPair.symm s).1
      obtain ⟨j₂, hj₂⟩ := exists_comp_ρ_eq hv' (smashPair.symm s).2
      exact ⟨j₁, j₂, Prod.ext (WideSubcategory.hom_ext _ hj₁) (WideSubcategory.hom_ext _ hj₂)⟩
    choose j₁ j₂ hj using hcomp_exists
    let d (s) : Edge _ _ :=
      (nerve.edgeMk (pairLeg (M₀, N₀) (some (j₁ s), some (j₂ s)))).map G
    have hd_eq (s) : SSet.yonedaEquiv.symm (d s).edge =
        nerveEdge (pairLeg (M₀, N₀) (some (j₁ s), some (j₂ s))) ≫ G :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    have hτ (s) : Nonempty (Edge.CompStruct e (c s) (d s)) :=
      ((nerve.nonempty_compStruct_iff _ _ _).2 (hj s)).map fun τ ↦ τ.map G
    rw [← he_eq]
    exact (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1 huv_inert he_over hc
      (fun s ↦ (hτ s).some)).2 fun s ↦ hd_eq s ▸ h _ _

/-- Restriction of bifunctors `𝔼₀ ⊗ 𝔼₀ ⟶ X` along `pointedArrow × pointedArrow` is a categorical
equivalence to squares in `X` over `pointedArrow ∧ pointedArrow`. -/
private theorem categoricalEquivalences_restriction_bifunctors (hq : IsInfinityOperad q)
    {R₂ : (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q) : SSet.{u}) ⟶
      overMappingSpace (Over.mk ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
        pointedSmashBase)) (Over.mk q)}
    (hR₂ : R₂ ≫ pullback.fst ((ihom _).map q)
        (functionSpaceDiagramPoint ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
          pointedSmashBase)) =
      mapsOverInclusion pointedSmashBase q _ ≫
        (pre (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow)).app X) :
    categoricalEquivalences R₂ := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hq_cat : categoricalFibrations q := categoricalFibrations_of_isInfinityOperad hq
  let E := PointedArity.{u} × PointedArity.{u}
  let sq := IsPullback.of_hasPullback q (nerveMap pointedBaseFunctor)
  let T := pullback q (nerveMap pointedBaseFunctor)
  let k : T ⟶ X := pullback.fst _ _
  let t : T ⟶ nerve E := pullback.snd _ _
  have ht_cat : categoricalFibrations t := categoricalFibrations.of_isPullback sq hq_cat
  have ht_inner : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  have : T.Quasicategory := quasicategory_of_innerFibration t
  have : InnerFibration (t ≫ 𝟙 (nerve E)) := by rwa [Category.comp_id]
  -- Compare `E₀ ⊗ E₀` with `nerve E` via `nerveProdComparisonIso`.
  let pIso := nerveProdComparisonIso PointedArity.{u} PointedArity.{u}
  have hpIso_base : pIso.hom ≫ nerveMap pointedBaseFunctor = pointedSmashBase := by
    change nerveProdComparison _ _ ≫ nerveMap pointedBaseFunctor = pointedSmashBase
    rw [pointedBaseFunctor_eq, nerveMap_comp, ← Category.assoc, ← nerveProdComparison_naturality]
    rfl
  -- Identify `BiFunc q` with sections of `t : T ⟶ nerve E` whose image is a bifunctor.
  let Q_sec (F : nerve E ⟶ T) : Prop :=
    IsPointedBifunctor q (pIso.hom ≫ F ≫ k)
  let Q_nerve (G : nerve E ⟶ X) : Prop :=
    IsPointedBifunctor q (pIso.hom ≫ G)
  obtain ⟨e₁, he₁⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp _)
    (Q := Q_sec) (Q' := Q_nerve) (fun _ _ ↦ Iff.rfl)
  -- Reindex along `pIso : E₀ ⊗ E₀ ≅ nerve E`.
  obtain ⟨e₂_hom, he₂_hom⟩ := exists_mapsOverSubcomplex_precomp (p := q) pIso.hom hpIso_base
    (Q := Q_nerve) (Q' := IsPointedBifunctor q) (fun _ _ h ↦ h)
  obtain ⟨e₂_inv, he₂_inv⟩ := exists_mapsOverSubcomplex_precomp (p := q) pIso.inv
    ((Iso.inv_comp_eq pIso).2 hpIso_base.symm)
    (Q := IsPointedBifunctor q) (Q' := Q_nerve) (fun F _ h ↦ by
      change IsPointedBifunctor q (pIso.hom ≫ pIso.inv ≫ F)
      rwa [← Category.assoc, pIso.hom_inv_id, Category.id_comp])
  have hpre {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app X ≫ (pre a).app X = (pre (a ≫ b)).app X :=
    (NatTrans.congr_app (pre_map a b) X).symm
  let e₂ : (mapsOverSubcomplex (nerveMap pointedBaseFunctor) q Q_nerve : SSet.{u}) ≅
      (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q) : SSet.{u}) :=
    { hom := e₂_hom
      inv := e₂_inv
      hom_inv_id := by
        rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, he₂_inv, reassoc_of% he₂_hom,
          hpre, pIso.inv_hom_id, pre_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := by
        rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, he₂_hom, reassoc_of% he₂_inv,
          hpre, pIso.hom_inv_id, pre_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  -- Apply `categoricalEquivalences_restriction_nerveMap` to `arrowFunctor.prod arrowFunctor`.
  let G := arrowFunctor.{u}.prod arrowFunctor.{u}
  obtain ⟨d, hd, -⟩ := exists_overMappingSpace_precomp (p := t) (nerveMap G) (Category.comp_id _)
  let θ_sec : (mapsOverSubcomplex (𝟙 _) t Q_sec : SSet.{u}) ⟶
      overMappingSpace (Over.mk (nerveMap G)) (Over.mk t) :=
    (mapsOverSubcomplex (𝟙 _) t Q_sec).ι ≫ d
  have hθ_sec : θ_sec ≫ pullback.fst ((ihom _).map t) (functionSpaceDiagramPoint (nerveMap G)) =
      mapsOverInclusion (𝟙 _) t Q_sec ≫ (pre (nerveMap G)).app T :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans (Category.assoc _ _ _).symm)
  have hθ_eq : categoricalEquivalences θ_sec :=
    categoricalEquivalences_restriction_nerveMap ht_cat (v := 𝟙 (nerve E)) G pairLeg
      existsUnique_pairLeg_comp exists_pairLeg_comp_eq_id
      (isRelativeLimitDiagram_of_pairLeg hq sq) (exists_edges_over_pairLeg hq sq)
      (fun F hF ↦ by
        have hFk : (F ≫ k) ≫ q = nerveMap pointedBaseFunctor := by
          rw [Category.assoc, sq.w, ← Category.assoc, hF, Category.id_comp]
        refine (isPointedBifunctor_iff_forall_pairLeg hq hFk).trans
          (forall₂_congr fun P j ↦ ?_)
        rw [Category.comp_id, ← Category.assoc]
        refine (isCocartesianEdge_pullback_iff sq hq (isInert_pointedBaseFunctor_pairLeg P j) ?_).symm
        rw [← Category.assoc, Category.assoc _ F t, hF, Category.comp_id, nerveEdge_comp_nerveMap])
      hθ_sec
  -- Compare `Δ[1] ⊗ Δ[1]` with `nerve (ULift (Fin 2) × ULift (Fin 2))`.
  let j₁ : (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) := stdSimplex.isoNerve 1
  have hj₁ : j₁.hom ≫ nerveMap arrowFunctor = nerveEdge pointedArrow := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let j₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ nerve (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) :=
    (j₁ ⊗ᵢ j₁) ≪≫ nerveProdComparisonIso _ _
  have hj₂ : j₂.hom ≫ nerveMap G =
      (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫ pIso.hom := by
    change (j₁.hom ⊗ₘ j₁.hom) ≫ nerveProdComparison _ _ ≫ nerveMap (arrowFunctor.prod arrowFunctor) =
      _
    rw [← nerveProdComparison_naturality, ← Category.assoc, tensorHom_comp_tensorHom, hj₁]
    rfl
  have hj₂_base : j₂.hom ≫ nerveMap G ≫ nerveMap pointedBaseFunctor =
      (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫ pointedSmashBase := by
    rw [← Category.assoc, hj₂, Category.assoc, hpIso_base]
  obtain ⟨c₁, hc₁⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveMap G) rfl
  obtain ⟨c₂, hc₂⟩ := exists_overMappingSpace_iso (p := q) j₂ hj₂_base
  -- Show `R₂ = e₂.inv ≫ e₁.inv ≫ θ_sec ≫ c₁.hom ≫ c₂.hom`.
  have hcomp : R₂ = e₂.inv ≫ e₁.inv ≫ θ_sec ≫ c₁.hom ≫ c₂.hom := by
    refine overMappingSpace_hom_ext ?_
    rw [hR₂]
    have h₁ : (e₂.inv ≫ e₁.inv ≫ θ_sec ≫ c₁.hom ≫ c₂.hom) ≫
        pullback.fst ((ihom _).map q)
          (functionSpaceDiagramPoint ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
            pointedSmashBase)) =
        e₂.inv ≫ e₁.inv ≫ mapsOverInclusion (𝟙 _) t Q_sec ≫ (ihom _).map k ≫
          (pre (j₂.hom ≫ nerveMap G)).app X := by
      simp only [Category.assoc, hc₂]
      rw [reassoc_of% hc₁, reassoc_of% hθ_sec, ← (pre (nerveMap G)).naturality_assoc k, hpre]
    have he₁' : e₁.inv ≫ mapsOverInclusion (𝟙 (nerve E)) t Q_sec ≫ (ihom (nerve E)).map k =
        mapsOverInclusion (nerveMap pointedBaseFunctor) q Q_nerve := by
      rw [← he₁, Iso.inv_hom_id_assoc]
    rw [h₁, reassoc_of% he₁', hj₂,
      ← hpre (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) pIso.hom]
    have h₂ : e₂.inv ≫ mapsOverInclusion (nerveMap pointedBaseFunctor) q Q_nerve ≫
        (pre pIso.hom).app X = mapsOverInclusion pointedSmashBase q (IsPointedBifunctor q) := by
      rw [← he₂_hom, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₂]
  rw [hcomp]
  have : IsIso e₂.inv := Iso.isIso_inv e₂
  have : IsIso e₁.inv := Iso.isIso_inv e₁
  have : IsIso c₁.hom := Iso.isIso_hom c₁
  have : IsIso c₂.hom := Iso.isIso_hom c₂
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hθ_eq
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _))))

end RestrictionBifunctors

/-! ### Step 3: Restriction along the diagonal `δ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` -/

section RestrictionDiagonal

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

private abbrev Fin2 : Type u := ULift.{u} (Fin 2)

/-- The diagonal functor `Fin2 ⥤ Fin2 × Fin2`. -/
private def diagFunctor : Fin2.{u} ⥤ Fin2.{u} × Fin2.{u} where
  obj x := (x, x)
  map f := (f, f)

/-- The meet retraction `Fin2 × Fin2 ⥤ Fin2`, sending `(a, b)` to `min a b`. -/
private def minFunctor : Fin2.{u} × Fin2.{u} ⥤ Fin2.{u} where
  obj x := ⟨min x.1.down x.2.down⟩
  map f := ⟨⟨min_le_min f.1.down.down f.2.down.down⟩⟩

/-- The homotopy cylinder `(Fin2 × Fin2) × Fin2 ⥤ Fin2 × Fin2` from `minFunctor ⋙ diagFunctor` to
`𝟙 (Fin2 × Fin2)`. -/
private def diagRetractCylinder :
    (Fin2.{u} × Fin2.{u}) × Fin2.{u} ⥤ Fin2.{u} × Fin2.{u} where
  obj x := if x.2.down = 0 then (⟨min x.1.1.down x.1.2.down⟩, ⟨min x.1.1.down x.1.2.down⟩) else x.1
  map {x y} f := (⟨⟨by
    obtain ⟨⟨⟨a₁⟩, ⟨a₂⟩⟩, ⟨t₁⟩⟩ := x
    obtain ⟨⟨⟨b₁⟩, ⟨b₂⟩⟩, ⟨t₂⟩⟩ := y
    have h₁ : a₁ ≤ b₁ := f.1.1.down.down
    have h₂ : a₂ ≤ b₂ := f.1.2.down.down
    have ht : t₁ ≤ t₂ := f.2.down.down
    dsimp only
    fin_cases t₁ <;> fin_cases t₂
    · exact min_le_min h₁ h₂
    · exact le_trans (min_le_left a₁ a₂) h₁
    · exact absurd ht (by decide)
    · exact h₁⟩⟩, ⟨⟨by
    obtain ⟨⟨⟨a₁⟩, ⟨a₂⟩⟩, ⟨t₁⟩⟩ := x
    obtain ⟨⟨⟨b₁⟩, ⟨b₂⟩⟩, ⟨t₂⟩⟩ := y
    have h₁ : a₁ ≤ b₁ := f.1.1.down.down
    have h₂ : a₂ ≤ b₂ := f.1.2.down.down
    have ht : t₁ ≤ t₂ := f.2.down.down
    dsimp only
    fin_cases t₁ <;> fin_cases t₂
    · exact min_le_min h₁ h₂
    · exact le_trans (min_le_right a₁ a₂) h₂
    · exact absurd ht (by decide)
    · exact h₂⟩⟩)

/-- The base functor `Fin2 × Fin2 ⥤ FinitePointed` sending `(1, 1)` to `⟨1⟩` and the other three
objects to `⟨0⟩`. -/
private abbrev sqBaseFunctor : Fin2.{u} × Fin2.{u} ⥤ FinitePointed.{u} :=
  (arrowFunctor.{u}.prod arrowFunctor.{u}) ⋙ pointedBaseFunctor

private theorem arrowBase_obj (a : Fin 2) :
    (arrowFunctor.{u} ⋙ wideSubcategoryInclusion atMostOnePreimage.{u}).obj ⟨a⟩ =
      if a = 0 then FinitePointed.obj 0 else FinitePointed.obj 1 := by
  fin_cases a <;> rfl

private theorem sqBaseFunctor_obj (a₁ a₂ : Fin 2) :
    sqBaseFunctor.{u}.obj (⟨a₁⟩, ⟨a₂⟩) =
      if min a₁ a₂ = 0 then FinitePointed.obj 0 else FinitePointed.obj 1 := by
  fin_cases a₁ <;> fin_cases a₂ <;> rfl

private theorem eq_one_of_min_ne_zero {a₁ a₂ : Fin 2} (h : min a₁ a₂ ≠ 0) : a₁ = 1 ∧ a₂ = 1 := by
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all

private theorem finitePointed_hom_ext_of_target_zero {M N : FinitePointed.{u}}
    (hN : N = FinitePointed.obj 0) (f g : M ⟶ N) : f = g := by
  subst hN
  exact Pointed.Hom.ext (funext fun _ ↦ (eq_none_of_arity_zero _).trans (eq_none_of_arity_zero _).symm)

private theorem finitePointed_hom_ext_of_source_zero {M N : FinitePointed.{u}}
    (hM : M = FinitePointed.obj 0) (f g : M ⟶ N) : f = g := by
  subst hM
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rw [eq_none_of_arity_zero x]
  exact f.map_point.trans g.map_point.symm

private theorem diagRetractCylinder_comp_sqBase :
    diagRetractCylinder.{u} ⋙ sqBaseFunctor =
      CategoryTheory.Prod.fst _ _ ⋙ sqBaseFunctor := by
  have hobj (x : (Fin2.{u} × Fin2.{u}) × Fin2.{u}) :
      (diagRetractCylinder ⋙ sqBaseFunctor).obj x =
        (CategoryTheory.Prod.fst _ _ ⋙ sqBaseFunctor).obj x := by
    obtain ⟨⟨⟨a₁⟩, ⟨a₂⟩⟩, ⟨t⟩⟩ := x
    change sqBaseFunctor.obj (if t = 0 then (⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) else (⟨a₁⟩, ⟨a₂⟩)) =
      sqBaseFunctor.obj (⟨a₁⟩, ⟨a₂⟩)
    split_ifs
    · rw [sqBaseFunctor_obj, sqBaseFunctor_obj, min_self]
    · rfl
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨⟨⟨a₁⟩, ⟨a₂⟩⟩, ⟨t₁⟩⟩ ⟨⟨⟨b₁⟩, ⟨b₂⟩⟩, ⟨t₂⟩⟩ f
  by_cases hb : min b₁ b₂ = 0
  · refine finitePointed_hom_ext_of_target_zero ?_ _ _
    rw [hobj]
    change sqBaseFunctor.obj (⟨b₁⟩, ⟨b₂⟩) = _
    rw [sqBaseFunctor_obj]; simp [hb]
  · by_cases ha : min a₁ a₂ = 0
    · refine finitePointed_hom_ext_of_source_zero ?_ _ _
      rw [hobj]
      change sqBaseFunctor.obj (⟨a₁⟩, ⟨a₂⟩) = _
      rw [sqBaseFunctor_obj]; simp [ha]
    · obtain ⟨rfl, rfl⟩ := eq_one_of_min_ne_zero ha
      obtain ⟨rfl, rfl⟩ := eq_one_of_min_ne_zero hb
      have hcyl : ∀ t : Fin 2,
          diagRetractCylinder.{u}.obj ((⟨1⟩, ⟨1⟩), ⟨t⟩) = ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}) := by
        intro t
        fin_cases t <;> rfl
      have h₁ : diagRetractCylinder.{u}.map f =
          eqToHom (hcyl t₁) ≫ 𝟙 ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}) ≫ eqToHom (hcyl t₂).symm :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have h₂ : (CategoryTheory.Prod.fst (Fin2.{u} × Fin2.{u}) Fin2.{u}).map f =
          𝟙 ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}) :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have hmid : sqBaseFunctor.{u}.map
          ((CategoryTheory.Prod.fst (Fin2.{u} × Fin2.{u}) Fin2.{u}).map f) = 𝟙 _ :=
        (congrArg sqBaseFunctor.{u}.map h₂).trans (sqBaseFunctor.{u}.map_id _)
      change sqBaseFunctor.map (diagRetractCylinder.map f) =
        eqToHom _ ≫ sqBaseFunctor.map ((CategoryTheory.Prod.fst _ _).map f) ≫ eqToHom _
      rw [h₁, Category.id_comp, eqToHom_trans, eqToHom_map, hmid, Category.id_comp, eqToHom_trans]

private theorem diagFunctor_comp_minFunctor : diagFunctor.{u} ⋙ minFunctor = 𝟭 Fin2.{u} := by
  refine CategoryTheory.Functor.ext (fun ⟨a⟩ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact congrArg ULift.up (min_self a)

private theorem minFunctor_comp_arrowBase :
    minFunctor.{u} ⋙ arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage.{u} =
      sqBaseFunctor := by
  have hobj (x : Fin2.{u} × Fin2.{u}) :
      (minFunctor ⋙ arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage.{u}).obj x =
        sqBaseFunctor.obj x := by
    obtain ⟨⟨a₁⟩, ⟨a₂⟩⟩ := x
    exact (arrowBase_obj (min a₁ a₂)).trans (sqBaseFunctor_obj a₁ a₂).symm
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨⟨a₁⟩, ⟨a₂⟩⟩ ⟨⟨b₁⟩, ⟨b₂⟩⟩ f
  by_cases hb : min b₁ b₂ = 0
  · refine finitePointed_hom_ext_of_target_zero ?_ _ _
    change (arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage).obj ⟨min b₁ b₂⟩ = _
    rw [arrowBase_obj]; simp [hb]
  · by_cases ha : min a₁ a₂ = 0
    · refine finitePointed_hom_ext_of_source_zero ?_ _ _
      change (arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage).obj ⟨min a₁ a₂⟩ = _
      rw [arrowBase_obj]; simp [ha]
    · obtain ⟨rfl, rfl⟩ := eq_one_of_min_ne_zero ha
      obtain ⟨rfl, rfl⟩ := eq_one_of_min_ne_zero hb
      have hf : f = 𝟙 ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}) :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      subst hf
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        eqToHom_trans, eqToHom_refl]

/-- Restriction of squares over `α ∧ α` along the diagonal `δ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` is a
categorical equivalence. -/
private theorem categoricalEquivalences_restriction_diagonal (hq : IsInfinityOperad q)
    {D : overMappingSpace (Over.mk ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
        pointedSmashBase)) (Over.mk q) ⟶
      overMappingSpace (Over.mk (nerveEdge pointedArrow ≫ pointedIncl)) (Over.mk q)}
    (hD : D ≫ pullback.fst ((ihom _).map q)
        (functionSpaceDiagramPoint (nerveEdge pointedArrow ≫ pointedIncl)) =
      pullback.fst ((ihom _).map q)
        (functionSpaceDiagramPoint ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
          pointedSmashBase)) ≫ (pre (lift (𝟙 _) (𝟙 _))).app X) :
    categoricalEquivalences D := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let j₁ : (Δ[1] : SSet.{u}) ≅ nerve Fin2.{u} := stdSimplex.isoNerve 1
  have hj₁ : j₁.hom ≫ nerveMap arrowFunctor = nerveEdge pointedArrow := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let j₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ nerve (Fin2.{u} × Fin2.{u}) :=
    (j₁ ⊗ᵢ j₁) ≪≫ nerveProdComparisonIso _ _
  have hj₂_diag : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫ j₂.hom = j₁.hom ≫ nerveMap diagFunctor := by
    have hlift : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫ (j₁.hom ⊗ₘ j₁.hom) = lift j₁.hom j₁.hom :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    change lift (𝟙 _) (𝟙 _) ≫ (j₁.hom ⊗ₘ j₁.hom) ≫ nerveProdComparison _ _ = _
    rw [← Category.assoc, hlift]
    ext n x
    change (nerveProdComparison Fin2 Fin2).app n (j₁.hom.app n x, j₁.hom.app n x) =
      (nerveMap diagFunctor).app n (j₁.hom.app n x)
    erw [nerveProdComparison_app]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  let b₁ : nerve Fin2.{u} ⟶ FinitePointed.nerve.{u} :=
    nerveMap (arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage.{u})
  let b₂ : nerve (Fin2.{u} × Fin2.{u}) ⟶ FinitePointed.nerve.{u} :=
    nerveMap sqBaseFunctor
  have hbase₁ : j₁.hom ≫ b₁ = nerveEdge pointedArrow ≫ pointedIncl := by
    change j₁.hom ≫ nerveMap (arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage.{u}) = _
    rw [nerveMap_comp, ← Category.assoc, hj₁]
  have hbase₂ : j₂.hom ≫ b₂ =
      (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫ pointedSmashBase := by
    change ((j₁.hom ⊗ₘ j₁.hom) ≫ nerveProdComparison Fin2.{u} Fin2.{u}) ≫
      nerveMap ((arrowFunctor.prod arrowFunctor) ⋙ pointedBaseFunctor) = _
    rw [nerveMap_comp, Category.assoc (j₁.hom ⊗ₘ j₁.hom),
      ← Category.assoc (nerveProdComparison Fin2.{u} Fin2.{u}), ← nerveProdComparison_naturality,
      ← Category.assoc (j₁.hom ⊗ₘ j₁.hom), ← Category.assoc (j₁.hom ⊗ₘ j₁.hom),
      tensorHom_comp_tensorHom, hj₁, pointedBaseFunctor_eq, nerveMap_comp,
      Category.assoc (nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow),
      ← Category.assoc (nerveProdComparison PointedArity.{u} PointedArity.{u}),
      ← nerveProdComparison_naturality, Category.assoc]
  -- Move `D` to the nerve side via `j₁` and `j₂`.
  obtain ⟨c₁, hc₁⟩ := exists_overMappingSpace_iso (p := q) j₁ hbase₁
  obtain ⟨c₂, hc₂⟩ := exists_overMappingSpace_iso (p := q) j₂ hbase₂
  have hdiag_base : nerveMap diagFunctor ≫ b₂ = b₁ := by
    change nerveMap diagFunctor ≫ nerveMap sqBaseFunctor = _
    rw [← minFunctor_comp_arrowBase, ← nerveMap_comp, ← Functor.assoc,
      diagFunctor_comp_minFunctor, Functor.id_comp]
  have hmin_base : nerveMap minFunctor ≫ b₁ = b₂ := by
    change nerveMap minFunctor ≫
      nerveMap (arrowFunctor ⋙ wideSubcategoryInclusion atMostOnePreimage.{u}) = _
    rw [← nerveMap_comp, minFunctor_comp_arrowBase]
  obtain ⟨D', hD', -⟩ := exists_overMappingSpace_precomp (p := q) (nerveMap diagFunctor) hdiag_base
  obtain ⟨S', hS', -⟩ := exists_overMappingSpace_precomp (p := q) (nerveMap minFunctor) hmin_base
  have hpre {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app X ≫ (pre a).app X = (pre (a ≫ b)).app X :=
    (NatTrans.congr_app (pre_map a b) X).symm
  have hD_eq : D = c₂.inv ≫ D' ≫ c₁.hom := by
    refine overMappingSpace_hom_ext ?_
    rw [hD, Category.assoc, Category.assoc, hc₁, reassoc_of% hD', hpre, ← hj₂_diag,
      ← hpre (lift (𝟙 _) (𝟙 _)) j₂.hom]
    have hc₂' : c₂.inv ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b₂) ≫
        (pre j₂.hom).app X =
        pullback.fst ((ihom _).map q)
          (functionSpaceDiagramPoint ((nerveEdge pointedArrow ⊗ₘ nerveEdge pointedArrow) ≫
            pointedSmashBase)) := by
      rw [← hc₂, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hc₂']
  -- Now prove `categoricalEquivalences D'` with inverse `S'`.
  have hS'D' : S' ≫ D' = 𝟙 _ := by
    refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, hD', reassoc_of% hS', hpre, ← nerveMap_comp, diagFunctor_comp_minFunctor,
      nerveMap_id, pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- Construct the homotopy `H : nerve (Fin2 × Fin2) ⊗ Δ[1] ⟶ nerve (Fin2 × Fin2)`.
  let H : nerve (Fin2.{u} × Fin2.{u}) ⊗ Δ[1] ⟶ nerve (Fin2.{u} × Fin2.{u}) :=
    (𝟙 _ ⊗ₘ j₁.hom) ≫ nerveProdComparison _ _ ≫ nerveMap diagRetractCylinder
  have hH_base : H ≫ b₂ = fst _ _ ≫ b₂ := by
    change (𝟙 _ ⊗ₘ j₁.hom) ≫ nerveProdComparison (Fin2.{u} × Fin2.{u}) Fin2.{u} ≫
      nerveMap diagRetractCylinder ≫ nerveMap sqBaseFunctor = _
    rw [← nerveMap_comp, diagRetractCylinder_comp_sqBase, nerveMap_comp]
    ext n ⟨x, t⟩
    change (nerveMap sqBaseFunctor).app n
      ((nerveMap (CategoryTheory.Prod.fst (Fin2.{u} × Fin2.{u}) Fin2.{u})).app n
        ((nerveProdComparison (Fin2.{u} × Fin2.{u}) Fin2.{u}).app n (x, j₁.hom.app n t))) =
      (nerveMap sqBaseFunctor).app n x
    erw [nerveProdComparison_app]
    exact congrArg (· ⋙ sqBaseFunctor)
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl))
  have hconst_nerve (t : Fin 2) :
      (SSet.const (nerveVertex (⟨t⟩ : Fin2.{u})) : nerve (Fin2.{u} × Fin2.{u}) ⟶ nerve Fin2.{u}) =
        nerveMap ((CategoryTheory.Functor.const (Fin2.{u} × Fin2.{u})).obj ⟨t⟩) := by
    ext n x
    rfl
  have hH_slice (t : Fin 2) :
      lift (𝟙 (nerve (Fin2.{u} × Fin2.{u}))) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ H =
        nerveMap (((𝟭 (Fin2.{u} × Fin2.{u})).prod'
          ((CategoryTheory.Functor.const (Fin2.{u} × Fin2.{u})).obj ⟨t⟩)) ⋙
            diagRetractCylinder.{u}) := by
    have h₁ : lift (𝟙 (nerve (Fin2.{u} × Fin2.{u}))) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫
        (𝟙 _ ⊗ₘ j₁.hom) = lift (𝟙 _) (SSet.const (nerveVertex (⟨t⟩ : Fin2.{u}))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
          SSet.const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ (by fin_cases t <;> rfl))
    have h₂ : lift (𝟙 (nerve (Fin2.{u} × Fin2.{u})))
        (nerveMap ((CategoryTheory.Functor.const (Fin2.{u} × Fin2.{u})).obj ⟨t⟩)) ≫
        nerveProdComparison (Fin2.{u} × Fin2.{u}) Fin2.{u} =
        nerveMap ((𝟭 (Fin2.{u} × Fin2.{u})).prod'
          ((CategoryTheory.Functor.const (Fin2.{u} × Fin2.{u})).obj ⟨t⟩)) := by
      ext n x
      change (nerveProdComparison (Fin2.{u} × Fin2.{u}) Fin2.{u}).app n
        (x, (nerveMap ((CategoryTheory.Functor.const _).obj ⟨t⟩)).app n x) = _
      erw [nerveProdComparison_app]
      exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
    change lift (𝟙 _) _ ≫ (𝟙 _ ⊗ₘ j₁.hom) ≫ nerveProdComparison _ _ ≫
      nerveMap diagRetractCylinder = _
    rw [← Category.assoc, h₁, hconst_nerve t, ← Category.assoc, h₂, ← nerveMap_comp]
  have hH₀ : ι₀ ≫ H = nerveMap minFunctor ≫ nerveMap diagFunctor := by
    refine (hH_slice 0).trans ?_
    rw [← nerveMap_comp]
    exact congrArg nerveMap (CategoryTheory.Functor.ext (fun _ ↦ rfl)
      (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  have hH₁ : ι₁ ≫ H = 𝟙 _ := by
    refine (hH_slice 1).trans ?_
    rw [← nerveMap_id]
    exact congrArg nerveMap (CategoryTheory.Functor.ext (fun _ ↦ rfl)
      (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  have hH_equiv : ∀ (k : (overMappingSpace (Over.mk b₂) (Over.mk q)) _⦋0⦌)
      (v : (nerve (Fin2.{u} × Fin2.{u})) _⦋0⦌),
      IsEquivalenceEdge (lift (SSet.const v) (𝟙 _) ≫ H ≫
        (functionSpaceVertexEquiv _ X).symm ((pullback.fst ((ihom _).map q)
          (functionSpaceDiagramPoint b₂)).app (op ⦋0⦌) k)) := by
    intro k v
    let F := (functionSpaceVertexEquiv _ X).symm
      ((pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b₂)).app (op ⦋0⦌) k)
    have hFq : F ≫ q = b₂ := by
      have hfst : (pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b₂)) ≫ (ihom _).map q =
          stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint b₂ :=
        pullback.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      apply (functionSpaceVertexEquiv _ FinitePointed.nerve.{u}).injective
      dsimp only [F]
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      have h : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ _) ≫
          pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b₂) ≫ (ihom _).map q =
          functionSpaceDiagramPoint b₂ := by
        rw [hfst, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ _) ≫ _) (𝟙 _),
          Category.id_comp]
      have h' := congrArg SSet.yonedaEquiv h
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h'
      exact h'.trans (SSet.yonedaEquiv.apply_symm_apply _)
    obtain ⟨⟨⟨a₁⟩, ⟨a₂⟩⟩, rfl⟩ : ∃ x : Fin2.{u} × Fin2.{u}, nerveVertex x = v :=
      ⟨nerveEquiv v, ComposableArrows.ext₀ rfl⟩
    have hEdge : lift (SSet.const (nerveVertex (⟨a₁⟩, ⟨a₂⟩))) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        nerveEdge (show (⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) ⟶ ((⟨a₁⟩, ⟨a₂⟩) : Fin2.{u} × Fin2.{u}) from
          (⟨⟨min_le_left _ _⟩⟩, ⟨⟨min_le_right _ _⟩⟩)) := by
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      change (nerveMap diagRetractCylinder).app (op ⦋1⦌) ((nerveProdComparison _ _).app (op ⦋1⦌)
        ((SSet.const (nerveVertex (⟨a₁⟩, ⟨a₂⟩))).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])),
         j₁.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])))) = _
      erw [nerveProdComparison_app]
      refine ComposableArrows.ext₁ ?_ ?_ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      · change (if (0 : Fin 2) = 0 then (⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) else (⟨a₁⟩, ⟨a₂⟩)) =
          ((⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) : Fin2.{u} × Fin2.{u})
        rfl
      · change (if (1 : Fin 2) = 0 then (⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) else (⟨a₁⟩, ⟨a₂⟩)) =
          ((⟨a₁⟩, ⟨a₂⟩) : Fin2.{u} × Fin2.{u})
        rfl
    rw [← Category.assoc, hEdge]
    by_cases h0 : min a₁ a₂ = 0
    · have ha_zero : sqBaseFunctor.obj (⟨a₁⟩, ⟨a₂⟩) = FinitePointed.obj 0 := by
        rw [sqBaseFunctor_obj]; simp [h0]
      have hm_zero : sqBaseFunctor.obj (⟨min a₁ a₂⟩, ⟨min a₁ a₂⟩) = FinitePointed.obj 0 := by
        rw [sqBaseFunctor_obj, min_self]; simp [h0]
      refine isEquivalenceEdge_of_edgeOver_zero hq ?_
      rw [Category.assoc, hFq]
      change nerveEdge _ ≫ nerveMap sqBaseFunctor = _
      rw [nerveEdge_comp_nerveMap]
      have hmap : ∀ {A B : FinitePointed.{u}} (hA : A = FinitePointed.obj 0)
          (hB : B = FinitePointed.obj 0) (u : A ⟶ B),
          nerveEdge u = nerveEdge (𝟙 (FinitePointed.obj 0)) := by
        rintro _ _ rfl rfl u
        exact congrArg nerveEdge (finitePointed_hom_ext_of_target_zero rfl u (𝟙 _))
      exact hmap hm_zero ha_zero _
    · obtain ⟨rfl, rfl⟩ := eq_one_of_min_ne_zero h0
      have hid : nerveEdge (show ((⟨min 1 1⟩, ⟨min 1 1⟩) : Fin2.{u} × Fin2.{u}) ⟶ (⟨1⟩, ⟨1⟩) from
          (⟨⟨min_le_left _ _⟩⟩, ⟨⟨min_le_right _ _⟩⟩)) =
          SSet.const (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u})) := by
        apply SSet.yonedaEquiv.injective
        change ComposableArrows.mk₁ _ = _
        have hconst : SSet.yonedaEquiv
            (SSet.const (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u})) : (Δ[1] : SSet.{u}) ⟶ _) =
            (nerve (Fin2.{u} × Fin2.{u})).σ 0 (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u})) :=
          congrArg (fun g : op ⦋0⦌ ⟶ op ⦋1⦌ ↦ (nerve (Fin2.{u} × Fin2.{u})).map g _)
            (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
        rw [hconst]
        erw [nerve.σ₀_mk₀_eq ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u})]
        exact ComposableArrows.ext₁ rfl rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      rw [hid, SSet.const_comp]
      have hdeg : SSet.const (F.app (op ⦋0⦌) (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}))) =
          SSet.yonedaEquiv.symm
            (Edge.id (F.app (op ⦋0⦌) (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u})))).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg (fun g : op ⦋0⦌ ⟶ op ⦋1⦌ ↦ X.map g _)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
      rw [hdeg]
      exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff
        (Edge.id (F.app (op ⦋0⦌) (nerveVertex ((⟨1⟩, ⟨1⟩) : Fin2.{u} × Fin2.{u}))))).2
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hD'S' : functionSpaceIsoClass (D' ≫ S') = functionSpaceIsoClass (𝟙 _) := by
    refine functionSpaceIsoClass_eq_of_homotopy (p := q) hH_base
      (pullback.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      hH_equiv ?_ ?_
    · rw [Category.assoc, hS', reassoc_of% hD', hpre, hH₀]
    · rw [hH₁, pre_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hD'_eq : categoricalEquivalences D' :=
    (categoricalEquivalences_iff_exists_inverse D').2 ⟨S', hD'S', congrArg _ hS'D'⟩
  rw [hD_eq]
  have : IsIso c₂.inv := Iso.isIso_inv c₂
  have : IsIso c₁.hom := Iso.isIso_hom c₁
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hD'_eq (categoricalEquivalences.of_isIso _))

end RestrictionDiagonal

/-! ### Main theorem: `𝔼₀` is its own tensor square -/

/-- **Higher Algebra, Proposition 2.3.1.6.** For every ∞-operad `q : X ⟶ N(Fin∗)`, precomposition
with `pointedOperadSmash : 𝔼₀ ⊗ 𝔼₀ ⟶ 𝔼₀` induces a categorical equivalence from the ∞-category of
`𝔼₀`-algebras in `X` to the ∞-category of bifunctors `𝔼₀ ⊗ 𝔼₀ ⟶ X`. -/
theorem exists_categoricalEquivalences_pointedOperadTensorSquare
    {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q) :
    ∃ θ : (algebraSubcomplex
          (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) q : SSet.{u}) ⟶
        (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q) : SSet.{u}),
      θ ≫ (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q)).ι ≫ pullback.fst _ _ =
        (algebraSubcomplex
          (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) q).ι ≫
          pullback.fst _ _ ≫ (pre pointedOperadSmash).app X ∧
      categoricalEquivalences θ := by
  -- Construct `θ` by precomposition with `pointedOperadSmash`.
  obtain ⟨θ, hθ⟩ := exists_mapsOverSubcomplex_precomp (p := q) pointedOperadSmash
    pointedOperadSmash_comp_incl (Q := IsOperadMap pointedIncl q) (Q' := IsPointedBifunctor q)
    fun G _ hG ↦ ⟨by rw [Category.assoc, hG.1, pointedOperadSmash_comp_incl],
      fun α β hα hβ ↦ by
        rw [← Category.assoc]
        exact hG.2 _ (isPointedBifunctor_pointedOperadSmash.2 α β hα hβ)⟩
  refine ⟨θ, hθ, ?_⟩
  -- Factor `nerveEdge pointedArrow = δ ≫ (g ⊗ g) ≫ pointedOperadSmash`.
  let g : (Δ[1] : SSet.{u}) ⟶ nerve PointedArity.{u} := nerveEdge pointedArrow
  let δ : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := lift (𝟙 _) (𝟙 _)
  have hfac : δ ≫ (g ⊗ₘ g) ≫ pointedOperadSmash = g := by
    have hlift : δ ≫ (g ⊗ₘ g) = lift g g :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [δ]) (by simp [δ])
    rw [← Category.assoc, hlift, pointedOperadSmash, ← Category.assoc,
      lift_nerveEdge_comp_nerveProdComparison, nerveEdge_comp_nerveMap]
    refine congrArg nerveEdge ?_
    change pointedSmashFunctor.map (CategoryTheory.Prod.mkHom pointedArrow pointedArrow) =
      pointedArrow
    exact hom_ext_toFun fun x ↦ by
      cases x with
      | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
      | some i => exact (show Fin 0 from i.down).elim0
  have hfac_base : δ ≫ (g ⊗ₘ g) ≫ pointedSmashBase = g ≫ pointedIncl := by
    rw [← pointedOperadSmash_comp_incl, ← Category.assoc (g ⊗ₘ g), ← Category.assoc δ, hfac]
  -- Build the three restriction maps `R₁`, `R₂`, `D` with `θ ≫ R₂ ≫ D = R₁`.
  obtain ⟨r₁, hr₁, -⟩ := exists_overMappingSpace_precomp (p := q) g rfl
  let R₁ : (algebraSubcomplex pointedIncl q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (g ≫ pointedIncl)) (Over.mk q) :=
    (algebraSubcomplex pointedIncl q).ι ≫ r₁
  have hR₁ : R₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (g ≫ pointedIncl)) =
      (algebraSubcomplex pointedIncl q).ι ≫
        pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint pointedIncl) ≫ (pre g).app X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr₁).trans (Category.assoc _ _ _).symm)
  obtain ⟨r₂, hr₂, -⟩ := exists_overMappingSpace_precomp (p := q) (g ⊗ₘ g) rfl
  let R₂ := (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q)).ι ≫ r₂
  have hR₂ : R₂ ≫ pullback.fst ((ihom _).map q)
        (functionSpaceDiagramPoint ((g ⊗ₘ g) ≫ pointedSmashBase)) =
      mapsOverInclusion pointedSmashBase q _ ≫ (pre (g ⊗ₘ g)).app X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr₂).trans (Category.assoc _ _ _).symm)
  obtain ⟨D, hD, -⟩ := exists_overMappingSpace_precomp (p := q) δ hfac_base
  have hpre {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app X ≫ (pre a).app X = (pre (a ≫ b)).app X :=
    (NatTrans.congr_app (pre_map a b) X).symm
  let θ' : (algebraSubcomplex pointedIncl q : SSet.{u}) ⟶
      (mapsOverSubcomplex pointedSmashBase q (IsPointedBifunctor q) : SSet.{u}) := θ
  have htri : θ' ≫ (R₂ ≫ D) = R₁ := by
    refine overMappingSpace_hom_ext ?_
    have hθ' : θ' ≫ mapsOverInclusion pointedSmashBase q (IsPointedBifunctor q) =
        (algebraSubcomplex pointedIncl q).ι ≫
          pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint pointedIncl) ≫
            (pre pointedOperadSmash).app X := hθ
    rw [Category.assoc, Category.assoc, hD, reassoc_of% hR₂, reassoc_of% hθ',
      Category.assoc ((algebraSubcomplex pointedIncl q).ι),
      hpre, hpre, Category.assoc δ, hfac, hr₁]
  have hR₁_eq : categoricalEquivalences R₁ :=
    categoricalEquivalences_restriction_pointedAlgebras hq hR₁
  have hR₂_eq : categoricalEquivalences R₂ :=
    categoricalEquivalences_restriction_bifunctors hq hR₂
  have hD_eq : categoricalEquivalences D :=
    categoricalEquivalences_restriction_diagonal hq hD
  exact categoricalEquivalences.of_postcomp θ (R₂ ≫ D)
    (categoricalEquivalences.comp_mem _ _ hR₂_eq hD_eq) (htri.symm ▸ hR₁_eq)

end Operad

end HigherAlgebra
