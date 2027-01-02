module

public import HigherAlgebra.Operad.LeftModuleOperads.PointedInclusions
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.NervePullback
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.Generalized.Criterion
import HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
-- The equivalence given by an inert partition is a private lemma of this file.
import all HigherAlgebra.Operad.Generalized.InertProducts

/-!
# Adding unused inputs to an ∞-operad

Let `p : X ⟶ N(Fin∗)` be an ∞-operad. An object of the simplicial set `unusedInputs p` is an
object `x` of `X` together with an injective map from its finite pointed set `M'` to a finite
pointed set `M`. We send this object to `M`. So the elements of `M` that are not in `M'` are
additional inputs that `x` does not use.

* `unusedInputsMap p : unusedInputs p ⟶ N(Fin∗)` is an ∞-operad
  (`isInfinityOperad_unusedInputsMap`), and an edge is inert if and only if its image in `X` and its
  image in the category of injective maps are inert (`isInertEdge_unusedInputsMap_iff`).
* A fibration of ∞-operads `q : X ⟶ Y` gives a fibration of ∞-operads between the ∞-operads with
  unused inputs (`isOperadFibration_unusedInputsLift`), because it is a base change of `q`.

With this construction a functor of two variables over a part of the smash product becomes a
bifunctor of ∞-operads over the whole smash product.

For the proof, let `A : M' ⟶ M` be an injective map and let `f` be an inert morphism with source
`M`. Then `f` lifts to a morphism of injective maps whose source component `f'` is inert, and we
combine it with a coCartesian lift of `f'` in `X`. For the morphisms `ρ M i` the source components
form an inert partition of `M'`. Hence `x` is a product of the targets of its lifts relative to `p`,
and this gives the decomposition of mapping spaces. In the same way a family of objects over `⟨1⟩`
is glued by choosing an object of `X` over the union of the sources.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (Inclusion IsInert IsInertPartition isInert_ρ isInertPartition_ρ ρ)
open FinitePointed.Inclusion

variable {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})

/-- The simplicial set of pairs of an object `x` of `X` and an injective map from its finite pointed
set `M'` to a finite pointed set `M`. We regard the elements of `M` outside of `M'` as unused
inputs. -/
noncomputable abbrev unusedInputs : SSet.{u} :=
  pullback p (nerveMap.{u, u} Inclusion.source)

/-- The map that sends a pair of an object `x` and an injective map `M' ⟶ M` to `M`. -/
noncomputable def unusedInputsMap : unusedInputs p ⟶ FinitePointed.nerve.{u} :=
  pullback.snd p (nerveMap.{u, u} Inclusion.source) ≫ nerveMap.{u, u} Inclusion.target

variable {p q}

/-- Every object is given by an object of `X` and an injective map. -/
private theorem exists_eq_pullbackVertex (x : (unusedInputs p) _⦋0⦌) :
    ∃ (x₀ : X _⦋0⦌) (A : Inclusion.{u})
      (h : p.app (op ⦋0⦌) x₀ = ComposableArrows.mk₀ (source.obj A)), x = pullbackVertex x₀ A h := by
  obtain ⟨A, hA⟩ := nerveEquiv.symm.surjective
    ((pullback.snd p (nerveMap.{u, u} Inclusion.source)).app (op ⦋0⦌) x)
  have h : p.app (op ⦋0⦌) ((pullback.fst p (nerveMap.{u, u} Inclusion.source)).app (op ⦋0⦌) x) =
      ComposableArrows.mk₀ (source.obj A) := by
    refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
      (g := nerveMap.{u, u} Inclusion.source)) (op ⦋0⦌)) x).trans ?_
    refine (congrArg ((nerveMap.{u, u} Inclusion.source).app (op ⦋0⦌)) hA.symm).trans ?_
    rfl
  refine ⟨_, A, h, SSet.yonedaEquiv.symm.injective ?_⟩
  rw [yonedaEquiv_symm_pullbackVertex]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  · rw [pullback.lift_snd, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← hA]
    rfl

private theorem const_pullbackVertex_fst {x : X _⦋0⦌} {A : Inclusion.{u}}
    (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (source.obj A)) {K : SSet.{u}} :
    (SSet.const (pullbackVertex x A h) : K ⟶ _) ≫ pullback.fst p _ = SSet.const x := by
  have := congrArg (· ≫ pullback.fst p _) (yonedaEquiv_symm_pullbackVertex h)
  rw [pullback.lift_fst, SSet.yonedaEquiv_symm_zero, SSet.const_comp] at this
  rw [SSet.const_comp]
  exact congrArg SSet.const (SSet.yonedaEquiv.symm.injective (by
    rwa [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]))

private theorem const_pullbackVertex_snd {x : X _⦋0⦌} {A : Inclusion.{u}}
    (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (source.obj A)) {K : SSet.{u}} :
    (SSet.const (pullbackVertex x A h) : K ⟶ _) ≫ pullback.snd p _ =
      SSet.const (HigherToposTheory.nerveVertex A) := by
  have := congrArg (· ≫ pullback.snd p _) (yonedaEquiv_symm_pullbackVertex h)
  rw [pullback.lift_snd, SSet.yonedaEquiv_symm_zero, SSet.const_comp] at this
  rw [SSet.const_comp]
  exact congrArg SSet.const (SSet.yonedaEquiv.symm.injective (by
    rwa [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]))

private theorem app_pullbackVertex {x : X _⦋0⦌} {A : Inclusion.{u}}
    (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (source.obj A)) :
    (unusedInputsMap p).app (op ⦋0⦌) (pullbackVertex x A h) =
      ComposableArrows.mk₀ (target.obj A) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_pullbackVertex, unusedInputsMap,
    pullback.lift_snd_assoc, SSet.const_comp]
  exact (SSet.yonedaEquiv_symm_zero _).symm

variable [X.Quasicategory] [Y.Quasicategory]

/-- The simplicial set of objects with unused inputs is an ∞-category. -/
instance : (unusedInputs p).Quasicategory := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  exact (HigherToposTheory.innerFibration_nerve_iff_quasicategory
    (pullback.snd p (nerveMap.{u, u} Inclusion.source))).1 inferInstance

/-- A pair of a coCartesian lift in `X` and a morphism of injective maps with inert source component
is a coCartesian lift. -/
private theorem isCocartesianLift_pullbackEdge {x y : X _⦋0⦌} {e : Edge x y} {A B : Inclusion.{u}}
    {φ : A ⟶ B} (he : IsCocartesianLift p e (source.map φ)) (hφ : IsInert (source.map φ)) :
    IsCocartesianLift (unusedInputsMap p) (pullbackEdge e φ he.1) (target.map φ) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have h : SSet.yonedaEquiv.symm (pullbackEdge e φ he.1).edge ≫
      pullback.snd p (nerveMap.{u, u} Inclusion.source) = nerveEdge φ := by
    rw [yonedaEquiv_symm_pullbackEdge, pullback.lift_snd]
  have := isStronglyCocartesian_target φ hφ
  refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_,
    isCocartesianEdge_of_isPullback_comp (IsPullback.of_hasPullback _ _) _ ?_ ?_⟩
  · rw [unusedInputsMap, ← Category.assoc, h, nerveEdge_comp_nerveMap]
  · rw [yonedaEquiv_symm_pullbackEdge, pullback.lift_fst]
    exact he.2
  · rw [h]
    exact isCocartesianEdge_nerveMap Inclusion.target φ

private theorem hasInertLifts_unusedInputsMap (hp : HasInertLifts p) :
    HasInertLifts (unusedInputsMap p) := by
  intro M N f hf x hx
  obtain ⟨x, A, h, rfl⟩ := exists_eq_pullbackVertex x
  obtain rfl : target.obj A = M :=
    congrArg nerveEquiv ((app_pullbackVertex h).symm.trans hx)
  obtain ⟨S, s, hs, φ, rfl, hφ⟩ := exists_lift A f hf
  obtain ⟨y, e, he⟩ := hp _ _ _ hφ x h
  exact ⟨_, _, isCocartesianLift_pullbackEdge he hφ⟩

/-- Suppose that `p` has inert lifts. An edge of `unusedInputs p` is inert if and only if its image
in `X` is inert and its image in the category of injective maps is inert. -/
theorem isInertEdge_unusedInputsMap_iff (hp : HasInertLifts p)
    (e : (Δ[1] : SSet.{u}) ⟶ unusedInputs p) :
    IsInertEdge (unusedInputsMap p) e ↔
      IsInertEdge p (e ≫ pullback.fst p (nerveMap.{u, u} Inclusion.source)) ∧
      IsInertEdge (nerveMap.{u, u} Inclusion.target)
        (e ≫ pullback.snd p (nerveMap.{u, u} Inclusion.source)) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  constructor
  · intro he
    obtain ⟨x, z, e, rfl⟩ : ∃ (x z : (unusedInputs p) _⦋0⦌) (k : Edge x z),
        SSet.yonedaEquiv.symm k.edge = e :=
      ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
    obtain ⟨M, N, f, hf, he⟩ := isInertEdge_iff.1 he
    obtain ⟨x, A, h, rfl⟩ := exists_eq_pullbackVertex x
    obtain rfl : target.obj A = M :=
      congrArg nerveEquiv ((app_pullbackVertex h).symm.trans he.1.source)
    -- compare the edge with the chosen lift
    obtain ⟨S, s, hs, φ, rfl, hφ⟩ := exists_lift A f hf
    obtain ⟨y, d, hd⟩ := hp _ _ _ hφ x h
    obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := (isCocartesianLift_pullbackEdge hd hφ).exists_invStruct he
    have key {Z : SSet.{u}} [Z.Quasicategory] (G : unusedInputs p ⟶ Z)
        (r : Z ⟶ FinitePointed.nerve.{u})
        (h : IsInertEdge r (SSet.yonedaEquiv.symm (pullbackEdge d φ hd.1).edge ≫ G)) :
        IsInertEdge r (SSet.yonedaEquiv.symm e.edge ≫ G) := by
      have hk : IsIso (HomotopyCategory.homMk (k.map G)) :=
        (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map G⟩
      have := Module.OperadicModuleTildeAlgebras.isInertEdge_of_simplex (p := r)
        (SSet.yonedaEquiv.symm τ.simplex ≫ G)
      rw [τ.δ_one_yonedaEquiv_symm_assoc, τ.δ_two_yonedaEquiv_symm_assoc,
        τ.δ_zero_yonedaEquiv_symm_assoc] at this
      refine this h (Module.OperadicModuleTildeAlgebras.isInertEdge_of_isEquivalenceEdge ?_)
      rw [SSet.yonedaEquiv_symm_comp]
      exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (k.map G)).2 hk
    have := isStronglyCocartesian_target φ hφ
    refine ⟨key _ _ ?_, key _ _ ?_⟩
    · rw [yonedaEquiv_symm_pullbackEdge, pullback.lift_fst]
      exact isInertEdge_iff.2 ⟨_, _, _, hφ, hd⟩
    · rw [yonedaEquiv_symm_pullbackEdge, pullback.lift_snd]
      exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap _ _, hf⟩, isCocartesianEdge_nerveMap target φ⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, isCocartesianEdge_of_isPullback_comp (IsPullback.of_hasPullback _ _) _ h₁.2 h₂.2⟩
    rw [unusedInputsMap, ← Category.assoc]
    exact h₂.1

private theorem hasInertProducts_unusedInputsMap (hp : IsInfinityOperad p) :
    HasInertProducts (unusedInputsMap p) (unusedInputsMap p) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : InnerFibration (unusedInputsMap p) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have : InnerFibration (nerveMap.{u, u} Inclusion.target) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  intro N x hx z e he
  obtain ⟨x, A, h, rfl⟩ := exists_eq_pullbackVertex x
  obtain rfl : target.obj A = N := congrArg nerveEquiv ((app_pullbackVertex h).symm.trans hx)
  choose S s hs φ hφ hφ' using fun i ↦ exists_lift A (ρ _ i) (isInert_ρ _ i)
  choose y d hd using fun i ↦ hp.1 _ _ _ (hφ' i) x h
  have hd' (i) := isCocartesianLift_pullbackEdge (hd i) (hφ' i)
  refine (isRelativeProduct_iff_of_isCocartesianLift he fun i ↦ hφ i ▸ hd' i).2 ?_
  have hδ {a b : (unusedInputs p) _⦋0⦌} (d : Edge a b) :
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm d.edge = SSet.const a := by
    rw [d.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_discreteCone (pullbackVertex x A h)
    (fun i ↦ SSet.yonedaEquiv.symm (pullbackEdge (d i) (φ i) (hd i).1).edge) fun i ↦ hδ _
  refine ⟨c, hc, hc', ?_⟩
  have hpart : IsInertPartition fun i ↦ source.map (φ i) :=
    isInertPartition_source φ hφ' ((funext hφ : (fun i ↦ target.map (φ i)) = ρ _) ▸
      isInertPartition_ρ (target.obj A))
  -- the image in the category of injective maps
  have h₁ : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram
      (nerveMap.{u, u} Inclusion.target)
      (c ≫ pullback.snd p (nerveMap.{u, u} Inclusion.source)) := by
    have hq := hasInertProducts_iff_hasSegalMappingSpaces.2 isInfinityOperad_nerveMap_target.2.1
      _ (nerveEquiv.symm A) (nerveMap_app_mk₀_eq_iff.2 rfl) (fun i ↦ nerveEquiv.symm _)
      (fun i ↦ nerve.edgeMk (φ i)) fun i ↦ by
        have := @isCocartesianLift_nerveMap _ _ _ _ target _ _ (φ i) _ _ _
          (isStronglyCocartesian_target (φ i) (hφ' i))
        exact hφ i ▸ this
    refine (isRelativeProduct_iff ?_ fun i ↦ ?_).1 hq
    · rw [← Category.assoc, hc, const_pullbackVertex_snd]
      rfl
    · rw [← Category.assoc, hc', yonedaEquiv_symm_pullbackEdge, pullback.lift_snd]
      rfl
  -- the image in `X`
  have h₂ : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram p
      (c ≫ pullback.fst p (nerveMap.{u, u} Inclusion.source)) := by
    have hq := hasInertProducts_iff_hasSegalMappingSpaces.2 hp.2.1
    refine (isRelativeProduct_iff ?_ fun i ↦ ?_).1
      ((isRelativeProduct_iff_isInertProduct hp.1 hpart h hd fun i ↦
        hq _ _ (hd i).1.target).2 (hq _ _ h))
    · rw [← Category.assoc, hc, const_pullbackVertex_fst]
    · rw [← Category.assoc, hc', yonedaEquiv_symm_pullbackEdge, pullback.lift_fst]
  exact (isRelativeLimitDiagram_iff_comp _ _ h₁).1
    (isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _) h₂)

/-- If `p` is an ∞-operad, then so is the map `unusedInputsMap p`. -/
theorem isInfinityOperad_unusedInputsMap (hp : IsInfinityOperad p) :
    IsInfinityOperad (unusedInputsMap p) := by
  refine ⟨hasInertLifts_unusedInputsMap hp.1,
    hasInertProducts_iff_hasSegalMappingSpaces.1 (hasInertProducts_unusedInputsMap hp),
    fun N z hz ↦ ?_⟩
  have hz' (i) : ∃ (w : X _⦋0⦌) (S : FinitePointed.{u}) (s : S ⟶ FinitePointed.obj 1)
      (hs : Function.Injective s.toFun) (h : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ S),
      z i = pullbackVertex w (mk s hs) h := by
    obtain ⟨w, A, h, hw⟩ := exists_eq_pullbackVertex (z i)
    have hA : target.obj A = FinitePointed.obj 1 :=
      congrArg nerveEquiv ((app_pullbackVertex h).symm.trans
        ((congrArg ((unusedInputsMap p).app (op ⦋0⦌)) hw.symm).trans (hz i)))
    obtain ⟨⟨S, M, s⟩, hs⟩ := A
    obtain rfl : M = FinitePointed.obj 1 := hA
    exact ⟨w, S, s, hs, h, hw⟩
  choose w S s hs h hz' using hz'
  obtain rfl : z = fun i ↦ pullbackVertex (w i) (mk (s i) (hs i)) (h i) := funext hz'
  obtain ⟨T, t, ht, e, he⟩ := exists_family N S s hs
  have hpart : IsInertPartition fun i ↦ source.map (e i) :=
    isInertPartition_source e (fun i ↦ (he i).2)
      ((funext fun i ↦ (he i).1 : (fun i ↦ target.map (e i)) = ρ N) ▸ isInertPartition_ρ N)
  obtain ⟨x, d, hx, hd⟩ :=
    SmashPattern.Decomposition.lift ⟨hpart.1, hpart.exists_equiv⟩ hp w h
  exact ⟨pullbackVertex x (mk t ht) hx, fun i ↦ pullbackEdge (d i) (e i) (hd i).1,
    app_pullbackVertex _, fun i ↦ (he i).1 ▸ isCocartesianLift_pullbackEdge (hd i) (he i).2⟩

section Map

variable (q : X ⟶ Y) (r : Y ⟶ FinitePointed.nerve.{u})

omit [X.Quasicategory] [Y.Quasicategory] in
/-- A map of simplicial sets over the nerve of the category of finite pointed sets gives a map
between the simplicial sets with unused inputs. -/
noncomputable def unusedInputsLift : unusedInputs (q ≫ r) ⟶ unusedInputs r :=
  pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The map `unusedInputsLift q r` is `q` on the component in `X`. -/
@[reassoc (attr := simp)]
theorem unusedInputsLift_fst :
    unusedInputsLift q r ≫ pullback.fst r (nerveMap.{u, u} Inclusion.source) =
      pullback.fst (q ≫ r) (nerveMap.{u, u} Inclusion.source) ≫ q :=
  pullback.lift_fst _ _ _

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The map `unusedInputsLift q r` is the identity on the injective maps. -/
@[reassoc (attr := simp)]
theorem unusedInputsLift_snd :
    unusedInputsLift q r ≫ pullback.snd r (nerveMap.{u, u} Inclusion.source) =
      pullback.snd (q ≫ r) (nerveMap.{u, u} Inclusion.source) :=
  pullback.lift_snd _ _ _

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The map between the simplicial sets with unused inputs is a base change. -/
theorem isPullback_unusedInputsLift :
    IsPullback (pullback.fst (q ≫ r) (nerveMap.{u, u} Inclusion.source)) (unusedInputsLift q r) q
      (pullback.fst r (nerveMap.{u, u} Inclusion.source)) :=
  IsPullback.of_bot
    (by simpa using IsPullback.of_hasPullback (q ≫ r) (nerveMap.{u, u} Inclusion.source))
    (unusedInputsLift_fst q r).symm (IsPullback.of_hasPullback r _)

variable {q r}

/-- A fibration of ∞-operads gives a fibration between the ∞-operads with unused inputs. -/
theorem isOperadFibration_unusedInputsLift (hX : IsInfinityOperad (q ≫ r)) (hY : IsInfinityOperad r)
    (hq : IsOperadFibration (q ≫ r) r q) :
    IsOperadFibration (unusedInputsMap (q ≫ r)) (unusedInputsMap r) (unusedInputsLift q r) := by
  refine ⟨⟨unusedInputsLift_snd_assoc q r _, fun e he ↦ ?_⟩,
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2
      (categoricalFibrations.of_isPullback (isPullback_unusedInputsLift q r)
        ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
          hq.2))⟩
  rw [isInertEdge_unusedInputsMap_iff hX.1] at he
  rw [isInertEdge_unusedInputsMap_iff hY.1, Category.assoc, Category.assoc, unusedInputsLift_fst,
    unusedInputsLift_snd, ← Category.assoc]
  exact ⟨hq.1.2 _ he.1, he.2⟩

end Map

end HigherAlgebra.Operad
