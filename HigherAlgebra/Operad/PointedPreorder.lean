module

public import HigherAlgebra.ColoredOperad.PointedPreorder
public import HigherAlgebra.Operad.OperadMap
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.OfColoredOperad
import HigherAlgebra.Operad.OperadMapLifts
import HigherAlgebra.Quasicategory.NerveCocartesianFibration
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A map of ∞-operads that is only an equivalence on fibers

Let `α` be a preorder with a chosen element `a`. The nerve of the category of operators of
`ColoredOperad.ofPointedPreorder a` is an ∞-operad with a coCartesian fibration to the ∞-operad with
one operation in each of the arities `0` and `1`. So it is a monoidal ∞-category over the latter,
which amounts to the preorder `α` with the object `a`.

Let `a ≤ b`. The functor `PointedPreorder.changePoint` gives a map of ∞-operads from the one of `b`
to the one of `a` (`isOperadMap_nerveMap_changePoint`). It is an isomorphism on the fiber over each
object (`isIso_baseChangeMap_changePoint`), because the operations without inputs do not occur in
the fibers. But it is an equivalence only if `b ≤ a` (`le_of_categoricalEquivalences_changePoint`).
Indeed, there is an operation without inputs with output `a` for the chosen element `a`, and an
equivalence gives one for `b`. So a map of ∞-operads between monoidal ∞-categories that is an
equivalence on the underlying ∞-categories does not need to be an equivalence.
-/

public section

open CategoryTheory HigherAlgebra.ColoredOperad HigherAlgebra.ColoredOperad.PointedPreorder
  HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration baseChangeMap baseChangeMap_fst
  isPullback_baseChangeMap)
open LeanFormalizations.Quasicategories (
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {α : Type u} [Preorder α] {a b : α}

variable (a) in
/-- The nerve of the functor that forgets the colors is a coCartesian fibration. -/
theorem isCocartesianFibration_nerveMap_forget :
    IsCocartesianFibration (nerveMap.{u, u} (forget a)) :=
  isCocartesianFibration_nerveMap _ fun A _ f ↦ exists_isStronglyCocartesian_forget A f

/-- Whether an edge is a coCartesian lift depends only on the underlying simplex. -/
private theorem isCocartesianLift_of_edge_eq {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}
    {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (he : IsCocartesianLift q e f) :
    IsCocartesianLift q e' f :=
  ⟨Eq.trans (congrArg (q.app (op ⦋1⦌)) h.symm) he.1, h ▸ he.2⟩

/-- If `a ≤ b`, then the identity on objects gives a map of ∞-operads from the ∞-operad of the
preorder with the element `b` to the one with the element `a`. -/
theorem isOperadMap_nerveMap_changePoint (h : a ≤ b) :
    IsOperadMap (nerveMap.{u, u} (ofPointedPreorder b).projection)
      (nerveMap.{u, u} (ofPointedPreorder a).projection) (nerveMap.{u, u} (changePoint h)) := by
  refine isOperadMap_of_exists_lift rfl fun M N f hf x hx ↦ ?_
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
  choose s hs using fun j ↦
    Nat.card_eq_one_iff_exists.1 ((FinitePointed.isInert_iff_card_fiber f).1 hf j)
  refine ⟨_, nerve.edgeMk (Operators.lift A f s hs),
    isCocartesianLift_nerveMap (h := Operators.isStronglyCocartesian_lift A f s hs) _ f,
    isCocartesianLift_of_edge_eq ?_ (isCocartesianLift_nerveMap
      (h := Operators.isStronglyCocartesian_lift ((changePoint h).obj A) f s hs) _ f)⟩
  exact (nerveMap_app_mk₁ (changePoint h) (Operators.lift A f s hs)).symm

/-! ### Fibers -/

/-- The map of fibers given by a monomorphism `F` is an isomorphism if the simplices of `Y` in the
fiber belong to the image of `F`. -/
private theorem isIso_baseChangeMap {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F : X ⟶ Y}
    [Mono F] (w : F ≫ q = p) (s : S _⦋0⦌)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (y : Y.obj n),
      q.app n y = (SSet.const s : Y ⟶ S).app n y → ∃ x, F.app n x = y) :
    IsIso (baseChangeMap w (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := by
  let c : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have hr : Subcomplex.range (pullback.fst q c) ≤ Subcomplex.range F := by
    rintro n _ ⟨z, rfl⟩
    refine h n _ ?_
    have e : pullback.fst q c ≫ q = pullback.fst q c ≫ SSet.const s := by
      rw [pullback.condition, SSet.comp_const, SSet.comp_const]
    exact ConcreteCategory.congr_hom (congr_app e n) z
  let l : pullback q c ⟶ X :=
    Subcomplex.lift (pullback.fst q c) hr ≫ inv (Subcomplex.toRange F)
  have hl : l ≫ F = 𝟙 _ ≫ pullback.fst q c := by
    simp only [l, Category.assoc, Category.id_comp]
    rw [(IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι F).symm, Subcomplex.lift_ι]
  have sq := isPullback_baseChangeMap w c
  have : Mono (baseChangeMap w c) :=
    (MorphismProperty.monomorphisms SSet.{u}).of_isPullback sq ‹Mono F›
  refine ⟨sq.lift l (𝟙 _) hl, ?_, sq.lift_snd _ _ _⟩
  rw [← cancel_mono (baseChangeMap w c), Category.assoc, sq.lift_snd, Category.comp_id,
    Category.id_comp]

/-- The simplices of the nerve of `B` that are degeneracies of a vertex are diagrams of
isomorphisms. -/
private theorem isIso_map_const {B : Type u} [SmallCategory B] {n : ℕ}
    (T : (nerve B) _⦋0⦌) {i j : Fin (n + 1)} (f : i ⟶ j) :
    IsIso (((nerve B).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op T : Fin (n + 1) ⥤ B).map f) := by
  let T' : Fin 1 ⥤ B := T
  let g := (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom.monotone.functor
  have : IsIso (g.map f) :=
    ⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (T'.map (g.map f)))

/-- The map `changePoint` is an isomorphism on fibers. The base can be the nerve of any category `B`
such that the projection from the category of operators to finite pointed sets factors through `B`.
-/
theorem isIso_baseChangeMap_changePoint (h : a ≤ b) {B : Type u} [SmallCategory B]
    (Q : Operators a ⥤ B) (R : B ⥤ FinitePointed.{u})
    (hR : Q ⋙ R = (ofPointedPreorder a).projection) {p : nerve (Operators b) ⟶ nerve B}
    (w : nerveMap.{u, u} (changePoint h) ≫ nerveMap.{u, u} Q = p) (T : (nerve B) _⦋0⦌) :
    IsIso (baseChangeMap w (SSet.const T : (Δ[0] : SSet.{u}) ⟶ nerve B)) := by
  have : Mono (nerveMap.{u, u} (changePoint h)) := by
    have (n : SimplexCategoryᵒᵖ) : Mono ((nerveMap.{u, u} (changePoint h)).app n) := by
      refine (CategoryTheory.mono_iff_injective _).2 fun G G' e ↦ ?_
      exact comp_changePoint_injective h e
    exact NatTrans.mono_of_mono_app _
  refine isIso_baseChangeMap w T fun ⟨⟨n⟩⟩ G hG ↦ ?_
  let G' : Fin (n + 1) ⥤ Operators a := G
  refine exists_comp_changePoint_eq h G' fun {i j} f ↦ ?_
  have h₁ : IsIso ((G' ⋙ Q).map f) := by
    have hG' : G' ⋙ Q = (nerve B).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op T := hG
    rw [hG']
    exact isIso_map_const T f
  have h₂ : IsIso ((G' ⋙ Q ⋙ R).map f) := inferInstanceAs (IsIso (R.map ((G' ⋙ Q).map f)))
  rw [hR] at h₂
  exact h₂

/-! ### The map is not an equivalence -/

/-- If `changePoint` is an equivalence, then `b ≤ a`. -/
theorem le_of_categoricalEquivalences_changePoint (h : a ≤ b)
    (hF : categoricalEquivalences (nerveMap.{u, u} (changePoint h))) : b ≤ a := by
  have hF' := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hF).2
  let A (c : α) : Operators c := ⟨FinitePointed.obj 0, fun i ↦ i.down.elim0⟩
  let S (c : α) : Operators c := ⟨FinitePointed.obj 1, fun _ ↦ a⟩
  have hA {c d : α} (f : (A c).1 ⟶ (S d).1) (j) : IsEmpty (FinitePointed.Fiber f j) :=
    ⟨fun i ↦ i.1.down.elim0⟩
  let φ : A a ⟶ S a := ⟨⟨fun _ ↦ none, rfl⟩, fun j ↦ ⟨⟨by
    have := hA (c := a) (d := a) ⟨fun _ ↦ none, rfl⟩ j
    exact ⟨by simp, fun i ↦ isEmptyElim i, fun _ ↦ le_rfl⟩⟩⟩⟩
  obtain ⟨g, -, -⟩ := hF' (nerveEquiv.symm (A b)) (nerveEquiv.symm (S b))
  let v : (rightMappingSpace (X := nerve (Operators a)) (nerveEquiv.symm (A a))
    (nerveEquiv.symm (S a))) _⦋0⦌ := (rightMappingSpaceVertexEquiv _ _).symm (nerve.edgeMk φ)
  obtain ⟨ψ, -⟩ := nerve.edgeMk_surjective (rightMappingSpaceVertexEquiv _ _ (g.app (op ⦋0⦌) v))
  exact (ψ.2 ⟨0⟩).down.down.le_of_isEmpty (hA (c := b) (d := b) ψ.1 ⟨0⟩)

end HigherAlgebra.Operad
