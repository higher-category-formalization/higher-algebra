module

public import HigherAlgebra.Operad.DirectSum
-- Use `isCocartesianEdge_comp_iff`, which compares coCartesian edges for `p` and for `p ≫ q`.
import all HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Nerve.Cones
-- Use `isInfinityOperad_of_iso`: the axioms of an ∞-operad are invariant under isomorphisms.
import all HigherAlgebra.Operad.MonoidalEnvelope
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Categories of operators with coCartesian inert morphisms

Let `P : A ⥤ Fin∗` be a functor such that `N(A)` is an ∞-operad in which every edge over an inert
morphism is coCartesian (`IsInertOperad`). This property is invariant under isomorphisms of `A`.
Morphisms over the projections `ρ i` exhibit an object of `A` as a direct sum, and for a coCartesian
fibration over `N(A)` the edges over inert morphisms are coCartesian relative to `N(A)` if and only
if they are coCartesian relative to `N(Fin∗)`.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A pointed map is inert if each element of the target is the image of exactly one element. -/
theorem FinitePointed.isInert_of_eq_some {M N : FinitePointed.{u}} {f : M ⟶ N}
    {g : ULift.{u} (Fin N.arity) → ULift.{u} (Fin M.arity)}
    (h : ∀ a k, f.toFun (some a) = some k ↔ a = g k) : IsInert f := fun k ↦
  ⟨some (g k), (h _ _).2 rfl, fun x hx ↦ by
    cases x with
    | none => cases f.map_point.symm.trans hx
    | some a => exact congrArg some ((h _ _).1 hx)⟩

/-- The relation on the source of `f : M ⟶ N` for the composite of `f` with the projection to `i`:
the elements `a` and `b` lie over `i`, and they satisfy the relation `p` of the fiber. -/
theorem FinitePointed.exists_fiber_rel_iff {M N : FinitePointed.{u}} {f : M ⟶ N} {i} {a b}
    {p : Prop} :
    (∃ k l, f.toFun (some a) = some k ∧ f.toFun (some b) = some l ∧ (k = i ∧ l = i) ∧
      (k = l → (∃ j, f.toFun (some a) = some j ∧ f.toFun (some b) = some j) ∧ p)) ↔
      f.toFun (some a) = some i ∧ f.toFun (some b) = some i ∧ p := by
  constructor
  · rintro ⟨_, _, ha, hb, ⟨rfl, rfl⟩, h⟩
    exact ⟨ha, hb, (h rfl).2⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨i, i, ha, hb, ⟨rfl, rfl⟩, fun _ ↦ ⟨⟨i, ha, hb⟩, h⟩⟩

namespace Operad

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- The nerve of `P` is an ∞-operad in which every edge over an inert morphism is coCartesian. -/
def IsInertOperad (P : A ⥤ FinitePointed.{u}) : Prop :=
  IsInfinityOperad (nerveMap.{u, u} P) ∧ ∀ {a b : A} (φ : a ⟶ b), FinitePointed.IsInert (P.map φ) →
    IsCocartesianEdge (nerveMap.{u, u} P) (SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge)

namespace IsInertOperad

/-- The property `IsInertOperad` is invariant under isomorphisms of categories. -/
theorem of_functor {P : B ⥤ FinitePointed.{u}} (F : A ⥤ B) [F.Full] [F.Faithful]
    (hF : Function.Bijective F.obj) (h : IsInertOperad (F ⋙ P)) : IsInertOperad P := by
  have := Nerve.isIso_nerveMap F hF
  refine ⟨MonoidalEnvelope.isInfinityOperad_of_iso (asIso (nerveMap F)) rfl h.1,
    fun {a b} φ hφ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hF.2 a
  obtain ⟨b, rfl⟩ := hF.2 b
  obtain ⟨φ, rfl⟩ := F.map_surjective φ
  refine (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2 <|
    LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback (p := nerveMap (F ⋙ P))
    (p' := nerveMap P) (b := 𝟙 _) (.of_horiz_isIso (fst := inv (nerveMap F)) ⟨by
      rw [Category.comp_id, IsIso.inv_comp_eq]; rfl⟩) _
      ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_)
  convert h.2 φ hφ using 1
  rw [IsIso.comp_inv_eq, SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (nerveMap_app_mk₁ F φ).symm

variable {P : A ⥤ FinitePointed.{u}} (h : IsInertOperad P)

include h

/-- Morphisms over the morphisms `ρ i` exhibit their source as a direct sum. -/
theorem isDirectSum {a : A} {b : ULift.{u} (Fin (P.obj a).arity) → A} (φ : ∀ i, a ⟶ b i)
    (hφ : ∀ i, ComposableArrows.mk₁ (P.map (φ i)) = ComposableArrows.mk₁ ((P.obj a).ρ i))
    (hφ' : ∀ i, FinitePointed.IsInert (P.map (φ i))) :
    IsDirectSum (N := P.obj a) (nerveMap.{u, u} P) (fun i ↦ ComposableArrows.mk₀ (b i))
      (ComposableArrows.mk₀ a) fun i ↦ nerve.edgeMk (φ i) :=
  ⟨ComposableArrows.ext₀ rfl, fun i ↦ ⟨(nerveMap_app_mk₁ P (φ i)).trans (hφ i), h.2 _ (hφ' i)⟩⟩

/-- For edges over inert morphisms, the relative notions of coCartesian edges over `N(A)` and over
`N(Fin∗)` agree. -/
theorem exists_isInert_and_isCocartesianEdge_iff {X : SSet.{u}} {q : X ⟶ nerve A}
    (hq : IsCocartesianFibration q) {e : (Δ[1] : SSet.{u}) ⟶ X} {a b : A} (φ : a ⟶ b)
    (hφ : FinitePointed.IsInert (P.map φ))
    (he : e ≫ q = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) :
    ((∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        e ≫ q ≫ nerveMap P = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
          FinitePointed.IsInert f) ∧ IsCocartesianEdge (q ≫ nerveMap P) e) ↔
      IsCocartesianEdge q e := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h' := MarkedOver.isCocartesianEdge_comp_iff q (nerveMap P) e (he ▸ h.2 φ hφ)
  refine ⟨fun h ↦ h'.1 h.2, fun h ↦ ⟨⟨_, _, _, ?_, hφ⟩, h'.2 h⟩⟩
  rw [← Category.assoc, he, SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (nerveMap_app_mk₁ P φ)

end IsInertOperad

end Operad

end HigherAlgebra
