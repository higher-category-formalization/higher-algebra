module

public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.InertPartitionLift
import HigherAlgebra.Quasicategory.CocartesianSectionRestriction
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Restriction of maps of ∞-operads along a functor with inert legs

Let `d : Q ⟶ N(E)` be a coCartesian fibration of ∞-operads, where `E` is a category over finite
pointed sets, and let `q : Z ⟶ Q` be a fibration of ∞-operads. Let `G : C ⥤ E` be a functor.
Suppose that the arrows from each object `x` of `E` to the objects `G c` factor in exactly one way
through a given family of inert arrows, the legs of `x`, and that the legs of `x` identify the
ordinary elements of `x` with the disjoint union of those of their targets. Then restriction to
`Q ×_{N(E)} N(C)` is a trivial Kan fibration on the sections of `q` that send coCartesian lifts of
the legs to inert edges (`exists_trivialKanFibrations_restriction_of_isInert`).

A cone of inert edges over the legs is a limit relative to `q`, and such cones exist in `Z`. So the
statement is a case of `exists_trivialKanFibrations_restriction_of_isPullback`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge overMappingSpace
  simplicialLeftCone simplicialLeftConePoint trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

variable {C E : Type u} [SmallCategory C] [SmallCategory E] {Q Z : SSet.{u}} [Q.Quasicategory]
  [Z.Quasicategory] {π : E ⥤ FinitePointed.{u}} {d : Q ⟶ nerve E} {q : Z ⟶ Q}

/-- Let `d : Q ⟶ N(E)` be a coCartesian fibration of ∞-operads and `q : Z ⟶ Q` a fibration of
∞-operads. Suppose that the arrows from an object `x` of `E` to the values of `G : C ⥤ E` factor in
exactly one way through the inert arrows `f x j`, that these identify the ordinary elements of `x`
with the disjoint union of those of their targets, and that they contain the identities of the
values of `G` up to isomorphism. Let `P` be the class of sections of `q` that send coCartesian lifts
of the `f x j` to inert edges. Then the restriction map from these sections to the maps over `Q`
from the base change of `G`, or from a simplicial set `K` categorically equivalent to it, is a
trivial Kan fibration. -/
theorem exists_trivialKanFibrations_restriction_of_isInert (hE : HasInertLifts (nerveMap.{u, u} π))
    (hd : IsCocartesianFibration d) (hQ : IsInfinityOperad (d ≫ nerveMap.{u, u} π))
    (hq : IsOperadFibration (q ≫ d ≫ nerveMap.{u, u} π) (d ≫ nerveMap.{u, u} π) q)
    (hZ : IsInfinityOperad (q ≫ d ≫ nerveMap.{u, u} π)) {G : C ⥤ E} {A : SSet.{u}}
    {k : A ⟶ nerve C} {s : A ⟶ Q} (sq : IsPullback k s (nerveMap G) d)
    {J : E → Type u} [∀ x, Nonempty (J x)] {c : ∀ x, J x → C} (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : E) (b : C) (g : x ⟶ G.obj b), ∃! y : Σ j, (c x j ⟶ b), f x y.1 ≫ G.map y.2 = g)
    (hG : ∀ b : C, ∃ (j : J (G.obj b)) (g : c _ j ⟶ b), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _)
    (hi : ∀ x j, IsInertEdge (nerveMap.{u, u} π) (nerveEdge (f x j)))
    (α : ∀ x, (Σ j, ULift.{u} (Fin (π.obj (G.obj (c x j))).arity)) ≃
      ULift.{u} (Fin (π.obj x).arity))
    (hα : ∀ x s, (π.map (f x s.1)).toFun (some (α x s)) = some s.2)
    {P : (Q ⟶ Z) → Prop} (hP : ∀ F, F ≫ q = 𝟙 _ → (P F ↔ ∀ x j (e : (Δ[1] : SSet.{u}) ⟶ Q),
      e ≫ d = nerveEdge (f x j) → IsCocartesianEdge d e →
        IsInertEdge (q ≫ d ≫ nerveMap.{u, u} π) (e ≫ F)))
    {K : SSet.{u}} (r : K ⟶ A) (hr : categoricalEquivalences r) [Mono (r ≫ s)] {g : K ⟶ Q}
    (hg : r ≫ s = g) :
    ∃ R : (mapsOverSubcomplex (𝟙 _) q P : SSet.{u}) ⟶ overMappingSpace (Over.mk g) (Over.mk q),
      R ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint g) =
        mapsOverInclusion (𝟙 _) q P ≫ (pre g).app Z ∧ trivialKanFibrations R := by
  have : InnerFibration (q ≫ d ≫ nerveMap.{u, u} π) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have hqc := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1
    hq.2
  -- An edge over a leg is inert if and only if it is coCartesian.
  have hm (x j) {X : SSet.{u}} {p : X ⟶ nerve E} {e : (Δ[1] : SSet.{u}) ⟶ X}
      (he : e ≫ p = nerveEdge (f x j)) : e ≫ p ≫ nerveMap.{u, u} π = nerveEdge (π.map (f x j)) := by
    rw [reassoc_of% he, nerveEdge_comp_nerveMap]
  have hl (x j) {e : (Δ[1] : SSet.{u}) ⟶ Q} (he : e ≫ d = nerveEdge (f x j))
      (he' : IsCocartesianEdge d e) : IsInertEdge (d ≫ nerveMap.{u, u} π) e :=
    (hE.isInertEdge_comp_iff hd).2 ⟨he ▸ hi x j, he'⟩
  have hi' (x j) : IsInert (π.map (f x j)) := by
    obtain ⟨⟨M, N, g, hg, hg'⟩, -⟩ := hi x j
    rw [nerveEdge_comp_nerveMap] at hg
    have key (a : Arrow FinitePointed.{u}) (ha : Arrow.mk g = a) : IsInert a.hom := ha ▸ hg'
    exact key (Arrow.mk (π.map (f x j))) (ComposableArrows.arrowEquiv.symm.injective
      (SSet.yonedaEquiv.symm.injective hg.symm))
  refine exists_trivialKanFibrations_restriction_of_isPullback hd hqc (v := d ≫ nerveMap.{u, u} π)
    sq f hf hG (fun x k h₁ h₂ h₃ ↦ ?_) (fun x y e z h ↦ ?_) (fun F hF ↦ (hP F hF).trans ?_) r hr hg
  · have h (j) : (discreteConeLeg j ≫ k) ≫ q ≫ d ≫ nerveMap.{u, u} π =
        nerveEdge (π.map (f x j)) := by
      simpa using hm x j (p := q ≫ d) (e := discreteConeLeg j ≫ k) (by simpa using h₁ j)
    obtain ⟨j₀⟩ := (inferInstance : Nonempty (J x))
    let y : Z _⦋0⦌ := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ k)
    have hy : simplicialLeftConePoint.app _ ≫ k = SSet.const y :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    refine hq.isRelativeLimitDiagram_of_isInertEdge hZ.1 hZ.2.1 hQ.1 hQ.2.1 (α x) (hα x) ?_ hy
      (fun j ↦ ⟨⟨_, _, _, h j, hi' x j⟩, h₃ j⟩) h
    have h' : (SSet.const ((q ≫ d ≫ nerveMap.{u, u} π).app _ y) : (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.const (HigherToposTheory.nerveVertex (π.obj x)) := by
      rw [← δ_one_nerveEdge (π.map (f x j₀)), ← h j₀, ← SSet.const_comp, ← hy,
        ← δ_one_discreteConeLeg j₀]
      simp only [Category.assoc]
    exact (const_vertex_injective h').trans (ComposableArrows.ext₀ rfl)
  · choose h₁ h₂ h₃ h₄ using h
    have hz (j) : q.app (op ⦋0⦌) (z j) = Q.δ 0 (SSet.yonedaEquiv (e j)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₄ j, SSet.const_comp, SSet.yonedaEquiv_const]
    let e' (j) : Edge y (q.app (op ⦋0⦌) (z j)) := Edge.mk (SSet.yonedaEquiv (e j))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁ j, SSet.yonedaEquiv_const]) (hz j).symm
    have he' (j) : SSet.yonedaEquiv.symm (e' j).edge = e j := Equiv.symm_apply_apply _ _
    have hl' (j) : IsCocartesianLift (d ≫ nerveMap.{u, u} π) (e' j) (π.map (f x j)) :=
      ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ((congrArg (· ≫ _) (he' j)).trans (hm x j (h₂ j))),
        (he' j).symm ▸ (hl x j (h₂ j) (h₃ j)).2⟩
    obtain ⟨j₀⟩ := (inferInstance : Nonempty (J x))
    obtain ⟨w, rfl, hw⟩ := hq.exists_edges_of_isInert hQ hZ (hi' x) (α x) (hα x)
      (hl' j₀).1.source z e' hl'
    choose g hg hg' using hw
    refine ⟨w, fun j ↦ SSet.yonedaEquiv.symm (g j).edge, rfl, fun j ↦
      ⟨(g j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _),
        (g j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _), ?_, hg' j⟩⟩
    rw [SSet.yonedaEquiv_symm_comp, hg j, he' j]
  · exact forall_congr' fun x ↦ forall_congr' fun j ↦ forall_congr' fun e ↦
      forall_congr' fun h ↦ forall_congr' fun h' ↦ ⟨fun H ↦ H.2, fun H ↦
        ⟨⟨_, _, _, by rw [Category.assoc, reassoc_of% hF, hm x j h], hi' x j⟩, H⟩⟩

end HigherAlgebra.Operad
