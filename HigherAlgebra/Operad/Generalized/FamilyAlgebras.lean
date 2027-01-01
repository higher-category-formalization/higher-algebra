module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.Generalized.Families
-- Use the simultaneous lifts in a fiber and in the total space.
import all HigherAlgebra.Operad.Generalized.FamilyFibers
import HigherAlgebra.Operad.OperadMapLifts
-- Identify the representing family of maps over a base with the section family.
import all HigherToposTheory.Chapter1.MappingSpaces
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Algebras over a family of ∞-operads

For the restrictions in [HA Proposition 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279),
the algebra condition on a functor over `N(Fin∗)` can be tested on each vertex fiber. It suffices
to check one coCartesian lift of each inert morphism from each object. The family supplies such
lifts inside the fibers. Since the algebra subcomplex is full, the same test works in every degree.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  overMappingSpaceVertexEquiv_symm_apply)
open LeanFormalizations.Quasicategories (sectionSpaceRestriction sectionSpaceHomEquiv_comp_restriction)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "Maps" a:arg b:arg => overMappingSpace (Over.mk a) (Over.mk b)

private theorem restriction_vertex {A X Y B : SSet.{u}} {a : X ⟶ B} {q : Y ⟶ B} (i : A ⟶ X)
    (r : Maps a q ⟶ Maps (i ≫ a) q)
    (hr : (overMappingSpaceHomEquiv (Over.mk (i ≫ a)) (Over.mk q) _ r).val =
      i ▷ Maps a q ≫ (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) _ (𝟙 _)).val)
    (x : (Maps a q) _⦋0⦌) :
    (overMappingSpaceVertexEquiv _ _ (r.app (op ⦋0⦌) x)).left =
      i ≫ (overMappingSpaceVertexEquiv _ _ x).left := by
  have e : r = sectionSpaceRestriction i q a := by
    apply (overMappingSpaceHomEquiv (Over.mk (i ≫ a)) (Over.mk q) _).injective
    apply Subtype.ext
    rw [hr, ← Category.id_comp (sectionSpaceRestriction i q a)]
    exact (sectionSpaceHomEquiv_comp_restriction q a i (𝟙 _)).symm
  have vertex {Z : SSet.{u}} (b : Z ⟶ B) (v : (Maps b q) _⦋0⦌) :
      (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) Δ[0] (SSet.yonedaEquiv.symm v)).val =
        fst Z Δ[0] ≫ (overMappingSpaceVertexEquiv _ _ v).left := by
    have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk b) (Over.mk q)
      (overMappingSpaceVertexEquiv _ _ v)
    rwa [Equiv.symm_apply_apply] at h
  have w := vertex (i ≫ a) (r.app (op ⦋0⦌) x)
  rw [← SSet.yonedaEquiv_symm_comp, e] at w
  have w' := sectionSpaceHomEquiv_comp_restriction q a i (SSet.yonedaEquiv.symm x)
  have h := w.symm.trans (w'.trans (congrArg (i ▷ Δ[0] ≫ ·) (vertex a x)))
  let t := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  simpa only [t, e, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
    CartesianMonoidalCategory.lift_whiskerRight] using congrArg (t ≫ ·) h

variable {S O C : SSet.{u}} [S.Quasicategory] [O.Quasicategory]
  {p : O ⟶ S ⊗ FinitePointed.nerve.{u}} [InnerFibration p]
  (h : HasFiberwiseInertLifts p)

include h

local notation "pN" => p ≫ snd S FinitePointed.nerve
local notation "inc" s:arg => pullback.fst (p ≫ fst S FinitePointed.nerve)
  (SSet.const s : (Δ[0] : SSet) ⟶ S)

/-- The inclusion of each fiber preserves inert edges. -/
theorem isOperadMap_familyFiberInclusion (s : S _⦋0⦌) :
    IsOperadMap (familyFiberMap p s) pN (inc s) := by
  have := quasicategory_familyFiber p s
  refine isOperadMap_of_exists_lift rfl fun M N f hf x hx ↦ ?_
  obtain ⟨y, l, hl, hl', -⟩ := exists_fiber_lift h hf hx
  exact ⟨y, l, hl, hl'⟩

variable [C.Quasicategory] {q : C ⟶ FinitePointed.nerve.{u}}

/-- A functor over the pointed nerve is a map of ∞-operads exactly when its restriction to
each fiber is a map of ∞-operads. -/
theorem isOperadMap_iff_familyFibers {F : O ⟶ C} (w : F ≫ q = pN) :
    IsOperadMap pN q F ↔ ∀ s, IsOperadMap (familyFiberMap p s) q (inc s ≫ F) := by
  refine ⟨fun hF s ↦ (isOperadMap_familyFiberInclusion h s).comp hF, fun hF ↦ ?_⟩
  refine isOperadMap_of_exists_lift w fun M N f hf x hx ↦ ?_
  generalize hs : (p ≫ fst S FinitePointed.nerve.{u}).app (op ⦋0⦌) x = s
  obtain ⟨z, rfl⟩ := exists_fiber_vertex (p := p) hs
  obtain ⟨y, l, hl, hl', -⟩ := exists_fiber_lift h hf (c := s) (x := z) hx
  refine ⟨_, l.map (inc s), hl', ?_, ?_⟩
  · change (F ≫ q).app (op ⦋1⦌) (l.map (inc s)).edge = ComposableArrows.mk₁ f
    rw [w]
    exact hl'.1
  · have he := ((hF s).2 _ (isInertEdge_iff.2 ⟨M, N, f, hf, hl⟩)).2
    rw [SSet.yonedaEquiv_symm_comp] at he
    exact he

/-- The algebra subcomplex is the intersection of the inverse images of the algebra subcomplexes
of the fibers. The equation on `res` expresses restriction of the universal family of maps. -/
theorem algebraSubcomplex_eq_iInf_familyFibers
    (res : ∀ s, Maps pN q ⟶ Maps (familyFiberMap p s) q)
    (hr : ∀ s, (overMappingSpaceHomEquiv (Over.mk (familyFiberMap p s)) (Over.mk q) _ (res s)).val =
      inc s ▷ Maps pN q ≫ (overMappingSpaceHomEquiv (Over.mk pN) (Over.mk q) _ (𝟙 _)).val) :
    algebraSubcomplex pN q = ⨅ s, (algebraSubcomplex (familyFiberMap p s) q).preimage (res s) := by
  have test (x : (Maps pN q) _⦋0⦌) :
      operadMapProperty pN q (HomotopyCategory.mk x) ↔
        ∀ s, operadMapProperty (familyFiberMap p s) q (HomotopyCategory.mk ((res s).app _ x)) := by
    refine (isOperadMap_iff_familyFibers (q := q) h
      (Over.w (overMappingSpaceVertexEquiv (Over.mk pN) (Over.mk q) x))).trans ?_
    apply forall_congr'
    intro s
    rw [← restriction_vertex (inc s) _ (hr s) x]
    rfl
  ext d x
  rw [Subfunctor.iInf_obj, Set.mem_iInter]
  exact ⟨fun hx s v ↦ by
    rw [← NatTrans.naturality_apply]
    exact (test _).1 (hx v) s,
    fun hx v ↦ (test _).2 fun s ↦ by
      rw [NatTrans.naturality_apply]
      exact hx s v⟩

end HigherAlgebra.Operad
