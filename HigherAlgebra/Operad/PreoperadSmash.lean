module

public import HigherAlgebra.Operad.PreoperadModel
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import HigherAlgebra.Quasicategory.NerveCommaObject
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# The marked smash product and operadic fibrant replacement

For a bifunctor on finite pointed sets preserving pairs of inert arrows, the cartesian
product of marked simplicial sets over its nerve is again an ∞-preoperad. This applies to
the lexicographic smash product because a pair of ordinary elements has a unique preimage
when both coordinates do. A fibrant replacement of this marked product gives the map into
a marked ∞-operad used in the construction of tensor products of ∞-operads.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (IsInert)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp sharpSliceEnrichment_whiskerRight)
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge nerveProdComparison
  simplicialGeometricWeakEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

private theorem isInert_of_transport {A B C D : FinitePointed.{u}} (f : A ⟶ B)
    (h : A = C) (k : B = D) (hf : IsInert (eqToHom h.symm ≫ f ≫ eqToHom k)) : IsInert f := by
  subst C D
  simpa using hf

/-- A bifunctor satisfying the lexicographic smash formula preserves pairs of inert maps.
The order of the source and target grids uses the respective second arities. -/
theorem isInert_map_of_smash (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))
    (action : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let pair {m n : ℕ} (x : ULift.{u} (Fin m)) (y : ULift.{u} (Fin n)) :
          ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (x.down, y.down)⟩
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a)))
    {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') (hf : IsInert f)
    (hg : IsInert g) : IsInert (F.map (CategoryTheory.Prod.mkHom f g)) := by
  apply isInert_of_transport _ (h M N) (h M' N')
  let pair {m n : ℕ} : ULift.{u} (Fin m) × ULift.{u} (Fin n) ≃ ULift.{u} (Fin (m * n)) :=
    (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans (finProdFinEquiv.trans Equiv.ulift.symm)
  intro t
  obtain ⟨⟨a, b⟩, rfl⟩ := (pair (m := M'.arity) (n := N'.arity)).surjective t
  obtain ⟨x, hx, ux⟩ := hf a
  obtain ⟨y, hy, uy⟩ := hg b
  cases x with
  | none => rw [f.map_point] at hx; contradiction
  | some i =>
    cases y with
    | none => rw [g.map_point] at hy; contradiction
    | some j =>
      refine ⟨some (pair (i, j)), ?_, ?_⟩
      · exact (action f g i j).trans (by rw [hx, hy]; rfl)
      rintro (_ | k) hk
      · have h₀ := (eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫
          eqToHom (h M' N')).map_point
        exact absurd (h₀.symm.trans hk) (Option.some_ne_none _).symm
      obtain ⟨⟨i', j'⟩, rfl⟩ := (pair (m := M.arity) (n := N.arity)).surjective k
      replace hk := (action f g i' j').symm.trans hk
      obtain ⟨a', ha, h'⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨b', hb, e⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pair.injective (a₁ := (a', b')) (a₂ := (a, b)) e)
      rw [Option.some.inj (ux _ ha), Option.some.inj (uy _ hb)]

/-- Product of two ∞-preoperads over a bifunctor preserving pairs of inert arrows. An edge
of the product is marked precisely when its two projections are marked. -/
noncomputable def preoperadProductOver
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    (A B : MarkedOver inertEdges.{u}) : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk (A.obj.left ⊗ B.obj.left)
    ((A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ nerveProdComparison _ _ ≫ nerveMap F), by
    intro e he
    change (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj ⊗ B.obj.left.obj at e
    let a : A.obj.left.obj ⟶ FinitePointed.nerve.{u} := A.obj.hom.hom
    let b : B.obj.left.obj ⟶ FinitePointed.nerve.{u} := B.obj.hom.hom
    obtain ⟨hx, hy⟩ := (MarkedSSet.mem_tensorObj_marked_iff A.obj.left B.obj.left e).1 he
    obtain ⟨M, M', f, hf, fi⟩ := A.property _ hx
    obtain ⟨N, N', g, hg, gi⟩ := B.property _ hy
    refine ⟨_, _, _, ?_, hF f g fi gi⟩
    change (e ≫ fst _ _) ≫ a = nerveEdge f at hf
    change (e ≫ snd _ _) ≫ b = nerveEdge g at hg
    have hp : e ≫ (a ⊗ₘ b) = lift (nerveEdge f) (nerveEdge g) := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa using hf
      · simpa using hg
    change e ≫ (a ⊗ₘ b) ≫ nerveProdComparison _ _ ≫ nerveMap F = _
    rw [← Category.assoc, hp, ← Category.assoc, ← Quasicategory.nerveEdge_comp_nerveMap]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, HigherToposTheory.nerveProdComparison_app]
    exact ComposableArrows.ext₁ rfl rfl (by
      change CategoryTheory.Prod.mkHom f g = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f g ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])⟩

/-- Every ∞-preoperad, in particular a marked product, embeds in a marked ∞-operad by a
map inducing weak homotopy equivalences on all mapping spaces into marked ∞-operads. -/
theorem exists_markedOperad_replacement (A : MarkedOver inertEdges.{u}) :
    ∃ (R : MarkedOver inertEdges.{u}) (i : A ⟶ R), IsMarkedOperad R ∧ Mono i.hom.left.hom ∧
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (sharpMapOverPrecomp i.hom Z.obj) := by
  obtain ⟨M, hC, hW, _, _, _, hF, _⟩ := exists_modelCategory.{u}
  let := M
  obtain ⟨R, hR, i, hi, wi⟩ := FibrantObject.HoCat.exists_resolution A
  refine ⟨R, i, (hF R).mp hR, ?_, ?_⟩
  · rw [cofibration_iff, hC] at hi
    exact hi
  · intro Z hZ
    rw [← sharpSliceEnrichment_whiskerRight]
    exact (hW i).mp wi Z hZ

end HigherAlgebra.Operad
