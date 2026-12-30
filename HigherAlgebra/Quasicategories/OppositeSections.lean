module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.FiniteLimitCompletion

/-!
# Sections of restriction maps and opposites

Let `i : Y ⟶ X` be a map of simplicial sets and suppose that `X` and `Y` are isomorphic to their
opposites. A section of a restriction map `Fun(X, Cᵒᵖ) ⟶ Fun(Y, Cᵒᵖ)` then gives a section of a
restriction map `Fun(X, C) ⟶ Fun(Y, C)`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.FiniteLimitCompletion
open SSet (functionSpaceVertexEquiv opFunctor opObjEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- The isomorphism from the opposite of `Fun(X, Cᵒᵖ)` to `Fun(X, C)` given by an isomorphism of
`X` with its opposite. -/
private noncomputable def functionSpaceIso {X : SSet.{u}} (b : X ≅ X.op) (C : SSet.{u}) :
    ((ihom X).obj C.op).op ≅ (ihom X).obj C :=
  functionSpaceOpIso X C.op ≪≫ (ihom X.op).mapIso (opOpIso C) ≪≫
    (internalHom.mapIso ((opOpIso X).symm ≪≫ opFunctor.mapIso b.symm).op).app C

private theorem functionSpaceIso_vertex {X : SSet.{u}} (b : X ≅ X.op) {C : SSet.{u}} (g : X ⟶ C) :
    (functionSpaceIso b C).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (functionSpaceVertexEquiv X C.op (b.hom ≫ opFunctor.map g))) =
      functionSpaceVertexEquiv X C g := by
  change ((pre ((opOpIso X).inv ≫ opFunctor.map b.inv)).app C).app (op ⦋0⦌)
    (((ihom X.op).map (opOpIso C).hom).app (op ⦋0⦌) ((functionSpaceOpIso X C.op).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv X C.op (b.hom ≫ opFunctor.map g))))) = _
  rw [functionSpaceOpIso_vertex, SSet.functionSpaceVertexEquiv_post,
    SSet.functionSpaceVertexEquiv_pre]
  congr 1
  rw [Category.assoc, ← opFunctor.map_comp_assoc, Iso.inv_hom_id_assoc, opOpIso_hom_naturality,
    Iso.inv_hom_id_assoc]

private theorem functionSpaceIso_pre {X Y : SSet.{u}} {bX : X ≅ X.op} {bY : Y ≅ Y.op}
    {i j : Y ⟶ X} (h : bY.hom ≫ opFunctor.map i = j ≫ bX.hom) (C : SSet.{u}) :
    opFunctor.map ((pre j).app C.op) ≫ (functionSpaceIso bY C).hom =
      (functionSpaceIso bX C).hom ≫ (pre i).app C := by
  have h' : (opOpIso Y).inv ≫ opFunctor.map bY.inv ≫ opFunctor.map j =
      i ≫ (opOpIso X).inv ≫ opFunctor.map bX.inv := by
    rw [← Category.assoc i, opOpIso_inv_naturality, Category.assoc, ← opFunctor.map_comp,
      ← opFunctor.map_comp]
    refine congrArg (fun f => (opOpIso Y).inv ≫ opFunctor.map f) ?_
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change _ ≫ (functionSpaceOpIso Y C.op).hom ≫ (ihom Y.op).map (opOpIso C).hom ≫
      (pre ((opOpIso Y).inv ≫ opFunctor.map bY.inv)).app C =
    ((functionSpaceOpIso X C.op).hom ≫ (ihom X.op).map (opOpIso C).hom ≫
      (pre ((opOpIso X).inv ≫ opFunctor.map bX.inv)).app C) ≫ (pre i).app C
  rw [← Category.assoc, functionSpaceOpIso_pre]
  simp only [Category.assoc]
  rw [← (pre (opFunctor.map j)).naturality_assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
    ← pre_map, ← pre_map, Category.assoc, h']

/-- Let `i` and `j` be maps `Y ⟶ X` that correspond to each other under isomorphisms of `X` and `Y`
with their opposites. A section `Φ` of the restriction along `j` for `Cᵒᵖ` gives a section `Ψ` of
the restriction along `i` for `C`. The values of `Ψ` are the opposites of values of `Φ`. -/
theorem exists_section_of_opposite {X Y C : SSet.{u}} {bX : X ≅ X.op} {bY : Y ≅ Y.op}
    {i j : Y ⟶ X} (h : bY.hom ≫ opFunctor.map i = j ≫ bX.hom)
    {Φ : (ihom Y).obj C.op ⟶ (ihom X).obj C.op} (hΦ : Φ ≫ (pre j).app C.op = 𝟙 _) :
    ∃ Ψ : (ihom Y).obj C ⟶ (ihom X).obj C, Ψ ≫ (pre i).app C = 𝟙 _ ∧
      ∀ x, ∃ y, bX.hom ≫ opFunctor.map ((functionSpaceVertexEquiv X C).symm (Ψ.app (op ⦋0⦌) x)) =
        (functionSpaceVertexEquiv X C.op).symm (Φ.app (op ⦋0⦌) y) := by
  refine ⟨(functionSpaceIso bY C).inv ≫ opFunctor.map Φ ≫ (functionSpaceIso bX C).hom, ?_,
    fun x => ⟨opObjEquiv ((functionSpaceIso bY C).inv.app (op ⦋0⦌) x), ?_⟩⟩
  · rw [Category.assoc, Category.assoc, ← functionSpaceIso_pre h,
      ← Category.assoc (opFunctor.map Φ), ← opFunctor.map_comp, hΦ, opFunctor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  · generalize hy : (functionSpaceIso bY C).inv.app (op ⦋0⦌) x = y
    obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv X C.op).surjective (Φ.app (op ⦋0⦌) (opObjEquiv y))
    have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
    obtain ⟨σ, hσ⟩ := opFunctor.map_surjective (bX.inv ≫ g)
    obtain rfl : g = bX.hom ≫ opFunctor.map σ := by rw [hσ, Iso.hom_inv_id_assoc]
    rw [← hg, Equiv.symm_apply_apply]
    refine congrArg (fun s => bX.hom ≫ opFunctor.map s) ((Equiv.symm_apply_eq _).2 ?_)
    rw [← functionSpaceIso_vertex bX, hg, ← hy]
    rfl

end HigherAlgebra.Quasicategories
