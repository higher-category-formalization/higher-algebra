module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Products in the opposite quasicategory

Let `J` be a set. A family of objects of a quasicategory `C` indexed by `J` is the same as such a
family in the opposite of `C`. If all such families have a coproduct in `C`, then all such families
have a product in the opposite of `C` (`exists_isLimitDiagram_const_op`). If a class of objects is
closed under these coproducts, then it is closed under the products in the opposite of `C`
(`range_le_fullSubcategory_of_isLimitDiagram_const_op`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (oppositeUnderJoinSimplexIso)
open SSet (opFunctor)
open SSet.HomotopyCategory (mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- The set `J`, as a constant simplicial set. -/
private abbrev discrete (J : Type u) : SSet.{u} := (SimplicialObject.const (Type u)).obj J

/-- A constant simplicial set is its own opposite. -/
private def discreteOpIso (J : Type u) : discrete J ≅ (discrete J).op where
  hom := { app _ := TypeCat.ofHom SSet.opObjEquiv.symm }
  inv := { app _ := TypeCat.ofHom SSet.opObjEquiv }

/-- The isomorphism of `J` with its opposite gives an isomorphism of the cones. -/
private noncomputable def coneOpIso (J : Type u) : simplicialJoin (Δ[0] : SSet.{u}) (discrete J) ≅
    (simplicialJoin (discrete J) (Δ[0] : SSet.{u})).op :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (discreteOpIso J)) ≪≫
    (oppositeUnderJoinSimplexIso (discrete J) ⦋0⦌).symm

private theorem coneOpIso_hom (J : Type u) (p : simplicialJoin (discrete J) (Δ[0] : SSet.{u}) ⟶ C) :
    (coneOpIso J).hom ≫ opFunctor.map p =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (discreteOpIso J).hom) ≫
        oppositeCoconeDiagram p :=
  Category.assoc _ _ _

private theorem inr_coneOpIso (J : Type u) (p : simplicialJoin (discrete J) (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinInr _ _ ≫ (coneOpIso J).hom ≫ opFunctor.map p =
      (discreteOpIso J).hom ≫ opFunctor.map (simplicialJoinInl _ _ ≫ p) := by
  rw [coneOpIso_hom, ← oppositeCoconeDiagram_restrict, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (discreteOpIso J).hom)

private theorem isLimitDiagram_coneOpIso_iff [C.Quasicategory] (J : Type u)
    (p : simplicialJoin (discrete J) (Δ[0] : SSet.{u}) ⟶ C) :
    IsLimitDiagram ((coneOpIso J).hom ≫ opFunctor.map p) ↔ IsColimitDiagram p := by
  have : C.op.Quasicategory := quasicategory_op
  rw [coneOpIso_hom, isColimitDiagram_iff_isLimitDiagram_opposite]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map (discreteOpIso J).hom)) (oppositeCoconeDiagram p)).symm

private theorem range_comp_opFunctor_map_le_iff {A B : SSet.{u}} (e : A ≅ B.op) (f : B ⟶ C)
    (R : ObjectProperty C.HomotopyCategory) :
    SSet.Subcomplex.range (e.hom ≫ opFunctor.map f) ≤
        fullSubcategory C.op (oppositeObjectProperty R) ↔
      SSet.Subcomplex.range f ≤ fullSubcategory C R := by
  constructor <;> refine fun h ↦ range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
  · obtain ⟨w, hw⟩ : ∃ w, e.hom.app (op ⦋0⦌) w = SSet.opObjEquiv.symm v :=
      ⟨e.inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm v),
        ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) _⟩
    have := (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨w, rfl⟩)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hw] at this
    exact (oppositeObjectProperty_mk R _).1 this
  · exact (oppositeObjectProperty_mk R _).2 ((mem_fullSubcategory_obj_zero _ _).1
      (h _ ⟨SSet.opObjEquiv (e.hom.app (op ⦋0⦌) v), rfl⟩))

/-- If all families of objects of `C` indexed by `J` have a coproduct, then all families of objects
of the opposite of `C` indexed by `J` have a product. -/
theorem exists_isLimitDiagram_const_op [C.Quasicategory] {J : Type u}
    (hC : ∀ q : (SimplicialObject.const (Type u)).obj J ⟶ C,
      ∃ p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C,
        IsColimitDiagram p ∧ simplicialJoinInl _ _ ≫ p = q)
    (q : (SimplicialObject.const (Type u)).obj J ⟶ C.op) :
    ∃ p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C.op,
      IsLimitDiagram p ∧ simplicialJoinInr _ _ ≫ p = q := by
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨q', hq'⟩ := opFunctor.map_surjective ((discreteOpIso J).inv ≫ q)
  obtain ⟨p, hp, rfl⟩ := hC q'
  refine ⟨_, (isLimitDiagram_coneOpIso_iff J p).2 hp, ?_⟩
  rw [inr_coneOpIso, hq', Iso.hom_inv_id_assoc]

/-- If a class `R` of objects of `C` is closed under coproducts indexed by `J`, then it is closed
under products indexed by `J` in the opposite of `C`. -/
theorem range_le_fullSubcategory_of_isLimitDiagram_const_op [C.Quasicategory] {J : Type u}
    {R : ObjectProperty C.HomotopyCategory}
    (hR : ∀ p : simplicialJoin ((SimplicialObject.const (Type u)).obj J) (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram p → SSet.Subcomplex.range (simplicialJoinInl _ _ ≫ p) ≤
        fullSubcategory C R → SSet.Subcomplex.range p ≤ fullSubcategory C R)
    {p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C.op}
    (hp : IsLimitDiagram p) (h : SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ p) ≤
      fullSubcategory C.op (oppositeObjectProperty R)) :
    SSet.Subcomplex.range p ≤ fullSubcategory C.op (oppositeObjectProperty R) := by
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨p, rfl⟩ : ∃ p', (coneOpIso J).hom ≫ opFunctor.map p' = p := by
    obtain ⟨p', h'⟩ := opFunctor.map_surjective ((coneOpIso J).inv ≫ p)
    exact ⟨p', by rw [h', Iso.hom_inv_id_assoc]⟩
  rw [inr_coneOpIso, range_comp_opFunctor_map_le_iff] at h
  exact (range_comp_opFunctor_map_le_iff _ p R).2 (hR p ((isLimitDiagram_coneOpIso_iff J p).1 hp) h)

end HigherAlgebra.Limits
