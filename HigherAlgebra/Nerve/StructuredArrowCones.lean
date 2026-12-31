module

public import HigherAlgebra.Nerve.CostructuredArrowCones
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

/-!
# Limits over the comma simplicial set under a vertex

Let `D` be a category, let `P` be a property of the vertices of its nerve, and let `d` be an object
of `D`. A right Kan extension along the inclusion of the objects with the property `P` exists at `d`
if the diagram on the comma simplicial set of the arrows from `d` to objects of `P` has a limit.
This file replaces the comma simplicial set by a smaller category `T` with a functor to the category
of the arrows `d ⟶ j a`. The condition on this functor is that every arrow from `d` to an object of
`P` has a last factorization through one of the arrows given by `T`.

The comma simplicial set is the nerve of the category of the arrows from `d` to objects of `P`, and
the condition gives a functor of categories which is cofinal in the sense for limits.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

variable {T A D : Type u} [SmallCategory T] [SmallCategory A] [SmallCategory D] {j : A ⥤ D} {d : D}
  {P : ObjectProperty (nerve D).HomotopyCategory}

variable (P) in
/-- Let `L` be a functor from `T` to the category of arrows `d ⟶ j a`. The condition says that each
arrow `d ⟶ x` to an object with the property `P` factors through one of the arrows `L t`, and that
the category of these factorizations has a terminal object. -/
@[expose] def HasTerminalFactorizations (L : T ⥤ StructuredArrow d j) : Prop :=
  ∀ (x : D) (_ : objectsOf P x) (f : d ⟶ x), ∃ (t : T) (g : j.obj (L.obj t).right ⟶ x),
    (L.obj t).hom ≫ g = f ∧ ∀ (t' : T) (g' : j.obj (L.obj t').right ⟶ x),
      (L.obj t').hom ≫ g' = f → ∃! k : t' ⟶ t, j.map (L.map k).right ≫ g = g'

private def liftArrow (hj : ∀ a, objectsOf P (j.obj a)) :
    StructuredArrow d j ⥤ StructuredArrow d (objectsOf P).ι where
  obj X := .mk (T := (objectsOf P).ι) (Y := (⟨j.obj X.right, hj _⟩ : (objectsOf P).FullSubcategory))
    (show d ⟶ (objectsOf P).ι.obj ⟨j.obj X.right, hj _⟩ from X.hom)
  map f := StructuredArrow.homMk (ObjectProperty.homMk (j.map f.right)) (StructuredArrow.w f)
  map_id _ := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (j.map_id _))
  map_comp _ _ := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (j.map_comp _ _))

private theorem isCofinal_op_of_hasTerminalFactorizations (hj : ∀ a, objectsOf P (j.obj a))
    {L : T ⥤ StructuredArrow d j} (hL : HasTerminalFactorizations P L) :
    IsCofinal (SSet.opFunctor.map (nerveMap (L ⋙ liftArrow hj))) := by
  have h : IsCofinal (nerveMap (L ⋙ liftArrow hj).op) := by
    refine (isCofinal_nerveMap_iff _).2 fun X ↦ ?_
    obtain ⟨⟨⟨⟨⟩⟩, ⟨x, hx⟩, f⟩⟩ := X
    obtain ⟨t, g, hg, hu⟩ := hL x hx f
    have key (Y : StructuredArrow (op (⟨⟨⟨⟩⟩, ⟨x, hx⟩, f⟩ : StructuredArrow d (objectsOf P).ι))
        (L ⋙ liftArrow hj).op) :=
      hu Y.right.unop Y.hom.unop.right.hom (StructuredArrow.w Y.hom.unop)
    let c : (L ⋙ liftArrow hj).obj t ⟶
        (⟨⟨⟨⟩⟩, ⟨x, hx⟩, f⟩ : StructuredArrow d (objectsOf P).ι) :=
      StructuredArrow.homMk (ObjectProperty.homMk g) hg
    refine isWeaklyContractible_nerve_of_isInitial
      (c := StructuredArrow.mk (T := (L ⋙ liftArrow hj).op) (Y := op t) c.op)
      (IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk (key Y).exists.choose.op
        (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
          (key Y).exists.choose_spec))))
        fun Y m ↦ StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
          ((key Y).unique ?_ (key Y).exists.choose_spec)))
    exact congrArg (fun z ↦ z.unop.right.hom) (StructuredArrow.w m)
  have e : SSet.opFunctor.map (nerveMap (L ⋙ liftArrow hj)) =
      (nerveOpIso _).inv ≫ nerveMap (L ⋙ liftArrow hj).op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp (h.comp (isCofinal_of_isIso _))

private theorem exists_map_rightCommaLink {L : T ⥤ StructuredArrow d (objectsOf P).ι}
    (hL : IsCofinal (SSet.opFunctor.map (nerveMap L))) :
    ∃ v : nerve T ⟶ rightCommaLink P (nerveVertex d), IsCofinal (SSet.opFunctor.map v) ∧
      v ≫ coLinkProjection (fullSubcategory (nerve D) P).ι _ =
        nerveMap (L ⋙ StructuredArrow.proj _ _) ≫ nerveToFullSubcategory P := by
  suffices ∀ σ : (Δ[0] : SSet.{u}) ⟶ nerve D, σ = SSet.const (nerveVertex d) →
      ∃ v : nerve T ⟶ relativeCoLink (fullSubcategory (nerve D) P).ι σ,
        IsCofinal (SSet.opFunctor.map v) ∧
          v ≫ coLinkProjection (fullSubcategory (nerve D) P).ι σ =
            nerveMap (L ⋙ StructuredArrow.proj _ _) ≫ nerveToFullSubcategory P from
    this _ (SSet.yonedaEquiv_symm_zero _)
  rintro _ rfl
  let M : pullback (nerveMap (objectsOf P).ι) (simplicialUndercategoryProjection
      (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve D)) ⟶
        relativeCoLink (fullSubcategory (nerve D) P).ι (SSet.const (nerveVertex d)) :=
    (pullbackSymmetry _ _).hom ≫ pullback.map _ _ _ _ (𝟙 _) (nerveToFullSubcategory P) (𝟙 _)
      (by simp) (by rw [Category.comp_id, nerveToFullSubcategory_ι])
  have : IsIso M := by
    dsimp only [M]
    infer_instance
  refine ⟨nerveMap L ≫ nerveStructuredArrowToPullback (objectsOf P).ι d ≫ M, ?_, ?_⟩
  · rw [Functor.map_comp]
    exact hL.comp (isCofinal_of_isIso _)
  · dsimp only [M]
    simp only [Category.assoc, pullback.map, pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc]
    rw [reassoc_of% nerveStructuredArrowToPullback_fst (objectsOf P).ι d]
    rfl

/-- A diagram on the comma simplicial set of the arrows from `d` to objects of `P` has a limit if
its restriction along a functor `L` with terminal factorizations has one. -/
theorem exists_isLimitDiagram_rightCommaLink {C : SSet.{u}} [C.Quasicategory]
    (hj : ∀ a, objectsOf P (j.obj a)) {L : T ⥤ StructuredArrow d j}
    (hL : HasTerminalFactorizations P L) (F : (fullSubcategory (nerve D) P : SSet.{u}) ⟶ C)
    {q : simplicialJoin Δ[0] (nerve T) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = nerveMap (L ⋙ StructuredArrow.proj _ _ ⋙
      (objectsOf P).lift j hj) ≫ nerveToFullSubcategory P ≫ F)
    (hc : IsLimitDiagram q) :
    ∃ q : simplicialJoin Δ[0] (rightCommaLink P (nerveVertex d)) ⟶ C,
      simplicialJoinInr _ _ ≫ q = coLinkProjection (fullSubcategory (nerve D) P).ι
        (SSet.yonedaEquiv.symm (nerveVertex d)) ≫ F ∧ IsLimitDiagram q := by
  obtain ⟨v, hv, h⟩ := exists_map_rightCommaLink (isCofinal_op_of_hasTerminalFactorizations hj hL)
  refine exists_limitDiagram_of_op_cofinal_restriction hv _ (hq.trans ?_) hc
  rw [← Category.assoc, ← Category.assoc, h]
  rfl

end HigherAlgebra.Nerve
