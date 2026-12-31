module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Preservation of coproducts, tested on generators

Let `j : A ⟶ P` be a functor that preserves coproducts indexed by a set `J`, and suppose that each
object of `P` is a colimit of a diagram `K ⟶ A`. Let `F : P ⟶ E` be a functor that preserves
colimits of shape `K`. If `j ≫ F` preserves coproducts indexed by `J`, then so does `F`
(`preservesColimitsOfShape_discrete_of_generators`).

We write the objects of a family in `P` as colimits of diagrams `U a : K ⟶ A`. The coproduct of the
functors `U a` is a diagram `K ⟶ A`, and its colimit in `P` is the coproduct of the family, because
colimits commute with colimits. The functor `F` preserves the colimits of shape `K` that occur here
and the coproducts of objects of `A`. So we may use again that colimits commute with colimits, now
in `E`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {A P E K L : SSet.{u}} [A.Quasicategory] [P.Quasicategory] [E.Quasicategory]

/-- The members of a family of functors after a change of the target. -/
private theorem symm_app_comp_map {T X Z Z' : SSet.{u}} (w : X ⟶ (ihom T).obj Z) (G : Z ⟶ Z')
    (k : X _⦋0⦌) : (SSet.functionSpaceVertexEquiv T Z').symm ((w ≫ (ihom T).map G).app (op ⦋0⦌) k) =
      (SSet.functionSpaceVertexEquiv T Z).symm (w.app (op ⦋0⦌) k) ≫ G := by
  obtain ⟨g, hg⟩ := (SSet.functionSpaceVertexEquiv T Z).surjective (w.app (op ⦋0⦌) k)
  rw [← hg, Equiv.symm_apply_apply, Equiv.symm_apply_eq,
    ← SSet.functionSpaceVertexEquiv_post, hg]
  rfl

/-- Evaluation of a family of functors after a change of the target. -/
private theorem comp_map_evalAtVertex {T X Z Z' : SSet.{u}} (w : X ⟶ (ihom T).obj Z) (G : Z ⟶ Z')
    (k : T _⦋0⦌) : (w ≫ (ihom T).map G) ≫ evalAtVertex k Z' = (w ≫ evalAtVertex k Z) ≫ G := by
  rw [Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc]

omit [A.Quasicategory] [P.Quasicategory] in
/-- Colimits commute with colimits in the image of `G`. Here `q` is a cone of diagrams `K ⟶ A`, and
`w` is a colimit cone on the diagram of cones in `P` that `q` gives. -/
private theorem isColimitDiagram_apex {j : A ⟶ P} {G : P ⟶ E}
    (hG : PreservesColimitsOfShape K G) (hjG : PreservesColimitsOfShape L (j ≫ G))
    {q : simplicialRightCone L ⟶ (ihom K).obj A}
    (hq : ∀ k, IsColimitDiagram (q ≫ evalAtVertex k A))
    {w : simplicialRightCone K ⟶ (ihom (simplicialRightCone L)).obj P}
    (hw : simplicialRightConeDiagram.app K ≫ w = swapFamily (q ≫ (ihom K).map j))
    (hwc : ∀ x, IsColimitDiagram (w ≫ evalAtVertex x P)) :
    IsColimitDiagram ((SSet.functionSpaceVertexEquiv _ P).symm (colimitConeApex w) ≫ G) := by
  have h := isColimitDiagram_comp_of_pointwise (𝟙 (simplicialRightCone L))
    (w ≫ (ihom _).map G) (fun x ↦ ?_) (fun k ↦ ?_)
  · exact (congrArg IsColimitDiagram
      ((Category.id_comp _).trans (symm_app_comp_map w G _))).mp h
  · exact (congrArg IsColimitDiagram (comp_map_evalAtVertex w G _)).mpr (hG _ (hwc _))
  · have e : (SSet.functionSpaceVertexEquiv _ E).symm
        ((simplicialRightConeDiagram.app K ≫ w ≫ (ihom _).map G).app (op ⦋0⦌) k) =
        (q ≫ evalAtVertex k A) ≫ j ≫ G := by
      rw [← Category.assoc, symm_app_comp_map, hw, ← swapFamily_evaluation, swapFamily_swapFamily,
        comp_map_evalAtVertex, Category.assoc]
    exact (congrArg IsColimitDiagram ((Category.id_comp _).trans e)).mpr (hjG _ (hq k))

/-- **Preservation of coproducts, tested on generators.** Let `j : A ⟶ P` be a functor such that
each object of `P` is a colimit of a diagram `K ⟶ A`. Suppose that `A` has coproducts indexed by `J`
and that `j` preserves them. A functor `F` out of `P` that preserves colimits of shape `K` preserves
coproducts indexed by `J` if `j ≫ F` does. -/
theorem preservesColimitsOfShape_discrete_of_generators {J : Type u} {j : A ⟶ P} {F : P ⟶ E}
    (hP : HasColimitsOfShape K P) (hA : HasColimitsOfShape (nerve (Discrete J)) A)
    (hj : PreservesColimitsOfShape (nerve (Discrete J)) j) (hF : PreservesColimitsOfShape K F)
    (hjF : PreservesColimitsOfShape (nerve (Discrete J)) (j ≫ F))
    (hgen : ∀ x : P _⦋0⦌, ∃ (U : K ⟶ A) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ P),
      IsColimitDiagram c ∧ AreHomotopic (simplicialJoinInl K Δ[0] ≫ c) (U ≫ j) ∧
        Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)) ≅
          SSet.HomotopyCategory.mk x)) :
    PreservesColimitsOfShape (nerve (Discrete J)) F := by
  intro x hx
  let := functorSimplicialSet_quasicategory K A
  choose U c hc hUc e using fun a : J ↦
    hgen ((simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ x).app (op ⦋0⦌) ((Functor.const _).obj ⟨a⟩))
  let D : nerve (Discrete J) ⟶ (ihom K).obj A :=
    discreteDiagram fun a ↦ SSet.functionSpaceVertexEquiv _ _ (U a)
  obtain ⟨q, hqD, hqc⟩ := exists_colimitDiagram_functorSimplicialSet D fun k ↦ hA _
  have hq := (isColimitDiagram_functorSimplicialSet_iff q fun k ↦ hA _).1 hqc
  obtain ⟨w, hw, hwc⟩ := exists_colimitDiagram_functorSimplicialSet
    (swapFamily (q ≫ (ihom K).map j)) fun y ↦ hP _
  have hwc := (isColimitDiagram_functorSimplicialSet_iff w fun y ↦ hP _).1 hwc
  let t := (SSet.functionSpaceVertexEquiv _ P).symm (colimitConeApex w)
  have ht : IsColimitDiagram t := by
    have := isColimitDiagram_apex (G := 𝟙 P) (fun c hc ↦ by rwa [Category.comp_id])
      (by rwa [Category.comp_id]) hq hw hwc
    rwa [Category.comp_id] at this
  have htx : AreHomotopic t x := ht.areHomotopic hx (areHomotopic_of_discrete fun a ↦ by
    obtain ⟨a, rfl⟩ : ∃ b : J, (Functor.const _).obj ⟨b⟩ = a :=
      ⟨(a.obj 0).as, CategoryTheory.Functor.ext
        (fun i ↦ congrArg a.obj (Subsingleton.elim (α := Fin 1) 0 i))
        (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
    let y : (simplicialRightCone (nerve (Discrete J))) _⦋0⦌ :=
      (simplicialRightConeDiagram.app (nerve (Discrete J))).app (op ⦋0⦌)
        ((Functor.const _).obj ⟨a⟩)
    have hy : simplicialRightConeDiagram.app K ≫ w ≫ evalAtVertex y P = U a ≫ j := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAtVertex y P) hw).trans
        ((swapFamily_evaluation _ _).trans ((symm_app_comp_map q j y).trans
          (congrArg (· ≫ j) ((Equiv.symm_apply_eq _).2 ?_)))))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hqD (op ⦋0⦌)) _).trans
        (discreteDiagram_app_zero _ a)
    obtain ⟨i⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base (hwc y) (hc a)
      ((congrArg (AreHomotopic · _) hy).mpr (hUc a).symm)
    refine ⟨eqToIso (congrArg _ ?_) ≪≫ i ≪≫ (e a).some⟩
    exact ((congrArg _ (Equiv.apply_symm_apply _ _).symm).trans
      (evalAtVertex_app_functionSpaceVertexEquiv t y)).symm)
  exact (isColimitDiagram_iff_of_areHomotopic (htx.comp_right F)).1
    (isColimitDiagram_apex hF hjF hq hw hwc)

end HigherAlgebra.Limits
