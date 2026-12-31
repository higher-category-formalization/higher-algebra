module

public import HASpec.Ch04.S03.S02.I002

import LeanFormalizations.Quasicategories.TriangleSectionFamilies

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero
  range_le_fullSubcategory_of_vertices)
open HASpec.Bimodules
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private abbrev atModule (K : SSet.{u}) : K ⟶ RM.{u} :=
  SSet.const (nerveEquiv.symm objRM_m.{u})

private theorem prMap_atModule (K : SSet.{u}) :
    (LM.{u} ◁ atModule K) ≫ prMap = fst LM K ≫ lmIncl := by
  have h : (LM.{u} ◁ atModule K) = fst LM K ≫ lift (𝟙 LM.{u}) (atModule LM.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd]
      rfl
  rw [h, Category.assoc, prMap_slice_RM]

private abbrev BarHomAtModule {O : SSet.{u}} (q : O ⟶ BM.{u}) (K : SSet.{u}) :=
  { g : K ⟶ LModBar q // g ≫ lModBarProj q = atModule K }

/-- At the module color the representing families are precisely the sections over `lmIncl`. -/
private def barSectionEquiv {O : SSet.{u}} (q : O ⟶ BM.{u}) (K : SSet.{u}) :
    BarHomAtModule q K ≃ (K ⟶ FunOver lmIncl q) :=
  (lModBarHomEquiv q (atModule K)).trans
    ((Equiv.subtypeEquivRight (fun _ ↦ by rw [prMap_atModule])).trans
      (sectionSpaceHomEquiv q lmIncl K).symm)

private theorem barSectionEquiv_eval {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) :
    (sectionSpaceHomEquiv q lmIncl K (barSectionEquiv q K g)).val =
      (lModBarHomEquiv q (atModule K) g).val := by
  simp only [barSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private def barPrecomp {O K L : SSet.{u}} (q : O ⟶ BM.{u})
    (i : K ⟶ L) (g : BarHomAtModule q L) : BarHomAtModule q K :=
  ⟨i ≫ g.1, by rw [Category.assoc, g.2]; rfl⟩

private theorem barSectionEquiv_precomp {O K L : SSet.{u}} (q : O ⟶ BM.{u})
    (i : K ⟶ L) (g : BarHomAtModule q L) :
    barSectionEquiv q K (barPrecomp q i g) = i ≫ barSectionEquiv q L g := by
  apply (sectionSpaceHomEquiv q lmIncl K).injective
  apply Subtype.ext
  rw [barSectionEquiv_eval, sectionSpaceHomEquiv_comp_parameter, barSectionEquiv_eval]
  exact whiskerLeft_comp_assoc LM.{u} i g.1 (lModBarEval q)

private theorem barSectionEquiv_overMap {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) (x : K _⦋0⦌) :
    overMap ((barSectionEquiv q K g).app (op ⦋0⦌) x) =
      lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
        LModBarSimplex.map (g.1.app (op ⦋0⦌) x) := by
  have hx := congrArg (fun h : BarHomAtModule q K ↦
    LModBarSimplex.map (h.1.app (op ⦋0⦌) x)) ((lModBarHomEquiv q (atModule K)).left_inv g)
  change (LM.{u} ◁ SSet.yonedaEquiv.symm x) ≫ (lModBarHomEquiv q (atModule K) g).val =
    LModBarSimplex.map (g.1.app (op ⦋0⦌) x) at hx
  delta overMap
  rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_parameter, barSectionEquiv_eval, hx]

private theorem barSectionEquiv_mem {O K : SSet.{u}} (q : O ⟶ BM.{u})
    (g : BarHomAtModule q K) (x : K _⦋0⦌) :
    (barSectionEquiv q K g).app (op ⦋0⦌) x ∈ (AlgOver bmMap lmIncl q).obj (op ⦋0⦌) ↔
      g.1.app (op ⦋0⦌) x ∈ (LModTensor q).obj (op ⦋0⦌) := by
  change _ ∈ (fullSubcategory _ _).obj _ ↔ _ ∈ (fullSubcategory _ _).obj _
  rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
  let F := overMap ((barSectionEquiv q K g).app (op ⦋0⦌) x)
  change (F ≫ (q ≫ bmMap) = lmIncl ≫ bmMap ∧
    ∀ e, inertEdge (lmIncl ≫ bmMap) e → inertEdge (q ≫ bmMap) (e ≫ F)) ↔ _
  have hover : F ≫ (q ≫ bmMap) = lmIncl ≫ bmMap := by
    rw [← Category.assoc, overMap_over]
  have hLM : lmIncl.{u} ≫ bmMap = lmMap := rfl
  have hF : F = _ := barSectionEquiv_overMap q g x
  rw [hover, hLM, hF]
  simp only [eq_self, true_and]
  rfl

/-- The strict fiber at the module color is the left-module simplicial set. Its forward map
classifies evaluation of the given `LModTensor` family on the fiber. -/
def leftModuleOperadStrictFiber {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    let m : (Δ[0] : SSet.{u}) ⟶ RM.{u} := SSet.const (nerveEquiv.symm objRM_m.{u})
    let F := pullback (lModTensorProj q) m
    { e : F ≅ (AlgOver bmMap lmIncl q : SSet.{u}) //
      (sectionSpaceHomEquiv q lmIncl F (e.hom ≫ (AlgOver bmMap lmIncl q).ι)).val =
        (LM.{u} ◁ pullback.fst (lModTensorProj q) m) ≫ lModTensorEval q } := by
  let m := atModule (Δ[0] : SSet.{u})
  let F := pullback (lModTensorProj q) m
  let A := AlgOver bmMap lmIncl q
  let T := LModTensor q
  let fromFiber : BarHomAtModule q F := ⟨pullback.fst (lModTensorProj q) m ≫ T.ι, by
    rw [Category.assoc]
    exact pullback.condition⟩
  let fromAlg : BarHomAtModule q (A : SSet.{u}) :=
    (barSectionEquiv q (A : SSet.{u})).symm A.ι
  have hAlg : barSectionEquiv q (A : SSet.{u}) fromAlg = A.ι :=
    Equiv.apply_symm_apply _ _
  let toAlg : F ⟶ (A : SSet.{u}) := Subcomplex.lift (barSectionEquiv q F fromFiber)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 ((barSectionEquiv_mem q fromFiber x).2
        ((pullback.fst (lModTensorProj q) m).app (op ⦋0⦌) x).property))
  have hToAlg : toAlg ≫ A.ι = barSectionEquiv q F fromFiber := rfl
  let toTensor : (A : SSet.{u}) ⟶ (T : SSet.{u}) := Subcomplex.lift fromAlg.1
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 ((barSectionEquiv_mem q fromAlg x).1 (by
        rw [hAlg]
        exact x.property)))
  let toFiber : (A : SSet.{u}) ⟶ F := pullback.lift toTensor (stdSimplex.isTerminalObj₀.from _) (by
    change (toTensor ≫ T.ι) ≫ lModBarProj q = _
    exact fromAlg.2)
  have hToFiber : toFiber ≫ fromFiber.1 = fromAlg.1 := by
    change toFiber ≫ pullback.fst (lModTensorProj q) m ≫ T.ι = _
    rw [← Category.assoc, pullback.lift_fst]
    rfl
  have hFromAlg : toAlg ≫ fromAlg.1 = fromFiber.1 := by
    have h : barSectionEquiv q F (barPrecomp q toAlg fromAlg) = barSectionEquiv q F fromFiber := by
      rw [barSectionEquiv_precomp, hAlg, hToAlg]
    exact congrArg Subtype.val ((barSectionEquiv q F).injective h)
  refine ⟨⟨toAlg, toFiber, ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · apply (cancel_mono T.ι).1
      simp only [Category.id_comp, Category.assoc]
      change toAlg ≫ toFiber ≫ fromFiber.1 = fromFiber.1
      rw [hToFiber, hFromAlg]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (cancel_mono A.ι).1
    rw [Category.assoc, hToAlg, Category.id_comp, ← hAlg, ← barSectionEquiv_precomp]
    exact congrArg (barSectionEquiv q (A : SSet.{u})) (Subtype.ext hToFiber)
  · change (sectionSpaceHomEquiv q lmIncl F (toAlg ≫ A.ι)).val =
      (LM.{u} ◁ pullback.fst (lModTensorProj q) m) ≫ lModTensorEval q
    rw [hToAlg, barSectionEquiv_eval]
    change (LM.{u} ◁ (pullback.fst (lModTensorProj q) m ≫ T.ι)) ≫ lModBarEval q = _
    rw [whiskerLeft_comp, Category.assoc]
    rfl

/-- Higher Algebra, Construction 4.3.2.2 and Remark 4.3.2.4. -/
theorem leftModuleOperadConstruction : HASpec.leftModuleOperadConstruction.{u} := by
  intro O _ q _
  refine ⟨?_, ⟨(leftModuleOperadStrictFiber q).val⟩⟩
  intro K L f i g
  exact whiskerLeft_comp_assoc LM.{u} i g.1 (lModBarEval q)

end

end HABook
