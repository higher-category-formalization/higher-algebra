module

public import HASpec.Ch01.S04.S01.I006
import HigherAlgebra.Pointed.SuspensionColimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.LeftAdjointableReflections

open CategoryTheory Opposite SSet HigherToposTheory HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u v w

namespace HABook

private theorem mapCoproduct_bijective {D : Type v} [Category.{v} D]
    (F : Dᵒᵖ ⥤ Type w) {I : Type u} {X : I → D} {P Q : D}
    (ι : ∀ i, X i ⟶ P) (κ : ∀ i, X i ⟶ Q)
    (hP : ∀ Y : D, Function.Bijective (fun f : P ⟶ Y ↦ fun i ↦ ι i ≫ f))
    (hQ : ∀ Y : D, Function.Bijective (fun f : Q ⟶ Y ↦ fun i ↦ κ i ≫ f))
    (hF : Function.Bijective (fun x : F.obj (op Q) ↦ fun i ↦ F.map (κ i).op x)) :
    Function.Bijective (fun x : F.obj (op P) ↦ fun i ↦ F.map (ι i).op x) := by
  obtain ⟨f, hf⟩ := (hP Q).2 κ
  obtain ⟨g, hg⟩ := (hQ P).2 ι
  have hf' (i : I) : ι i ≫ f = κ i := congrFun hf i
  have hg' (i : I) : κ i ≫ g = ι i := congrFun hg i
  have hfg : f ≫ g = 𝟙 P := (hP P).1 (funext fun i ↦ by
    change ι i ≫ (f ≫ g) = ι i ≫ 𝟙 P
    rw [← Category.assoc, hf' i, hg' i, Category.comp_id])
  have hgf : g ≫ f = 𝟙 Q := (hQ Q).1 (funext fun i ↦ by
    change κ i ≫ (g ≫ f) = κ i ≫ 𝟙 Q
    rw [← Category.assoc, hg' i, hf' i, Category.comp_id])
  let e : P ≅ Q := ⟨f, g, hfg, hgf⟩
  have hMap : Function.Bijective (F.map g.op) := (F.mapIso e.symm.op).toEquiv.bijective
  convert hF.comp hMap using 1
  funext x i
  change F.map (ι i).op x = F.map (κ i).op (F.map g.op x)
  rw [← hg' i, op_comp, F.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coproductHom_bijective {C : SSet.{max u v}} [C.Quasicategory] {I : Type u}
    {c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C} (hc : IsColimitDiagram c)
    (Y : C.HomotopyCategory) :
    Function.Bijective (fun f : mk (colimitConeApex c) ⟶ Y ↦ fun i : I ↦
      homMk (colimitConeLeg c (discreteVertex (ULift.up i))) ≫ f) := by
  have hc' : IsCoproductDiagram (A := ULift.{v} I) c := hc
  refine ⟨fun f g h ↦ hc'.hom_ext (T := objEquiv Y) (fun a ↦ congrFun h a.down), ?_⟩
  intro f
  obtain ⟨g, hg⟩ := hc'.exists_leg_comp (T := objEquiv Y) (fun a ↦ f a.down)
  exact ⟨g, funext fun i ↦ hg (ULift.up i)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesCoproducts_iff {C : SSet.{max u v}} [C.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) :
    (∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective (fun x : F.obj (op (mk (colimitConeApex c))) ↦
        fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x)) ↔
    ∀ (I : Type u) (X : I → C.HomotopyCategory) (P : C.HomotopyCategory)
      (ι : ∀ i, X i ⟶ P),
      (∀ Y : C.HomotopyCategory, Function.Bijective (fun f : P ⟶ Y ↦ fun i ↦ ι i ≫ f)) →
      Function.Bijective (fun x : F.obj (op P) ↦ fun i ↦ F.map (ι i).op x) := by
  constructor
  · intro hF I X P ι hP
    let d := discreteDiagram (fun a : ULift.{v} I ↦ objEquiv (X a.down))
    let : FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{v} I))) :=
      LocalMorphismClasses.small_nerve_discrete _
    obtain ⟨c, hDiagram, hc⟩ := hColim d
    have hX : (fun i : I ↦ mk ((colimitConeDiagram c).app (op ⦋0⦌)
        (discreteVertex (ULift.up i)))) = X := by
      funext i
      change mk ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) _) = X i
      rw [hDiagram]
      exact (congrArg mk (discreteDiagram_app_zero _ _)).trans (objEquiv.symm_apply_apply _)
    subst X
    exact mapCoproduct_bijective F ι _ hP (coproductHom_bijective hc) (hF I c hc)
  · intro hF I c hc
    exact hF I _ _ _ (coproductHom_bijective hc)

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeLeg_eq {C : SSet.{v}} {A : Type v}
    (c : simplicialRightCone (nerve (Discrete A)) ⟶ C) (a : A)
    (l : Edge (yonedaEquiv (discreteNerveVertex A a ≫ simplicialRightConeDiagram.app _))
      (simplicialRightConeVertex (nerve (Discrete A))))
    (hl : l.edge = yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (discreteNerveVertex A a))) :
    l.map c = colimitConeLeg (K := nerve (Discrete A)) c (discreteVertex a) := by
  apply Edge.ext
  change c.app (op ⦋1⦌) l.edge = _
  rw [hl, colimitConeLeg_edge c (discreteVertex a), ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The suspension, coproduct and cofiber conditions in Higher Algebra, Definition 1.4.1.6. -/
public theorem cohomologyTheory : HASpec.cohomologyTheory.{u, v, w} := by
  unfold HASpec.cohomologyTheory
  intro K coneLeg mkEdge1 squareEdge eTop eLeft eRight Squares square SuspensionSection suspension
    C _ hC hColim PreservesCoproducts IsZeroElement ExactOnCofiber
  have hSection (s : C ⟶ Squares C) : SuspensionSection s ↔ IsSuspensionSection s :=
    isSuspensionSection_iff.symm
  have hPush : AdmitsPushouts C := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{max u v}) := LocalMorphismClasses.small_horn20
    exact fun p ↦ hColim p
  have hCofiber := hasCofiber_of_admitsPushouts hC hPush
  have hLeg (I : Type u) (c : simplicialRightCone (K I) ⟶ C) (i : I) :
      (coneLeg I i).map c = colimitConeLeg (K := K I) c (discreteVertex (ULift.up i)) :=
    colimitConeLeg_eq c (ULift.up i) (coneLeg I i) rfl
  have hPres (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) : PreservesCoproducts F ↔
      ∀ (I : Type u) (X : I → C.HomotopyCategory) (P : C.HomotopyCategory)
        (ι : ∀ i, X i ⟶ P),
        (∀ Y : C.HomotopyCategory, Function.Bijective (fun f : P ⟶ Y ↦ fun i ↦ ι i ≫ f)) →
        Function.Bijective (fun x : F.obj (op P) ↦ fun i ↦ F.map (ι i).op x) := by
    simp only [PreservesCoproducts, hLeg]
    exact preservesCoproducts_iff.{u, v, w} hColim F
  have hTerminal (z : C _⦋0⦌) (hz : IsZero C z) :
      Nonempty (Limits.IsTerminal (mk z)) :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hz.2).isTerminal_homotopyCategory
  have hValues (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) (hF : PreservesCoproducts F)
      (z : C _⦋0⦌) (hz : IsZero C z) : ∃! _ : F.obj (op (mk z)), True := by
    obtain ⟨Z⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hz.1).isInitial_homotopyCategory
    let ι : ∀ i : PEmpty.{u + 1}, mk z ⟶ mk z := fun i ↦ i.elim
    have hBij := (hPres F).1 hF PEmpty (fun _ ↦ mk z) (mk z) ι (fun Y ↦
      ⟨fun f g _ ↦ Z.hom_ext f g, fun f ↦ ⟨Z.to Y, funext fun i ↦ i.elim⟩⟩)
    obtain ⟨a, _⟩ := hBij.2 (fun i ↦ i.elim)
    exact ⟨a, trivial, fun b _ ↦ hBij.1 (funext fun i ↦ i.elim)⟩
  have hZero (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) (hF : PreservesCoproducts F)
      (x : C _⦋0⦌) (a : F.obj (op (mk x))) : IsZeroElement F a ↔
      ∀ (z : C _⦋0⦌), IsZero C z →
        ∀ (t : mk x ⟶ mk z) (b : F.obj (op (mk z))), F.map t.op b = a := by
    constructor
    · rintro ⟨z₀, hz₀, t₀, a₀, rfl⟩ z hz t b
      obtain ⟨Z₀⟩ := hTerminal z₀ hz₀
      let k := Z₀.from (mk z)
      have ht : t ≫ k = t₀ := Z₀.hom_ext _ _
      obtain ⟨_, _, hb⟩ := hValues F hF z hz
      have hk : b = F.map k.op a₀ := (hb b trivial).trans (hb _ trivial).symm
      rw [← ht, op_comp, F.map_comp]
      exact congrArg (fun a ↦ F.map t.op a) hk
    · intro h
      obtain ⟨z, hz⟩ := hC
      obtain ⟨Z⟩ := hTerminal z hz
      obtain ⟨b, _, _⟩ := hValues F hF z hz
      exact ⟨z, hz, Z.from (mk x), b, h z hz _ b⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_isSuspensionSection hC hCofiber
    exact ⟨s, (hSection s).2 hs⟩
  · intro s t hs ht
    have h := ((hSection s).1 hs).areHomotopic hC hCofiber ((hSection t).1 ht)
    exact (h.comp_right (evalAtVertex (squareShapeVertex 1 1) C)).nonempty_mapHomotopyCategory_iso
  · intro F
    refine ⟨hPres F, fun hF ↦ ⟨hValues F hF, ?_, hZero F hF⟩⟩
    intro x
    obtain ⟨z, hz⟩ := hC
    obtain ⟨Z⟩ := hTerminal z hz
    obtain ⟨b, _, _⟩ := hValues F hF z hz
    let t := Z.from (mk x)
    exact ⟨F.map t.op b, ⟨z, hz, t, b, rfl⟩,
      fun a ha ↦ ((hZero F hF x a).1 ha z hz t b).symm⟩
  · intro _ _ H _
    constructor
    · intro h n
      refine ⟨(h n).1, fun σ hz hp η hη ↦ ?_⟩
      obtain ⟨b, hb⟩ := hη
      exact (h n).2 σ hz hp η ⟨_, hz, homMk (eLeft.map σ), b, hb⟩
    · intro h n
      refine ⟨(h n).1, fun σ hz hp η hη ↦ ?_⟩
      obtain ⟨b, _, _⟩ := hValues (H n) (h n).1 _ hz
      exact (h n).2 σ hz hp η
        ⟨b, (hZero (H n) (h n).1 _ _).1 hη _ hz (homMk (eLeft.map σ)) b⟩

end HABook
