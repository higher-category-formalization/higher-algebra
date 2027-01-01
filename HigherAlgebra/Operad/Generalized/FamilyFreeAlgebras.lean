module

public import HigherAlgebra.Operad.Generalized.FamilyAlgebraFibrations
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Adjunction.SectionUnits
import HigherAlgebra.Adjunction.UniversalArrowRestriction
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
-- Unfold `simplicialHomotopyOfCylinder` so its cylinder map `.h` is definitionally given.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Free algebras over a family of ∞-operads

For an `S`-family of ∞-operads `p : O ⟶ S ⊗ N(Fin∗)` over a Kan complex `S` and a symmetric
monoidal ∞-category `q : C ⟶ N(Fin∗)`, if each fiber forgetful functor
`θ_s : Alg_{O_s}(C) ⟶ Fun((O_s)₁, C₁)` admits a left adjoint, then:
1. the global forgetful functor `θ : Alg_O(C) ⟶ Fun(O₁, C₁)` admits a left adjoint `F` with a
   unit `η : 𝟙 ⟶ F ≫ θ`;
2. an adjoint morphism `F(B) ⟶ A` to `α : B ⟶ θ(A)` is an equivalence if and only if for every
   vertex `s ∈ S`, the adjoint morphism `F_s(B|_{(O_s)₁}) ⟶ A|_{O_s}` is an equivalence.

This proves [HA Proposition 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279)
by combining the algebra and functor fibrations over `S` (`FamilyAlgebraFibrations`),
compatible adjunction units on sections (`SectionUnits`), and fiberwise universal arrow
detection (`UniversalArrowRestriction`).
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Adjunction
  HigherAlgebra.Operad.FamilyAlgebraFibrations HigherAlgebra.Quasicategory HigherToposTheory
  Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap
  (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories
  (functionSpaceDiagramPoint kanComplex_standardPoint sectionSpace sectionSpacePostcompose
    sectionSpaceRestriction simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Conjugating adjunction units along isomorphisms -/

private noncomputable def conjugateUnit {C D C' D' : SSet.{u}}
    (eC : C ≅ C') (eD : D ≅ D') {G : D ⟶ C} {G' : D' ⟶ C'} (hG : eD.inv ≫ G ≫ eC.hom = G')
    {F : C ⟶ D} (η : AdjunctionUnitTransformation F G) :
    AdjunctionUnitTransformation (eC.inv ≫ F ≫ eD.hom) G' :=
  simplicialHomotopyOfCylinder (eC.inv ▷ Δ[1] ≫ η.h ≫ eC.hom)
    (by
      rw [ι₀_comp_assoc, ← Category.assoc SSet.ι₀, η.h₀, Category.id_comp, eC.inv_hom_id])
    (by
      rw [ι₁_comp_assoc, ← Category.assoc SSet.ι₁, η.h₁, ← hG]
      simp only [Category.assoc, Iso.hom_inv_id_assoc])

private theorem conjugateUnit_h {C D C' D' : SSet.{u}}
    (eC : C ≅ C') (eD : D ≅ D') {G : D ⟶ C} {G' : D' ⟶ C'} (hG : eD.inv ≫ G ≫ eC.hom = G')
    {F : C ⟶ D} (η : AdjunctionUnitTransformation F G) :
    (conjugateUnit eC eD hG η).h = eC.inv ▷ Δ[1] ≫ η.h ≫ eC.hom := rfl

private theorem conjugateUnit_isUnit {C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    (eC : C ≅ C') (eD : D ≅ D') {G : D ⟶ C} {G' : D' ⟶ C'} (hG : eD.inv ≫ G ≫ eC.hom = G')
    {F : C ⟶ D} {η : AdjunctionUnitTransformation F G} (hη : η.IsUnit) :
    (conjugateUnit eC eD hG η).IsUnit := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : InnerFibration (stdSimplex.isTerminalObj₀.from C) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 ‹_›
  have : InnerFibration (stdSimplex.isTerminalObj₀.from D) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 ‹_›
  have sqC : IsPullback eC.inv (stdSimplex.isTerminalObj₀.from C')
      (stdSimplex.isTerminalObj₀.from C) (𝟙 Δ[0]) :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have sqD : IsPullback eD.inv (stdSimplex.isTerminalObj₀.from D')
      (stdSimplex.isTerminalObj₀.from D) (𝟙 Δ[0]) :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h1 : G' ≫ eC.inv = eD.inv ≫ G := by
    rw [← hG, Category.assoc, Category.assoc, eC.hom_inv_id, Category.comp_id]
  intro x'
  let x := eC.inv.app (op ⦋0⦌) x'
  refine isUniversalArrow_of_isPullback sqC sqD (stdSimplex.isTerminalObj₀.hom_ext _ _)
    h1 (stdSimplex.isTerminalObj₀.hom_ext _ _) (η.component x) (hη x) ?_
    ((conjugateUnit eC eD hG η).component x') rfl ?_ ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · change (eC.inv ≫ F ≫ eD.hom ≫ eD.inv).app (op ⦋0⦌) x' = (eC.inv ≫ F).app (op ⦋0⦌) x'
    rw [eD.hom_inv_id, Category.comp_id]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, (conjugateUnit eC eD hG η).component_yoneda,
      conjugateUnit_h, Category.assoc, Category.assoc, Category.assoc, eC.hom_inv_id,
      Category.comp_id, ← Category.assoc, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, η.component_yoneda]
  · apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_leftAdjoint_of_iso {C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    (eC : C ≅ C') (eD : D ≅ D') {G : D ⟶ C} {G' : D' ⟶ C'} (hG : eD.inv ≫ G ≫ eC.hom = G')
    (h : ∃ F : C ⟶ D, IsQuasicategoryLeftAdjoint F G) :
    ∃ F' : C' ⟶ D', IsQuasicategoryLeftAdjoint F' G' := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hF
  exact ⟨eC.inv ≫ F ≫ eD.hom,
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ G').2
      ⟨conjugateUnit eC eD hG η, conjugateUnit_isUnit eC eD hG hη⟩⟩

/-! ### Detecting equivalences in a section space fiberwise -/

private theorem sectionSpaceRestriction_evalAtVertex {D S : SSet.{u}} (r : D ⟶ S) (s : S _⦋0⦌) :
    sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) r (𝟙 S) ≫
      pullback.fst ((ihom Δ[0]).map r) (functionSpaceDiagramPoint (SSet.const s ≫ 𝟙 S)) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
    pullback.fst ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S)) ≫ evalAtVertex s D := by
  have hfst : sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) r (𝟙 S) ≫
      pullback.fst ((ihom Δ[0]).map r) (functionSpaceDiagramPoint (SSet.const s ≫ 𝟙 S)) =
      pullback.fst ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S)) ≫
        (pre (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).app D :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc, hfst, Category.assoc]
  congr 1

private theorem isEquivalenceEdge_comp_of_isEquivalenceEdge {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsEquivalenceEdge e) : IsEquivalenceEdge (e ≫ f) := by
  have he' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (isEquivalenceEdge_edge_iff _).1 (by rwa [Edge.mk'_edge, Equiv.symm_apply_apply])
  have hf : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv e)).map f)) :=
    (SSet.mapHomotopyCategory f).map_isIso (homMk (Edge.mk' (SSet.yonedaEquiv e)))
  have h := (isEquivalenceEdge_edge_iff ((Edge.mk' (SSet.yonedaEquiv e)).map f)).2 hf
  have hed : SSet.yonedaEquiv.symm ((Edge.mk' (SSet.yonedaEquiv e)).map f).edge = e ≫ f := by
    change SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (SSet.yonedaEquiv e)) = e ≫ f
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
  rwa [hed] at h

/-- An edge in the quasicategory of global sections of a categorical fibration over a Kan complex
is an equivalence if its restriction to every vertex of the base is an equivalence. -/
private theorem isEquivalenceEdge_sectionSpace_of_forall_restrict {D S : SSet.{u}}
    [S.KanComplex] (r : D ⟶ S) (hr : IsCategoricalFibration r)
    (e : (Δ[1] : SSet.{u}) ⟶ sectionSpace r (𝟙 S))
    (he : ∀ s : S _⦋0⦌,
      IsEquivalenceEdge (e ≫ sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) r (𝟙 S))) :
    IsEquivalenceEdge e := by
  have : InnerFibration r := hr.innerFibration
  have : D.Quasicategory := quasicategory_of_innerFibration r
  have : (sectionSpace r (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration r (𝟙 S)
  have hcart_r : IsCartesianFibration r :=
    isCartesianFibration_iff_categoricalFibrations_of_kanComplex.mpr
      ((isCategoricalFibration_iff_categoricalFibrations r).mp hr)
  let πS := pullback.fst ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S))
  have hcart_ihom : IsCartesianEdge ((ihom S).map r) (e ≫ πS) := by
    rw [isCartesianEdge_ihom_map_iff hcart_r S (e ≫ πS)]
    intro s
    have : (sectionSpace r ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S)).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration r
        ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S)
    let ev0 : sectionSpace r ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S) ⟶ D :=
      pullback.fst ((ihom Δ[0]).map r)
          (functionSpaceDiagramPoint ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S)) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
    have hev : IsEquivalenceEdge ((e ≫ πS) ≫ evalAtVertex s D) := by
      rw [Category.assoc, ← sectionSpaceRestriction_evalAtVertex r s, ← Category.assoc]
      exact isEquivalenceEdge_comp_of_isEquivalenceEdge ev0 (he s)
    rw [isCartesianEdge_iff_invStruct_of_kanBase]
    exact (isIso_homMk_iff_nonempty_invStruct _).1
      ((isEquivalenceEdge_edge_iff (Edge.mk' (SSet.yonedaEquiv ((e ≫ πS) ≫ evalAtVertex s D)))).1
        (by rwa [Edge.mk'_edge, Equiv.symm_apply_apply]))
  have hcart_sec : IsCartesianEdge
      (pullback.snd ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S))) e :=
    ((isCartesianFibration_ihom_map hcart_r S).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S))) e).2 hcart_ihom
  have hiso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (pullback.snd ((ihom S).map r) (functionSpaceDiagramPoint (𝟙 S)))
      stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv e))).1
      (by rwa [Edge.mk'_edge, Equiv.symm_apply_apply])
  have h := (isEquivalenceEdge_edge_iff (Edge.mk' (SSet.yonedaEquiv e))).2 hiso
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h

/-! ### Naturality of `sectionSpaceRestriction` with `sectionSpacePostcompose` -/

private theorem sectionSpacePostcompose_comp_restriction {C D S K L : SSet.{u}}
    (q : C ⟶ S) (p : D ⟶ S) (G : D ⟶ C) (w : G ≫ q = p) (b : K ⟶ S) (i : L ⟶ K) :
    sectionSpacePostcompose p q G w b ≫ sectionSpaceRestriction i q b =
      sectionSpaceRestriction i p b ≫ sectionSpacePostcompose p q G w (i ≫ b) := by
  have hrq : sectionSpaceRestriction i q b ≫
      pullback.fst ((ihom L).map q) (functionSpaceDiagramPoint (i ≫ b)) =
      pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) ≫ (pre i).app C :=
    pullback.lift_fst _ _ _
  have hrp : sectionSpaceRestriction i p b ≫
      pullback.fst ((ihom L).map p) (functionSpaceDiagramPoint (i ≫ b)) =
      pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint b) ≫ (pre i).app D :=
    pullback.lift_fst _ _ _
  have hp1 : sectionSpacePostcompose p q G w b ≫
      pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom K).map p) (functionSpaceDiagramPoint b) ≫ (ihom K).map G :=
    pullback.lift_fst _ _ _
  have hp2 : sectionSpacePostcompose p q G w (i ≫ b) ≫
      pullback.fst ((ihom L).map q) (functionSpaceDiagramPoint (i ≫ b)) =
      pullback.fst ((ihom L).map p) (functionSpaceDiagramPoint (i ≫ b)) ≫ (ihom L).map G :=
    pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, hrq, ← Category.assoc, hp1, Category.assoc, Category.assoc, hp2,
      ← Category.assoc (sectionSpaceRestriction i p b), hrp, Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Adjoint edge existence from a unit transformation -/

private theorem exists_adjointEdge_of_isUnit {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {U : D ⟶ C} {η : AdjunctionUnitTransformation F U} (hη : η.IsUnit)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : Edge x (U.app (op ⦋0⦌) y)) :
    ∃ g : Edge (F.app (op ⦋0⦌) x) y,
      Nonempty (Edge.CompStruct (η.component x) (g.map U) a) := by
  obtain ⟨φ, hφ⟩ :=
    (bijective_homMk_comp_map_of_universalArrow U (η.component x) (hη x)
      (HomotopyCategory.mk y)).2 (homMk a)
  obtain ⟨g, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  exact ⟨g, nonempty_compStruct_iff.2 hφ⟩

private theorem edge_ndrec_edge {X : SSet.{u}} {x y z : X _⦋0⦌} (a : Edge x y) (h : y = z) :
    (Eq.ndrec (motive := fun t ↦ Edge x t) a h).edge = a.edge := by
  cases h; rfl

private theorem isUniversalArrow_congr {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (V : D ⟶ C) {x : C _⦋0⦌} {y₁ y₂ : D _⦋0⦌} (hy : y₁ = y₂)
    {a₁ : Edge x (V.app (op ⦋0⦌) y₁)} {a₂ : Edge x (V.app (op ⦋0⦌) y₂)}
    (ha : a₁.edge = a₂.edge) :
    IsUniversalArrow V x y₁ a₁ ↔ IsUniversalArrow V x y₂ a₂ := by
  subst hy
  rw [Edge.ext ha]

/-- Abstract Part (2) of HA Proposition 2.3.4.9: given compatible global and fiberwise adjunction
units where global equivalences are detected by fiberwise restriction, an adjoint morphism to
`α : B ⟶ θ(A)` is an equivalence if and only if each fiberwise adjoint morphism is an equivalence. -/
private theorem isEquivalenceEdge_iff_forall_restrict_of_compatibleUnits
    {S : SSet.{u}} [S.KanComplex]
    {AlgO FunO : SSet.{u}} [AlgO.Quasicategory] [FunO.Quasicategory]
    {AlgS FunS : S _⦋0⦌ → SSet.{u}} [∀ s, (AlgS s).Quasicategory] [∀ s, (FunS s).Quasicategory]
    (θ : AlgO ⟶ FunO) (θS : ∀ s, AlgS s ⟶ FunS s)
    (resFun : ∀ s, FunO ⟶ FunS s) (resAlg₀ : ∀ s, AlgO ⟶ AlgS s)
    (F₀ : FunO ⟶ AlgO) (η₀ : AdjunctionUnitTransformation F₀ θ) (hη₀ : η₀.IsUnit)
    (F₀s : ∀ s, FunS s ⟶ AlgS s) (η₀s : ∀ s, AdjunctionUnitTransformation (F₀s s) (θS s))
    (hη₀s : ∀ s, (η₀s s).IsUnit)
    (hcomm : ∀ s, θ ≫ resFun s = resAlg₀ s ≫ θS s)
    (hcommF : ∀ s, F₀ ≫ resAlg₀ s = resFun s ≫ F₀s s)
    (hη₀_res : ∀ s, η₀.h ≫ resFun s = (resFun s ▷ Δ[1]) ≫ (η₀s s).h)
    (hDetect : ∀ e : (Δ[1] : SSet.{u}) ⟶ AlgO,
      (∀ s, IsEquivalenceEdge (e ≫ resAlg₀ s)) → IsEquivalenceEdge e)
    (F : FunO ⟶ AlgO) (η : AdjunctionUnitTransformation F θ) (hη : η.IsUnit)
    (Fs : ∀ s, FunS s ⟶ AlgS s) (ηs : ∀ s, AdjunctionUnitTransformation (Fs s) (θS s))
    (hηs : ∀ s, (ηs s).IsUnit)
    (resAlg : ∀ s, AlgO ⟶ AlgS s) (hresAlg_eq : ∀ s, resAlg s = resAlg₀ s)
    (A : AlgO _⦋0⦌) (B : FunO _⦋0⦌) (α : Edge B (θ.app (op ⦋0⦌) A))
    (g : Edge (F.app (op ⦋0⦌) B) A)
    (gs : ∀ s, Edge ((Fs s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B))
      ((resAlg s).app (op ⦋0⦌) A))
    (hg : Nonempty (Edge.CompStruct (η.component B) (g.map θ) α))
    (hgs : ∀ s, ∃ h : (resFun s).app (op ⦋0⦌) (θ.app (op ⦋0⦌) A) =
        (θS s).app (op ⦋0⦌) ((resAlg s).app (op ⦋0⦌) A),
      Nonempty (Edge.CompStruct ((ηs s).component ((resFun s).app (op ⦋0⦌) B))
        ((gs s).map (θS s))
        (Eq.ndrec (motive := fun y ↦ Edge _ y) (α.map (resFun s)) h))) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) ↔
      ∀ s, IsEquivalenceEdge (SSet.yonedaEquiv.symm (gs s).edge) := by
  have hedgeη (s : S _⦋0⦌) : ((η₀.component B).map (resFun s)).edge =
      ((η₀s s).component ((resFun s).app (op ⦋0⦌) B)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm ((resFun s).app (op ⦋1⦌) (η₀.component B).edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, η₀.component_yoneda, Category.assoc, hη₀_res s,
      ← Category.assoc, IntervalCorrespondence.intervalEdge,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, (η₀s s).component_yoneda]
  rw [isEquivalenceEdge_iff_isUniversalArrow hη α g hg]
  have hfib_iff (s : S _⦋0⦌) :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm (gs s).edge) ↔
        IsUniversalArrow (θS s) ((resFun s).app (op ⦋0⦌) B) ((resAlg₀ s).app (op ⦋0⦌) A)
          (Eq.ndrec (motive := fun t ↦ Edge _ t) (α.map (resFun s))
            (congrArg (fun H : AlgO ⟶ FunS s ↦ H.app (op ⦋0⦌) A) (hcomm s))) := by
    obtain ⟨h, hcomp⟩ := hgs s
    rw [isEquivalenceEdge_iff_isUniversalArrow (hηs s) _ (gs s) hcomp]
    exact isUniversalArrow_congr (θS s)
      (congrArg (fun r : AlgO ⟶ AlgS s ↦ r.app (op ⦋0⦌) A) (hresAlg_eq s))
      ((edge_ndrec_edge _ _).trans (edge_ndrec_edge _ _).symm)
  simp_rw [hfib_iff]
  refine isUniversalArrow_iff_forall_restrict θS resAlg₀ resFun hcomm B ?_ ?_ A α
  · refine ⟨F₀.app (op ⦋0⦌) B, η₀.component B, fun s ↦ ?_⟩
    have hsrc : (resAlg₀ s).app (op ⦋0⦌) (F₀.app (op ⦋0⦌) B) =
        (F₀s s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B) :=
      ConcreteCategory.congr_hom (congr_app (hcommF s) (op ⦋0⦌)) B
    exact (isUniversalArrow_congr (θS s) hsrc.symm
      ((hedgeη s).symm.trans (edge_ndrec_edge _ _).symm)).1
      (hη₀s s ((resFun s).app (op ⦋0⦌) B))
  · intro y a ha
    obtain ⟨f, ⟨τ⟩⟩ := exists_adjointEdge_of_isUnit hη₀ a
    rw [← isEquivalenceEdge_iff_isUniversalArrow hη₀ a f ⟨τ⟩]
    refine hDetect (SSet.yonedaEquiv.symm f.edge) fun s ↦ ?_
    have hsrc : (resAlg₀ s).app (op ⦋0⦌) (F₀.app (op ⦋0⦌) B) =
        (F₀s s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B) :=
      ConcreteCategory.congr_hom (congr_app (hcommF s) (op ⦋0⦌)) B
    let f' : Edge ((F₀s s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B))
        ((resAlg₀ s).app (op ⦋0⦌) y) :=
      Edge.mk (f.map (resAlg₀ s)).edge ((f.map (resAlg₀ s)).src_eq.trans hsrc)
        (f.map (resAlg₀ s)).tgt_eq
    have hτs : Edge.CompStruct
        ((η₀s s).component ((resFun s).app (op ⦋0⦌) B))
        (f'.map (θS s))
        (Eq.ndrec (motive := fun t ↦ Edge _ t) (a.map (resFun s))
          (congrArg (fun H : AlgO ⟶ FunS s ↦ H.app (op ⦋0⦌) y) (hcomm s))) :=
      (τ.map (resFun s)).ofEq (hedgeη s)
        (ConcreteCategory.congr_hom (congr_app (hcomm s) (op ⦋1⦌)) f.edge)
        (edge_ndrec_edge _ _).symm
    have hf' : IsEquivalenceEdge (SSet.yonedaEquiv.symm f'.edge) :=
      (isEquivalenceEdge_iff_isUniversalArrow (hη₀s s) _ f' ⟨hτs⟩).2 (ha s)
    rwa [SSet.yonedaEquiv_symm_comp]

/-! ### Main theorem: existence and fiberwise equivalence criterion for free algebras -/

/-- Existence and fiberwise equivalence criterion for free algebras over a family of ∞-operads
([HA Proposition 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279)). -/
public theorem familyFreeAlgebras_of_hasFiberwiseInertLifts
    {S O C : SSet.{u}} [S.KanComplex] [O.Quasicategory] [C.Quasicategory]
    (p : O ⟶ S ⊗ FinitePointed.nerve.{u}) (q : C ⟶ FinitePointed.nerve.{u})
    (hp : IsCategoricalFibration p) (hLifts : HasFiberwiseInertLifts p)
    (hq : IsCocartesianFibration q)
    (hAdj : ∀ s : S _⦋0⦌,
      ∃ Fs : (ihom (fiberOne (familyFiberMap p s))).obj (fiberOne q) ⟶
          (algebraSubcomplex (familyFiberMap p s) q : SSet.{u}),
        IsQuasicategoryLeftAdjoint Fs (forgetOne (familyFiberMap p s) q)) :
    let AlgO : SSet.{u} := (algebraSubcomplex (pOperad p) q : SSet.{u})
    let FunO : SSet.{u} := (ihom (fiberOne (pOperad p))).obj (fiberOne q)
    let θ : AlgO ⟶ FunO := forgetOne (pOperad p) q
    let AlgS (s : S _⦋0⦌) : SSet.{u} := (algebraSubcomplex (familyFiberMap p s) q : SSet.{u})
    let FunS (s : S _⦋0⦌) : SSet.{u} := (ihom (fiberOne (familyFiberMap p s))).obj (fiberOne q)
    let θS (s : S _⦋0⦌) : AlgS s ⟶ FunS s := forgetOne (familyFiberMap p s) q
    let resFun (s : S _⦋0⦌) : FunO ⟶ FunS s := (pre (incFiberOne p s)).app (fiberOne q)
    (∃ (_ : FunO.Quasicategory) (F : FunO ⟶ AlgO) (η : AdjunctionUnitTransformation F θ),
      IsQuasicategoryLeftAdjoint F θ ∧ η.IsUnit) ∧
    ∀ [FunO.Quasicategory] [∀ s, (FunS s).Quasicategory]
      (F : FunO ⟶ AlgO) (η : AdjunctionUnitTransformation F θ),
      IsQuasicategoryLeftAdjoint F θ → η.IsUnit →
      ∀ (Fs : ∀ s : S _⦋0⦌, FunS s ⟶ AlgS s)
        (ηs : ∀ s : S _⦋0⦌, AdjunctionUnitTransformation (Fs s) (θS s)),
        (∀ s, IsQuasicategoryLeftAdjoint (Fs s) (θS s) ∧ (ηs s).IsUnit) →
        ∀ (resAlg : ∀ s : S _⦋0⦌, AlgO ⟶ AlgS s),
          (∀ s, resAlg s ≫ (algebraSubcomplex (familyFiberMap p s) q).ι =
            (algebraSubcomplex (pOperad p) q).ι ≫ resAll p q s) →
          ∀ (A : AlgO _⦋0⦌) (B : FunO _⦋0⦌) (α : Edge B (θ.app (op ⦋0⦌) A))
            (g : Edge (F.app (op ⦋0⦌) B) A)
            (gs : ∀ s : S _⦋0⦌,
              Edge ((Fs s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B))
                ((resAlg s).app (op ⦋0⦌) A)),
            Nonempty (Edge.CompStruct (η.component B) (g.map θ) α) →
            (∀ s : S _⦋0⦌, ∃ h : (resFun s).app (op ⦋0⦌) (θ.app (op ⦋0⦌) A) =
                (θS s).app (op ⦋0⦌) ((resAlg s).app (op ⦋0⦌) A),
              Nonempty (Edge.CompStruct ((ηs s).component ((resFun s).app (op ⦋0⦌) B))
                ((gs s).map (θS s))
                (Eq.ndrec (motive := fun y ↦ Edge _ y) (α.map (resFun s)) h))) →
              (IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) ↔
                ∀ s : S _⦋0⦌, IsEquivalenceEdge (SSet.yonedaEquiv.symm (gs s).edge)) := by
  intro AlgO FunO θ AlgS FunS θS resFun
  have : InnerFibration p := hp.innerFibration
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (fiberOne q).Quasicategory := quasicategory_fiberOne q hq
  have hFunO_qc : FunO.Quasicategory := quasicategory_ihom _ _
  have hFunS_qc : ∀ s : S _⦋0⦌, (FunS s).Quasicategory := fun _ ↦ quasicategory_ihom _ _
  -- Categorical fibrations over `S` and fiberwise left adjoints.
  have hqFun : IsCategoricalFibration (familyFunProj p q) :=
    isCategoricalFibration_familyFunProj p q hp hq
  have hpAlg : IsCategoricalFibration (familyAlgProj p q) :=
    isCategoricalFibration_familyAlgProj p q hp hLifts hq
  have : InnerFibration (familyFunProj p q) := hqFun.innerFibration
  have : InnerFibration (familyAlgProj p q) := hpAlg.innerFibration
  have hFibAdj : ∀ s : S _⦋0⦌,
      let Ds := pullback (familyAlgProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Cs := pullback (familyFunProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      let Gs : Ds ⟶ Cs := pullback.lift (pullback.fst _ _ ≫ familyForgetOne p q) (pullback.snd _ _)
        (by rw [Category.assoc, familyForgetOne_comp, pullback.condition])
      ∃ Fs : Cs ⟶ Ds, IsQuasicategoryLeftAdjoint Fs Gs := by
    intro s Ds Cs Gs
    have : InnerFibration (pullback.snd (familyAlgProj p q)
        (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
      (innerFibration_iff _).2
        (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback (familyAlgProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
          (mem_innerFibrations (familyAlgProj p q)))
    have : InnerFibration (pullback.snd (familyFunProj p q)
        (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
      (innerFibration_iff _).2
        (innerFibrations.of_isPullback
          (IsPullback.of_hasPullback (familyFunProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
          (mem_innerFibrations (familyFunProj p q)))
    have : Ds.Quasicategory :=
      quasicategory_of_innerFibration
        (pullback.snd (familyAlgProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    have : Cs.Quasicategory :=
      quasicategory_of_innerFibration
        (pullback.snd (familyFunProj p q) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    let eAlgF : AlgS s ≅ Ds :=
      ((sectionSpaceConstIsoFiber (familyAlgProj p q) s).symm ≪≫
        familyAlgPointSectionsIso p q rfl).symm
    let eFunF : FunS s ≅ Cs :=
      ((sectionSpaceConstIsoFiber (familyFunProj p q) s).symm ≪≫
        familyFunPointSectionsIso p q rfl).symm
    have hGs : eAlgF.inv ≫ θS s ≫ eFunF.hom = Gs := by
      dsimp only [eAlgF, eFunF, θS, Iso.symm_inv, Iso.symm_hom]
      rw [← familyForgetOne_fiber p q s]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      rfl
    exact exists_leftAdjoint_of_iso eFunF eAlgF hGs (hAdj s)
  -- Obtain compatible adjunction units on all section categories.
  obtain ⟨Fbase, hFbase, u, hu, hres⟩ := exists_compatibleSectionUnits
    (familyFunProj p q) (familyAlgProj p q) (familyForgetOne p q)
    hqFun hpAlg (familyForgetOne_comp p q) hFibAdj
  -- Global and point-section isomorphisms.
  let eFun : sectionSpace (familyFunProj p q) (𝟙 S) ≅ FunO := familyFunGlobalSectionsIso p q
  let eAlg : sectionSpace (familyAlgProj p q) (𝟙 S) ≅ AlgO :=
    familyAlgGlobalSectionsIso p q hLifts
  let eFunS (s : S _⦋0⦌) :
      sectionSpace (familyFunProj p q) ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S) ≅ FunS s :=
    familyFunPointSectionsIso p q (Category.comp_id (SSet.const s))
  let eAlgS (s : S _⦋0⦌) :
      sectionSpace (familyAlgProj p q) ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S) ≅ AlgS s :=
    familyAlgPointSectionsIso p q (Category.comp_id (SSet.const s))
  have : (sectionSpace (familyFunProj p q) (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (sectionSpace (familyAlgProj p q) (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have hSecFunS_qc (s : S _⦋0⦌) :
      (sectionSpace (familyFunProj p q)
        ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have hSecAlgS_qc (s : S _⦋0⦌) :
      (sectionSpace (familyAlgProj p q)
        ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  -- Transport the global unit and each fiber unit.
  let F₀ : FunO ⟶ AlgO :=
    eFun.inv ≫ sectionSpacePostcompose (familyFunProj p q) (familyAlgProj p q) Fbase hFbase (𝟙 S) ≫
      eAlg.hom
  let η₀ : AdjunctionUnitTransformation F₀ θ :=
    conjugateUnit eFun eAlg (familyForgetOne_globalSections p q hLifts) (u S (𝟙 S))
  have hη₀ : η₀.IsUnit :=
    conjugateUnit_isUnit eFun eAlg (familyForgetOne_globalSections p q hLifts) (hu S (𝟙 S))
  have hF₀ : IsQuasicategoryLeftAdjoint F₀ θ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F₀ θ).2 ⟨η₀, hη₀⟩
  let F₀s (s : S _⦋0⦌) : FunS s ⟶ AlgS s :=
    (eFunS s).inv ≫
      sectionSpacePostcompose (familyFunProj p q) (familyAlgProj p q) Fbase hFbase
        ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S) ≫ (eAlgS s).hom
  let η₀s (s : S _⦋0⦌) : AdjunctionUnitTransformation (F₀s s) (θS s) :=
    conjugateUnit (eFunS s) (eAlgS s)
      (familyForgetOne_pointSections p q (Category.comp_id (SSet.const s)))
      (u Δ[0] ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S))
  have hη₀s (s : S _⦋0⦌) : (η₀s s).IsUnit :=
    conjugateUnit_isUnit (eFunS s) (eAlgS s)
      (familyForgetOne_pointSections p q (Category.comp_id (SSet.const s)))
      (hu Δ[0] ((SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ 𝟙 S))
  refine ⟨⟨hFunO_qc, F₀, η₀, hF₀, hη₀⟩, ?_⟩
  -- Part (2): fiberwise equivalence criterion.
  intro _ _ F η _ hη Fs ηs hFs resAlg hresAlg A B α g gs hg hgs
  let resAlg₀ (s : S _⦋0⦌) : AlgO ⟶ AlgS s :=
    eAlg.inv ≫ sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
      (familyAlgProj p q) (𝟙 S) ≫ (eAlgS s).hom
  have hresAlg_eq (s : S _⦋0⦌) : resAlg s = resAlg₀ s := by
    rw [← cancel_mono (algebraSubcomplex (familyFiberMap p s) q).ι, hresAlg s]
    exact (familyAlgRestriction_comp_iso p q hLifts s).symm
  have hresFun_eq (s : S _⦋0⦌) :
      resFun s = eFun.inv ≫
        sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
          (familyFunProj p q) (𝟙 S) ≫ (eFunS s).hom := by
    rw [← cancel_epi eFun.hom, Iso.hom_inv_id_assoc]
    exact (familyFunRestriction_comp_iso p q s).symm
  have hcomm (s : S _⦋0⦌) : θ ≫ resFun s = resAlg₀ s ≫ θS s := by
    dsimp only [θ, θS]
    rw [hresFun_eq s, ← familyForgetOne_globalSections p q hLifts,
      ← familyForgetOne_pointSections p q (Category.comp_id (SSet.const s))]
    simp only [resAlg₀, eFun, eAlg, eFunS, eAlgS, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (sectionSpacePostcompose _ _ _ _ _),
      sectionSpacePostcompose_comp_restriction, Category.assoc]
  have hcommF (s : S _⦋0⦌) : F₀ ≫ resAlg₀ s = resFun s ≫ F₀s s := by
    rw [hresFun_eq s]
    simp only [F₀, F₀s, resAlg₀, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (sectionSpacePostcompose _ _ _ _ _),
      sectionSpacePostcompose_comp_restriction, Category.assoc]
  have hη₀_res (s : S _⦋0⦌) : η₀.h ≫ resFun s = (resFun s ▷ Δ[1]) ≫ (η₀s s).h := by
    dsimp only [η₀, η₀s]
    rw [conjugateUnit_h, conjugateUnit_h, hresFun_eq s]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (u S (𝟙 S)).h, hres S Δ[0] (𝟙 S) (SSet.const s)]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (eFunS s).hom (eFunS s).inv, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have hDetect (e : (Δ[1] : SSet.{u}) ⟶ AlgO)
      (he : ∀ s : S _⦋0⦌, IsEquivalenceEdge (e ≫ resAlg₀ s)) : IsEquivalenceEdge e := by
    have heSec : IsEquivalenceEdge (e ≫ eAlg.inv) := by
      refine isEquivalenceEdge_sectionSpace_of_forall_restrict (familyAlgProj p q) hpAlg _ fun s ↦ ?_
      have hcomp : (e ≫ eAlg.inv) ≫
          sectionSpaceRestriction (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (familyAlgProj p q) (𝟙 S) =
          (e ≫ resAlg₀ s) ≫ (eAlgS s).inv := by
        simp only [resAlg₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hcomp]
      exact isEquivalenceEdge_comp_of_isEquivalenceEdge (eAlgS s).inv (he s)
    have hfEq : (e ≫ eAlg.inv) ≫ eAlg.hom = e := by
      rw [Category.assoc, eAlg.inv_hom_id, Category.comp_id]
    rw [← hfEq]
    exact isEquivalenceEdge_comp_of_isEquivalenceEdge eAlg.hom heSec
  exact isEquivalenceEdge_iff_forall_restrict_of_compatibleUnits θ θS resFun resAlg₀
    F₀ η₀ hη₀ F₀s η₀s hη₀s hcomm hcommF hη₀_res hDetect F η hη Fs ηs (fun s ↦ (hFs s).2)
    resAlg hresAlg_eq A B α g gs hg hgs

end HigherAlgebra.Operad
