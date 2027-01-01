module

public import HASpec.Ch03.S04.S01.I007
import all HABook.Ch03.S04.S01.I005
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import all HigherAlgebra.Module.ModuleInertEdges
import all HigherAlgebra.Module.NullArrowRestriction
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Quasicategory.MapsOverTrivialFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion
import HigherAlgebra.Module.OperadicModuleTildeAlgebras
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherToposTheory.Chapter5.LocalObjectLimits
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.RightMappingSpaceZeroContraction
import HigherAlgebra.Module.NullArrowEvaluation
import HigherAlgebra.Operad.OperadFibration
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import HigherAlgebra.Quasicategory.MapsOverSubcategory

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (comp_evalAtVertex evalAtVertex fullSubcategory mem_fullSubcategory_obj_zero
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv range_le_fullSubcategory_of_vertices)
open HigherAlgebra.Quasicategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (overMappingSpaceHomEquiv_naturality)
open scoped Simplicial

universe u

namespace HABook

section
variable {O C M K X Y : SSet.{u}} {π : M ⟶ O} {a b : K ⟶ O} {q : C ⟶ O}
  {ev : pullback π a ⟶ C} (hev : ev ≫ q = pullback.snd π a ≫ b)
  {γ : O ⊗ (Δ[1] : SSet.{u}) ⟶ K} (hγ : γ ≫ b = fst O Δ[1])

/-- The raw comparison of 3.4.1.5 and 3.4.1.7, with the family of sections as parameter. -/
private noncomputable def moduleArrow (E : O ⊗ X ⟶ M) (hE : E ≫ π = fst O X)
    (hev : ev ≫ q = pullback.snd π a ≫ b) (hγ : γ ≫ b = fst O Δ[1]) :
    X ⟶ (ihom (Δ[1] : SSet.{u})).obj (overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)) :=
  let D := (Δ[1] : SSet.{u}) ⊗ X
  let k := lift (fst O D) (snd O D ≫ fst Δ[1] X) ≫ γ
  let m := lift (k ≫ a) (snd O D ≫ snd Δ[1] X) ≫ E
  let p := pullback.lift m k (show m ≫ π = k ≫ a by
    dsimp only [m]
    rw [Category.assoc, hE, CartesianMonoidalCategory.lift_fst])
  curry ((overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D).symm
    ⟨p ≫ ev, by
      change (p ≫ ev) ≫ q = fst O D ≫ 𝟙 O
      rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd, Category.comp_id]
      dsimp only [k]
      rw [Category.assoc, hγ, CartesianMonoidalCategory.lift_fst]⟩)

include hev hγ in
private theorem moduleArrow_restrict (i : X ⟶ Y) (E : O ⊗ Y ⟶ M) (hE : E ≫ π = fst O Y)
    (F : O ⊗ X ⟶ M) (hF : F ≫ π = fst O X) (hi : (O ◁ i) ≫ E = F) :
    i ≫ moduleArrow E hE hev hγ = moduleArrow F hF hev hγ := by
  apply uncurry_injective
  unfold moduleArrow
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Δ[1] ⊗ X)).injective
  apply Subtype.ext
  rw [overMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (O ◁ (Δ[1] ◁ i)) ≫ _ = _
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← hi]
    simp only [Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    simp only [CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd_assoc]

include hev hγ in
private theorem moduleArrow_evalAtVertex (E : O ⊗ X ⟶ M) (hE : E ≫ π = fst O X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    let k := lift (fst O X) (SSet.const v) ≫ γ
    let m := lift (k ≫ a) (snd O X) ≫ E
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) X
      (moduleArrow E hE hev hγ ≫ evalAtVertex v _)).val =
      pullback.lift m k (by
        dsimp only [m]
        rw [Category.assoc, hE, CartesianMonoidalCategory.lift_fst]) ≫ ev := by
  intro k m
  let D := (Δ[1] : SSet.{u}) ⊗ X
  let l : X ⟶ D := lift (SSet.const v) (𝟙 X)
  let k' : O ⊗ D ⟶ K := lift (fst O D) (snd O D ≫ fst Δ[1] X) ≫ γ
  let m' : O ⊗ D ⟶ M := lift (k' ≫ a) (snd O D ≫ snd Δ[1] X) ≫ E
  let p : O ⊗ D ⟶ pullback π a := pullback.lift m' k' (by
    dsimp only [m']
    rw [Category.assoc, hE, CartesianMonoidalCategory.lift_fst])
  let g := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D).symm
    ⟨p ≫ ev, by
      change (p ≫ ev) ≫ q = fst O D ≫ 𝟙 O
      rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd, Category.comp_id]
      dsimp only [k']
      rw [Category.assoc, hγ, CartesianMonoidalCategory.lift_fst]⟩
  change (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) X
    (curry g ≫ evalAtVertex v _)).val = _
  rw [comp_evalAtVertex, uncurry_curry, ← show l = lift (SSet.const v) (𝟙 X) from rfl,
    overMappingSpaceHomEquiv_naturality, show
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D g).val = p ≫ ev
      from congrArg Subtype.val (Equiv.apply_symm_apply _ _), ← Category.assoc]
  have hk : (O ◁ l) ≫ k' = k := by
    dsimp only [k', k]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show l ≫ fst Δ[1] X = SSet.const v from CartesianMonoidalCategory.lift_fst _ _,
      SSet.comp_const]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, show p ≫ pullback.fst _ _ = m' from pullback.lift_fst _ _ _,
      pullback.lift_fst]
    change (O ◁ l) ≫ m' = m
    change (O ◁ l) ≫ lift (k' ≫ a) (snd O D ≫ snd Δ[1] X) ≫ E =
      lift (k ≫ a) (snd O X) ≫ E
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      ← Category.assoc (O ◁ l) k' a, hk, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show l ≫ snd Δ[1] X = 𝟙 X from CartesianMonoidalCategory.lift_snd _ _, Category.comp_id]
  · rw [Category.assoc, show p ≫ pullback.snd _ _ = k' from pullback.lift_snd _ _ _,
      pullback.lift_snd]
    exact hk

/-- At a null arrow the algebra coordinate is taken at its source, and the resulting
algebra is evaluated at its target. -/
private theorem moduleArrow_evalAtNull {U K₀ D : SSet.{u}} {p : U ⟶ O}
    {j : U ⟶ M} (hj : j ≫ π = p) (d : U ⟶ D) (ι : K₀ ⟶ K)
    (eval : O ⊗ D ⟶ C)
    (hEval : pullback.map p (ι ≫ a) π a j ι (𝟙 O)
          (by rw [Category.comp_id, hj]) (Category.comp_id _) ≫ ev =
        lift (pullback.snd p (ι ≫ a) ≫ ι ≫ b) (pullback.fst p (ι ≫ a) ≫ d) ≫ eval)
    (E : O ⊗ X ⟶ U) (hE : E ≫ p = fst O X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (κ : O ⟶ K₀)
    (hκ : lift (𝟙 O) (SSet.const v) ≫ γ = κ ≫ ι) (hκb : κ ≫ ι ≫ b = 𝟙 O) :
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) X
      (moduleArrow (E ≫ j) (by rw [Category.assoc, hj, hE]) hev hγ ≫ evalAtVertex v _)).val =
      lift (fst O X) (lift (fst O X ≫ κ ≫ ι ≫ a) (snd O X) ≫ E ≫ d) ≫ eval := by
  let k : O ⊗ X ⟶ K₀ := fst O X ≫ κ
  let m := lift (k ≫ ι ≫ a) (snd O X) ≫ E
  have hmp : m ≫ p = k ≫ ι ≫ a := by
    dsimp only [m]
    rw [Category.assoc, hE, CartesianMonoidalCategory.lift_fst]
  let W := pullback p (ι ≫ a)
  let w : O ⊗ X ⟶ W := pullback.lift m k hmp
  let wM : W ⟶ pullback π a :=
    pullback.map p (ι ≫ a) π a j ι (𝟙 O)
      (by rw [Category.comp_id, hj]) (Category.comp_id _)
  have hwM₁ : wM ≫ pullback.fst π a = pullback.fst p (ι ≫ a) ≫ j := by
    dsimp only [wM, pullback.map]
    exact pullback.lift_fst _ _ _
  have hwM₂ : wM ≫ pullback.snd π a = pullback.snd p (ι ≫ a) ≫ ι := by
    dsimp only [wM, pullback.map]
    exact pullback.lift_snd _ _ _
  have hk : lift (fst O X) (SSet.const v) ≫ γ = k ≫ ι := by
    dsimp only [k]
    rw [Category.assoc, ← hκ, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  have hw : (w ≫ wM) ≫ ev =
      lift (fst O X) (lift (fst O X ≫ κ ≫ ι ≫ a) (snd O X) ≫ E ≫ d) ≫ eval := by
    rw [Category.assoc, show wM ≫ ev = _ from hEval, ← Category.assoc]
    congr 1
    rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc w, ← Category.assoc w,
      show w ≫ pullback.snd p (ι ≫ a) = k from pullback.lift_snd _ _ _,
      show w ≫ pullback.fst p (ι ≫ a) = m from pullback.lift_fst _ _ _]
    dsimp only [k, m]
    rw [Category.assoc (fst O X), hκb, Category.comp_id]
    simp only [Category.assoc]
  rw [moduleArrow_evalAtVertex, ← hw]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc w wM, hwM₁, ← Category.assoc w,
      show w ≫ pullback.fst p (ι ≫ a) = m from pullback.lift_fst _ _ _, hk]
    dsimp only [m]
    rw [Category.assoc k, Category.assoc (lift _ _) E j]
  · rw [pullback.lift_snd, Category.assoc w wM, hwM₂, ← Category.assoc w,
      show w ≫ pullback.snd p (ι ≫ a) = k from pullback.lift_snd _ _ _]
    exact hk

end

private theorem productSectionsIso (O A : SSet.{u}) (Q : (O ⟶ A) → Prop) :
    let R := fun f : O ⟶ A ⊗ O ↦ Q (f ≫ fst A O)
    let B := mapsOverSubcomplex (𝟙 O) (snd A O) R
    let D := fullSubcategory ((ihom O).obj A) fun f ↦
      Q ((functionSpaceVertexEquiv O A).symm (HomotopyCategory.objEquiv f))
    ∃ e : (B : SSet.{u}) ≅ (D : SSet.{u}),
      e.hom ≫ D.ι = mapsOverInclusion (𝟙 O) (snd A O) R ≫ (ihom O).map (fst A O) := by
  intro R B D
  let j := mapsOverInclusion (𝟙 O) (snd A O) R
  let f := j ≫ (ihom O).map (fst A O)
  let F : (B : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift f
    (range_le_fullSubcategory_of_vertices _ f (fun x ↦ by
      have hp := prop_of_mapsOverSubcomplex x
      change Q ((functionSpaceVertexEquiv O A).symm ((j ≫ (ihom O).map (fst A O)).app _ x))
      change Q ((functionSpaceVertexEquiv O (A ⊗ O)).symm (j.app _ x) ≫ fst A O) at hp
      refine (congrArg Q ?_).mpr hp
      rw [Equiv.symm_apply_eq]
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      rfl))
  have hF : F ≫ D.ι = f := Subcomplex.lift_ι _ _
  let K : O ⊗ (D : SSet.{u}) ⟶ A ⊗ O := lift (uncurry D.ι) (fst O _)
  obtain ⟨G, hG⟩ := exists_comp_mapsOverInclusion (a := 𝟙 O) (p := snd A O) (Q := R) (curry K)
    (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, CartesianMonoidalCategory.lift_snd,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint, Category.comp_id])
    (fun x ↦ by
      change Q ((functionSpaceVertexEquiv O (A ⊗ O)).symm ((curry K).app _ x) ≫ fst A O)
      rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry,
        Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      exact (mem_fullSubcategory_obj_zero _ x.val).1 x.property)
  have hGD : (G ≫ j) ≫ (ihom O).map (fst A O) = D.ι := by
    rw [hG, ← curry_natural_right, CartesianMonoidalCategory.lift_fst, curry_uncurry]
  refine ⟨⟨F, G, ?_, ?_⟩, hF⟩
  · apply (cancel_mono j).1
    rw [Category.assoc, hG, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← uncurry_natural_left, hF,
        uncurry_natural_right]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_fst,
        ← uncurry_natural_right, mapsOverInclusion_comp_map (𝟙 O) (snd A O) R,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint, Category.comp_id]
  · apply (cancel_mono D.ι).1
    rw [Category.assoc, hF, Category.id_comp, ← Category.assoc, hGD]

end HABook

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HABook

set_option maxHeartbeats 800000 in
/-- The final-object contraction gives an inverse to the constant-family inclusion. -/
private theorem constantAlgebraSections {O A : SSet.{u}} [A.Quasicategory]
    (I : ((Δ[1] : SSet.{u}) ⟶ O) → Prop)
    {z : O _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsFinal O z)
    (hI : ∀ d : (Δ[1] : SSet.{u}) ⟶ O, O.δ 0 (SSet.yonedaEquiv d) = z → I d) :
    let P : ObjectProperty ((ihom O).obj A).HomotopyCategory := fun x ↦
      ∀ e, I e → IsEquivalenceEdge (e ≫ (functionSpaceVertexEquiv O A).symm
        (HomotopyCategory.objEquiv x))
    let B := HigherToposTheory.fullSubcategory _ P
    ∃ c : A ⟶ (B : SSet.{u}), c ≫ B.ι = curry (snd O A) ∧ categoricalEquivalences c := by
  intro P B
  let c : A ⟶ (B : SSet.{u}) := Subcomplex.lift (curry (snd O A))
    (range_le_fullSubcategory_of_vertices P _ (fun x ↦ by
      intro e _
      change IsEquivalenceEdge (e ≫ (functionSpaceVertexEquiv O A).symm
        ((curry (snd O A)).app (op ⦋0⦌) x))
      rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      exact HigherToposTheory.isEquivalenceEdge_const x))
  have hc : c ≫ B.ι = curry (snd O A) := Subcomplex.lift_ι _ _
  let ev : (B : SSet.{u}) ⟶ A := B.ι ≫ evalAtVertex z A
  have hce : c ≫ ev = 𝟙 A := by
    rw [show ev = B.ι ≫ evalAtVertex z A from rfl, ← Category.assoc, hc, comp_evalAtVertex, uncurry_curry,
      CartesianMonoidalCategory.lift_snd]
  obtain ⟨H⟩ := hz.exists_pointedContraction
  have h₀ : ι₀ ≫ H.h = 𝟙 O := H.h₀
  have h₁ : ι₁ ≫ H.h = SSet.const z := H.h₁
  let E := uncurry B.ι
  let W : SSet.{u} := (B : SSet.{u}) ⊗ Δ[1]
  let U : O ⊗ W ⟶ A :=
    lift (lift (fst O W) (snd O W ≫ snd (B : SSet.{u}) Δ[1]) ≫ H.h)
      (snd O W ≫ fst (B : SSet.{u}) Δ[1]) ≫ E
  have hU₀ : (ι₀ : (B : SSet.{u}) ⟶ W) ≫ curry U = B.ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    change (O ◁ (ι₀ : (B : SSet.{u}) ⟶ W)) ≫ U = E
    dsimp only [U, W]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show (ι₀ : (B : SSet.{u}) ⟶ W) ≫ snd (B : SSet.{u}) Δ[1] = SSet.const _ from rfl,
      SSet.comp_const, show lift (fst O (B : SSet.{u})) (SSet.const _) =
        fst O (B : SSet.{u}) ≫ ι₀ from rfl,
      Category.assoc (fst O (B : SSet.{u})), h₀, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show (ι₀ : (B : SSet.{u}) ⟶ W) ≫ fst (B : SSet.{u}) Δ[1] = 𝟙 _ from rfl,
      Category.comp_id, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  have hU₁ : (ι₁ : (B : SSet.{u}) ⟶ W) ≫ curry U = (ev ≫ c) ≫ B.ι := by
    rw [Category.assoc, hc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd,
      show ev = B.ι ≫ evalAtVertex z A from rfl, comp_evalAtVertex]
    change (O ◁ (ι₁ : (B : SSet.{u}) ⟶ W)) ≫ U =
      snd O (B : SSet.{u}) ≫ lift (SSet.const z) (𝟙 _) ≫ E
    dsimp only [U, W]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show (ι₁ : (B : SSet.{u}) ⟶ W) ≫ snd (B : SSet.{u}) Δ[1] = SSet.const _ from rfl,
      SSet.comp_const, show lift (fst O (B : SSet.{u})) (SSet.const _) =
        fst O (B : SSet.{u}) ≫ ι₁ from rfl, Category.assoc (fst O (B : SSet.{u})), h₁, SSet.comp_const,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      show (ι₁ : (B : SSet.{u}) ⟶ W) ≫ fst (B : SSet.{u}) Δ[1] = 𝟙 _ from rfl,
      Category.comp_id]
    rw [← Category.assoc (snd O (B : SSet.{u})), CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id]
  have hHom : AreHomotopic (𝟙 (B : SSet.{u})) (ev ≫ c) := by
    have : ((ihom O).obj A).Quasicategory := functorSimplicialSet_quasicategory O A
    have : (B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
    apply PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι P
    rw [Category.id_comp]
    refine HigherToposTheory.areHomotopic_of_pointwise_isIso (curry U) hU₀ hU₁ fun k ↦ ?_
    apply (EdgeClass.isEquivalenceEdge_edge_iff _).1
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, isEquivalenceEdge_iff_pointwise]
    intro x
    let d : (Δ[1] : SSet.{u}) ⟶ O := lift (SSet.const x) (𝟙 _) ≫ H.h
    have hd : O.δ 0 (SSet.yonedaEquiv d) = z := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
      change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ d) = z
      have hd' : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ d =
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O) ≫ ι₁ ≫ H.h := by
        dsimp only [d]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
        rfl
      rw [hd', h₁, SSet.comp_const, SSet.yonedaEquiv_const]
    have hp := (mem_fullSubcategory_obj_zero P k.val).1 k.property d (hI d hd)
    change IsEquivalenceEdge (d ≫ (functionSpaceVertexEquiv O A).symm (B.ι.app (op ⦋0⦌) k)) at hp
    rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app] at hp
    rw [uncurry_natural_left, uncurry_curry]
    convert hp using 1
    change lift (SSet.const x) (𝟙 Δ[1]) ≫ (O ◁ lift (SSet.const k) (𝟙 Δ[1])) ≫ U =
      d ≫ lift (𝟙 O) (SSet.const k) ≫ E
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    dsimp only [U, d]
    simp only [Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
      Category.comp_id, SSet.comp_const]
    rfl
  have : ((ihom O).obj A).Quasicategory := functorSimplicialSet_quasicategory O A
  have : (B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  refine ⟨c, hc, (categoricalEquivalences_iff_exists_inverse c).2 ⟨ev, ?_, ?_⟩⟩
  · rw [hce]
  · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom.symm

end HABook

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

namespace HABook

set_option maxHeartbeats 1000000 in
private theorem moduleSection_projects_inert {O C M U K₀ : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    [InnerFibration q] (hq : IsOperadFibration (q ≫ r) r q)
    {π : M ⟶ O} {ev : pullback π (e₀ r) ⟶ C}
    {P : ObjectProperty (overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)).HomotopyCategory}
    (n : K₀ ⟶ (KO r : SSet.{u}))
    {j : U ⟶ (ModTilde r q π ev : SSet.{u})} {p : U ⟶ O}
    (hj : j ≫ (ModTilde r q π ev).ι ≫ π = p) :
    let Alg := fullSubcategory _ P
    let E := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ Alg.ι).val
    ∀ (a : U ⟶ (Alg : SSet.{u}))
      (_ : trivialKanFibrations (lift (n ≫ e₀ r) (n ≫ e₁ r)))
      (_ :
        pullback.map p (n ≫ e₀ r) π (e₀ r) (j ≫ (ModTilde r q π ev).ι) n (𝟙 O)
            (by rw [Category.comp_id, Category.assoc, hj]) (Category.comp_id _) ≫ ev =
          lift (pullback.snd p _ ≫ n ≫ e₁ r) (pullback.fst p _ ≫ a) ≫ E)
      (d : (Δ[1] : SSet.{u}) ⟶ U),
      InertEdgeModTilde r q π ev (d ≫ j) → IsEquivalenceEdge (d ≫ a) := by
  intro Alg E a hNull hEval d hd
  let v := d ≫ a
  let F := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
  let proj := pullback.fst ((ihom O).map q) (functionSpaceDiagramPoint (𝟙 O))
  have : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  have : F.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have hv : IsEquivalenceEdge (v ≫ Alg.ι) := by
    apply isEquivalenceEdge_overMappingSpace
    rw [isEquivalenceEdge_iff_pointwise]
    intro x
    let k : (Δ[1] : SSet.{u}) ⟶ O ⊗ O := lift (d ≫ p) (SSet.const x)
    obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app hNull (op ⦋1⦌) (SSet.yonedaEquiv k)
    let g : (Δ[1] : SSet.{u}) ⟶ K₀ := SSet.yonedaEquiv.symm w
    have hg : g ≫ lift (n ≫ e₀ r) (n ≫ e₁ r) = k := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hw
    have hg₀ : g ≫ n ≫ e₀ r = d ≫ p := by
      have h := congrArg (· ≫ fst O O) hg
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, show k ≫ fst O O = d ≫ p from
        CartesianMonoidalCategory.lift_fst _ _] at h
      exact h
    have hg₁ : g ≫ n ≫ e₁ r = SSet.const x := by
      have h := congrArg (· ≫ snd O O) hg
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, show k ≫ snd O O = SSet.const x from
        CartesianMonoidalCategory.lift_snd _ _] at h
      exact h
    have hbase : (g ≫ n) ≫ e₀ r = (d ≫ j) ≫ (ModTilde r q π ev).ι ≫ π := by
      rw [Category.assoc g, hg₀, Category.assoc d, hj]
    have htarget : IsEquivalenceEdge ((g ≫ n) ≫ e₁ r) := by
      rw [Category.assoc, hg₁]
      exact HigherToposTheory.isEquivalenceEdge_const x
    have hI := hd.2 (g ≫ n) hbase htarget
    let L := pullback.lift d g hg₀.symm
    have hE : lift (SSet.const x) v ≫ E =
        pullback.lift ((d ≫ j) ≫ (ModTilde r q π ev).ι) (g ≫ n)
          (by rw [Category.assoc, hbase]) ≫ ev := by
      have hR : L ≫ lift (pullback.snd p _ ≫ n ≫ e₁ r)
          (pullback.fst p _ ≫ a) = lift (SSet.const x) v := by
        rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc L, pullback.lift_snd, hg₁,
          ← Category.assoc L, pullback.lift_fst]
      rw [← hR, Category.assoc, ← hEval, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst,
          ← Category.assoc L, pullback.lift_fst, Category.assoc]
      · rw [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd,
          ← Category.assoc L, pullback.lift_snd]
    have hrel : IsInertEdge (q ≫ r) (lift (SSet.const x) v ≫ E) := hE.symm ▸ hI
    have hEq : IsEquivalenceEdge (lift (SSet.const x) v ≫ E) := by
      have hC := ((hq.isInertEdge_iff _).1 hrel).1
      apply isEquivalenceEdge_of_isCocartesianEdge_const hC (x := x)
      rw [Category.assoc, show E ≫ q = fst O (Alg : SSet.{u}) from
        (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ Alg.ι).property.trans
          (Category.comp_id (fst O (Alg : SSet.{u}))), CartesianMonoidalCategory.lift_fst]
    change IsEquivalenceEdge ((v ≫ Alg.ι ≫ proj) ≫ evalAtVertex x C)
    rw [comp_evalAtVertex, uncurry_natural_left]
    change IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ (O ◁ v) ≫ uncurry (Alg.ι ≫ proj))
    rw [show uncurry (Alg.ι ≫ proj) = E from overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) q Alg.ι,
      ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    exact hEq
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have : (mapHomotopyCategory Alg.ι).ReflectsIsomorphisms := ff.reflectsIsomorphisms
  let e := Edge.mk' (SSet.yonedaEquiv v)
  have h₁ : SSet.yonedaEquiv.symm e.edge = v := Equiv.symm_apply_apply _ _
  have h₂ : SSet.yonedaEquiv.symm (e.map Alg.ι).edge = v ≫ Alg.ι := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, h₁]
  change IsEquivalenceEdge v
  rw [← h₁]
  apply (EdgeClass.isEquivalenceEdge_edge_iff e).2
  have : IsIso ((mapHomotopyCategory Alg.ι).map (HomotopyCategory.homMk e)) :=
    (EdgeClass.isEquivalenceEdge_edge_iff (e.map Alg.ι)).1 (h₂.symm ▸ hv)
  exact isIso_of_reflects_iso (HomotopyCategory.homMk e) (mapHomotopyCategory Alg.ι)

end HABook

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

namespace HABook

private theorem algebraFamilyEndpoint {O C T : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} [InnerFibration q]
    (k : O ⟶ O) :
    let Alg := mapsOverSubcomplex (𝟙 O) q (IsOperadMap r (q ≫ r))
    let E := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ Alg.ι).val
    ∀ (f : T ⟶ (ihom O).obj (Alg : SSet.{u})),
      (∀ (t : T _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ O), IsInertEdge r e →
        IsEquivalenceEdge ((e ≫ k) ≫ (functionSpaceVertexEquiv O _).symm (f.app _ t))) →
      ∃ R : T ⟶ (Alg : SSet.{u}),
        (O ◁ R) ≫ E = lift (fst O T) (lift (fst O T ≫ k) (snd O T) ≫ uncurry f) ≫ E := by
  intro Alg E f hf
  let hAlg : (Alg : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex (𝟙 O) q (IsOperadMap r (q ≫ r))
  let V := lift (fst O T) (lift (fst O T ≫ k) (snd O T) ≫ uncurry f) ≫ E
  have hE : E ≫ q = fst O (Alg : SSet.{u}) :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ Alg.ι).property.trans (Category.comp_id _)
  have hV : V ≫ q = fst O T := by
    dsimp only [V]
    rw [Category.assoc, hE, CartesianMonoidalCategory.lift_fst]
  obtain ⟨R, hR⟩ := exists_comp_mapsOverInclusion (a := 𝟙 O) (p := q) (Q := IsOperadMap r (q ≫ r))
    (curry V) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, hV,
        show stdSimplex.isTerminalObj₀.from T = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
          stdSimplex.isTerminalObj₀.hom_ext _ _,
        uncurry_functionSpaceDiagramPoint, Category.comp_id])
    (fun t ↦ by
      rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, uncurry_curry]
      let F := (functionSpaceVertexEquiv O (Alg : SSet.{u})).symm (f.app (op ⦋0⦌) t)
      have hF : lift (𝟙 O) (SSet.const t) ≫ uncurry f = F :=
        (LocalEquivalences.functionSpaceVertexEquiv_symm_app f t).symm
      have hF' : lift (𝟙 O) (SSet.const t) ≫ V = lift (𝟙 O) (k ≫ F) ≫ E := by
        dsimp only [V]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
          show lift k (SSet.const t) = k ≫ lift (𝟙 O) (SSet.const t) from rfl,
          Category.assoc, hF]
      rw [hF']
      refine ⟨?_, fun e he ↦ ?_⟩
      · rw [Category.assoc, ← Category.assoc E, hE, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.id_comp]
      · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
        apply isInertEdge_lift_comp
        · let v := (Alg : SSet.{u}).δ 1 (SSet.yonedaEquiv (e ≫ k ≫ F))
          have h := prop_of_mapsOverSubcomplex (Q := IsOperadMap r (q ≫ r)) v
          have hEval : lift (𝟙 O) (SSet.const v) ≫ E =
              (functionSpaceVertexEquiv O C).symm
                ((mapsOverInclusion (𝟙 O) q (IsOperadMap r (q ≫ r))).app _ v) := by
            rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
            exact congrArg (lift (𝟙 O) (SSet.const v) ≫ ·)
              (overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) q Alg.ι).symm
          change IsInertEdge (q ≫ r) (lift e (SSet.const v) ≫ E)
          rw [show lift e (SSet.const v) = e ≫ lift (𝟙 O) (SSet.const v) from rfl, Category.assoc, hEval]
          exact h.2 e he
        · apply isInertEdge_of_isEquivalenceEdge
          have heq : IsEquivalenceEdge (e ≫ k ≫ F) := by
            rw [← Category.assoc]
            exact hf t e he
          let x := O.δ 0 (SSet.yonedaEquiv e)
          rw [show lift (SSet.const x) (e ≫ k ≫ F) = (e ≫ k ≫ F) ≫ lift (SSet.const x) (𝟙 _) from rfl,
            Category.assoc]
          exact (@HigherAlgebra.equivalenceMarkingMap (Alg : SSet.{u}) C hAlg ‹C.Quasicategory›
            (lift (SSet.const x) (𝟙 _) ≫ E)).map_mem heq)
  refine ⟨R, ?_⟩
  change (O ◁ R) ≫ E = V
  rw [show E = uncurry (mapsOverInclusion (𝟙 O) q (IsOperadMap r (q ≫ r))) from
    (overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) q Alg.ι).symm, ← uncurry_natural_left]
  exact (congrArg uncurry (show R ≫ mapsOverInclusion _ _ _ = curry V from hR)).trans
    (uncurry_curry V)

end HABook

end

section

open CategoryTheory Limits MonoidalClosed SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory (overMappingSpaceVertexEquiv)
open scoped Simplicial

namespace HABook

private theorem fixedSections_isPullback {O X Y Z : SSet.{u}}
    {p : X ⟶ Y} {r : Y ⟶ O} {a : O ⟶ Y} {b : O ⟶ O}
    {i : Z ⟶ X} {q : Z ⟶ O}
    (sq : IsPullback i q p a) (ha : a ≫ r = b)
    {Q : (O ⟶ X) → Prop} {R : (O ⟶ Y) → Prop} {P : (O ⟶ Z) → Prop}
    (hP : ∀ F, F ≫ q = 𝟙 O → (P F ↔ Q (F ≫ i))) (hR : R a)
    {π : (mapsOverSubcomplex b (p ≫ r) Q : SSet.{u}) ⟶ (mapsOverSubcomplex b r R : SSet.{u})}
    (hπ : π ≫ mapsOverInclusion b r R = mapsOverInclusion b (p ≫ r) Q ≫ (ihom O).map p) :
    ∃ t : (mapsOverSubcomplex b r R : SSet.{u}) _⦋0⦌,
      (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk r) t.val).left = a ∧
      ∃ j : (mapsOverSubcomplex (𝟙 O) q P : SSet.{u}) ⟶
          (mapsOverSubcomplex b (p ≫ r) Q : SSet.{u}),
        j ≫ mapsOverInclusion b (p ≫ r) Q = mapsOverInclusion (𝟙 O) q P ≫ (ihom O).map i ∧
        IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const t) := by
  subst b
  obtain ⟨t, ht, j, hj, sj⟩ := exists_isPullback_mapsOverSubcomplex hπ hR
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp a) hP
  have se : IsPullback e.hom (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨t, ht, e.hom ≫ j, ?_, ?_⟩
  · rw [Category.assoc, hj, he]
  · simpa only [Category.id_comp] using se.paste_horiz sj

end HABook

end


section

open HigherAlgebra
open HigherAlgebra.Operad (IsInertEdge IsOperadMap)
open HigherToposTheory (IsEquivalenceEdge edgeSource functorSimplicialSet_quasicategory)
open HigherToposTheory.SimplicialMap
  (isCategoricalFibration_iff_categoricalFibrations)
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (overMappingSpaceHomEquiv_val_eq_uncurry)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)

namespace HABook

set_option maxHeartbeats 6500000 in
/-- Higher Algebra 3.4.1.7. The arrow comparison of 3.4.1.5 induces the specified
equivalence from algebras in modules over a fixed algebra to its strict evaluation fiber. -/
public theorem algebraOverModuleOperad : HASpec.algebraOverModuleOperad.{u} := by
  delta HASpec.algebraOverModuleOperad
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O OPointed
    e₀ e₁ e0Null e1Null ePointed O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg
    evAlg hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ hφev ModOC j ψ hjπ A ModA incModA qA FunModA mapModA AlgModA evMA AlgUnderA
    sSec hsSec γO hγO hγ₁ Xdom toPair toMMod toC toFunOver θRawA
  let πModOC : ModOC ⟶ O := pullback.snd θ φAlg ≫ snd (Alg : SSet.{u}) O
  let inertEdgeModTilde (e : (Δ[1] : SSet.{u}) ⟶ (ModTilde : SSet.{u})) : Prop :=
    inertEdge r (e ≫ ModTilde.ι ≫ πM) ∧
    ∀ (fTilde : (Δ[1] : SSet.{u}) ⟶ (KO : SSet.{u}))
      (hf : fTilde ≫ e₀ = e ≫ ModTilde.ι ≫ πM),
      IsEquivalenceEdge (fTilde ≫ e₁) →
      inertEdge s
        (pullback.lift (e ≫ ModTilde.ι) fTilde
          (by rw [Category.assoc]; exact hf.symm) ≫ evM)
  let FunModOC : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk πModOC)
  let mapModOC (F : FunModOC _⦋0⦌) : O ⟶ ModOC :=
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk πModOC) F).left
  let AlgModOC : FunModOC.Subcomplex :=
    fullSubcategory FunModOC fun F ↦
      ∀ e : (Δ[1] : SSet.{u}) ⟶ O, inertEdge r e →
        inertEdgeModTilde (e ≫ mapModOC (HomotopyCategory.objEquiv F) ≫ j)
  let evMOC :=
    overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πModOC)
      (AlgModOC : SSet.{u}) AlgModOC.ι
  have hr' : HigherAlgebra.Operad.IsInfinityOperad r := hr
  have hl : HigherAlgebra.Operad.HasInertLifts (q ≫ r) := hs.1
  have hq' : HigherAlgebra.Operad.IsOperadFibration (q ≫ r) r q := hq
  have ha : categoricalFibrations e₀ :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1
  have hflat : HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen.IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  obtain ⟨θ₅, hθ₅, hEq⟩ := operadicModuleAlgebras O C r q hr hcoh hs hq MMod πM evM hevM hM
    AAlg πA evA hevA hA θ hθπ hθev φAlg hφπ hφev sSec hsSec γO hγO
  let E := evMOC
  let k₀ : O ⟶ (KO : SSet.{u}) := lift (𝟙 O) (SSet.const v0) ≫ γO
  have hpoint : k₀ ≫ KO.ι = sSec ≫ OPointed.ι :=
    HigherAlgebra.Module.OperadicModuleTildeAlgebras.initialEndpoint_eq sSec γO hγO
  obtain ⟨kNull, hkNull⟩ : ∃ m : O ⟶ (K0O : SSet.{u}), m ≫ K0O.ι = k₀ := by
    let P : ObjectProperty (KO : SSet.{u}).HomotopyCategory := fun v ↦
      nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).1)
    suffices h : Subcomplex.range k₀ ≤ K0O from ⟨Subcomplex.lift k₀ h, Subcomplex.lift_ι _ _⟩
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices P
    intro x
    have h := (HigherToposTheory.mem_fullSubcategory_obj_zero _
      (sSec.app (op ⦋0⦌) x).val).1 (sSec.app (op ⦋0⦌) x).property
    have hw := ConcreteCategory.congr_hom (congr_app hpoint (op ⦋0⦌)) x
    change (k₀.app (op ⦋0⦌) x).val = (sSec.app (op ⦋0⦌) x).val at hw
    change nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (k₀.app _ x).val)
    rw [hw]
    let f := (functionSpaceVertexEquiv Δ[1] O).symm (sSec.app (op ⦋0⦌) x).val
    let d := SSet.Edge.mk' (SSet.yonedaEquiv f)
    have hd₀ : r.app (op ⦋0⦌) (O.δ 1 (SSet.yonedaEquiv f)) =
        ComposableArrows.mk₀ (FinitePointed.obj 0) := by
      have hdSource : edgeSource f = O.δ 1 (SSet.yonedaEquiv f) :=
        (congrArg edgeSource (Equiv.symm_apply_apply _ (f : (Δ[1] : SSet.{u}) ⟶ O)).symm).trans
          (HigherToposTheory.ColimitCompletion.edgeSource_yonedaEquiv_symm d)
      exact (congrArg (fun y : O _⦋0⦌ ↦ r.app (op ⦋0⦌) y) hdSource).symm.trans h
    obtain ⟨b, hb⟩ := exists_edgeOver (p := r) d hd₀ (ComposableArrows.ext₀ rfl)
    refine ⟨_, _, b, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact hb.trans (Equiv.apply_symm_apply _ _).symm
    · intro y
      cases y with
      | none => exact b.map_point
      | some j => exact j.down.elim0
  have hk₁ : kNull ≫ e1Null = 𝟙 O := by
    change kNull ≫ K0O.ι ≫ KO.ι ≫ evalAtVertex v1 O = 𝟙 O
    rw [← Category.assoc, hkNull, ← Category.assoc, hpoint, Category.assoc]
    exact hsSec
  let P := ModTilde.ι ≫ πM
  let S := snd (Alg : SSet.{u}) O
  let X := (AlgModOC : SSet.{u})
  let jM := j ≫ ModTilde.ι
  have hjM : jM ≫ πM = πModOC := (Category.assoc _ _ _).trans hjπ
  have hψ : ψ ≫ S = πModOC := rfl
  let mT := pullback.map πModOC e0Null P e0Null j (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hjπ]) (by rw [Category.comp_id, Category.id_comp])
  let mS := pullback.map πModOC e0Null S e0Null ψ (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hψ]) (by rw [Category.comp_id, Category.id_comp])
  let mM := pullback.map P e0Null πM e₀ ModTilde.ι K0O.ι (𝟙 O)
    (Category.comp_id _) (Category.comp_id _)
  let mΘ := pullback.map P e0Null πA e0Null (θ ≫ pAlg.ι) (𝟙 _) (𝟙 O)
    (by rw [Category.comp_id, Category.assoc, hθπ]) (by rw [Category.comp_id, Category.id_comp])
  let mΦ := pullback.map S e0Null πA e0Null (φAlg ≫ pAlg.ι) (𝟙 _) (𝟙 O)
    (by rw [Category.comp_id, Category.assoc, hφπ]) (by rw [Category.comp_id, Category.id_comp])
  let m := pullback.map πModOC e0Null πM e₀ jM K0O.ι (𝟙 O)
    (by rw [Category.comp_id, hjM]) (Category.comp_id _)
  have hm : mT ≫ mM = m := by
    apply pullback.hom_ext
    · simp only [mT, mM, m, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, jM]
    · simp only [mT, mM, m, pullback.map, Category.assoc, pullback.lift_snd_assoc,
        pullback.lift_snd, Category.comp_id]
  have hcomm : mT ≫ mΘ = mS ≫ mΦ := by
    have h : j ≫ θ = ψ ≫ φAlg := pullback.condition
    apply pullback.hom_ext
    · simp only [mT, mS, mΘ, mΦ, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      rw [← Category.assoc j θ, h, Category.assoc]
    · simp only [mT, mS, mΘ, mΦ, pullback.map, Category.assoc,
        pullback.lift_snd, Category.comp_id]
  have hmS₁ : mS ≫ pullback.fst S e0Null = pullback.fst πModOC e0Null ≫ ψ := by
    dsimp only [mS, pullback.map]
    rw [pullback.lift_fst]
  have hmS₂ : mS ≫ pullback.snd S e0Null = pullback.snd πModOC e0Null := by
    dsimp only [mS, pullback.map]
    rw [pullback.lift_snd, Category.comp_id]
  have hEval : m ≫ evM =
      lift (pullback.snd πModOC e0Null ≫ e1Null)
        (pullback.fst πModOC e0Null ≫ ψ ≫ fst (Alg : SSet.{u}) O) ≫ evAlg := by
    calc
      m ≫ evM = mT ≫ (mM ≫ evM) :=
        (congrArg (· ≫ evM) hm.symm).trans (Category.assoc _ _ _)
      _ = mT ≫ (mΘ ≫ evA) := congrArg (mT ≫ ·) hθev.symm
      _ = mS ≫ (mΦ ≫ evA) := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ evA) hcomm).trans (Category.assoc _ _ _))
      _ = _ := by
        rw [show mΦ ≫ evA = _ from hφev, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          ← Category.assoc mS, hmS₂, ← Category.assoc mS, hmS₁, Category.assoc]
  have hE : E.val ≫ πModOC = fst O X := E.property.trans (Category.comp_id _)
  have hγ₀ : lift (𝟙 O) (SSet.const v0) ≫ γO = kNull ≫ K0O.ι := hkNull.symm
  have hraw : θ₅ ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι =
      moduleArrow (E.val ≫ jM) (by rw [Category.assoc, hjM]; exact hE) hevM hγ₁ := hθ₅
  have hSource : kNull ≫ K0O.ι ≫ KO.ι = sSec ≫ OPointed.ι := by
    rw [← Category.assoc, hkNull, hpoint]
  let l : O ⟶ (Alg : SSet.{u}) ⊗ O := lift (SSet.const A) (𝟙 O)
  let sA : O ⟶ (pAlg : SSet.{u}) := l ≫ φAlg
  let Amap : O ⟶ C := lift (𝟙 O) (SSet.const A) ≫ evAlg
  have hsA : sA ≫ pAlg.ι ≫ πA = 𝟙 O := by
    rw [show sA = l ≫ φAlg from rfl, Category.assoc, hφπ]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hsection : incModA ≫ ψ = qA ≫ l := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact (pullback.condition (f := ψ ≫ fst (Alg : SSet.{u}) O)
        (g := (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u})) )).trans (SSet.comp_const _ _)
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have hP : IsPullback incModA qA ψ l := by
    let toFiber (c : PullbackCone ψ l) : c.pt ⟶ ModA :=
      pullback.lift c.fst (stdSimplex.isTerminalObj₀.from _) (by
        rw [← Category.assoc, c.condition, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        rw [SSet.comp_const, SSet.comp_const])
    refine IsPullback.of_isLimit' ⟨hsection⟩
      (PullbackCone.IsLimit.mk hsection toFiber (fun _ ↦ pullback.lift_fst _ _ _) ?_ ?_)
    · intro c
      have h := c.condition =≫ snd (Alg : SSet.{u}) O
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id] at h
      change toFiber c ≫ pullback.fst _ _ ≫ ψ ≫ snd (Alg : SSet.{u}) O = c.snd
      rw [← Category.assoc, pullback.lift_fst]
      exact h
    · intro c m hm _
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact hm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have sq : IsPullback (incModA ≫ j) qA θ sA :=
    hP.paste_horiz (IsPullback.of_hasPullback θ φAlg)
  let U := pullback (𝟙 O) e0Null
  let m : U ⟶ pullback (snd (Alg : SSet.{u}) O) e0Null :=
    pullback.map (𝟙 O) e0Null (snd (Alg : SSet.{u}) O) e0Null l (𝟙 _) (𝟙 O)
      (by rw [Category.comp_id, CartesianMonoidalCategory.lift_snd])
      (by rw [Category.comp_id, Category.id_comp])
  have hm₁ : m ≫ pullback.fst (snd (Alg : SSet.{u}) O) e0Null =
      pullback.fst (𝟙 O) e0Null ≫ l := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd (snd (Alg : SSet.{u}) O) e0Null =
      pullback.snd (𝟙 O) e0Null := by
    dsimp only [m, pullback.map]
    rw [pullback.lift_snd, Category.comp_id]
  let mφ := pullback.map (snd (Alg : SSet.{u}) O) e0Null πA e0Null
    (φAlg ≫ pAlg.ι) (𝟙 _) (𝟙 O) (by rw [Category.comp_id, Category.assoc, hφπ])
    (by rw [Category.comp_id, Category.id_comp])
  have hmap : pullback.map (𝟙 O) e0Null πA e0Null (sA ≫ pAlg.ι) (𝟙 _) (𝟙 O)
      (by rw [Category.comp_id, Category.assoc, hsA]) (by rw [Category.comp_id, Category.id_comp]) =
      m ≫ mφ := by
    apply pullback.hom_ext
    · simp only [mφ, sA, pullback.map, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc m, hm₁, Category.assoc]
    · simp only [mφ, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
      exact hm₂.symm
  let jA := lift (pullback.snd (snd (Alg : SSet.{u}) O) e0Null ≫ e1Null)
    (pullback.fst (snd (Alg : SSet.{u}) O) e0Null ≫ fst (Alg : SSet.{u}) O)
  have hpair : m ≫ jA =
      pullback.snd (𝟙 O) e0Null ≫ e1Null ≫ lift (𝟙 O) (SSet.const A) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [jA, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      rw [← Category.assoc m, hm₂]
    · simp only [jA, Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc m, hm₁, Category.assoc, show l ≫ fst (Alg : SSet.{u}) O =
        SSet.const A from CartesianMonoidalCategory.lift_fst _ _]
      simp only [SSet.comp_const]
  have hsev : pullback.map (𝟙 O) e0Null πA e0Null (sA ≫ pAlg.ι) (𝟙 _) (𝟙 O)
        (by rw [Category.comp_id, Category.assoc, hsA]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
      pullback.snd (𝟙 O) e0Null ≫ e1Null ≫ Amap :=
    (congrArg (· ≫ evA) hmap).trans ((Category.assoc m mφ evA).trans
      ((congrArg (m ≫ ·) hφev).trans ((Category.assoc m jA evAlg).symm.trans
        ((congrArg (· ≫ evAlg) hpair).trans (by simp only [Amap, Category.assoc])))))
  have hfixed := HigherAlgebra.Module.fixedAlgebra_inert_edges hr' ha hflat hq' hl
    (hevM := hevM) (hevA := hevA) hM hA θ hθπ hθev Amap sA hsA hsev sq
  -- Project the inert-preserving module sections to families of algebras.
  let Y := (Alg : SSet.{u}) ⊗ O
  let A₀ := (Alg : SSet.{u})
  let DX (F : O ⟶ ModOC) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e → inertEdgeModTilde (e ≫ F ≫ j)
  let DY (F : O ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e →
      IsEquivalenceEdge (e ≫ F ≫ fst A₀ O)
  let DA (F : O ⟶ ModA) : Prop := IsOperadMap r (qA ≫ r) F
  let B := mapsOverSubcomplex (𝟙 O) S DY
  let D := fullSubcategory ((ihom O).obj A₀) fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e →
      IsEquivalenceEdge (e ≫ (functionSpaceVertexEquiv O A₀).symm (HomotopyCategory.objEquiv F))
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq'.2
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : FunOver.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : A₀.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have hNull := HigherAlgebra.Module.trivialKanFibrations_nullArrowEvaluation hr' hcoh.1
  have hDY : ∀ F, DX F → DY (F ≫ ψ) := by
    intro F hF d hd
    have h := moduleSection_projects_inert (P := fun F ↦
      IsOperadMap r (q ≫ r) (mapOver (HomotopyCategory.objEquiv F))) hq' K0O.ι hjπ
      (ψ ≫ fst A₀ O) hNull hEval (d ≫ F) (by exact (congrArg inertEdgeModTilde (Category.assoc d F j)).mpr (hF d hd))
    simpa only [Category.assoc] using
      (show IsEquivalenceEdge ((d ≫ F) ≫ ψ ≫ fst A₀ O) from h)
  obtain ⟨π₀, hπ₀⟩ := exists_comp_mapsOverInclusion_eq_comp_map ψ S (𝟙 O) hDY
  obtain ⟨eB, heB⟩ := productSectionsIso O A₀
    (fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e → IsEquivalenceEdge (e ≫ F))
  let πD : X ⟶ (D : SSet.{u}) := π₀ ≫ eB.hom
  have hπD : uncurry (πD ≫ D.ι) = E.val ≫ ψ ≫ fst A₀ O := by
    change uncurry ((π₀ ≫ eB.hom) ≫ D.ι) = _
    rw [Category.assoc, heB, ← Category.assoc π₀, hπ₀, Category.assoc, ← Functor.map_comp,
      uncurry_natural_right]
    unfold mapsOverInclusion
    exact congrArg (· ≫ ψ ≫ fst A₀ O)
      (overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) πModOC AlgModOC.ι)
  obtain ⟨z, hz₀, hz⟩ := HigherAlgebra.Operad.finalObjectsOfOperad O r hr' |>.2
  have intoZero (d : (Δ[1] : SSet.{u}) ⟶ O)
      (hd : r.app (op ⦋0⦌) (O.δ 0 (SSet.yonedaEquiv d)) =
        ComposableArrows.mk₀ (FinitePointed.obj 0)) : IsInertEdge r d := by
    let e := SSet.Edge.mk' (SSet.yonedaEquiv d)
    obtain ⟨f, hf⟩ := exists_edgeOver (p := r) e (ComposableArrows.ext₀ rfl) hd
    exact (show SSet.yonedaEquiv.symm e.edge = d from Equiv.symm_apply_apply _ _) ▸
      HigherAlgebra.Module.isInertEdge_of_target_over_zero hr' e hf
  obtain ⟨c, hc, hce⟩ := constantAlgebraSections (A := A₀) (fun d ↦ IsInertEdge r d) hz
    (fun d hd ↦ intoZero d (by rw [hd]; exact hz₀))
  -- The endpoint formula evaluates the algebra at the source of the null arrow.
  let k := kNull ≫ e0Null
  have hkzero (x : O _⦋0⦌) : r.app (op ⦋0⦌) (k.app _ x) =
      ComposableArrows.mk₀ (FinitePointed.obj 0) := by
    have hκ : k = sSec ≫ OPointed.ι ≫ evalAtVertex v0 O := by
      simpa only [k, e0Null, e₀, Category.assoc] using congrArg (· ≫ evalAtVertex v0 O) hSource
    rw [hκ]
    have hv := (mem_fullSubcategory_obj_zero _ (sSec.app (op ⦋0⦌) x).val).1
      (sSec.app (op ⦋0⦌) x).property
    change r.app (op ⦋0⦌) ((evalAtVertex v0 O).app _ (sSec.app (op ⦋0⦌) x).val) = _
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Δ[1] O) (sSec.app (op ⦋0⦌) x).val,
      HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv]
    exact hv
  obtain ⟨R₀, hR₀⟩ := algebraFamilyEndpoint (r := r) (q := q) k D.ι
    (fun t d _ ↦ by
      have hd : IsInertEdge r (d ≫ k) := intoZero _ (by
        rw [SSet.yonedaEquiv_comp]
        exact (congrArg (r.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (k.naturality ((SimplexCategory.δ (0 : Fin 2)).op))
          (SSet.yonedaEquiv d))).symm.trans
          (hkzero (O.δ 0 (SSet.yonedaEquiv d))))
      exact (mem_fullSubcategory_obj_zero _ t.val).1 t.property (d ≫ k) hd)
  let R : (D : SSet.{u}) ⟶ A₀ := R₀
  have hR : (O ◁ R) ≫ evAlg =
      lift (fst O (D : SSet.{u}))
        (lift (fst O (D : SSet.{u}) ≫ k) (snd O (D : SSet.{u})) ≫ uncurry D.ι) ≫ evAlg := hR₀
  have hLift {T : SSet.{u}} (m : T ⟶ (D : SSet.{u})) :
      (O ◁ m) ≫ lift (fst O (D : SSet.{u}))
          (lift (fst O (D : SSet.{u}) ≫ k) (snd O (D : SSet.{u})) ≫ uncurry D.ι) =
        lift (fst O T) (lift (fst O T ≫ k) (snd O T) ≫ uncurry (m ≫ D.ι)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        uncurry_natural_left, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  have hRc : c ≫ R = 𝟙 A₀ := by
    apply (cancel_mono Alg.ι).1
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) A₀).injective
    apply Subtype.ext
    let eval := fun f : A₀ ⟶ FunOver ↦
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) A₀ f).val
    change eval ((c ≫ R) ≫ Alg.ι) = evAlg
    calc
      _ = eval (c ≫ R ≫ Alg.ι) := congrArg eval (Category.assoc c R Alg.ι)
      _ = (O ◁ c) ≫ (O ◁ R) ≫ evAlg := by
        dsimp only [eval]
        rw [overMappingSpaceHomEquiv_naturality, overMappingSpaceHomEquiv_naturality]
        rfl
      _ = _ := by
        rw [hR, ← Category.assoc (O ◁ c), hLift, hc, uncurry_curry, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  have hRe : categoricalEquivalences R :=
    categoricalEquivalences.of_precomp c R hce (hRc.symm ▸ categoricalEquivalences.id_mem _)
  have hright : θ₅ ≫ evalAtVertex v0 A₀ = πD ≫ R := by
    apply (cancel_mono Alg.ι).1
    rw [Category.assoc, ← HigherToposTheory.ihom_map_comp_evalAtVertex,
      ← Category.assoc θ₅, hraw]
    apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) X).injective
    apply Subtype.ext
    have h := moduleArrow_evalAtNull hevM hγ₁ hjM (ψ ≫ fst A₀ O) K0O.ι evAlg
      hEval E.val hE v0 kNull hγ₀ hk₁
    rw [h, Category.assoc, overMappingSpaceHomEquiv_naturality]
    change _ = (O ◁ πD) ≫ (O ◁ R) ≫ evAlg
    rw [hR, ← Category.assoc (O ◁ πD), hLift, hπD]
  have hqfib : categoricalFibrations q := (isCategoricalFibration_iff_categoricalFibrations q).1 hq'.2
  have hθfib : categoricalFibrations θ :=
    HigherAlgebra.Module.categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA)
      hr' ha hflat hqfib hM hA pAlg θ hθπ hθev
  have hψfib : categoricalFibrations ψ :=
    categoricalFibrations.pullback_snd θ φAlg hθfib
  have hSfib : categoricalFibrations S :=
    categoricalFibrations.of_isPullback
      (.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct A₀ O) terminalIsTerminal)
      ((quasicategory_iff_categoricalFibrations_terminal_from A₀).1 inferInstance)
  have hOCfib : categoricalFibrations πModOC := categoricalFibrations.comp_mem _ _ hψfib hSfib
  let : InnerFibration S := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hSfib)
  let : InnerFibration πModOC := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2 hOCfib)
  let : InnerFibration (Over.mk S).hom := inferInstanceAs (InnerFibration S)
  let : InnerFibration (Over.mk πModOC).hom := inferInstanceAs (InnerFibration πModOC)
  let : Y.Quasicategory := quasicategory_of_innerFibration S
  let : ModOC.Quasicategory := quasicategory_of_innerFibration πModOC
  let : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk S)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : FunModOC.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have hπT : categoricalFibrations (ModTilde.ι ≫ πM) :=
    HigherAlgebra.Module.categoricalFibrations_fiberInert (r := r) (hev := hevM) ha hflat hqfib hM
  let : InnerFibration (ModTilde.ι ≫ πM) :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
      ((isCategoricalFibration_iff_categoricalFibrations _).2 hπT)
  let : InnerFibration (Over.mk (ModTilde.ι ≫ πM)).hom :=
    inferInstanceAs (InnerFibration (ModTilde.ι ≫ πM))
  let : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk (ModTilde.ι ≫ πM))).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let QT (F : O ⟶ (ModTilde : SSet.{u})) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e → inertEdgeModTilde (e ≫ F)
  let : ObjectProperty.IsClosedUnderIsomorphisms
    (fun F : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk (ModTilde.ι ≫ πM))).HomotopyCategory ↦
      QT (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) :=
    isClosedUnderIsomorphisms_moduleSections (hevM := hevM) hM
  let hDX : ObjectProperty.IsClosedUnderIsomorphisms
    (fun F : FunModOC.HomotopyCategory ↦ DX (mapModOC (HomotopyCategory.objEquiv F))) := by
    have h := isClosedUnderIsomorphisms_mapsOver_comp (Q := QT) (g := j) (c := 𝟙 O)
      (Category.comp_id (𝟙 O)) (hjπ.trans (Category.comp_id _).symm)
    exact h
  have hπfib : categoricalFibrations π₀ :=
    (isCategoricalFibration_iff_categoricalFibrations _).1 (isCategoricalFibration_mapsOverSubcomplex (Q := DX) (Q' := DY) (p := ψ) (r := S)
      ((isCategoricalFibration_iff_categoricalFibrations _).2 hψfib) hπ₀)
  have hYAlgebra : DY l := by
    intro d _
    dsimp only [l]
    rw [CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    exact HigherToposTheory.isEquivalenceEdge_const A
  have hDA (F : O ⟶ ModA) (hF : F ≫ qA = 𝟙 O) : DA F ↔ DX (F ≫ incModA) := by
    have hEdge (d : (Δ[1] : SSet.{u}) ⟶ O) :
        (d ≫ F) ≫ incModA ≫ j = d ≫ (F ≫ incModA) ≫ j :=
      (Category.assoc d F (incModA ≫ j)).trans
        (congrArg (d ≫ ·) (Category.assoc F incModA j).symm)
    refine ⟨fun h d hd ↦ ?_, fun h ↦ ⟨by rw [← Category.assoc, hF, Category.id_comp], ?_⟩⟩
    · exact (congrArg inertEdgeModTilde (hEdge d)).mp ((hfixed.2 (d ≫ F)).1 (h.2 d hd))
    · intro d hd
      exact (hfixed.2 (d ≫ F)).2 ((congrArg inertEdgeModTilde (hEdge d)).mpr (h d hd))
  obtain ⟨t, ht, i, hi, si⟩ := fixedSections_isPullback hP
    (by dsimp only [l, S]; rw [CartesianMonoidalCategory.lift_snd]) hDA hYAlgebra hπ₀
  have ht' : SSet.const t ≫ mapsOverInclusion (𝟙 O) S DY = functionSpaceDiagramPoint l := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    apply (functionSpaceVertexEquiv O Y).symm.injective
    rw [functionSpaceVertexEquiv_symm_mapsOverInclusion, ht, Equiv.symm_apply_apply]
  have htD : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})) ≫ eB.hom =
      SSet.const A ≫ c := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, heB, ← Category.assoc, ht', Category.assoc, hc,
      functionSpaceDiagramPoint_comp_map, show l ≫ fst A₀ O = SSet.const A from
        CartesianMonoidalCategory.lift_fst _ _]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    have h := uncurry_functionSpaceDiagramPoint (SSet.const A : O ⟶ A₀) (Δ[0] : SSet.{u})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, SSet.comp_const] at h
    exact h
  have hconst : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})) ≫ eB.hom ≫ R =
      SSet.const A := by
    rw [← Category.assoc, htD, Category.assoc, hRc, Category.comp_id]
  -- Restrict the strict square to the vertex of the constant family at A.
  let ev₀ := evalAtVertex v0 A₀
  let point := stdSimplex.isTerminalObj₀.from (AlgModA : SSet.{u})
  let iA : (AlgModA : SSet.{u}) ⟶ X := i
  let proj : X ⟶ (B : SSet.{u}) := π₀
  let fam : (B : SSet.{u}) ⟶ (D : SSet.{u}) := eB.hom
  have leftSq : IsPullback iA point proj (SSet.const t) := si
  have hbottom : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})) ≫ fam ≫ R =
      SSet.const A := hconst
  have htop : proj ≫ (fam ≫ R) = θ₅ ≫ ev₀ :=
    (Category.assoc proj fam R).symm.trans hright.symm
  have hFiber : (iA ≫ θ₅) ≫ ev₀ = point ≫ SSet.const A := by
    rw [Category.assoc, ← htop, ← Category.assoc iA proj, leftSq.w, Category.assoc, hbottom]
  let θA : (AlgModA : SSet.{u}) ⟶ AlgUnderA := pullback.lift (iA ≫ θ₅) point hFiber
  have hRestr : (O ◁ iA) ≫ E.val = evMA.val ≫ incModA := by
    have h := congrArg (fun f ↦ uncurry f) hi
    rw [uncurry_natural_left, uncurry_natural_right] at h
    unfold mapsOverInclusion at h
    rw [overMappingSpaceHomEquiv_val_eq_uncurry, overMappingSpaceHomEquiv_val_eq_uncurry] at h
    exact h
  have hF : (evMA.val ≫ incModA ≫ j ≫ ModTilde.ι) ≫ πM = fst O (AlgModA : SSet.{u}) := by
    rw [Category.assoc, Category.assoc, Category.assoc, hjπ]
    exact evMA.property.trans (Category.comp_id _)
  refine ⟨θA, ?_, ?_⟩
  · rw [← Category.assoc, pullback.lift_fst, Category.assoc, hraw,
      show θRawA = moduleArrow (evMA.val ≫ incModA ≫ j ≫ ModTilde.ι) hF hevM hγ₁ from rfl]
    apply moduleArrow_restrict
    exact (Category.assoc (O ◁ iA) E.val (j ≫ ModTilde.ι)).symm.trans
      ((congrArg (· ≫ j ≫ ModTilde.ι) hRestr).trans
        (Category.assoc evMA.val incModA (j ≫ ModTilde.ι)))
  · let : (B : SSet.{u}).Quasicategory := quasicategory_mapsOverSubcomplex (𝟙 O) S DY
    let : ((ihom (Δ[1] : SSet.{u})).obj A₀).Quasicategory :=
      HigherToposTheory.functorSimplicialSet_quasicategory _ _
    let : X.Quasicategory := quasicategory_mapsOverSubcomplex (𝟙 O) πModOC DX
    exact HigherToposTheory.categoricalEquivalences_of_pullbackMap
      (m := θA) (r := 𝟙 (Δ[0] : SSet.{u})) (p := fam ≫ R) (q := θ₅)
      leftSq.flip (IsPullback.of_hasPullback ev₀ (SSet.const A)).flip
      ((categoricalFibrations_iff_quasicategoryIsofibrations proj).1 hπfib)
      (HigherToposTheory.CellLikePullback.quasicategoryIsofibrations_evalAtVertex v0)
      (hbottom.trans (Category.id_comp _).symm) htop
      (categoricalEquivalences.id_mem _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eB.hom) hRe)
      hEq ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) (pullback.lift_fst _ _ _)

end HABook

end
