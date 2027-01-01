module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOneRestriction
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsConverse
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
public import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.NerveSimplices
import all HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.CofinalKanComplex
public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Comparing the active and ordinary comma diagrams for the relative tensor product

The same family of strings is cofinal in both comma categories. Restriction to
one coordinate is cofinal since it takes the diagonal to the diagonal.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HigherToposTheory Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert)
open HigherAlgebra.Nerve (HasInitialFactorizations nerveToFullSubcategory
  nerveToFullSubcategory_ι objectsOf)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.PointwiseKanExtension (commaLink inducedCommaCone linkEvaluation
  linkEvaluation_inl linkProjection HasRelativeCommaColimits linkPostcomp linkPostcomp_evaluation)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable (Tens : Type u) [SmallCategory Tens]
  (eObj : Tens ≃ TensObj.{u})
  (eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y))
  (hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌))
  (hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2))

theorem isWeaklyContractible_nerve_fun_deltaOp {I : Type u} :
    IsWeaklyContractible (nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ)) := by
  let t : AsSmall.{u} SimplexCategoryᵒᵖ := AsSmall.up.obj (op ⦋0⦌)
  have ht : IsInitial t := by
    refine IsInitial.ofUniqueHom (fun x ↦ AsSmall.up.map
      (SimplexCategory.const (AsSmall.down.obj x).unop ⦋0⦌ 0).op) ?_
    intro x f
    have hf : (AsSmall.down.map f).unop =
        SimplexCategory.const (AsSmall.down.obj x).unop ⦋0⦌ 0 := by
      ext i
      exact congrArg Fin.val (Fin.eq_zero _)
    exact congrArg (fun g ↦ AsSmall.up.map g.op) hf
  exact isWeaklyContractible_nerve_of_isInitial (c := fun _ : I ↦ t)
    (IsInitial.ofUniqueHom (fun y i ↦ ht.to (y i)) (fun _ _ ↦ funext fun _ ↦ ht.hom_ext _ _))

/-- The projection functor `restrictQFunctor Y hY j` is cofinal. -/
theorem isCofinal_restrictQFunctor
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    IsCofinal (nerveMap (restrictQFunctor (Tens := Tens) (eObj := eObj) (eHom := eHom)
      (hid := hid) (hcomp := hcomp) Y hY j)) := by
  let Z := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)
    (yC₁ Y hY j) (yC₂ Y hY j) (yC_le Y hY j)
  have diag {I : Type u} [Finite I] :
      IsCofinal (nerveMap (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) I)) := by
    by_cases hI : Nonempty I
    · exact isCofinal_piDiag_deltaOp
    have hE : IsEmpty I := not_nonempty_iff.1 hI
    let pt : I → AsSmall.{u} SimplexCategoryᵒᵖ := isEmptyElim
    let i : (Δ[0] : SSet.{u}) ⟶ nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ) :=
      SSet.const (nerveVertex pt)
    have : IsIso i := by
      refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      ext n x
      exact ComposableArrows.ext (fun _ ↦ funext fun j ↦ hE.elim j)
        (fun _ _ ↦ funext fun j ↦ hE.elim j)
    have hdelta : IsWeaklyContractible deltaOpU.{u} := by
      have h := isWeaklyContractible_nerve_fun_deltaOp (I := ULift.{u} (Fin 1))
      have he := isCofinal_piDiag_deltaOp (I := ULift.{u} (Fin 1))
      rw [← isCofinal_terminal_iff_isWeaklyContractible] at h ⊢
      have hd := he.comp h
      have heq : nerveMap (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))) ≫
          stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from deltaOpU.{u} :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rwa [heq] at hd
    rw [show nerveMap (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) I) =
        stdSimplex.isTerminalObj₀.from deltaOpU.{u} ≫ i from by
      ext n x
      exact ComposableArrows.ext (fun _ ↦ funext fun j ↦ hE.elim j)
        (fun _ _ ↦ funext fun j ↦ hE.elim j)]
    exact ((isCofinal_terminal_iff_isWeaklyContractible _).2 hdelta).comp (isCofinal_of_isIso _)
  exact (isCofinal_comp_iff (diag (I := MCoords Y hY)) _).1 (diag (I := MCoords Z rfl))

private theorem fiberZero_lam_iff {a b : ℕ} (h : b = a)
    {x y : ULift.{u} (Fin 2)} (hxy : x = y) (g : x ⟶ y)
    (hx : AsSmall.up.obj (op ⦋a⦌) = delta1ToDeltaOp.obj x)
    (hy : AsSmall.up.obj (op ⦋b⦌) = delta1ToDeltaOp.obj y)
    (f : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    AsSmall.up.map f.op ≫ eqToHom hy = eqToHom hx ≫ delta1ToDeltaOp.map g ↔
      f = eqToHom (congrArg SimplexCategory.mk h) := by
  subst b y
  rw [Subsingleton.elim g (𝟙 x), delta1ToDeltaOp.map_id, Category.comp_id,
    eqToHom_refl]
  constructor
  · intro h'
    have hf : AsSmall.up.map f.op = 𝟙 (AsSmall.up.obj (op ⦋a⦌)) :=
      (cancel_mono (eqToHom hx)).1 (h'.trans (Category.id_comp _).symm)
    exact congrArg (fun m : AsSmall.up.obj (op ⦋a⦌) ⟶ AsSmall.up.obj (op ⦋a⦌) ↦
      (AsSmall.down.map m).unop) hf
  · intro hf
    rw [hf, op_id, AsSmall.up.map_id, Category.id_comp]

private theorem fiberZero_lam_val {a b : ℕ} (h : a = b) (z : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h) : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌).toOrderHom z).val =
      z.val := by
  subst b; rfl

/-- Every morphism in `TensTwoCat` over an inert `Fin∗` morphism is strongly coCartesian for
`tensTwoIncl ⋙ tensSuccCatToFin`. -/
theorem isStronglyCocartesian_tensTwo_of_isInert
    {X Y : TensTwoCat (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)}
    (u : X ⟶ Y)
    (hu : IsInert ((tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
      tensSuccCatToFin Tens eObj eHom hid hcomp).map u)) :
    (tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
      tensSuccCatToFin Tens eObj eHom hid hcomp).IsStronglyCocartesian
        ((tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
          tensSuccCatToFin Tens eObj eHom hid hcomp).map u) u where
  universal_property' {Z} β w hw := by
    let F := tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
      tensSuccCatToFin Tens eObj eHom hid hcomp
    have hβw : F.map u ≫ β = F.map w := IsHomLift.eq_of_isHomLift F _ w
    let fβ : (eObj Y.obj.obj).1 ⟶ (eObj Z.obj.obj).1 := β
    have hX0 : X.obj.fiber = ⟨0⟩ := X.property
    have hY0 : Y.obj.fiber = ⟨0⟩ := Y.property
    have hZ0 : Z.obj.fiber = ⟨0⟩ := Z.property
    have hX2 : (eObj X.obj.obj).2.1 = 2 := by have := X.obj.deg_nat; simp [hX0] at this; exact this
    have hY2 : (eObj Y.obj.obj).2.1 = 2 := by have := Y.obj.deg_nat; simp [hY0] at this; exact this
    have hZ2 : (eObj Z.obj.obj).2.1 = 2 := by have := Z.obj.deg_nat; simp [hZ0] at this; exact this
    let eu := eHom X.obj.obj Y.obj.obj u.hom.1.1
    let ew := eHom X.obj.obj Z.obj.obj w.hom.1.1
    have hlam_u : eu.1.2 = eqToHom (congrArg SimplexCategory.mk (hY2.trans hX2.symm)) :=
      (fiberZero_lam_iff (hY2.trans hX2.symm) (hX0.trans hY0.symm) u.hom.1.2 X.obj.deg Y.obj.deg eu.1.2).1 u.hom.2
    have hlam_w : ew.1.2 = eqToHom (congrArg SimplexCategory.mk (hZ2.trans hX2.symm)) :=
      (fiberZero_lam_iff (hZ2.trans hX2.symm) (hX0.trans hZ0.symm) w.hom.1.2 X.obj.deg Z.obj.deg ew.1.2).1 w.hom.2
    change IsInert eu.1.1.1 at hu
    have hpre_ex : ∀ j : ULift.{u} (Fin (eObj Y.obj.obj).1.arity),
        ∃! i : ULift.{u} (Fin (eObj X.obj.obj).1.arity), eu.1.1.1.toFun (some i) = some j := by
      intro j
      obtain ⟨x, hx, hxu⟩ := hu j
      cases x with
      | none =>
        have hn : eu.1.1.1.toFun none = none := eu.1.1.1.map_point
        exact (Option.some_ne_none _ (hx.symm.trans hn)).elim
      | some i => exact ⟨i, hx, fun i' hi' ↦ Option.some.inj (hxu (some i') hi')⟩
    choose pre hpre using fun j ↦ (hpre_ex j).exists
    have hpre_uniq j a (ha : eu.1.1.1.toFun (some a) = some j) :
        a = pre j := (hpre_ex j).unique ha (hpre j)
    have hYc1 : ∀ j, ((eObj Y.obj.obj).2.2.1.1 j).val = ((eObj X.obj.obj).2.2.1.1 (pre j)).val := by
      intro j
      have h1 := (eu.2.2 j).2.1 (pre j) (hpre j) (fun a ha ↦ by
        rw [hpre_uniq j a ha]; exact eu.2.1.2.1 (pre j) j (hpre j))
      rw [hlam_u] at h1
      exact (fiberZero_lam_val (hY2.trans hX2.symm) _).symm.trans (congrArg Fin.val h1)
    have hYc2 : ∀ j, ((eObj Y.obj.obj).2.2.1.2 j).val = ((eObj X.obj.obj).2.2.1.2 (pre j)).val := by
      intro j
      have h1 := (eu.2.2 j).2.2.1 (pre j) (hpre j) (fun a ha ↦ by
        rw [hpre_uniq j a ha]; exact eu.2.1.2.1 (pre j) j (hpre j))
      rw [hlam_u] at h1
      exact (fiberZero_lam_val (hY2.trans hX2.symm) _).symm.trans (congrArg Fin.val h1)
    have hβ_pre : ∀ j, fβ.toFun (some j) = ew.1.1.1.toFun (some (pre j)) := by
      intro j
      have h1 := congrFun (congrArg Pointed.Hom.toFun hβw) (some (pre j))
      change fβ.toFun (eu.1.1.1.toFun (some (pre j))) = ew.1.1.1.toFun (some (pre j)) at h1
      rwa [hpre j] at h1
    have lift_index {k} (a) (ha : ew.1.1.1.toFun (some a) = some k) :
        ∃ j, eu.1.1.1.toFun (some a) = some j ∧ fβ.toFun (some j) = some k := by
      have h1 := congrFun (congrArg Pointed.Hom.toFun hβw) (some a)
      change fβ.toFun (eu.1.1.1.toFun (some a)) = ew.1.1.1.toFun (some a) at h1
      rw [ha] at h1
      cases h2 : eu.1.1.1.toFun (some a) with
      | none =>
        rw [h2, show fβ.toFun none = none from fβ.map_point] at h1
        exact (Option.some_ne_none _ h1.symm).elim
      | some j => exact ⟨j, rfl, by rwa [h2] at h1⟩
    let leV : ULift.{u} (Fin (eObj Y.obj.obj).1.arity) →
        ULift.{u} (Fin (eObj Y.obj.obj).1.arity) → Prop :=
      fun j₁ j₂ ↦ ew.1.1.2 (pre j₁) (pre j₂)
    let lamV : (⦋(eObj Z.obj.obj).2.1⦌ : SimplexCategory) ⟶ ⦋(eObj Y.obj.obj).2.1⦌ :=
      eqToHom (congrArg SimplexCategory.mk (hZ2.trans hY2.symm))
    have hvProp : tensHomProp (x := eObj Y.obj.obj) (y := eObj Z.obj.obj) fβ leV lamV := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro a b hab
        obtain ⟨k, h1, h2⟩ := ew.2.1.1 (pre a) (pre b) hab
        exact ⟨k, (hβ_pre a).trans h1, (hβ_pre b).trans h2⟩
      · intro a k ha; exact ew.2.1.2.1 (pre a) k ((hβ_pre a).symm.trans ha)
      · intro a b c hab hbc; exact ew.2.1.2.2.1 _ _ _ hab hbc
      · intro a b hab hba
        have hpeq := ew.2.1.2.2.2.1 _ _ hab hba
        exact Option.some.inj ((hpre a).symm.trans (hpeq ▸ hpre b))
      · intro a b k ha hb
        exact ew.2.1.2.2.2.2 _ _ k ((hβ_pre a).symm.trans ha) ((hβ_pre b).symm.trans hb)
      · intro k
        have lamVal (z : Fin ((eObj Z.obj.obj).2.1 + 1)) :
            (lamV.toOrderHom z).val = (ew.1.2.toOrderHom z).val := by
          rw [hlam_w]
          exact (fiberZero_lam_val (hZ2.trans hY2.symm) z).trans
            (fiberZero_lam_val (hZ2.trans hX2.symm) z).symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hemp
          have hempW : ∀ a, ew.1.1.1.toFun (some a) ≠ some k := by
            intro a ha
            obtain ⟨j, -, hj⟩ := lift_index a ha
            exact hemp j hj
          have h1 := (ew.2.2 k).1 hempW
          apply Fin.ext
          rw [lamVal, lamVal, h1]
        · intro j₀ hj₀ hmin
          have h1 := (ew.2.2 k).2.1 (pre j₀) ((hβ_pre j₀).symm.trans hj₀) fun a ha ↦ by
            obtain ⟨j, hj1, hj2⟩ := lift_index a ha
            have ha_eq : a = pre j := hpre_uniq j a hj1
            rw [ha_eq]; exact hmin j hj2
          apply Fin.ext
          rw [lamVal, h1, hYc1]
        · intro j₁ hj₁ hmax
          have h1 := (ew.2.2 k).2.2.1 (pre j₁) ((hβ_pre j₁).symm.trans hj₁) fun a ha ↦ by
            obtain ⟨j, hj1, hj2⟩ := lift_index a ha
            have ha_eq : a = pre j := hpre_uniq j a hj1
            rw [ha_eq]; exact hmax j hj2
          apply Fin.ext
          rw [lamVal, h1, hYc2]
        · intro j j' hj hj' hle hne hcov
          have h1 := (ew.2.2 k).2.2.2 (pre j) (pre j') ((hβ_pre j).symm.trans hj)
            ((hβ_pre j').symm.trans hj') hle (fun h ↦ hne (Option.some.inj ((hpre j).symm.trans (h ▸ hpre j'))))
            (fun a ha h1 h2 ↦ by
              obtain ⟨ja, hja1, hja2⟩ := lift_index a ha
              have ha_eq : a = pre ja := hpre_uniq ja a hja1
              rw [ha_eq] at h1 h2 ⊢
              rcases hcov ja hja2 h1 h2 with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl)
          apply Fin.ext; rw [hYc2 j, hYc1 j']; exact congrArg Fin.val h1
    let vHom : Y.obj.obj ⟶ Z.obj.obj := (eHom Y.obj.obj Z.obj.obj).symm ⟨((fβ, leV), lamV), hvProp⟩
    let vSide := eqToHom (hY0.trans hZ0.symm)
    have hvComm : (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up).map vHom ≫ eqToHom Z.obj.deg =
        eqToHom Y.obj.deg ≫ delta1ToDeltaOp.map vSide := by
      apply (fiberZero_lam_iff (hZ2.trans hY2.symm) (hY0.trans hZ0.symm)
        vSide Y.obj.deg Z.obj.deg (eHom _ _ vHom).1.2).2
      dsimp only [vHom]
      rw [Equiv.apply_symm_apply]
    let v : Y ⟶ Z := ObjectProperty.homMk ⟨(vHom, vSide), hvComm⟩
    have hv_lift : F.map v = β := by
      change (eHom Y.obj.obj Z.obj.obj vHom).1.1.1 = fβ; simp [vHom]
    have huv : u ≫ v = w := by
      apply ObjectProperty.hom_ext; apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
      apply (eHom X.obj.obj Z.obj.obj).injective; apply Subtype.ext
      change (eHom X.obj.obj Z.obj.obj (u.hom.1.1 ≫ vHom)).1 = _
      rw [hcomp u.hom.1.1 vHom]
      have hv_eq : (eHom Y.obj.obj Z.obj.obj vHom).1 = ((fβ, leV), lamV) := by simp [vHom]
      rw [hv_eq]
      refine Prod.ext (Prod.ext hβw ?_) ?_
      · funext a b; apply propext; constructor
        · rintro ⟨p, q', hp, hq', hle, -⟩
          rw [hpre_uniq p a hp, hpre_uniq q' b hq']; exact hle
        · intro hab
          obtain ⟨k, ha, hb⟩ := ew.2.1.1 a b hab
          obtain ⟨p, hpa, -⟩ := lift_index a ha
          obtain ⟨q', hpb, -⟩ := lift_index b hb
          refine ⟨p, q', hpa, hpb, ?_, fun hpq ↦ ?_⟩
          · change leV p q'
            dsimp only [leV]; rw [← hpre_uniq p a hpa, ← hpre_uniq q' b hpb]; exact hab
          · subst hpq
            have heq : a = b := (hpre_uniq p a hpa).trans (hpre_uniq p b hpb).symm
            subst heq; exact eu.2.1.2.1 a p hpa
      · change lamV ≫ eu.1.2 = ew.1.2
        rw [hlam_u, hlam_w, eqToHom_trans]
    refine ⟨v, ⟨hv_lift ▸ inferInstance, huv⟩, fun v' ⟨hv'l, huv'⟩ ↦ ?_⟩
    have hv'β : (eHom Y.obj.obj Z.obj.obj v'.hom.1.1).1.1.1 = β :=
      (IsHomLift.eq_of_isHomLift F β v').symm
    apply ObjectProperty.hom_ext; apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
    apply (eHom Y.obj.obj Z.obj.obj).injective; apply Subtype.ext
    have hv_eq : (eHom Y.obj.obj Z.obj.obj vHom).1 = ((fβ, leV), lamV) := by simp [vHom]
    change (eHom Y.obj.obj Z.obj.obj v'.hom.1.1).1 = (eHom Y.obj.obj Z.obj.obj vHom).1
    rw [hv_eq]
    have hcomp' := congrArg (fun m : X ⟶ Z ↦ (eHom X.obj.obj Z.obj.obj m.hom.1.1).1) huv'
    change (eHom X.obj.obj Z.obj.obj (u.hom.1.1 ≫ v'.hom.1.1)).1 = ew.1 at hcomp'
    rw [hcomp u.hom.1.1 v'.hom.1.1] at hcomp'
    refine Prod.ext (Prod.ext hv'β ?_) ?_
    · funext j₁ j₂; apply propext
      have hle' := congrFun (congrFun (congrArg (fun t ↦ t.1.2) hcomp') (pre j₁)) (pre j₂)
      dsimp only at hle'
      rw [← hle']
      constructor
      · intro h
        refine ⟨j₁, j₂, hpre j₁, hpre j₂, h, fun heq ↦ ?_⟩
        subst heq; exact eu.2.1.2.1 (pre j₁) j₁ (hpre j₁)
      · rintro ⟨p, q', hp, hq', hle, -⟩
        have h1 : p = j₁ := Option.some.inj (hp.symm.trans (hpre j₁))
        have h2 : q' = j₂ := Option.some.inj (hq'.symm.trans (hpre j₂))
        rwa [← h1, ← h2]
    · exact (fiberZero_lam_iff (hZ2.trans hY2.symm) (hY0.trans hZ0.symm)
        v'.hom.1.2 Y.obj.deg Z.obj.deg (eHom _ _ v'.hom.1.1).1.2).1 v'.hom.2

/-- Every edge of `tensFiber 0` lying over an inert `Fin∗` morphism is coCartesian over `N(Fin∗)`. -/
theorem isCocartesianEdge_tensFiberZero_of_isInert
    (e : (Δ[1] : SSet.{u}) ⟶
      pullback (pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
        (nerveEdge (AsSmall.up.map d1Map.op)))
        (SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
    (he : ∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
      e ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) =
        nerveEdge α ∧ IsInert α) :
    IsCocartesianEdge
      (pullback.fst _ _ ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp)) e := by
  let eZero := tensFiberZeroIso Tens eObj eHom hid hcomp
  let iFull := nerveToFullSubcategory (tensZeroObjProp Tens eObj eHom hid hcomp)
  let eCat : pullback (pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)))
      (SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≅
      nerve (TensTwoCat (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)) :=
    eZero ≪≫ (asIso iFull).symm
  have hproj : eCat.inv ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp) =
      nerveMap (tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
        tensSuccCatToFin Tens eObj eHom hid hcomp) := by
    dsimp only [eCat, Iso.trans_inv, Iso.symm_inv, asIso_hom, iFull, eZero]
    rw [Category.assoc, reassoc_of% (tensFiberZeroIso_inv_ι Tens eObj eHom hid hcomp),
      ← Category.assoc, nerveToFullSubcategory_ι,
      reassoc_of% (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)]
    rfl
  let e' : (Δ[1] : SSet.{u}) ⟶
      nerve (TensTwoCat (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp)) :=
    e ≫ eCat.hom
  obtain ⟨X, Y, u, hu⟩ := HigherToposTheory.NerveSimplices.edge_exists e'
  have hu_inert : IsInert ((tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
      tensSuccCatToFin Tens eObj eHom hid hcomp).map u) := by
    obtain ⟨M, N, α, hα, hαi⟩ := he
    have hcomp1 : nerveEdge ((tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
        tensSuccCatToFin Tens eObj eHom hid hcomp).map u) = nerveEdge α := by
      rw [← nerveEdge_comp_nerveMap, show nerveEdge u = e' from hu, ← hproj,
        ← Category.assoc, show e' ≫ eCat.inv = e from by simp [e'], hα]
    have hcomp2 : ComposableArrows.mk₁ ((tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
        tensSuccCatToFin Tens eObj eHom hid hcomp).map u) = ComposableArrows.mk₁ α :=
      SSet.yonedaEquiv.symm.injective hcomp1
    exact (congrArg (fun s : ComposableArrows FinitePointed.{u} 1 ↦ IsInert s.hom) hcomp2).mpr hαi
  have := isStronglyCocartesian_tensTwo_of_isInert Tens eObj eHom hid hcomp u hu_inert
  have hcoc_nerve : IsCocartesianEdge
      (nerveMap (tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
        tensSuccCatToFin Tens eObj eHom hid hcomp)) e' := by
    rw [← hu]; exact isCocartesianEdge_nerveMap _ u
  have hpb : IsPullback eCat.hom
      (pullback.fst _ _ ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
      (nerveMap (tensTwoIncl (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) ⋙
        tensSuccCatToFin Tens eObj eHom hid hcomp)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← hproj, Iso.hom_inv_id_assoc]⟩
  exact isCocartesianEdge_of_isPullback hpb e hcoc_nerve

/-! ### Active comma comparison for `a_-`, `m`, `a_+` -/

def tensSuccActProp : MorphismProperty (TensSuccCat Tens eObj eHom hid hcomp) :=
  fun _ _ f ↦ isActive ((tensSuccCatToFin Tens eObj eHom hid hcomp).map f)

instance instIsMultiplicativeTensSuccActProp : (tensSuccActProp Tens eObj eHom hid hcomp).IsMultiplicative where
  id_mem X := by
    change isActive ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    exact fun i ↦ ⟨i, rfl⟩
  comp_mem f g hf hg := by
    change isActive ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (f ≫ g))
    rw [CategoryTheory.Functor.map_comp, isActive_iff_preimage]
    exact FinitePointed.active_comp _ _ _ _ _ ((isActive_iff_preimage _).1 hf)
      ((isActive_iff_preimage _).1 hg)

abbrev TensSuccActCat :=
  WideSubcategory (tensSuccActProp Tens eObj eHom hid hcomp)

def tensActZeroObjProp :
    ObjectProperty (nerve (TensSuccActCat Tens eObj eHom hid hcomp)).HomotopyCategory :=
  fun X ↦ ((HomotopyCategory.objEquiv X).obj 0).obj.fiber = ⟨0⟩

def activeTensIsoNerve :
    (activeSubcomplex (pullback.fst
      (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp)) : SSet.{u}) ≅
      nerve (TensSuccActCat Tens eObj eHom hid hcomp) := by
  let tensSuccToFin := pullback.fst
    (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
    (nerveEdge (AsSmall.up.map d1Map.op)) ≫
    nerveMap (tensProjFin Tens eObj eHom hid hcomp)
  let e := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let inclW : TensSuccActCat Tens eObj eHom hid hcomp ⥤ TensSuccCat Tens eObj eHom hid hcomp :=
    wideSubcategoryInclusion _
  let i := nerveMap inclW ≫ e.hom
  have hi : i ≫ tensSuccToFin = nerveMap (inclW ⋙ tensSuccCatToFin Tens eObj eHom hid hcomp) := by
    dsimp only [i, e, tensSuccToFin]
    rw [Category.assoc, ← Category.assoc (tensSuccIsoNerve _ _ _ _ _).hom, tensSuccIsoNerve_hom_fst]
    rfl
  have hm : Subcomplex.range i ≤ activeSubcomplex tensSuccToFin := by
    rintro n _ ⟨v, rfl⟩ θ
    obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective
      ((nerve (TensSuccActCat Tens eObj eHom hid hcomp)).map θ.op v)
    refine ⟨_, _, (inclW ⋙ tensSuccCatToFin Tens eObj eHom hid hcomp).map f, ?_, f.property⟩
    have hn := ConcreteCategory.congr_hom (i.naturality θ.op) v
    simp only [types_comp_apply] at hn
    rw [← hn, hf]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋1⦌))
      (ComposableArrows.mk₁ f)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let u := Subcomplex.lift i hm
  have : Mono (nerveMap inclW) := ReedyStage.mono_nerveMap_of_obj_injective inclW
    (fun ⟨a⟩ ⟨b⟩ h ↦ congrArg WideSubcategory.mk h)
  have hmono : Mono u := mono_of_mono_fac (Subcomplex.lift_ι i hm)
  have hi' : e.inv ≫ nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) = tensSuccToFin := by
    dsimp only [e, tensSuccToFin]
    rw [Iso.inv_comp_eq, ← Category.assoc, tensSuccIsoNerve_hom_fst]
    rfl
  have (n : SimplexCategoryᵒᵖ) : IsIso (u.app n) := by
    refine (isIso_iff_bijective _).2 ⟨(mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1 hmono n), ?_⟩
    intro s
    let t := e.inv.app n s.1
    have hall {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) :
        tensSuccActProp Tens eObj eHom hid hcomp (t.map f) := by
      let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.Hom.mk ⟨![a, b], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [leOfHom f]⟩
      obtain ⟨M, N, α, hα, ha⟩ := s.2 θ
      have hθ : FinitePointed.nerve.map θ.op (tensSuccToFin.app n s.1) =
          ComposableArrows.mk₁ α :=
        (ConcreteCategory.congr_hom (tensSuccToFin.naturality θ.op) s.1).symm.trans hα
      have hiθ := congrArg (FinitePointed.nerve.map θ.op)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hi' n) s.1)
      exact Eq.mpr (congrArg (fun A : Arrow FinitePointed.{u} ↦ isActive A.hom)
        (congrArg ComposableArrows.arrowEquiv (hiθ.trans hθ))) ha
    let v : (nerve (TensSuccActCat Tens eObj eHom hid hcomp)).obj n :=
      { obj a := ⟨t.obj a⟩
        map f := ⟨t.map f, hall f⟩
        map_id a := WideSubcategory.hom_ext _ (t.map_id a)
        map_comp f g := WideSubcategory.hom_ext _ (t.map_comp f g) }
    have hv : (nerveMap inclW).app n v = t := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine ⟨v, Subtype.ext ?_⟩
    change e.hom.app n ((nerveMap inclW).app n v) = s.1
    rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) s.1
  letI := NatIso.isIso_of_isIso_app u
  exact (asIso u).symm

theorem activeTensIsoNerve_inv_ι :
    (activeTensIsoNerve Tens eObj eHom hid hcomp).inv ≫ (activeSubcomplex _).ι =
      nerveMap (wideSubcategoryInclusion (tensSuccActProp Tens eObj eHom hid hcomp)) ≫
        (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom :=
  rfl


open HigherToposTheory.PointwiseKanExtension
  (relativeLink linkEvaluation_on_probe linkPostcomp_projection)

/-- Transport comma links along a pair of compatible isomorphisms. -/
private theorem activeLinkIso {A A' B B' S : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : B ≅ B') (e₀ : A ≅ A') {s : S ⟶ B} {t : S ⟶ B'}
    (h : i ≫ e.hom = e₀.hom ≫ i') (hs : s ≫ e.hom = t) :
    IsIso (linkPostcomp h hs) := by
  have comp {X X' Y Y' : SSet.{u}} {a : X ⟶ Y} {b : X' ⟶ Y'}
      {s : S ⟶ Y} {t : S ⟶ Y'} {f : Y ⟶ Y'} {g : Y' ⟶ Y}
      {u : X ⟶ X'} {v : X' ⟶ X} (h₁ : a ≫ f = u ≫ b) (h₂ : b ≫ g = v ≫ a)
      (k₁ : s ≫ f = t) (k₂ : t ≫ g = s) (hf : f ≫ g = 𝟙 Y) (hu : u ≫ v = 𝟙 X) :
      linkPostcomp h₁ k₁ ≫ linkPostcomp h₂ k₂ = 𝟙 _ := by
    refine pullback.hom_ext ((simplicialOvercategoryHomEquiv _ _).injective (Subtype.ext ?_)) ?_
    · rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, ← prod_id,
        simplicialJoinBifunctor.map_id, Category.id_comp]
      have he : (linkPostcomp h₁ k₁ ≫ linkPostcomp h₂ k₂) ×ₘ 𝟙 S =
          (linkPostcomp h₁ k₁ ×ₘ 𝟙 S) ≫ (linkPostcomp h₂ k₂ ×ₘ 𝟙 S) := by ext <;> simp
      rw [he, CategoryTheory.Functor.map_comp, Category.assoc, linkPostcomp_evaluation,
        ← Category.assoc, linkPostcomp_evaluation, Category.assoc, hf, Category.comp_id]
    · change _ ≫ linkProjection a s = _ ≫ linkProjection a s
      rw [Category.assoc, linkPostcomp_projection, ← Category.assoc, linkPostcomp_projection,
        Category.assoc, hu, Category.comp_id, Category.id_comp]
  have h' : i' ≫ e.inv = e₀.inv ≫ i := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have hs' : t ≫ e.inv = s := by rw [← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨linkPostcomp h' hs', comp h h' hs hs' e.hom_inv_id e₀.hom_inv_id,
    comp h' h hs' hs e.inv_hom_id e₀.inv_hom_id⟩

/-- Restriction to active maps commutes with taking the full subcategory at time zero. -/
private theorem activeTensZeroIso :
    let π := pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op))
    let p := pullback.fst (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp)
    let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)))
    let i := pullback.fst π v
    let P' := tensActZeroObjProp Tens eObj eHom hid hcomp
    ∃ e₀ : (fullSubcategory _ P' : SSet.{u}) ≅ (activeSubcomplex (i ≫ p) : SSet.{u}),
      (fullSubcategory _ P').ι ≫ (activeTensIsoNerve Tens eObj eHom hid hcomp).inv =
        e₀.hom ≫ activeMap i rfl := by
  intro π p v i P'
  let P := tensZeroObjProp Tens eObj eHom hid hcomp
  let e := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let ea := activeTensIsoNerve Tens eObj eHom hid hcomp
  let ez := tensFiberZeroIso Tens eObj eHom hid hcomp
  let W := nerveMap (wideSubcategoryInclusion (tensSuccActProp Tens eObj eHom hid hcomp))
  let z := (fullSubcategory _ P).ι
  let j := (fullSubcategory _ P').ι
  let ai := activeMap (pY := p) i rfl
  let u := (activeSubcomplex (i ≫ p)).ι
  have he : ea.inv ≫ (activeSubcomplex p).ι = W ≫ e.hom :=
    activeTensIsoNerve_inv_ι Tens eObj eHom hid hcomp
  have hz : ez.inv ≫ i = z ≫ e.hom := tensFiberZeroIso_inv_ι Tens eObj eHom hid hcomp
  have hj : Subcomplex.range (j ≫ W) ≤ fullSubcategory _ P := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (mem_fullSubcategory_obj_zero P' x.1).1 x.2
  let m := Subcomplex.lift (j ≫ W) hj
  have hm : (m ≫ ez.inv) ≫ i = (j ≫ ea.inv) ≫ (activeSubcomplex p).ι := by
    rw [Category.assoc, hz, ← Category.assoc, show m ≫ z = j ≫ W from Subcomplex.lift_ι _ _,
      Category.assoc, Category.assoc, he]
  let pb := isPullback_activeSubcomplex p i
  let f := pb.lift _ _ hm
  have hf : f ≫ ai = j ≫ ea.inv := pb.lift_snd _ _ _
  have hi : ai ≫ ea.hom ≫ W = u ≫ ez.hom ≫ z := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← he, Iso.hom_inv_id_assoc,
      Category.assoc, Category.assoc, ← hz, Iso.hom_inv_id_assoc]
    exact activeMap_ι i rfl
  have hr : Subcomplex.range (ai ≫ ea.hom) ≤ fullSubcategory _ P' := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) x
    apply (congrArg (fun v ↦ P (HomotopyCategory.mk v)) hw).mpr
    exact (mem_fullSubcategory_obj_zero P _).1 ((u ≫ ez.hom).app (op ⦋0⦌) x).2
  let g := Subcomplex.lift (ai ≫ ea.hom) hr
  have hg : g ≫ j = ai ≫ ea.hom := Subcomplex.lift_ι _ _
  have : Mono v := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono i := by dsimp only [i]; infer_instance
  have : Mono ai := mono_of_mono_fac (show ai ≫ (activeSubcomplex p).ι = u ≫ i from rfl)
  refine ⟨⟨f, g, ?_, ?_⟩, hf.symm⟩
  · rw [← cancel_mono j, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono ai, Category.assoc, hf, ← Category.assoc g j, hg, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]

open HigherToposTheory.PointwiseKanExtension in
/-- Every map `F₀ : Tens^⊗_[2] ⟶ C` over `f` admits all relative comma colimits along
`tensZeroObjProp`. -/
theorem hasRelativeCommaColimits_tensZero
    (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hAdm : ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      Admits deltaOpU.{u} (strictFiber q X))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    (f : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ O)
    (F₀ : (fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp))
      (tensZeroObjProp Tens eObj eHom hid hcomp) : SSet.{u}) ⟶ C)
    (hF₀ : F₀ ≫ q = (fullSubcategory _ (tensZeroObjProp Tens eObj eHom hid hcomp)).ι ≫
      (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ f) :
    HasRelativeCommaColimits (tensZeroObjProp Tens eObj eHom hid hcomp) F₀ q
      ((tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ f) := by
  let P := tensZeroObjProp Tens eObj eHom hid hcomp
  let B := nerve (TensSuccCat Tens eObj eHom hid hcomp)
  let G := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ f
  let i := (fullSubcategory B P).ι
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  intro y
  let d := linkProjection i (SSet.yonedaEquiv.symm y) ≫ F₀
  let b := inducedCommaCone P G y
  have hb : simplicialJoinInl (commaLink P y) Δ[0] ≫ b = d ≫ q := by
    dsimp only [d, b, inducedCommaCone, i, G]
    rw [← Category.assoc, linkEvaluation_inl, Category.assoc, Category.assoc, hF₀]
  have build {K : SSet.{u}} {g : K ⟶ commaLink P y} (hg : IsCofinal g)
      (hA : ∀ X, Admits K (strictFiber q X))
      (hT : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F) :
      ∃ c, IsRelativeCommaColimit P F₀ q G (x := y) c := by
    let j := simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have w : (g ≫ d) ≫ q = simplicialRightConeDiagram.app K ≫ j ≫ b := by
      change (g ≫ d) ≫ q = simplicialJoinInl K Δ[0] ≫ j ≫ b
      rw [Category.assoc, ← hb, ← Category.assoc (simplicialJoinInl K Δ[0]) j b,
        simplicialJoinInl_naturality g (𝟙 Δ[0]), Category.assoc]
    obtain ⟨c, hc, hq', hcol⟩ :=
      exists_relativeColimit_of_isCofinal_of_isCocartesianFibration q hq hg d b hb
        (exists_relativeColimit_of_shape hq hA hT (g ≫ d) (j ≫ b) w)
    exact ⟨c, hc, hq', (isRelativeColimitDiagram_iff_relativeColimits q c).2 hcol⟩
  have point {g : (Δ[0] : SSet.{u}) ⟶ commaLink P y} (hg : IsCofinal g) :
      ∃ c, IsRelativeCommaColimit P F₀ q G (x := y) c :=
    build hg (fun _ ↦ admits_point) (fun {_ _ _ F _} _ ↦ preserves_point F)
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  by_cases hY : Y.fiber = ⟨1⟩
  · rcases exists_cofinal_commaLink Y hY with ⟨_, g, hg, _⟩ | ⟨_, g, hg, _⟩
    · exact point hg
    · exact build hg (admitsFiberColimits hq hr hqr hAdm) hPres
  · have hY0 : Y.fiber = ⟨0⟩ := by
      have hy : ∀ v : ULift.{u} (Fin 2), v ≠ ⟨1⟩ → v = ⟨0⟩ := by
        rintro ⟨v⟩ h
        fin_cases v
        · rfl
        · exact (h rfl).elim
      exact hy _ hY
    let z : (fullSubcategory B P : SSet.{u}) _⦋0⦌ :=
      ⟨nerveVertex Y, (mem_fullSubcategory_obj_zero P _).2 hY0⟩
    have hσ : includedVertexMap P z = SSet.yonedaEquiv.symm (nerveVertex Y) := by
      rw [includedVertexMap_eq_const, SSet.yonedaEquiv_symm_zero]; rfl
    have hp : ∃ g : (Δ[0] : SSet.{u}) ⟶ relativeLink i (includedVertexMap P z), IsCofinal g :=
      ⟨_, isCofinal_of_isRightAnodyne (isRightAnodyne_includedVertexCommaIdentityInclusion P z)⟩
    rw [hσ] at hp
    obtain ⟨g, hg⟩ := hp
    exact point hg


private theorem activePhi (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    let P := tensActZeroObjProp Tens eObj eHom hid hcomp
    let W := wideSubcategoryInclusion (tensSuccActProp Tens eObj eHom hid hcomp)
    ∃ (L : (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⥤
        CostructuredArrow (objectsOf P).ι ⟨Y⟩),
      HasInitialFactorizations P L ∧
      relCostructuredCone L ≫ nerveMap W = relCostructuredCone (phiFunctor Y hY) := by
  intro P W
  let F := tensSuccCatToFin Tens eObj eHom hid hcomp
  let A := tensSuccActProp Tens eObj eHom hid hcomp
  have cancel {x y z} (g : x ⟶ y) (f : y ⟶ z) (h : A (g ≫ f)) : A g := by
    change isActive (F.map (g ≫ f)) at h
    rw [CategoryTheory.Functor.map_comp] at h
    intro i
    obtain ⟨j, hj⟩ := h i
    change (F.map f).toFun ((F.map g).toFun (some i)) = some j at hj
    change ∃ k, (F.map g).toFun (some i) = some k
    cases he : (F.map g).toFun (some i) with
    | none =>
      rw [he] at hj
      have heq : (none : Option (ULift.{u} (Fin _))) = some j := (F.map f).map_point.symm.trans hj
      cases heq
    | some k => exact ⟨k, rfl⟩
  have hphi (x) : A (phiHom Y hY x) := by
    have castA {a b c : TensObj.{u}} (h : a = b) (f : TensHom b c) (ha : isActive f.1.1.1) :
        isActive (tensHomCastLeft h f).1.1.1 := by subst h; exact ha
    change isActive (eHom _ _ (phiHom Y hY x).1.1).1.1.1
    dsimp only [phiHom]
    rw [Equiv.apply_symm_apply]
    exact castA _ _ (fun i ↦ ⟨_, rfl⟩)
  have hm {x y} (θ : x ⟶ y) : A (tensTwoIncl.map (phiMap Y hY θ)) :=
    cancel _ (phiHom Y hY y) (by rw [phiMap_comp_phiHom]; exact hphi _)
  let ob (x) : (objectsOf P).FullSubcategory :=
    ⟨⟨(phiObj Y hY x).obj⟩, (phiObj Y hY x).property⟩
  let L : (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⥤
      CostructuredArrow (objectsOf P).ι ⟨Y⟩ :=
    { obj x := CostructuredArrow.mk (S := (objectsOf P).ι) (Y := ob x)
        ⟨phiHom Y hY x, hphi x⟩
      map {x y} θ := CostructuredArrow.homMk
        (ObjectProperty.homMk ⟨tensTwoIncl.map (phiMap Y hY θ), hm θ⟩)
        (WideSubcategory.hom_ext _ (phiMap_comp_phiHom Y hY θ))
      map_id x := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
        (congrArg (fun m ↦ m.left.hom) ((phiFunctor Y hY).map_id x))))
      map_comp f g := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
        (congrArg (fun m ↦ m.left.hom) ((phiFunctor Y hY).map_comp f g)))) }
  refine ⟨L, ?_, ?_⟩
  · intro x hx f
    obtain ⟨q₀, g, hgf, hu⟩ := hasInitialFactorizations_phiFunctor Y hY x.obj hx f.hom
    have hg := cancel _ _ (hgf.symm ▸ f.property : A (g ≫ (phiFunctor Y hY |>.obj q₀).hom))
    refine ⟨q₀, ⟨g, hg⟩, WideSubcategory.hom_ext _ hgf, fun q' g' hg' ↦ ?_⟩
    obtain ⟨θ, hθ, hθ_uniq⟩ := hu q' g'.hom (congrArg W.map hg')
    exact ⟨θ, WideSubcategory.hom_ext _ hθ, fun θ' hθ' ↦
      hθ_uniq θ' (congrArg W.map hθ')⟩
  · rw [relCostructuredCone, relCostructuredCone, Category.assoc]
    have he : relJoinFunctor L ⋙ W = relJoinFunctor (phiFunctor Y hY) := by
      refine CategoryTheory.Functor.hext (by rintro (x | x) <;> rfl) ?_
      rintro (x | x) (y | y) f
      exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, HEq.rfl]
    exact congrArg (fun G ↦ relJoinPt _ ≫ nerveMap G) he

theorem relativeColimit_restrict {C O K L : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (q : C ⟶ O) [InnerFibration q] {i : L ⟶ K} (hi : IsCofinal i)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram q c ↔ IsRelativeColimitDiagram q
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q hi c

private theorem cofinal_activePhi {D T : Type u} [SmallCategory D] [SmallCategory T]
    (P : ObjectProperty (nerve D).HomotopyCategory) (B : D)
    (L : T ⥤ CostructuredArrow (objectsOf P).ι B) (hL : HasInitialFactorizations P L)
    {A X : SSet.{u}} (i : A ⟶ X) (e : nerve D ≅ X)
    (e₀ : (fullSubcategory _ P : SSet.{u}) ≅ A)
    (hw : (fullSubcategory _ P).ι ≫ e.hom = e₀.hom ≫ i) :
    let t : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (e.hom.app (op ⦋0⦌) (nerveVertex B))
    let U := simplicialOvercategory t
    let v := (simplicialOvercategoryHomEquiv t U (𝟙 U)).val
    let p := simplicialJoinInl U (Δ[0] : SSet.{u}) ≫ v
    let K := pullback p i
    ∃ a : nerve T ⟶ K, K.Quasicategory ∧ IsCofinal a ∧
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (pullback.fst p i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v =
          relCostructuredCone L ≫ e.hom := by
  intro t U v p K
  let b := nerveVertex B
  have hb : SSet.yonedaEquiv.symm b ≫ e.hom = t := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  let d := linkPostcomp hw hb
  have : IsIso d := activeLinkIso e e₀ hw hb
  let a := relToLink (P := P) (d := B) L
  have ha : IsCofinal a := isCofinal_relToLink_of_hasInitialFactorizations L hL
  refine ⟨a ≫ d, ?_, ha.comp (isCofinal_of_isIso d), ?_⟩
  · let g := relToLink (P := P) (d := B) (𝟭 _)
    exact quasicategory_of_iso (asIso (g ≫ d)).symm
  have hv : simplicialJoinBifunctor.map (pullback.fst p i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v =
      linkEvaluation i t := by
    dsimp only [v]
    rw [← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]
    rfl
  have hprod : (a ≫ d) ×ₘ 𝟙 (Δ[0] : SSet.{u}) = (a ×ₘ 𝟙 _) ≫ (d ×ₘ 𝟙 _) := by ext <;> simp
  change simplicialJoinBifunctor.map ((a ≫ d) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialJoinBifunctor.map (pullback.fst p i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v = _
  refine (congrArg (fun q ↦ simplicialJoinBifunctor.map ((a ≫ d) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) hv).trans ?_
  rw [hprod, CategoryTheory.Functor.map_comp, Category.assoc,
    linkPostcomp_evaluation hw hb, ← Category.assoc, relToLink_evaluation]

/-- The active and ordinary comma cones admit a common cofinal restriction. -/
theorem activeCommaComparison
    (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁)
    (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (hq : IsCocartesianFibration q)
    (F : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ C)
    (hF : F ≫ q ≫ r = pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp)) :
    let B_cat := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) c₀ c₁ hc
    let tensSuccToFin := pullback.fst
      (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp)
    let BAct : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
      (activeTensIsoNerve Tens eObj eHom hid hcomp).inv.app (op ⦋0⦌) (nerveVertex ⟨B_cat⟩)
    let overB := simplicialOvercategory (SSet.const BAct : (Δ[0] : SSet.{u}) ⟶ _)
    let univCone : simplicialJoin overB (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
      (simplicialOvercategoryHomEquiv (SSet.const BAct) overB (𝟙 overB)).val
    let projB : overB ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
      simplicialJoinInl overB (Δ[0] : SSet.{u}) ≫ univCone
    let incl2Act := activeMap (pY := tensSuccToFin) (pullback.fst
      (pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
        (nerveEdge (AsSmall.up.map d1Map.op)))
      (SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) rfl
    let K := pullback projB incl2Act
    let cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
      simplicialJoinBifunctor.map (pullback.fst projB incl2Act ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        univCone ≫ activeMap F hF
    let F' := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F
    ∃ (cofK : nerve (MCoords B_cat rfl → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ K),
      K.Quasicategory ∧
      IsCofinal cofK ∧
      IsWeaklyContractible K ∧
      simplicialJoinBifunctor.map (cofK ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        cone ≫ (activeSubcomplex (q ≫ r)).ι =
        relCostructuredCone (phiFunctor B_cat rfl) ≫ F' ∧
      (IsRelativeColimitDiagram q (cone ≫ (activeSubcomplex (q ≫ r)).ι) ↔
        IsRelativeColimitDiagram q (inducedCommaCone (tensZeroObjProp Tens eObj eHom hid hcomp) F'
          (nerveVertex B_cat))) := by
  intro B p BAct overB univCone projB incl2Act K cone F'
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let P := tensActZeroObjProp Tens eObj eHom hid hcomp
  let e := activeTensIsoNerve Tens eObj eHom hid hcomp
  obtain ⟨e₀, h₀⟩ := activeTensZeroIso Tens eObj eHom hid hcomp
  obtain ⟨L, hL, hforget⟩ := activePhi Tens eObj eHom hid hcomp B rfl
  obtain ⟨a, hKqc, hd, heval⟩ := cofinal_activePhi P ⟨B⟩ L hL incl2Act e.symm e₀ h₀
  refine ⟨a, hKqc, hd, ?_, ?_⟩
  · rw [← isCofinal_terminal_iff_isWeaklyContractible,
      ← isCofinal_comp_iff hd, stdSimplex.isTerminalObj₀.hom_ext
        (a ≫ stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.from _),
      isCofinal_terminal_iff_isWeaklyContractible]
    exact isWeaklyContractible_nerve_fun_deltaOp
  have hc₂ : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      cone ≫ (activeSubcomplex (q ≫ r)).ι =
      relCostructuredCone (phiFunctor B rfl) ≫ F' := by
    have assoc {A B C D E G X Y : SSet.{u}}
        (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (e : E ⟶ G)
        (i : D ⟶ X) (k : A ⟶ Y) (l : Y ⟶ D) (m : Y ⟶ X) (n : X ⟶ G)
        (h : a ≫ b ≫ c = k ≫ l) (hi : d ≫ e = i ≫ n) (hl : l ≫ i = m) :
        a ≫ (b ≫ c ≫ d) ≫ e = (k ≫ m) ≫ n := by
      rw [Category.assoc b, Category.assoc c, hi, ← Category.assoc c,
        ← Category.assoc b, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        Category.assoc a b, h, Category.assoc k, hl]
    let W := nerveMap (wideSubcategoryInclusion (tensSuccActProp Tens eObj eHom hid hcomp))
    let ee := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom
    have hh := assoc _ _ _ (activeMap F hF) _ _ _ e.inv (W ≫ ee) F heval (activeMap_ι F hF)
      (activeTensIsoNerve_inv_ι Tens eObj eHom hid hcomp)
    refine hh.trans ?_
    rw [← Category.assoc _ W, hforget, Category.assoc]
  refine ⟨hc₂, ?_⟩
  refine (relativeColimit_restrict q hd (cone ≫ (activeSubcomplex (q ≫ r)).ι)).trans
    (Iff.trans ?_ (relativeColimit_restrict q (isCofinal_toLink_phiFunctor B rfl)
      (inducedCommaCone _ F' _)).symm)
  exact iff_of_eq (congrArg (IsRelativeColimitDiagram q)
    (hc₂.trans ((reassoc_of% (relToLink_evaluation (phiFunctor B rfl))) F').symm))

end
end HigherAlgebra.Monoidal.RelativeTensorFunctor
