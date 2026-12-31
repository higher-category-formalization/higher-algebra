module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.PointwiseSquares
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Exact colimits from a stable quasicategory

Let `A` be a category, and let `I : nerve A ⟶ C` be a functor to a stable quasicategory that
preserves colimits of shape `J`. Let `Q` be a class of objects of `C` that is closed under these
colimits, and suppose that a map of `A` is a monomorphism exactly when the cofiber of its image is
in `Q`. We prove that colimits of shape `J` in `A` preserve monomorphisms. If `A` is abelian, these
colimits are exact.

The maps `F j ⟶ G j` of a transformation of functors form a diagram in the arrow quasicategory of
`nerve A`, and the map between the colimits is a colimit of this diagram. We take cofiber sequences
of the images in `C` in families. The cofiber of the map between the colimits is a colimit of the
cofibers of the maps `F j ⟶ G j`, so it is in `Q` if they are.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CategoryTheory.Limits (Cocone IsColimit)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section Small

variable {J A : Type u} [SmallCategory J] [SmallCategory A]

/-- The two ways to see an edge as a vertex of the arrow quasicategory agree. -/
private theorem functionSpaceVertexEquiv_eq_arrowVertex {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) : SSet.functionSpaceVertexEquiv _ C f = arrowVertex f := rfl

/-- Let `f` be a transformation of functors `J ⥤ A`, and let `φ` be the map between their colimits.
The arrows `f.app j` form a diagram in the arrow quasicategory of the nerve of `A`, and `φ` is a
colimit of it. -/
private theorem exists_isColimitDiagram_arrows {F G : J ⥤ A} (f : F ⟶ G) {a : Cocone F}
    {b : Cocone G} (ha : IsColimit a) (hb : IsColimit b) (φ : a.pt ⟶ b.pt)
    (h : ∀ j, a.ι.app j ≫ φ = f.app j ≫ b.ι.app j) :
    ∃ c : simplicialRightCone (nerve J) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve A),
      IsColimitDiagram c ∧
      (∀ j, (simplicialRightConeDiagram.app (nerve J) ≫ c).app (op ⦋0⦌) (nerveEquiv.symm j) =
        SSet.functionSpaceVertexEquiv _ _ (nerveEdge (f.app j))) ∧
      colimitConeApex c = SSet.functionSpaceVertexEquiv _ _ (nerveEdge φ) := by
  let Φ : J ⥤ Arrow A :=
    { obj j := Arrow.mk (f.app j)
      map g := Arrow.homMk (F.map g) (G.map g) (f.naturality g) }
  let s : Cocone Φ :=
    { pt := Arrow.mk φ
      ι := { app j := Arrow.homMk (a.ι.app j) (b.ι.app j) (h j)
             naturality i j g := by
               ext
               · exact a.ι.naturality g
               · exact b.ι.naturality g } }
  let S := (ordinaryArrowDiagram A).mapCocone s
  have hS : IsColimit S := Limits.evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦ by
    match i with
    | 0 => exact ha
    | 1 => exact hb
  have hv {X Y : A} (g : X ⟶ Y) : (ordinaryArrowNerveIso A).hom.app (op ⦋0⦌)
      (nerveEquiv.symm ((ordinaryArrowDiagram A).obj (Arrow.mk g))) =
        SSet.functionSpaceVertexEquiv _ _ (nerveEdge g) := by
    refine (ordinaryArrowNerveIso_vertex _).trans ?_
    rw [functionSpaceVertexEquiv_eq_arrowVertex]
    exact congrArg arrowVertex (CechShiftedSquares.yonedaEquiv_symm_mk₁ g).symm
  refine ⟨nerveCoconeDiagram S ≫ (ordinaryArrowNerveIso A).hom, ?_, fun j ↦ ?_, ?_⟩
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) _).2
        ((isColimitDiagram_nerveCoconeDiagram_iff S).2 ⟨hS⟩)
  · refine Eq.trans ?_ (hv (f.app j))
    have e : simplicialRightConeDiagram.app (nerve J) ≫ nerveCoconeDiagram S ≫
        (ordinaryArrowNerveIso A).hom = nerveMap _ ≫ (ordinaryArrowNerveIso A).hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (nerveCoconeDiagram_inl S))
    rw [e]
    exact congrArg ((ordinaryArrowNerveIso A).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (colimitConeApex_comp_app (K := nerve J) (nerveCoconeDiagram S) _).trans
      (Eq.trans ?_ (hv φ))
    refine congrArg ((ordinaryArrowNerveIso A).hom.app (op ⦋0⦌)) ?_
    exact (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr S)).trans (Equiv.apply_symm_apply _ _)

variable {C : SSet.{u}} [C.Quasicategory] {Q : ObjectProperty C.HomotopyCategory}

/-- The statement on colimits of monomorphisms for small categories. -/
private theorem mono_of_isColimit_of_small (hC : IsStable C)
    (hQ : StableUnderColimitsOfShape Q (nerve J)) (hA : HasColimitsOfShape (nerve J) (nerve A))
    {I : nerve A ⟶ C} (hI : PreservesColimitsOfShape (nerve J) I)
    (hm : ∀ {x y : A} (φ : x ⟶ y) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsCofiberSequence σ →
      squareTopEdge σ = nerveEdge φ ≫ I →
        (Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) ↔ Mono φ))
    {F G : J ⥤ A} (f : F ⟶ G) (hf : ∀ j, Mono (f.app j)) {a : Cocone F} {b : Cocone G}
    (ha : IsColimit a) (hb : IsColimit b) (φ : a.pt ⟶ b.pt)
    (h : ∀ j, a.ι.app j ≫ φ = f.app j ≫ b.ι.app j) : Mono φ := by
  obtain ⟨c, hc, h₀, h₁⟩ := exists_isColimitDiagram_arrows f ha hb φ h
  obtain ⟨R₀, hR₀⟩ := transpose_bijective.2 (c ≫ (ihom (Δ[1] : SSet.{u})).map I)
  obtain ⟨R, hR, hR'⟩ := hC.exists_family_isCofiberSequence R₀
  -- The first two corners are the images of colimit cones in the nerve of `A`.
  have hs (i : Fin 2) : IsColimitConeAt (simplicialJoinInr (nerve J) Δ[0])
      (sliceLeft R (squareShapeVertex i 0)) := by
    have e : sliceLeft R (squareShapeVertex i 0) =
        (c ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm i) (nerve A)) ≫ I := by
      have e₁ : sliceLeft R (squareShapeVertex i 0) =
          sliceLeft R₀ (SSet.stdSimplex.obj₀Equiv.symm i) :=
        congrArg (sliceLeft · (SSet.stdSimplex.obj₀Equiv.symm i)) hR
      rw [e₁, ← transpose_evalAtVertex, hR₀, Category.assoc, Category.assoc,
        ihom_map_comp_evalAtVertex]
    refine (congrArg (IsColimitConeAt _) e).mpr ((isColimitConeAt_simplicialJoinInr_iff _).2 ?_)
    exact hI _ ((isColimitDiagram_functorSimplicialSet_iff c fun s ↦ hA _).1 hc _)
  have key := (isColimitConeAt_middle_iff hC (isRightConePoint_simplicialJoinInr _) R hR'
    (hs 0)).1 (hs 1)
  rw [isColimitConeAt_simplicialJoinInr_iff] at key
  -- At each vertex the first arrow of the cofiber sequence is the image of the given arrow.
  have ht (x : (simplicialRightCone (nerve J)) _⦋0⦌) {X Y : A} (g : X ⟶ Y)
      (hx : c.app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ _ (nerveEdge g)) :
      Q (mk ((sliceLeft R (squareShapeVertex 1 1)).app (op ⦋0⦌) x)) ↔ Mono g := by
    rw [sliceLeft_app_zero, ← sliceRight_app_zero]
    refine hm g _ (hR' x) ?_
    have e : squareTopEdge (sliceRight R x) = sliceRight R₀ x := congrArg (sliceRight · x) hR
    rw [e, ← functionSpaceVertexEquiv_symm_transpose_app, hR₀, Equiv.symm_apply_eq]
    refine (congrArg (((ihom (Δ[1] : SSet.{u})).map I).app (op ⦋0⦌)) hx).trans ?_
    change ((ihom (Δ[1] : SSet.{u})).map I).app (op ⦋0⦌) (SSet.yonedaEquiv (curry
      (CartesianMonoidalCategory.fst _ _ ≫ nerveEdge g))) =
        SSet.yonedaEquiv (curry (CartesianMonoidalCategory.fst _ _ ≫ nerveEdge g ≫ I))
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  exact (ht _ φ h₁).1 (stableUnderColimitsOfShape_iff.1 hQ _ key fun k ↦ by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    exact (ht _ (f.app j) (h₀ j)).2 (hf j))

end Small

variable {A : Type w} [Category.{v} A] {J : Type (max w v)} [SmallCategory J]
  {C : SSet.{max w v}} [C.Quasicategory] {Q : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- The arrows of the two nerves have the same images in `C`. -/
private theorem nerveEdge_comp_inv {x y : AsSmall.{0} A} (ψ : x ⟶ y) (I : nerve A ⟶ C) :
    nerveEdge ψ ≫ (nerveAsSmallIso A).inv ≫ I =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.down.map ψ)).edge ≫ I := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ I) ?_)
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Colimits of monomorphisms.** Let `I : nerve A ⟶ C` be a functor to a stable quasicategory that
preserves colimits of shape `J`, and let `Q` be a class of objects of `C` that is closed under these
colimits. Suppose that a map of `A` is a monomorphism exactly when the cofiber of its image is in
`Q`. If a map of diagrams `J ⥤ A` consists of monomorphisms, then the induced map of colimits is a
monomorphism. -/
theorem mono_of_isColimit (hC : IsStable C) (hQ : StableUnderColimitsOfShape Q (nerve J))
    [CategoryTheory.Limits.HasColimitsOfShape J A]
    {I : nerve A ⟶ C} (hI : PreservesColimitsOfShape (nerve J) I)
    (hm : ∀ {x y : A} (φ : x ⟶ y) (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C), IsCofiberSequence σ →
      squareTopEdge σ = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ I →
        (Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) ↔ Mono φ))
    {F G : J ⥤ A} (f : F ⟶ G) (hf : ∀ j, Mono (f.app j)) {a : Cocone F} {b : Cocone G}
    (ha : IsColimit a) (hb : IsColimit b) (φ : a.pt ⟶ b.pt)
    (h : ∀ j, a.ι.app j ≫ φ = f.app j ≫ b.ι.app j) : Mono φ := by
  let E := AsSmall.equiv.{v, w, 0} (C := A)
  have hA : HasColimitsOfShape (nerve J) (nerve (AsSmall.{0} A)) :=
    ((hasColimitsOfShape_nerve_iff A).2 inferInstance).of_iso (nerveAsSmallIso A)
  have key := mono_of_isColimit_of_small hC hQ hA (I := (nerveAsSmallIso A).inv ≫ I)
    (.comp (.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _)) hI)
    (fun {x y} ψ σ hσ hs ↦ (hm (E.inverse.map ψ) σ hσ (hs.trans (nerveEdge_comp_inv ψ I))).trans
      ⟨fun _ ↦ E.inverse.mono_of_mono_map inferInstance, fun _ ↦ inferInstance⟩)
    (Functor.whiskerRight f E.functor) (fun j ↦ inferInstanceAs (Mono (E.functor.map (f.app j))))
    (Limits.isColimitOfPreserves E.functor ha) (Limits.isColimitOfPreserves E.functor hb)
    (E.functor.map φ) (fun j ↦ by simp [← Functor.map_comp, h])
  exact E.functor.mono_of_mono_map key

/-- **Exact colimits.** Let `I : nerve A ⟶ C` be a functor from the nerve of an abelian category to
a stable quasicategory that preserves colimits of shape `J`, and let `Q` be a class of objects of
`C` that is closed under these colimits. Suppose that a map of `A` is a monomorphism exactly when
the cofiber of its image is in `Q`. Then colimits of shape `J` in `A` are exact. -/
theorem hasExactColimitsOfShape_of_mono_iff [Abelian A] (hC : IsStable C)
    (hQ : StableUnderColimitsOfShape Q (nerve J)) [CategoryTheory.Limits.HasColimitsOfShape J A]
    {I : nerve A ⟶ C} (hI : PreservesColimitsOfShape (nerve J) I)
    (hm : ∀ {x y : A} (φ : x ⟶ y) (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C), IsCofiberSequence σ →
      squareTopEdge σ = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ I →
        (Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) ↔ Mono φ)) :
    HasExactColimitsOfShape J A := by
  have : (Limits.colim : (J ⥤ A) ⥤ A).PreservesMonomorphisms := ⟨fun {F G} f _ ↦
    mono_of_isColimit hC hQ hI hm f (fun _ ↦ inferInstance) (Limits.colimit.isColimit F)
      (Limits.colimit.isColimit G) _ fun j ↦ Limits.ι_colimMap f j⟩
  exact hasExactColimitsOfShape_of_preservesMono (J := J) (C := A)

end HigherAlgebra.Stable
