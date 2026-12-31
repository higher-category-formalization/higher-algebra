module

public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Operad.Generalized.InertProducts
public import HigherAlgebra.Limits.SquareCone
import HigherAlgebra.Fibrations.CocartesianSections
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareDiagonal
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftExactness
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

/-!
# Pullback squares of fibers

Let `q : X ⟶ N(Fin∗)` be a map from a quasicategory such that inert morphisms have coCartesian
lifts. We express the condition `HasPullbackFibers q`, that the fibers of `q` over an inert pushout
square form a pullback square of ∞-categories, in terms of single edges.

For a coCartesian fibration over the square, the classifying square is a pullback if and only if
coCartesian sections over the square restrict to coCartesian sections over its right and bottom
edges by an equivalence. This gives the following results.

* `isClassifiedByPullbackSquare_of_sections`: the classifying square is a pullback if coCartesian
  sections over the square are relative limits and coCartesian sections over the right and the
  bottom edge extend to the square.
* `IsClassifiedByPullbackSquare.exists_section`: if the classifying square is a pullback, then
  coCartesian sections over the right and the bottom edge extend to the square up to homotopy.
* `hasPullbackFibers_iff`: if `HasRelativeLimitSquares q q` holds, then `HasPullbackFibers q` means
  that two coCartesian edges `y ⟶ w` and `y' ⟶ w` over the right and the bottom morphism of an inert
  pushout square extend to a square of coCartesian edges (`HasInertSquareExtensions q`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsCocartesianFibration
  IsPullbackSquare bookCospanInSquare bookCospanInSquare_first bookCospanInSquare_second
  catInfinity horn22LeftConeIsoSquare simplicialJoin simplicialLeftCone
  simplicialJoinBifunctor simplicialJoinInr simplicialLeftConeDiagram uliftLeftConeIso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.RelativeHomotopyBoundary (uliftHorn22Iso uliftSquareIso)
open HigherAlgebra.Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra

namespace Quasicategory

/-! ### Pullback squares and coCartesian sections -/

private theorem horn_comp_uliftSquareIso : uliftHorn22Iso.{u, u + 1}.inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map bookCospanInSquare.{u} = bookCospanInSquare.{u + 1} ≫
      uliftSquareIso.{u, u + 1}.hom := by
  have h := congrArg (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ ·)
    HigherToposTheory.RelativeHomotopyBoundary.horn22LeftConeIsoSquare_ulift.{u, u + 1}
  calc
    _ = uliftHorn22Iso.{u, u + 1}.inv ≫ simplicialJoinInr _ _ ≫
        HigherToposTheory.RelativeHomotopyBoundary.liftLeftCone.{u, u + 1}
          horn22LeftConeIsoSquare.hom := congrArg (uliftHorn22Iso.{u, u + 1}.inv ≫ ·)
      ((congrArg _ simplicialJoinInr_horn22LeftConeIsoSquare_hom.symm).trans
        (HigherToposTheory.RelativeHomotopyBoundary.liftLeftCone_diagram.{u, u + 1} _).symm)
    _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (HigherToposTheory.simplicialJoinInr_naturality _ _).symm).trans (Category.assoc _ _ _))
    _ = _ := h.symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) simplicialJoinInr_horn22LeftConeIsoSquare_hom)

/-- The square in the larger universe, as a cone over the lifted horn. -/
private noncomputable def coneLift :
    simplicialJoin (Δ[0] : SSet.{u + 1}) ((SSet.uliftFunctor.{u + 1, u}).obj Λ[2, 2]) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  (uliftLeftConeIso.{u, u + 1} Λ[2, 2]).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map horn22LeftConeIsoSquare.{u}.hom

private theorem inr_coneLift : simplicialJoinInr _ _ ≫ coneLift.{u} =
    (SSet.uliftFunctor.{u + 1, u}).map bookCospanInSquare := by
  have h := HigherToposTheory.uliftLeftConeIso_diagram.{u, u + 1} Λ[2, 2]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map
    horn22LeftConeIsoSquare.{u}.hom) h)).trans ((Functor.map_comp _ _ _).symm.trans
      (congrArg _ simplicialJoinInr_horn22LeftConeIsoSquare_hom))

private theorem cone_comp_uliftSquareIso :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ uliftHorn22Iso.{u, u + 1}.inv) ≫
      coneLift = horn22LeftConeIsoSquare.{u + 1}.hom ≫ uliftSquareIso.{u, u + 1}.hom := by
  rw [← Iso.comp_inv_eq]
  apply eq_horn22LeftConeIsoSquare_hom
  rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
    Category.assoc _ _ coneLift, inr_coneLift, Iso.comp_inv_eq]
  exact horn_comp_uliftSquareIso

private theorem isPullbackSquare_uliftSquareIso_iff {C : SSet.{u + 1}}
    [C.Quasicategory] (χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) :
    IsPullbackSquare (uliftSquareIso.{u, u + 1}.hom ≫ χ) ↔
      HigherToposTheory.IsLimitDiagram (coneLift ≫ χ) := by
  rw [IsPullbackSquare, ← Category.assoc, ← cone_comp_uliftSquareIso, Category.assoc]
  exact (HigherToposTheory.isLimitDiagram_restrict_iff_of_op_cofinal
    (HigherToposTheory.isCofinal_of_isIso _) _).symm

section

variable {E : SSet.{u}} {q : E ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}

/-- The square as a cone over the horn. -/
private noncomputable def coneIso : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ≅ Δ[1] ⊗ Δ[1] :=
  horn22LeftConeIsoSquare

/-- The inclusion of the horn into its cone. -/
private noncomputable def hornCone : (Λ[2, 2] : SSet.{u}) ⟶ simplicialLeftCone Λ[2, 2] :=
  simplicialLeftConeDiagram.app Λ[2, 2]

private theorem hornCone_coneIso : hornCone.{u} ≫ coneIso.hom = bookCospanInSquare :=
  simplicialJoinInr_horn22LeftConeIsoSquare_hom

private theorem bookCospanInSquare_coneIso : bookCospanInSquare.{u} ≫ coneIso.inv = hornCone := by
  rw [← hornCone_coneIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem isPullback_cone (q : E ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    IsPullback (𝟙 E) (q ≫ coneIso.inv) q coneIso.hom :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem isPullback_cone' (q : E ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    IsPullback (𝟙 E) q (q ≫ coneIso.inv) coneIso.inv :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem isCocartesianEdge_cone_iff (e : (Δ[1] : SSet.{u}) ⟶ E) :
    IsCocartesianEdge (q ≫ coneIso.inv) e ↔ IsCocartesianEdge q e :=
  ⟨fun h ↦ HigherToposTheory.isCocartesianEdge_of_isPullback (isPullback_cone' q) e
      ((Category.comp_id e).symm ▸ h),
    fun h ↦ HigherToposTheory.isCocartesianEdge_of_isPullback (isPullback_cone q) e
      ((Category.comp_id e).symm ▸ h)⟩

private theorem isSection_of_cone {s : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ E}
    (hs : s ≫ q ≫ coneIso.inv = 𝟙 _) : (coneIso.inv ≫ s) ≫ q = 𝟙 _ := by
  rw [← cancel_mono coneIso.inv, Category.assoc, Category.assoc, hs, Category.comp_id,
    Category.id_comp]

private theorem isPullbackSquare_iff_categoricalEquivalences
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) :
    ∃ hq' : HigherToposTheory.IsCartesianFibration (opFunctor.map (q ≫ coneIso.inv)),
      IsPullbackSquare (uliftSquareIso.{u, u + 1}.hom ≫ χ) ↔
        categoricalEquivalences (cocartesianSectionsOpRestriction hq' (𝟙 _) hornCone) := by
  have hχ' := HigherToposTheory.ClassifiesCocartesianFibration.of_isPullback hχ (isPullback_cone q)
  exact ⟨hχ'.2.1, (isPullbackSquare_uliftSquareIso_iff χ).trans
    ((iff_of_eq (congrArg _ (Category.assoc _ _ _))).trans
      (isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction hχ'))⟩

/-- A coCartesian fibration `q` over the square is classified by a pullback square if its
coCartesian sections are limits relative to `q`, and if coCartesian sections over the right and the
bottom edge extend to the square. -/
theorem isClassifiedByPullbackSquare_of_sections (hq : IsCocartesianFibration q)
    (h₁ : ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E, s ≫ q = 𝟙 _ →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) →
        IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ s))
    (h₀ : ∀ t : (Λ[2, 2] : SSet.{u}) ⟶ E, t ≫ q = bookCospanInSquare →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ t)) →
        ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E, s ≫ q = 𝟙 _ ∧ bookCospanInSquare ≫ s = t ∧
          ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) :
    IsClassifiedByPullbackSquare q := by
  obtain ⟨χ, hχ⟩ := HigherToposTheory.exists_classifiesCocartesianFibration hq
  obtain ⟨hq', h⟩ := isPullbackSquare_iff_categoricalEquivalences hχ
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : InnerFibration (q ≫ coneIso.inv) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_cone q) (mem_innerFibrations q))
  refine ⟨χ, hχ, h.2 (categoricalEquivalences_cocartesianSectionsOpRestriction hq'
    (fun s hs hs' ↦ ?_) fun t ht ht' ↦ ?_)⟩
  · have h : IsRelativeLimitDiagram q (coneIso.hom ≫ coneIso.inv ≫ s) :=
      h₁ (coneIso.inv ≫ s) (isSection_of_cone hs)
      fun e ↦ (isCocartesianEdge_cone_iff _).1 (Category.assoc e _ s ▸ hs' _)
    rw [Iso.hom_inv_id_assoc] at h
    exact isRelativeLimitDiagram_of_isPullback (isPullback_cone q) ((Category.comp_id s).symm ▸ h)
  · have ht₀ : t ≫ q ≫ coneIso.inv = hornCone := ht
    obtain ⟨s, hs, hst, hs'⟩ := h₀ t (by
      rw [← cancel_mono coneIso.inv, bookCospanInSquare_coneIso, Category.assoc, ht₀])
        fun e ↦ (isCocartesianEdge_cone_iff _).1 (ht' e)
    refine ⟨coneIso.hom ≫ s, ?_, ?_, fun e ↦ (isCocartesianEdge_cone_iff _).2 ?_⟩
    · rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, Iso.hom_inv_id]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hornCone_coneIso).trans hst)
    · rw [← Category.assoc]
      exact hs' _

/-- If `q` is classified by a pullback square, then every coCartesian section over the right and the
bottom edge is, up to a homotopy through equivalences, the restriction of a coCartesian section
over the square. -/
theorem IsClassifiedByPullbackSquare.exists_section (h : IsClassifiedByPullbackSquare q)
    {t : (Λ[2, 2] : SSet.{u}) ⟶ E} (ht : t ≫ q = bookCospanInSquare)
    (ht' : ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ t)) :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) (φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ E), s ≫ q = 𝟙 _ ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) ∧
        φ ≫ q = fst _ _ ≫ bookCospanInSquare ∧ ι₀ ≫ φ = bookCospanInSquare ≫ s ∧ ι₁ ≫ φ = t ∧
          ∀ a : (Λ[2, 2] : SSet.{u}) _⦋0⦌, Nonempty
            (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 _) ≫ φ))).InvStruct := by
  obtain ⟨χ, hχ, h⟩ := h
  obtain ⟨hq', h'⟩ := isPullbackSquare_iff_categoricalEquivalences hχ
  obtain ⟨s, φ, hs, hs', hφ, h₀, h₁, hφ'⟩ := exists_section_of_categoricalEquivalences hq' _ _
    (h'.1 h) (t := t) (by rw [← Category.assoc, ht, bookCospanInSquare_coneIso, Category.comp_id])
      fun e ↦ (isCocartesianEdge_cone_iff _).2 (ht' e)
  refine ⟨coneIso.inv ≫ s, φ, isSection_of_cone hs, fun e ↦ ?_, ?_, ?_, h₁, hφ'⟩
  · rw [← Category.assoc]
    exact (isCocartesianEdge_cone_iff _).1 (hs' _)
  · rw [← cancel_mono coneIso.inv, Category.assoc, hφ, Category.assoc, bookCospanInSquare_coneIso,
      Category.comp_id]
  · rw [h₀, ← hornCone_coneIso, Category.assoc, Iso.hom_inv_id_assoc]

end

end Quasicategory

/-! ### Extension of coCartesian lifts -/

namespace Operad

open FinitePointed (IsInert IsInertPushoutSquare)
open HigherToposTheory (IsSquareWithSides nerveEdge)
open HigherToposTheory.LocalMorphismClasses (square_edge_cases)
open HigherToposTheory.SliceClassification (exists_square_of_comp_eq)
open LeanFormalizations.Quasicategories (SimplicialSquareGluing.diagonal quasicategory_tensorSquare)
open Quasicategories (exists_edge_yonedaEquiv_symm)
open Quasicategory

variable {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})

/-- Over an inert pushout square, two coCartesian edges `y ⟶ w` and `y' ⟶ w` over the right and the
bottom morphism are completed by an object `x` and coCartesian edges `x ⟶ y` and `x ⟶ y'` to a
commutative square. -/
@[expose] def HasInertSquareExtensions : Prop :=
  ∀ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
    IsInertPushoutSquare f g h k → ∀ (y y' w : X _⦋0⦌) (d : Edge y w) (e : Edge y' w),
      IsCocartesianLift q d h → IsCocartesianLift q e k →
        ∃ (x : X _⦋0⦌) (a : Edge x y) (b : Edge x y') (c : Edge x w), IsCocartesianLift q a f ∧
          IsCocartesianLift q b g ∧ Nonempty (Edge.CompStruct a d c) ∧
            Nonempty (Edge.CompStruct b e c)

variable {q} {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'}

/-- The diagonal of a square in `N(Fin∗)`. -/
private theorem IsSquareOf.diagonal_eq {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}
    (hσ : IsSquareOf f g h k σ) :
    SimplicialSquareGluing.diagonal ≫ σ = nerveEdge (f ≫ h) := by
  obtain ⟨a, b, d, e, hσ'⟩ := exists_isSquareWithSides σ
  obtain ⟨ha, -, hd, -⟩ := (isSquareOf_comp_iff (q := 𝟙 _) hσ').1 (by rwa [Category.comp_id])
  obtain ⟨c, ⟨s⟩, -, hc⟩ := exists_diagonal_of_isSquareWithSides hσ'
  rw [← hc, ← Category.comp_id (SSet.yonedaEquiv.symm c.edge)]
  exact (symm_edge_comp_eq_nerveEdge_iff c _).2 (ha.comp s hd)

/-- Every edge of the square lies over an inert morphism. -/
private theorem IsSquareOf.exists_isInert (H : IsInertPushoutSquare f g h k)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}} (hσ : IsSquareOf f g h k σ)
    (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    ∃ (L L' : FinitePointed.{u}) (m : L ⟶ L'), IsInert m ∧ t ≫ σ = nerveEdge m := by
  rcases square_edge_cases t with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, _, 𝟙 ((σ.app _ v).obj 0), FinitePointed.isInert_of_isIso _, ?_⟩
    rw [← HigherToposTheory.yonedaEquiv_symm_id_edge]
    exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (.id (ComposableArrows.ext₀ rfl))
  · exact ⟨_, _, f, H.2.1, hσ.1⟩
  · exact ⟨_, _, k, H.2.2.2.2.1, hσ.2.2.2⟩
  · exact ⟨_, _, g, H.2.2.1, hσ.2.1⟩
  · exact ⟨_, _, h, H.2.2.2.1, hσ.2.2.1⟩
  · exact ⟨_, _, f ≫ h, H.2.1.comp H.2.2.2.1, hσ.diagonal_eq⟩

/-- A square in `N(Fin∗)` is determined by its four sides. -/
private theorem IsSquareOf.eq {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}
    (hσ : IsSquareOf f g h k σ) (hτ : IsSquareOf f g h k τ) : σ = τ := by
  refine nerve_hom_ext_of_edges fun t ↦ ?_
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.surjective t
  suffices ht : t ≫ σ = t ≫ τ by
    simpa only [SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv ht
  rcases square_edge_cases t with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨i, j⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    refine (SSet.const_comp _ _).trans (Eq.trans (congrArg SSet.const ?_)
      (SSet.const_comp _ _).symm)
    have key {a b : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}} (h : a = b) :
        a.app _ (stdSimplex.obj₀Equiv.symm i) = b.app _ (stdSimplex.obj₀Equiv.symm i) := by rw [h]
    fin_cases j
    · exact key (hσ.1.trans hτ.1.symm)
    · exact key (hσ.2.2.2.trans hτ.2.2.2.symm)
  · exact hσ.1.trans hτ.1.symm
  · exact hσ.2.2.2.trans hτ.2.2.2.symm
  · exact hσ.2.1.trans hτ.2.1.symm
  · exact hσ.2.2.1.trans hτ.2.2.1.symm
  · exact hσ.diagonal_eq.trans hτ.diagonal_eq.symm

/-- Every commutative square in `Fin∗` gives a square in `N(Fin∗)`. -/
private theorem exists_isSquareOf (H : IsInertPushoutSquare f g h k) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}, IsSquareOf f g h k σ := by
  have hq : HasInertLifts (𝟙 FinitePointed.nerve.{u}) := isInfinityOperad_id.1
  obtain ⟨y, a, ha⟩ := hq _ _ _ H.2.1 (ComposableArrows.mk₀ M) rfl
  obtain ⟨y', b, hb⟩ := hq _ _ _ H.2.2.1 (ComposableArrows.mk₀ M) rfl
  obtain ⟨w, d, hd⟩ := hq _ _ _ H.2.2.2.1 y ha.1.target
  obtain ⟨e, σ, he, hσ⟩ := exists_isCocartesianSquare hq H.1 H.2.2.2.2.1 ha hb hd
  exact ⟨σ, Category.comp_id σ ▸ (isSquareOf_comp_iff hσ).2 ⟨ha.1, hb.1, hd.1, he.1⟩⟩

section

variable [X.Quasicategory]

private theorem isCocartesianEdge_const (x : X _⦋0⦌) :
    IsCocartesianEdge q (SSet.const x) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const q x)

/-- All edges of a square of coCartesian edges are coCartesian. -/
private theorem isCocartesianEdge_square {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} {x y y' w : X _⦋0⦌}
    {a : Edge x y} {b : Edge x y'} {d : Edge y w} {e : Edge y' w} (hσ : IsSquareWithSides σ a b d e)
    (ha : IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge))
    (hb : IsCocartesianEdge q (SSet.yonedaEquiv.symm b.edge))
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge))
    (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsCocartesianEdge q (t ≫ σ) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  rcases square_edge_cases t with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [SSet.const_comp]
    exact isCocartesianEdge_const _
  · exact (congrArg (IsCocartesianEdge q) hσ.left).mp ha
  · exact (congrArg (IsCocartesianEdge q) hσ.right).mp he
  · exact (congrArg (IsCocartesianEdge q) hσ.top).mp hb
  · exact (congrArg (IsCocartesianEdge q) hσ.bottom).mp hd
  · obtain ⟨c, ⟨s⟩, -, hc⟩ := exists_diagonal_of_isSquareWithSides hσ
    exact hc ▸ (isCocartesianEdge_iff_of_compStruct s ha).1 hd

variable {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}

private theorem isCocartesianEdge_pullbackSnd_iff (hq : HasInertLifts q)
    (H : IsInertPushoutSquare f g h k) (hσ : IsSquareOf f g h k σ)
    (t : (Δ[1] : SSet.{u}) ⟶ pullback q σ) :
    IsCocartesianEdge (pullback.snd q σ) t ↔ IsCocartesianEdge q (t ≫ pullback.fst q σ) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨fun ht ↦ ?_, HigherToposTheory.isCocartesianEdge_of_isPullback (.of_hasPullback q σ) t⟩
  have := quasicategory_tensorSquare (Δ[1] : SSet.{u})
  obtain ⟨L, L', m, hm, hm'⟩ := hσ.exists_isInert H (t ≫ pullback.snd q σ)
  let d := Edge.mk' (SSet.yonedaEquiv t)
  have hd : EdgeOver q (d.map (pullback.fst q σ)) m := by
    rw [← symm_edge_comp_eq_nerveEdge_iff, ← hm', Category.assoc, ← pullback.condition,
      ← Category.assoc]
    refine congrArg (· ≫ q) ?_
    rw [SSet.yonedaEquiv.symm_apply_eq, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨y, e, he⟩ := hq _ _ m hm _ hd.source
  have h := isCocartesianEdge_map_of_isPullback (.of_hasPullback q σ) d
    (by rwa [show SSet.yonedaEquiv.symm d.edge = t from SSet.yonedaEquiv.symm_apply_apply t]) e he.2
    (he.1.trans (hd.symm.trans ?_))
  · rwa [show SSet.yonedaEquiv.symm (d.map (pullback.fst q σ)).edge = t ≫ pullback.fst q σ from
      SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_comp _ _).symm] at h
  · exact ConcreteCategory.congr_hom
      (congr_app (pullback.condition (f := q) (g := σ)) (op ⦋1⦌)) d.edge

/-- The base change of `q` to an inert pushout square is a coCartesian fibration. -/
private theorem isCocartesianFibration_snd (hq : HasInertLifts q)
    (H : IsInertPushoutSquare f g h k) (hσ : IsSquareOf f g h k σ) :
    IsCocartesianFibration (pullback.snd q σ) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback (.of_hasPullback q σ)
      (mem_innerFibrations q)), fun t v hv ↦ ?_⟩
  obtain ⟨L, L', m, hm, hm'⟩ := hσ.exists_isInert H t
  obtain ⟨x, hx⟩ : ∃ x, v ≫ pullback.fst q σ = SSet.const x :=
    ⟨SSet.yonedaEquiv (v ≫ pullback.fst q σ), by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨y, e, he⟩ := hq _ _ m hm x (by
    have h : (SSet.const (q.app _ x) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) =
        SSet.const (ComposableArrows.mk₀ L) := by
      rw [← SSet.const_comp, ← hx, Category.assoc, pullback.condition, ← Category.assoc, hv,
        Category.assoc, hm', δ_one_nerveEdge]
      rfl
    exact SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans (h.trans (SSet.yonedaEquiv_symm_zero _).symm)))
  refine ⟨pullback.lift (SSet.yonedaEquiv.symm e.edge) t
    (((symm_edge_comp_eq_nerveEdge_iff e m).2 he.1).trans hm'.symm), ?_,
    pullback.lift_snd _ _ _, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hx, e.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
    · rw [Category.assoc, pullback.lift_snd, hv]
  · refine (isCocartesianEdge_pullbackSnd_iff hq H hσ _).2 ?_
    rw [pullback.lift_fst]
    exact he.2

/-- Two edges with a common target give a map from the horn, and the horn maps to the base change
of `q` if the edges lie over the right and the bottom side of the square. -/
private theorem exists_hornMap (hq : HasInertLifts q) (H : IsInertPushoutSquare f g h k)
    (hσ : IsSquareOf f g h k σ) {y y' w : X _⦋0⦌} {d : Edge y w} {e : Edge y' w}
    (hd : IsCocartesianLift q d h) (he : IsCocartesianLift q e k) :
    ∃ t : (Λ[2, 2] : SSet.{u}) ⟶ pullback q σ, t ≫ pullback.snd q σ = bookCospanInSquare ∧
      horn₂₂.ι₀₂ ≫ t ≫ pullback.fst q σ = SSet.yonedaEquiv.symm d.edge ∧
      horn₂₂.ι₁₂ ≫ t ≫ pullback.fst q σ = SSet.yonedaEquiv.symm e.edge ∧
      ∀ r : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge (pullback.snd q σ) (r ≫ t) := by
  let t₀ : (Λ[2, 2] : SSet.{u}) ⟶ X := horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm d.edge)
    (SSet.yonedaEquiv.symm e.edge) (by rw [d.δ_zero_yonedaEquiv_symm, e.δ_zero_yonedaEquiv_symm])
  have h₁ : horn₂₂.ι₀₂ ≫ t₀ = SSet.yonedaEquiv.symm d.edge := horn₂₂.isPushout.inl_desc _ _ _
  have h₂ : horn₂₂.ι₁₂ ≫ t₀ = SSet.yonedaEquiv.symm e.edge := horn₂₂.isPushout.inr_desc _ _ _
  have h₃ : t₀ ≫ q = bookCospanInSquare ≫ σ := by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, h₁, reassoc_of% bookCospanInSquare_first]
      exact ((symm_edge_comp_eq_nerveEdge_iff d h).2 hd.1).trans hσ.2.2.1.symm
    · rw [← Category.assoc, h₂, reassoc_of% bookCospanInSquare_second]
      exact ((symm_edge_comp_eq_nerveEdge_iff e k).2 he.1).trans hσ.2.2.2.symm
  refine ⟨pullback.lift t₀ bookCospanInSquare h₃, pullback.lift_snd _ _ _, ?_, ?_, fun r ↦ ?_⟩
  · rw [pullback.lift_fst, h₁]
  · rw [pullback.lift_fst, h₂]
  · refine (isCocartesianEdge_pullbackSnd_iff hq H hσ _).2 ?_
    rw [Category.assoc, pullback.lift_fst]
    rcases horn22_edge_cases r with ⟨v, rfl⟩ | rfl | rfl
    · rw [SSet.const_comp]
      exact isCocartesianEdge_const _
    · exact h₁ ▸ hd.2
    · exact h₂ ▸ he.2

private theorem ι₀₂_app_one : horn₂₂.ι₀₂.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
    horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  have h : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := stdSimplex.δ_zero_eq_const
  have w := horn₂₂.isPushout.{u}.w
  rw [h, SSet.const_comp, SSet.const_comp] at w
  exact SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_zero _).trans (w.trans (SSet.yonedaEquiv_symm_zero _).symm))

private theorem hasPullbackFibers_of_extensions (hq : HasInertLifts q)
    (h₂ : HasRelativeLimitSquares q q) (h₃ : HasInertSquareExtensions q) :
    HasPullbackFibers q := by
  intro M N M' N' f g h k H σ hσ
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine isClassifiedByPullbackSquare_of_sections (isCocartesianFibration_snd hq H hσ)
    (fun s hs hs' ↦ isRelativeLimitDiagram_of_isPullback (.of_hasPullback q σ) ?_)
      fun t ht ht' ↦ ?_
  · have hs₀ (r) := (isCocartesianEdge_pullbackSnd_iff hq H hσ _).1 (hs' r)
    simp only [Category.assoc] at hs₀
    exact h₂ M N M' N' f g h k H σ (s ≫ pullback.fst q σ) hσ
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp])
      (hs₀ _) (hs₀ _) (hs₀ _) (hs₀ _)
  · let t₀ := t ≫ pullback.fst q σ
    have ht₀ : t₀ ≫ q = bookCospanInSquare ≫ σ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ht]
    have hr (r) : IsCocartesianEdge q (r ≫ t₀) := by
      rw [← Category.assoc]
      exact (isCocartesianEdge_pullbackSnd_iff hq H hσ _).1 (ht' r)
    obtain ⟨d, hd⟩ := exists_edge_yonedaEquiv_symm (horn₂₂.ι₀₂ ≫ t₀) rfl rfl
    obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm (horn₂₂.ι₁₂ ≫ t₀) rfl
      (congrArg (t₀.app _) ι₀₂_app_one.symm)
    have hd' : IsCocartesianLift q d h := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff d h).1 ?_, by rw [hd]; exact hr _⟩
      rw [hd, Category.assoc, ht₀, reassoc_of% bookCospanInSquare_first]
      exact hσ.2.2.1
    have he' : IsCocartesianLift q e k := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff e k).1 ?_, by rw [he]; exact hr _⟩
      rw [he, Category.assoc, ht₀, reassoc_of% bookCospanInSquare_second]
      exact hσ.2.2.2
    obtain ⟨x, a, b, c, ha, hb, ⟨τ⟩, ⟨τ'⟩⟩ := h₃ M N M' N' f g h k H _ _ _ d e hd' he'
    obtain ⟨σ', hσ'⟩ := exists_square_of_comp_eq a b d e
      ((HomotopyCategory.homMk_comp_homMk τ).trans (HomotopyCategory.homMk_comp_homMk τ').symm)
    have hσ₀ : σ' ≫ q = 𝟙 _ ≫ σ := by
      rw [Category.id_comp]
      exact ((isSquareOf_comp_iff hσ').2 ⟨ha.1, hb.1, hd'.1, he'.1⟩).eq hσ
    refine ⟨pullback.lift σ' (𝟙 _) hσ₀, pullback.lift_snd _ _ _, ?_, fun r ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        apply horn₂₂.isPushout.hom_ext
        · rw [reassoc_of% bookCospanInSquare_first]
          exact hσ'.bottom.symm.trans hd
        · rw [reassoc_of% bookCospanInSquare_second]
          exact hσ'.right.symm.trans he
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, ht]
    · refine (isCocartesianEdge_pullbackSnd_iff hq H hσ _).2 ?_
      rw [Category.assoc, pullback.lift_fst]
      exact isCocartesianEdge_square hσ' ha.2 hb.2 hd'.2 he'.2 r

omit [X.Quasicategory] in
private theorem edgeOver_id_of_const {z z' : X _⦋0⦌} {α : Edge z z'} {L : FinitePointed.{u}}
    (hz : q.app (op ⦋0⦌) z' = ComposableArrows.mk₀ L) {v : FinitePointed.nerve.{u} _⦋0⦌}
    (h : SSet.yonedaEquiv.symm α.edge ≫ q = SSet.const v) : EdgeOver q α (𝟙 L) := by
  have hv : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const (q.app _ z') := by
    rw [← SSet.comp_const (stdSimplex.δ 0), ← h, ← Category.assoc, α.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hv' : v = q.app _ z' := SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_zero _).trans (hv.trans (SSet.yonedaEquiv_symm_zero _).symm))
  refine (symm_edge_comp_eq_nerveEdge_iff α _).1 ?_
  rw [h, hv', ← SSet.const_comp, ← HigherToposTheory.yonedaEquiv_symm_id_edge]
  exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (.id hz)

omit [X.Quasicategory] in
/-- If the first and the last side of a square are given edges, then the other two sides are edges
between their vertices. -/
private theorem exists_isSquareWithSides_of_opposite {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {x y y' w : X _⦋0⦌} {a : Edge x y} {e : Edge y' w}
    (ha : SSet.yonedaEquiv.symm a.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ)
    (he : SSet.yonedaEquiv.symm e.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ) :
    ∃ (b : Edge x y') (d : Edge y w), IsSquareWithSides σ a b d e := by
  obtain ⟨a', b, d, e', h⟩ := exists_isSquareWithSides σ
  have h₁ : a.edge = a'.edge := SSet.yonedaEquiv.symm.injective (ha.trans h.left.symm)
  have h₂ : e.edge = e'.edge := SSet.yonedaEquiv.symm.injective (he.trans h.right.symm)
  obtain rfl := (a'.src_eq.symm.trans (congrArg _ h₁.symm)).trans a.src_eq
  obtain rfl := (a'.tgt_eq.symm.trans (congrArg _ h₁.symm)).trans a.tgt_eq
  obtain rfl := (e'.src_eq.symm.trans (congrArg _ h₂.symm)).trans e.src_eq
  obtain rfl := (e'.tgt_eq.symm.trans (congrArg _ h₂.symm)).trans e.tgt_eq
  exact ⟨b, d, ha, h.top, h.bottom, he⟩

/-- A homotopy through equivalences between maps `A ⟶ X` over the same map to `N(Fin∗)` relates the
images `l₁` and `l` of an edge of `A` by equivalences over identities. -/
private theorem exists_homotopy_edges {A : SSet.{u}} (j : A ⟶ FinitePointed.nerve.{u})
    {φ : A ⊗ Δ[1] ⟶ X} (hφ : φ ≫ q = fst _ _ ≫ j)
    (hφ' : ∀ v, Nonempty (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫ φ))).InvStruct)
    {i : Δ[1] ⟶ A} {z z₁ w w₁ : X _⦋0⦌} {l₁ : Edge z₁ w₁} {l : Edge z w}
    (hl₁ : i ≫ ι₀ ≫ φ = SSet.yonedaEquiv.symm l₁.edge)
    (hl : i ≫ ι₁ ≫ φ = SSet.yonedaEquiv.symm l.edge) {L : FinitePointed.{u}}
    (hz : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ L) :
    ∃ (α : Edge z₁ z) (γ : Edge w₁ w) (r : Edge z₁ w), EdgeOver q α (𝟙 L) ∧
      IsIso (HomotopyCategory.homMk α) ∧
      SSet.yonedaEquiv.symm γ.edge =
        lift (SSet.const (i.app _ (stdSimplex.obj₀Equiv.symm 1))) (𝟙 _) ≫ φ ∧
      Nonempty (Edge.CompStruct α l r) ∧ Nonempty (Edge.CompStruct l₁ γ r) := by
  obtain ⟨α, γ, h⟩ := exists_isSquareWithSides_of_opposite (σ := i ▷ _ ≫ φ) (a := l₁) (e := l)
    (hl₁ ▸ rfl) (hl ▸ rfl)
  obtain ⟨r, hr, hr', -⟩ := exists_diagonal_of_isSquareWithSides h
  have hside (k) : lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫ i ▷ Δ[1] ≫ φ =
      lift (SSet.const (i.app _ (stdSimplex.obj₀Equiv.symm k))) (𝟙 _) ≫ φ := by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
  have hα := h.top.trans (hside 0)
  refine ⟨α, γ, r, edgeOver_id_of_const (v := j.app _ (i.app _ (stdSimplex.obj₀Equiv.symm 0)))
    hz ?_, ?_, h.bottom.trans (hside 1), hr', hr⟩
  · rw [hα, Category.assoc, hφ, lift_fst_assoc, SSet.const_comp]
  · refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct α).2 ?_
    obtain ⟨I⟩ := hφ' (i.app _ (stdSimplex.obj₀Equiv.symm 0))
    exact ⟨I.ofEq ((congrArg SSet.yonedaEquiv hα.symm).trans (Equiv.apply_symm_apply _ _))⟩

/-- A square `s₀` of coCartesian edges whose right and bottom edges are homotopic to `d` and `e`
can be changed to a square with right edge `d` and bottom edge `e`. -/
private theorem exists_extension_of_homotopy {s₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hσ : IsSquareOf f g h k (s₀ ≫ q)) (hr : ∀ r, IsCocartesianEdge q (r ≫ s₀))
    {φ₀ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X} {j : (Λ[2, 2] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (hφ₀ : φ₀ ≫ q = fst _ _ ≫ j)
    (hφ₀' : ∀ v, Nonempty
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫ φ₀))).InvStruct)
    (h₀ : ι₀ ≫ φ₀ = bookCospanInSquare ≫ s₀) {y y' w : X _⦋0⦌} {d : Edge y w} {e : Edge y' w}
    (hd : horn₂₂.ι₀₂ ≫ ι₁ ≫ φ₀ = SSet.yonedaEquiv.symm d.edge)
    (he : horn₂₂.ι₁₂ ≫ ι₁ ≫ φ₀ = SSet.yonedaEquiv.symm e.edge)
    (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (hy' : q.app (op ⦋0⦌) y' = ComposableArrows.mk₀ M') :
    ∃ (x : X _⦋0⦌) (a : Edge x y) (b : Edge x y') (c : Edge x w), IsCocartesianLift q a f ∧
      IsCocartesianLift q b g ∧ Nonempty (Edge.CompStruct a d c) ∧
        Nonempty (Edge.CompStruct b e c) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨a₁, b₁, d₁, e₁, hE⟩ := exists_isSquareWithSides s₀
  obtain ⟨c₁, ⟨τ⟩, ⟨τ'⟩, -⟩ := exists_diagonal_of_isSquareWithSides hE
  obtain ⟨ha₁, hb₁, hd₁, he₁⟩ := (isSquareOf_comp_iff hE).1 hσ
  obtain ⟨α, γ, r, hα, hα', hγ, ⟨ρ₁⟩, ⟨ρ₂⟩⟩ := exists_homotopy_edges j hφ₀ hφ₀'
    (i := horn₂₂.ι₀₂) (l₁ := d₁) (l := d)
    (by rw [h₀, reassoc_of% bookCospanInSquare_first]; exact hE.bottom.symm) hd hy
  obtain ⟨β, γ', r', hβ, hβ', hγ', ⟨ρ₁'⟩, ⟨ρ₂'⟩⟩ := exists_homotopy_edges j hφ₀ hφ₀'
    (i := horn₂₂.ι₁₂) (l₁ := e₁) (l := e)
    (by rw [h₀, reassoc_of% bookCospanInSquare_second]; exact hE.right.symm) he hy'
  obtain rfl : γ = γ' := Edge.ext (SSet.yonedaEquiv.symm.injective (hγ.trans
    (Eq.trans (by rw [ι₀₂_app_one]) hγ'.symm)))
  obtain ⟨a, ⟨ta⟩⟩ := exists_compStruct a₁ α
  obtain ⟨b, ⟨tb⟩⟩ := exists_compStruct b₁ β
  obtain ⟨c, ⟨tc⟩⟩ := exists_compStruct c₁ γ
  refine ⟨_, a, b, c, ⟨by simpa using ha₁.comp ta hα, ?_⟩, ⟨by simpa using hb₁.comp tb hβ, ?_⟩,
    nonempty_compStruct_iff.2 ?_, nonempty_compStruct_iff.2 ?_⟩
  · refine (isCocartesianEdge_iff_of_compStruct ta ?_).1 (isCocartesianEdge_of_isIso_homMk q α)
    rw [hE.left]
    exact hr _
  · refine (isCocartesianEdge_iff_of_compStruct tb ?_).1 (isCocartesianEdge_of_isIso_homMk q β)
    rw [hE.top]
    exact hr _
  · rw [← HomotopyCategory.homMk_comp_homMk ta, ← HomotopyCategory.homMk_comp_homMk tc,
      ← HomotopyCategory.homMk_comp_homMk τ, Category.assoc, Category.assoc,
      HomotopyCategory.homMk_comp_homMk ρ₁, HomotopyCategory.homMk_comp_homMk ρ₂]
  · rw [← HomotopyCategory.homMk_comp_homMk tb, ← HomotopyCategory.homMk_comp_homMk tc,
      ← HomotopyCategory.homMk_comp_homMk τ', Category.assoc, Category.assoc,
      HomotopyCategory.homMk_comp_homMk ρ₁', HomotopyCategory.homMk_comp_homMk ρ₂']

private theorem extensions_of_hasPullbackFibers (hq : HasInertLifts q) (h₁ : HasPullbackFibers q) :
    HasInertSquareExtensions q := by
  intro M N M' N' f g h k H y y' w d e hd he
  obtain ⟨σ, hσ⟩ := exists_isSquareOf H
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨t, ht, ht₁, ht₂, ht'⟩ := exists_hornMap hq H hσ hd he
  have := quasicategory_tensorSquare (Δ[1] : SSet.{u})
  have : InnerFibration (pullback.snd q σ) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (.of_hasPullback q σ) (mem_innerFibrations q))
  have : (pullback q σ).Quasicategory := quasicategory_of_innerFibration (pullback.snd q σ)
  obtain ⟨s, φ, hs, hs', hφ, h₀, hφ₁, hφ'⟩ :=
    (h₁ M N M' N' f g h k H σ hσ).exists_section ht ht'
  let s₀ := s ≫ pullback.fst q σ
  let φ₀ := φ ≫ pullback.fst q σ
  have hs₀ : s₀ ≫ q = σ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have hr (r) : IsCocartesianEdge q (r ≫ s₀) := by
    rw [← Category.assoc]
    exact (isCocartesianEdge_pullbackSnd_iff hq H hσ _).1 (hs' r)
  have hφ₀ : φ₀ ≫ q = fst _ _ ≫ bookCospanInSquare ≫ σ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hφ, Category.assoc]
  have hφ₀' (v) : Nonempty
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫ φ₀))).InvStruct := by
    obtain ⟨I⟩ := hφ' v
    exact ⟨(I.map (pullback.fst q σ)).ofEq
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ (Category.assoc _ _ _)))⟩
  have h₀' : ι₀ ≫ φ₀ = bookCospanInSquare ≫ s₀ := by rw [← Category.assoc, h₀, Category.assoc]
  have h₁' : ι₁ ≫ φ₀ = t ≫ pullback.fst q σ := by rw [← Category.assoc, hφ₁]
  exact exists_extension_of_homotopy (hs₀.symm ▸ hσ) hr hφ₀ hφ₀' h₀' (by rw [h₁', ht₁])
    (by rw [h₁', ht₂]) hd.1.source he.1.source

/-- **Pullback squares of fibers and extension of coCartesian lifts.** Suppose that inert morphisms
have coCartesian lifts and that coCartesian squares over inert pushout squares are limits relative
to `q`. Then the fibers over each inert pushout square form a pullback square of ∞-categories if and
only if two coCartesian edges over its right and bottom morphism extend to a square of coCartesian
edges. -/
theorem hasPullbackFibers_iff (hq : HasInertLifts q) (h₂ : HasRelativeLimitSquares q q) :
    HasPullbackFibers q ↔ HasInertSquareExtensions q :=
  ⟨extensions_of_hasPullbackFibers hq, hasPullbackFibers_of_extensions hq h₂⟩

end

end Operad

end HigherAlgebra
