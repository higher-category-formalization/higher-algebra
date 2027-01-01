module

public import HigherAlgebra.Operad.Generalized.PullbackFibers
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareDiagonal
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverConeRestriction
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Generalized ∞-operads and restriction of coCartesian squares

Let `q : X ⟶ N(Fin∗)` be a map from a quasicategory such that inert morphisms have coCartesian
lifts, and let `σ` be an inert pushout square. The maps from the square to `X` over `σ` that send
every edge to a coCartesian edge form a quasicategory `cocartesianMapsOver q σ`. In the same way
there is a quasicategory of such maps on the right and the bottom edge of the square.

* `hasPullbackFibers_iff_restriction`: if coCartesian squares over inert pushout squares are
  relative limits, then `HasPullbackFibers q` means that restriction from the square to its right
  and bottom edge is a categorical equivalence between these quasicategories, for every `σ`.
* `isGeneralizedOperad_iff_restriction`: the resulting form of the definition of a generalized
  ∞-operad, which does not use classifying maps.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsSquareWithSides bookCospanInSquare
  bookCospanInSquare_first bookCospanInSquare_second horn22LeftConeIsoSquare trivialKanFibrations)
open HigherToposTheory.LocalMorphismClasses (square_edge_cases)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SliceClassification (exists_square_of_comp_eq)
open HigherAlgebra.Limits
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace Quasicategory

/-- Two squares in the nerve of a category are equal if their four sides are equal. -/
theorem nerve_square_ext {C : Type u} [SmallCategory C]
    {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve C}
    (h : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ τ)
    (h' : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ σ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ τ) : σ = τ := by
  refine nerve_hom_ext_of_edges fun t ↦ ?_
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.surjective t
  suffices ht : t ≫ σ = t ≫ τ by
    simpa only [SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv ht
  rcases square_edge_cases t with ⟨⟨v, w⟩, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    have e : (SSet.const (v, stdSimplex.obj₀Equiv.symm j) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
        SSet.const v ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
      rw [SSet.const_comp]
      rfl
    rw [e, Category.assoc, Category.assoc, h]
  · exact h 0
  · exact h 1
  · exact h' 0
  · exact h' 1
  · obtain ⟨a, b, d, e, hσ⟩ := exists_isSquareWithSides σ
    have hτ : IsSquareWithSides τ a b d e := ⟨hσ.left.trans (h 0), hσ.top.trans (h' 0),
      hσ.bottom.trans (h' 1), hσ.right.trans (h 1)⟩
    obtain ⟨c, ⟨s⟩, -, hc⟩ := exists_diagonal_of_isSquareWithSides hσ
    obtain ⟨c', ⟨s'⟩, -, hc'⟩ := exists_diagonal_of_isSquareWithSides hτ
    refine hc.symm.trans (Eq.trans ?_ hc')
    have hv (v : (nerve C) _⦋0⦌) :
        (𝟙 (nerve C) : nerve C ⟶ nerve C).app (op ⦋0⦌) v = ComposableArrows.mk₀ (v.obj 0) :=
      ComposableArrows.ext₀ rfl
    obtain ⟨f, hf⟩ := exists_edgeOver a (hv _) (hv _)
    obtain ⟨g, hg⟩ := exists_edgeOver d (hv _) (hv _)
    exact congrArg SSet.yonedaEquiv.symm ((hf.comp s hg).trans (hf.comp s' hg).symm)

/-- The maps to `X` over `b` that send every edge to a coCartesian edge. -/
@[expose] noncomputable def cocartesianMapsOver {P S X : SSet.{u}} (q : X ⟶ S) (b : P ⟶ S) :
    SSet.{u} :=
  mapsOverSubcomplex b q fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ P, IsCocartesianEdge q (e ≫ F)

/-- The inclusion of `cocartesianMapsOver q b` into the simplicial set of all maps. -/
@[expose] noncomputable def cocartesianMapsOverInclusion {P S X : SSet.{u}} (q : X ⟶ S)
    (b : P ⟶ S) : cocartesianMapsOver q b ⟶ (ihom P).obj X :=
  mapsOverInclusion b q _

end Quasicategory

namespace Operad

open FinitePointed (IsInert IsInertPushoutSquare)
open Quasicategories (exists_edge_yonedaEquiv_symm)
open Quasicategory

variable {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}

section

variable [X.Quasicategory]

/-- A square in `X` whose four sides are coCartesian sends every edge of the square to a coCartesian
edge. -/
theorem isCocartesianEdge_comp_square {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : ∀ i : Fin 2, IsCocartesianEdge q
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ))
    (h' : ∀ i : Fin 2, IsCocartesianEdge q
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ σ))
    (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsCocartesianEdge q (t ≫ σ) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  rcases square_edge_cases t with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [SSet.const_comp]
    exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
  · exact h 0
  · exact h 1
  · exact h' 0
  · exact h' 1
  · obtain ⟨a, b, d, e, hσ⟩ := exists_isSquareWithSides σ
    obtain ⟨c, ⟨s⟩, -, hc⟩ := exists_diagonal_of_isSquareWithSides hσ
    have ha : IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge) := by
      rw [hσ.left]
      exact h 0
    have hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
      rw [hσ.bottom]
      exact h' 1
    exact hc ▸ (isCocartesianEdge_iff_of_compStruct s ha).1 hd

end

variable (q) in
/-- For every inert pushout square `σ`, restriction to the right and the bottom edge of the square
is a categorical equivalence from the maps over `σ` that send edges to coCartesian edges to such
maps over the restriction of `σ`. -/
@[expose] def HasSquareRestrictionEquivalences : Prop :=
  ∀ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
    IsInertPushoutSquare f g h k →
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}, IsSquareOf f g h k σ →
      ∃ θ : cocartesianMapsOver q σ ⟶ cocartesianMapsOver q (bookCospanInSquare ≫ σ),
        θ ≫ cocartesianMapsOverInclusion q _ =
          cocartesianMapsOverInclusion q σ ≫ (pre bookCospanInSquare).app X ∧
        categoricalEquivalences θ

variable [X.Quasicategory] {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'}
  {k : M' ⟶ N'} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}}

private theorem ι₀₂_app_one : horn₂₂.ι₀₂.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
    horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  have w := horn₂₂.isPushout.{u}.w
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp] at w
  exact SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_zero _).trans (w.trans (SSet.yonedaEquiv_symm_zero _).symm))

/-- If two coCartesian edges over the right and the bottom morphism extend to a square, then maps
from the right and the bottom edge of the square extend strictly. -/
private theorem HasInertSquareExtensions.exists_extension (hq : HasInertSquareExtensions q)
    (H : IsInertPushoutSquare f g h k) (hσ : IsSquareOf f g h k σ)
    {t : (Λ[2, 2] : SSet.{u}) ⟶ X} (ht : t ≫ q = bookCospanInSquare ≫ σ)
    (ht' : ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ t)) :
    ∃ s, s ≫ q = σ ∧ (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCocartesianEdge q (e ≫ s)) ∧
      bookCospanInSquare ≫ s = t := by
  obtain ⟨d, hd⟩ := exists_edge_yonedaEquiv_symm (horn₂₂.ι₀₂ ≫ t) rfl rfl
  obtain ⟨e, he⟩ := exists_edge_yonedaEquiv_symm (horn₂₂.ι₁₂ ≫ t) rfl
    (congrArg (t.app _) ι₀₂_app_one.symm)
  have hd' : IsCocartesianLift q d h := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff d h).1 ?_, by rw [hd]; exact ht' _⟩
    rw [hd, Category.assoc, ht, reassoc_of% bookCospanInSquare_first]
    exact hσ.2.2.1
  have he' : IsCocartesianLift q e k := by
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff e k).1 ?_, by rw [he]; exact ht' _⟩
    rw [he, Category.assoc, ht, reassoc_of% bookCospanInSquare_second]
    exact hσ.2.2.2
  obtain ⟨x, a, b, c, ha, hb, ⟨τ⟩, ⟨τ'⟩⟩ := hq M N M' N' f g h k H _ _ _ d e hd' he'
  obtain ⟨s, hs⟩ := exists_square_of_comp_eq a b d e
    ((HomotopyCategory.homMk_comp_homMk τ).trans (HomotopyCategory.homMk_comp_homMk τ').symm)
  have hs' : IsSquareOf f g h k (s ≫ q) :=
    (isSquareOf_comp_iff hs).2 ⟨ha.1, hb.1, hd'.1, he'.1⟩
  refine ⟨s, nerve_square_ext (fun i ↦ ?_) (fun i ↦ ?_),
    isCocartesianEdge_comp_square (fun i ↦ ?_) (fun i ↦ ?_), horn₂₂.isPushout.hom_ext ?_ ?_⟩
  · fin_cases i
    exacts [hs'.1.trans hσ.1.symm, hs'.2.2.2.trans hσ.2.2.2.symm]
  · fin_cases i
    exacts [hs'.2.1.trans hσ.2.1.symm, hs'.2.2.1.trans hσ.2.2.1.symm]
  · fin_cases i
    exacts [(congrArg (IsCocartesianEdge q) hs.left).mp ha.2,
      (congrArg (IsCocartesianEdge q) hs.right).mp he'.2]
  · fin_cases i
    exacts [(congrArg (IsCocartesianEdge q) hs.top).mp hb.2,
      (congrArg (IsCocartesianEdge q) hs.bottom).mp hd'.2]
  · rw [reassoc_of% bookCospanInSquare_first]
    exact hs.bottom.symm.trans hd
  · rw [reassoc_of% bookCospanInSquare_second]
    exact hs.right.symm.trans he

/-- Every commutative square of inert morphisms gives a square in `N(Fin∗)`. -/
private theorem exists_isSquareOf (H : IsInertPushoutSquare f g h k) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}, IsSquareOf f g h k σ := by
  have hq : HasInertLifts (𝟙 FinitePointed.nerve.{u}) := isInfinityOperad_id.1
  obtain ⟨y, a, ha⟩ := hq _ _ _ H.2.1 (ComposableArrows.mk₀ M) rfl
  obtain ⟨y', b, hb⟩ := hq _ _ _ H.2.2.1 (ComposableArrows.mk₀ M) rfl
  obtain ⟨w, d, hd⟩ := hq _ _ _ H.2.2.2.1 y ha.1.target
  obtain ⟨e, σ, he, hσ⟩ := exists_isCocartesianSquare hq H.1 H.2.2.2.2.1 ha hb hd
  exact ⟨σ, Category.comp_id σ ▸ (isSquareOf_comp_iff hσ).2 ⟨ha.1, hb.1, hd.1, he.1⟩⟩

/-- If restriction to the right and the bottom edge is a categorical equivalence, then two
coCartesian edges over the right and the bottom morphism extend to a square. -/
private theorem HasSquareRestrictionEquivalences.hasInertSquareExtensions
    (hq : HasInertLifts q) (h₂ : HasSquareRestrictionEquivalences q) :
    HasInertSquareExtensions q := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : Mono bookCospanInSquare.{u} := by
    have : Mono (HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2]) :=
      mono_simplicialLeftConeDiagram _
    rw [← simplicialJoinInr_horn22LeftConeIsoSquare_hom]
    exact mono_comp _ _
  intro M N M' N' f g h k H y y' w d e hd he
  obtain ⟨σ, hσ⟩ := exists_isSquareOf H
  obtain ⟨θ, hθ, hθ'⟩ := h₂ M N M' N' f g h k H σ hσ
  let t : (Λ[2, 2] : SSet.{u}) ⟶ X := horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm d.edge)
    (SSet.yonedaEquiv.symm e.edge) (by rw [d.δ_zero_yonedaEquiv_symm, e.δ_zero_yonedaEquiv_symm])
  have h₁ : horn₂₂.ι₀₂ ≫ t = SSet.yonedaEquiv.symm d.edge := horn₂₂.isPushout.inl_desc _ _ _
  have h₂ : horn₂₂.ι₁₂ ≫ t = SSet.yonedaEquiv.symm e.edge := horn₂₂.isPushout.inr_desc _ _ _
  have h₃ : t ≫ q = bookCospanInSquare ≫ σ := by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, h₁, reassoc_of% bookCospanInSquare_first]
      exact ((symm_edge_comp_eq_nerveEdge_iff d h).2 hd.1).trans hσ.2.2.1.symm
    · rw [← Category.assoc, h₂, reassoc_of% bookCospanInSquare_second]
      exact ((symm_edge_comp_eq_nerveEdge_iff e k).2 he.1).trans hσ.2.2.2.symm
  have h₄ (r : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) : IsCocartesianEdge q (r ≫ t) := by
    rcases horn22_edge_cases r with ⟨v, rfl⟩ | rfl | rfl
    · rw [SSet.const_comp]
      exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
    · exact h₁ ▸ hd.2
    · exact h₂ ▸ he.2
  obtain ⟨s, hs, hs', hst⟩ := exists_extension_of_trivialKanFibrations_mapsOver hθ
    (trivialKanFibrations_mapsOver_of_categoricalEquivalences hq.categoricalFibrations hθ hθ')
    h₃ h₄
  obtain ⟨x, a, b, h₅⟩ := exists_isSquareWithSides_of_cospan (σ := s) (ac := d) (bc := e)
    (by rw [← h₁, ← hst, reassoc_of% bookCospanInSquare_first]; rfl)
    (by rw [← h₂, ← hst, reassoc_of% bookCospanInSquare_second]; rfl)
  obtain ⟨c, hc, hc', -⟩ := exists_diagonal_of_isSquareWithSides h₅
  obtain ⟨ha, hb, -⟩ := (isSquareOf_comp_iff h₅).1 (hs.symm ▸ hσ)
  refine ⟨x, a, b, c, ⟨ha, ?_⟩, ⟨hb, ?_⟩, hc, hc'⟩
  · rw [h₅.left]
    exact hs' _
  · rw [h₅.top]
    exact hs' _

/-- **Pullback squares of fibers as squares of coCartesian maps.** Suppose that inert morphisms have
coCartesian lifts and that coCartesian squares over inert pushout squares are limits relative to
`q`. Then the fibers over each inert pushout square form a pullback square of ∞-categories if and
only if restriction of coCartesian squares to the right and the bottom edge is a categorical
equivalence. -/
theorem hasPullbackFibers_iff_restriction (hq : HasInertLifts q)
    (h₂ : HasRelativeLimitSquares q q) :
    HasPullbackFibers q ↔ HasSquareRestrictionEquivalences q := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  rw [hasPullbackFibers_iff hq h₂]
  refine ⟨fun h₃ M N M' N' f g h k H σ hσ ↦ ?_, fun h ↦ h.hasInertSquareExtensions hq⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : cocartesianMapsOver q σ ⟶ cocartesianMapsOver q (bookCospanInSquare ≫ σ),
      θ ≫ cocartesianMapsOverInclusion q _ =
        cocartesianMapsOverInclusion q σ ≫ (pre bookCospanInSquare).app X :=
    exists_mapsOverSubcomplex_precomp bookCospanInSquare rfl fun F _ hF e ↦ by
      rw [← Category.assoc]
      exact hF _
  refine ⟨θ, hθ, SSet.categoricalEquivalence_of_rlp_monomorphisms
    (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _ <|
      trivialKanFibrations_mapsOver_of_isRelativeLimitDiagram horn22LeftConeIsoSquare
      simplicialJoinInr_horn22LeftConeIsoSquare_hom (fun s hs hs' ↦ ?_)
        (fun t ht ht' ↦ h₃.exists_extension H hσ ht ht') hθ)⟩
  exact h₂ M N M' N' f g h k H σ s hσ hs (hs' _) (hs' _) (hs' _) (hs' _)

/-- **Generalized ∞-operads by restriction of coCartesian squares.** A map `q : X ⟶ N(Fin∗)` from a
quasicategory is a generalized ∞-operad if and only if inert morphisms have coCartesian lifts,
restriction of coCartesian squares over inert pushout squares to their right and bottom edges is a
categorical equivalence, and these squares are limit diagrams relative to `q`. -/
theorem isGeneralizedOperad_iff_restriction : IsGeneralizedOperad q ↔
    HasInertLifts q ∧ HasSquareRestrictionEquivalences q ∧ HasRelativeLimitSquares q q :=
  and_congr_right fun hq ↦ and_congr_left fun h ↦ hasPullbackFibers_iff_restriction hq h

end Operad

end HigherAlgebra
