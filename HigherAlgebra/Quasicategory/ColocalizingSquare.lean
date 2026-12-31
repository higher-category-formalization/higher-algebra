module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareCancellation
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Localization.InvertedEdges
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.ColocalizingEdgeOpposite
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-!
# Colocalizing edges and pullback squares

Let `X` be a quasicategory with pullbacks and `P` a property of its objects. Consider a pullback
square with top edge `d ⟶ x` and bottom edge `w ⟶ b`. If the mapping spaces from the objects with
`P` to `w` and to `b` are weakly contractible, then the top edge is colocalizing for `P`.

If every object `x` is the vertex 10 of such a square whose vertex 00 has `P`, then the inclusion of
the full subcategory on `P` has a right adjoint. The squares can be chosen so that their top edges
are the components of the counit. In the proof the top edge of a pullback square is replaced by
another colocalizing edge with the same target; this does not change the right edge and the bottom
edge.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory hiding rightMappingSpace
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge squareBottomEdge)
open LeanFormalizations.Quasicategories (rightMappingSpace
  rightMappingSpacePostcompose exists_edge_of_homotopyCategory_hom toKanHomotopyCategory)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

omit [X.Quasicategory] in
private theorem yonedaEquiv_symm_opEdge {d x : X _⦋0⦌} (e : Edge d x) :
    SSet.yonedaEquiv.symm (opEdge e).edge =
      Limits.oppositeEdge (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ((LeanFormalizations.Quasicategories.yonedaEquiv_map_op _).trans
    (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))).symm

/-- An edge is colocalizing if the mapping spaces from the objects with `P` to its two ends are
weakly contractible. -/
theorem isColocalizing_of_isWeaklyContractible {a b : X _⦋0⦌} (e : Edge a b)
    (ha : ∀ z, P (mk z) → IsWeaklyContractible (rightMappingSpace z a))
    (hb : ∀ z, P (mk z) → IsWeaklyContractible (rightMappingSpace z b)) : IsColocalizing P e := by
  rw [isColocalizing_iff]
  intro z hz
  have h {y : X _⦋0⦌} (hy : IsWeaklyContractible (rightMappingSpace z y)) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hy
  have := h (ha z hz)
  have := h (hb z hz)
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e) ≫
      toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (rightMappingSpace z b))) := by
    rwa [← Functor.map_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _)
      (SSet.stdSimplex.isTerminalObj₀.from (rightMappingSpace z a))]
  exact IsIso.of_isIso_comp_right _
    (toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (rightMappingSpace z b)))

/-- Let `X` have pullbacks. If the mapping spaces from the objects with `P` to the two vertices of
the bottom edge of a pullback square are weakly contractible, then the top edge of the square is
colocalizing for `P`. -/
theorem _root_.HigherToposTheory.IsPullbackSquare.isColocalizing (hX : AdmitsPullbacks X)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (h₀ : ∀ z, P (mk z) →
      IsWeaklyContractible (rightMappingSpace z (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁ : ∀ z, P (mk z) →
      IsWeaklyContractible (rightMappingSpace z (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))))
    {d x : X _⦋0⦌} {e : Edge d x} (he : SSet.yonedaEquiv.symm e.edge = squareTopEdge σ) :
    IsColocalizing P e := by
  have : X.op.Quasicategory := quasicategory_op
  obtain ⟨t, l, r, s, h⟩ := Limits.exists_isSquareWithSides σ
  rw [isColocalizing_iff_opEdge_mem_arrowsInvertedBy, yonedaEquiv_symm_opEdge, he,
    ← Limits.squareRightEdge_oppositeSquare]
  refine (Localization.isQuasisaturated_arrowsInvertedBy
    (admitsPushouts_op_of_admitsPullbacks hX) _).right_mem_of_isPushoutSquare _
      ((Limits.isPushoutSquare_oppositeSquare_iff σ).2 hσ) ?_
  have hs := isColocalizing_iff_opEdge_mem_arrowsInvertedBy.1
    (isColocalizing_of_isWeaklyContractible s h₀ h₁)
  rw [yonedaEquiv_symm_opEdge, h.right] at hs
  exact hs

/-- Two colocalizing edges with the same target whose sources have `P` can be exchanged as top edges
of a pullback square. The right edge and the bottom edge of the square do not change. -/
theorem IsColocalizing.exists_isPullbackSquare {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hσ : IsPullbackSquare σ) {d d' x : X _⦋0⦌} {e : Edge d x} {e' : Edge d' x}
    (he : SSet.yonedaEquiv.symm e.edge = squareTopEdge σ) (h : IsColocalizing P e)
    (h' : IsColocalizing P e') (hd : P (mk d)) (hd' : P (mk d')) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare τ ∧
      squareTopEdge τ = SSet.yonedaEquiv.symm e'.edge ∧ squareRightEdge τ = squareRightEdge σ ∧
      squareBottomEdge τ = squareBottomEdge σ := by
  obtain ⟨t, l, r, s, hs⟩ := Limits.exists_isSquareWithSides σ
  obtain rfl : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = d := by
    rw [← Quasicategories.edge_app_zero e, he]; rfl
  obtain rfl : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x := by
    rw [← Quasicategories.edge_app_one e, he]; rfl
  obtain rfl : t = e := Edge.ext (SSet.yonedaEquiv.symm.injective (hs.left.trans he.symm))
  obtain ⟨m, hm, hm'⟩ := h'.exists_isIso h hd' hd
  have hc : homMk t ≫ homMk r = homMk l ≫ homMk s :=
    Quasicategories.Represents.comp_eq_comp (A := σ) ⟨t, hs.left, rfl⟩ ⟨r, hs.bottom, rfl⟩
      ⟨l, hs.top, rfl⟩ ⟨s, hs.right, rfl⟩
  -- A square with the given edges.
  obtain ⟨l', hl'⟩ := Quasicategories.exists_arrow_represents (m ≫ homMk l)
  obtain ⟨τ, h₁, h₂, -, h₄⟩ := Quasicategories.Represents.exists_square (f := homMk e')
    (g := homMk r) (b := homMk s) ⟨e', rfl, rfl⟩ ⟨r, hs.bottom, rfl⟩ hl' ⟨s, hs.right, rfl⟩
      (by rw [← hm', Category.assoc, hc, Category.assoc])
  refine ⟨τ, ?_, h₁, h₂, h₄⟩
  obtain ⟨c, t', l'', ht⟩ := Limits.exists_isSquareWithSides_of_cospan (σ := τ) (ac := r) (bc := s)
    (hs.bottom.trans h₂.symm) (hs.right.trans h₄.symm)
  have ht' := ht.left.trans h₁
  obtain rfl : d' = c := by
    rw [← Quasicategories.edge_app_zero e', ← ht', Quasicategories.edge_app_zero]
  obtain rfl : t' = e' := Edge.ext (SSet.yonedaEquiv.symm.injective ht')
  -- It is the paste of the given square and a square with two invertible edges.
  obtain ⟨n, L, hL, hn, hL'⟩ := Limits.exists_isSquareWithSides_of_paste ht hs hσ
    (bc := Edge.id _) (by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp])
  have hn' : IsIso (homMk n) := by
    rwa [(h.bijective_comp_homMk hd').1 (hn.trans hm'.symm)]
  refine hL'.1 (isPullbackSquare_of_isEquivalenceEdge_ι L ?_ ?_)
  · exact (Quasicategories.Represents.isEquivalenceEdge_iff ⟨n, hL.left, rfl⟩).2 hn'
  · refine (Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, hL.right, rfl⟩).2 ?_
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance

/-- Suppose that every object `x` of a quasicategory with pullbacks is the vertex 10 of a pullback
square `σ x` such that the vertex 00 has `P` and the mapping spaces from the objects with `P` to the
vertices 01 and 11 are weakly contractible. Then the inclusion of the full subcategory on `P` has a
right adjoint. The components of its counit are colocalizing edges, and they are the top edges of
pullback squares with the same right edges and bottom edges as the squares `σ x`. -/
theorem exists_rightAdjoint_of_isPullbackSquare (hX : AdmitsPullbacks X)
    (σ : X _⦋0⦌ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)) (hσ : ∀ x, IsPullbackSquare (σ x))
    (hx : ∀ x, (σ x).app (op ⦋0⦌) (squareShapeVertex 1 0) = x)
    (hP : ∀ x, P (mk ((σ x).app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (h₀ : ∀ x z, P (mk z) →
      IsWeaklyContractible (rightMappingSpace z ((σ x).app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁ : ∀ x z, P (mk z) →
      IsWeaklyContractible (rightMappingSpace z ((σ x).app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    ∃ (R : X ⟶ (fullSubcategory X P : SSet.{u}))
      (ε : SSet.Homotopy (R ≫ (fullSubcategory X P).ι) (𝟙 X)),
      IsQuasicategoryLeftAdjoint (fullSubcategory X P).ι R ∧
      ∀ x, IsColocalizing P (homEdge ε x) ∧
        ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare τ ∧
          squareTopEdge τ = SSet.yonedaEquiv.symm (homEdge ε x).edge ∧
          squareRightEdge τ = squareRightEdge (σ x) ∧
          squareBottomEdge τ = squareBottomEdge (σ x) := by
  have key (x : X _⦋0⦌) : ∃ (d : X _⦋0⦌) (e : Edge d x), P (mk d) ∧ IsColocalizing P e ∧
      SSet.yonedaEquiv.symm e.edge = squareTopEdge (σ x) := by
    obtain ⟨e, he⟩ := Quasicategories.exists_edge_yonedaEquiv_symm (squareTopEdge (σ x)) rfl (hx x)
    exact ⟨_, e, hP x, (hσ x).isColocalizing hX (h₀ x) (h₁ x) he, he⟩
  obtain ⟨R, hR⟩ := exists_isQuasicategoryLeftAdjoint_fullSubcategory_ι (P := P) fun x ↦
    let ⟨d, e, hd, he, _⟩ := key x
    ⟨d, e, hd, he⟩
  obtain ⟨ε, hε⟩ := exists_homotopy_isColocalizing hR
  refine ⟨R, ε, hR, fun x ↦ ⟨hε x, ?_⟩⟩
  obtain ⟨d, e, hd, he, he'⟩ := key x
  exact he.exists_isPullbackSquare (hσ x) he' (hε x) hd (prop_fullSubcategory (R.app _ x))

/-- A right adjoint of the inclusion of the full subcategory on `P` whose counit consists of
colocalizing edges inverts all colocalizing edges. -/
theorem IsColocalizing.isIso_homMk_map {R : X ⟶ (fullSubcategory X P : SSet.{u})}
    (ε : SSet.Homotopy (R ≫ (fullSubcategory X P).ι) (𝟙 X))
    (hε : ∀ x, IsColocalizing P (homEdge ε x)) {a b : X _⦋0⦌} {e : Edge a b}
    (he : IsColocalizing P e) : IsIso (homMk (e.map (R ≫ (fullSubcategory X P).ι))) := by
  have h := SliceClassification.homEdge_naturality ε e
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk (homEdge ε a) ≫ homMk e)
  have hg' : IsColocalizing P g := (he.comp_iff hg.symm).1 (hε a)
  have hk := ((hε b).comp_iff (h.trans hg.symm)).2 hg'
  have hi : IsIso (homMk (Edge.id ((R ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) b))) := by
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨n, hn, hn'⟩ := hk.exists_isIso (isColocalizing_of_isIso_homMk (P := P) (Edge.id _))
    (prop_fullSubcategory (R.app _ a)) (prop_fullSubcategory (R.app _ b))
  rw [← hn']
  exact IsIso.comp_isIso' hn hi

end HigherAlgebra.Quasicategory
