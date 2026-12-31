module

public import HigherAlgebra.Quasicategory.CorrespondenceSections
public import HigherAlgebra.Recollements.Basic
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherAlgebra.Recollements.LeftExactGluing
import HigherAlgebra.Recollements.Transport
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# The recollement of sections of a left exact correspondence

Let `p : M ⟶ Δ[1]` be a Cartesian fibration whose fibers have finite limits, such that the
associated functor `g` from the fiber at `1` to the fiber at `0` is left exact. We show that the
quasicategory of sections of `p` is a recollement: `isRecollement_correspondenceSections`. The first
subcategory consists of the sections with a final value at `1`. The second subcategory consists of
the sections that are Cartesian edges.

If `p` is the correspondence `totalOver g`, then the sections are the arrows with target in the
image of `g`, and `isRecollement_arrowTargetPullback` applies. In general `p` and `totalOver g` are
connected by two equivalences of Cartesian fibrations. These preserve both classes of sections.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Quasicategory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.PointwiseKanExtension (quasicategory_sectionSpace_of_innerFibration)
open HigherToposTheory.SliceClassification (IsCartesianHom isCartesianHom_homMk_iff
  isCartesianHom_of_isIso)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {M : SSet.{u}} {p : M ⟶ (Δ[1] : SSet.{u})}

/-- Homotopic edges of the total space are Cartesian together. -/
private theorem isCartesianEdge_of_areHomotopic [M.Quasicategory] [SSet.InnerFibration p]
    {e e' : (Δ[1] : SSet.{u}) ⟶ M} (h : AreHomotopic e e') (he : IsCartesianEdge p e) :
    IsCartesianEdge p e' := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  let i : SSet.Edge (X := (Δ[1] : SSet.{u})) _ _ := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 _))
  have key (f : (Δ[1] : SSet.{u}) ⟶ M) :
      IsCartesianHom p ((SSet.mapHomotopyCategory f).map (homMk i)) ↔ IsCartesianEdge p f := by
    refine (isCartesianHom_homMk_iff (i.map f)).trans (iff_of_eq (congrArg _ ?_))
    rw [Equiv.symm_apply_eq, SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      Category.id_comp]
  rw [← key] at he ⊢
  have hθ (X) : IsIso (θ.inv.app X) := inferInstance
  have h₁ := (IsCartesianHom.comp_iff (φ := θ.inv.app (mk _)) he).2 (isCartesianHom_of_isIso (hθ _))
  have h₂ := (congrArg (IsCartesianHom p (v := e'.app _ _) (w := e.app _ _))
    (θ.inv.naturality (homMk i))).mpr h₁
  exact (IsCartesianHom.comp_iff (isCartesianHom_of_isIso (hθ _))).1 h₂

section Transport

variable {N : SSet.{u}} {s : N ⟶ M}
  {P₀ P₁ : ObjectProperty (correspondenceSections p).HomotopyCategory}

private theorem isClosedUnderIsomorphisms_final [(correspondenceSections p).Quasicategory]
    [(correspondenceFiber p 1).Quasicategory]
    (h₀ : ∀ x, P₀ (mk x) ↔ IsFinal _ ((correspondenceEvaluation p 1).app (op ⦋0⦌) x)) :
    P₀.IsClosedUnderIsomorphisms where
  of_iso := by
    intro X Y e hX
    obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective X
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective Y
    exact (h₀ y).2 (isFinal_of_nonempty_iso ((h₀ x).1 hX)
      ⟨(SSet.mapHomotopyCategory (correspondenceEvaluation p 1)).mapIso e⟩)

private theorem isClosedUnderIsomorphisms_cartesian [M.Quasicategory] [SSet.InnerFibration p]
    (h₁ : ∀ x, P₁ (mk x) ↔ IsCartesianEdge p (sectionOfVertex p x)) :
    P₁.IsClosedUnderIsomorphisms where
  of_iso := by
    intro X Y e hX
    obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective X
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective Y
    exact (h₁ y).2 (isCartesianEdge_of_areHomotopic (areHomotopic_sectionOfVertex e) ((h₁ x).1 hX))

private theorem isRecollement_sections_iff {q : N ⟶ (Δ[1] : SSet.{u})} (hsp : s ≫ p = q)
    {Q₀ Q₁ : ObjectProperty (correspondenceSections q).HomotopyCategory}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hs : SSet.categoricalEquivalences s)
    {D : SSet.{u}} {t : D ⟶ correspondenceFiber q 1} {t' : D ⟶ correspondenceFiber p 1}
    (ht : SSet.categoricalEquivalences t) (ht' : SSet.categoricalEquivalences t')
    (htt' : (t ≫ pullback.fst _ _) ≫ s = t' ≫ pullback.fst _ _)
    (h₀ : ∀ x, P₀ (mk x) ↔ IsFinal _ ((correspondenceEvaluation p 1).app (op ⦋0⦌) x))
    (h₁ : ∀ x, P₁ (mk x) ↔ IsCartesianEdge p (sectionOfVertex p x))
    (k₀ : ∀ x, Q₀ (mk x) ↔ IsFinal _ ((correspondenceEvaluation q 1).app (op ⦋0⦌) x))
    (k₁ : ∀ x, Q₁ (mk x) ↔ IsCartesianEdge q (sectionOfVertex q x)) :
    IsRecollement (correspondenceSections q) Q₀ Q₁ ↔
      IsRecollement (correspondenceSections p) P₀ P₁ := by
  subst hsp
  have hf : SSet.categoricalEquivalences (correspondenceFiberMap s p 1) := by
    refine SSet.categoricalEquivalences.of_precomp t _ ht ?_
    have : t ≫ correspondenceFiberMap s p 1 = t' := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, correspondenceFiberMap_fst, ← htt', Category.assoc]
    rwa [this]
  have := hp.1
  have := hq.1
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration p
  have := quasicategory_sectionSpace_of_innerFibration p (𝟙 _)
  have := quasicategory_sectionSpace_of_innerFibration (s ≫ p) (𝟙 _)
  have hfib {X : SSet.{u}} (r : X ⟶ (Δ[1] : SSet.{u})) [SSet.InnerFibration r] :
      (correspondenceFiber r 1).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have := hfib p
  have := hfib (s ≫ p)
  have := isClosedUnderIsomorphisms_final h₀
  have := isClosedUnderIsomorphisms_cartesian h₁
  refine isRecollement_iff_of_categoricalEquivalences
    (categoricalEquivalences_sectionSpacePostcompose s rfl hp hq hs) (fun x => ?_) fun x => ?_
  · rw [k₀, h₀, ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hf]
    refine iff_of_eq (congrArg (IsFinal _) ?_)
    exact (ConcreteCategory.congr_hom
      (congr_app (sectionSpacePostcompose_correspondenceEvaluation s 1) (op ⦋0⦌)) x).symm
  · rw [k₁, h₁, sectionOfVertex_sectionSpacePostcompose]
    exact isCartesianEdge_iff_of_equivalence_over s p hp.categoricalFibrations
      hq.categoricalFibrations hs _

end Transport

/-- The sections of the correspondence of a left exact functor are a recollement. -/
private theorem isRecollement_sections_totalOver {A D : SSet.{u}} [A.Quasicategory]
    [D.Quasicategory] {g : D ⟶ A} (hA : AdmitsFiniteLimits A) (hD : AdmitsFiniteLimits D)
    (hg : PreservesFiniteLimitDiagrams g)
    {P₀ P₁ : ObjectProperty (correspondenceSections (totalOver g).hom).HomotopyCategory}
    (h₀ : ∀ x, P₀ (mk x) ↔ IsFinal _
      ((correspondenceEvaluation (totalOver g).hom 1).app (op ⦋0⦌) x))
    (h₁ : ∀ x, P₁ (mk x) ↔ IsCartesianEdge (totalOver g).hom (sectionOfVertex _ x)) :
    IsRecollement (correspondenceSections (totalOver g).hom) P₀ P₁ := by
  have hp := isCartesianFibration_totalOver g
  have := hp.1
  have : (totalOver g).left.Quasicategory := SSet.quasicategory_of_innerFibration (totalOver g).hom
  have := quasicategory_sectionSpace_of_innerFibration (totalOver g).hom (𝟙 _)
  have : (correspondenceFiber (totalOver g).hom 1).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have := quasicategory_arrowTargetPullback g
  have := isClosedUnderIsomorphisms_final h₀
  have := isClosedUnderIsomorphisms_cartesian h₁
  have := isIso_arrowSections g
  let F := SSet.mapHomotopyCategory (arrowSections g)
  refine (isRecollement_iff_of_categoricalEquivalences (Q₀ := P₀.inverseImage F)
    (Q₁ := P₁.inverseImage F) (SSet.categoricalEquivalences.of_isIso (arrowSections g))
    (fun _ => Iff.rfl) fun _ => Iff.rfl).1 ?_
  refine isRecollement_arrowTargetPullback hA hD hg (fun x => (h₀ _).trans ?_) fun x =>
    (h₁ _).trans (isCartesianEdge_arrowSections_iff g x)
  rw [ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (targetFiberIso g).hom)]
  exact iff_of_eq (congrArg (IsFinal _)
    (ConcreteCategory.congr_hom (congr_app (arrowSections_evaluation_one g) (op ⦋0⦌)) x))

/-- Let `p : M ⟶ Δ[1]` be a Cartesian fibration whose fibers have finite limits. Suppose that the
functor of the fibers that is associated to `p` is left exact. Then the quasicategory of sections of
`p` is a recollement of the sections with a final value at `1` and the Cartesian sections. -/
theorem isRecollement_correspondenceSections (hp : IsCartesianFibration p)
    (hA : AdmitsFiniteLimits (correspondenceFiber p 0))
    (hD : AdmitsFiniteLimits (correspondenceFiber p 1))
    {g : correspondenceFiber p 1 ⟶ correspondenceFiber p 0}
    (hg : (strictSectionIntervalCorrespondence p).IsAssociatedRight g)
    (hg' : PreservesFiniteLimitDiagrams g)
    {P₀ P₁ : ObjectProperty (correspondenceSections p).HomotopyCategory}
    (h₀ : ∀ x, P₀ (mk x) ↔ IsFinal _ ((correspondenceEvaluation p 1).app (op ⦋0⦌) x))
    (h₁ : ∀ x, P₁ (mk x) ↔ IsCartesianEdge p (sectionOfVertex p x)) :
    IsRecollement (correspondenceSections p) P₀ P₁ := by
  have := hp.1
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration p
  have hfib (i : Fin 2) : (correspondenceFiber p i).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have := hfib 0
  have := hfib 1
  obtain ⟨W, a, b, hW, _, ha, hb, wa, wb, -, -, ta, tb⟩ :=
    exists_commonCartesianIntervalCorrespondence (strictSectionIntervalCorrespondence p)
      (correspondence g) g hp (isCartesianFibration_correspondence g) hg (isAssociatedRight g)
  let R₀ {N : SSet.{u}} (q : N ⟶ (Δ[1] : SSet.{u})) :
      ObjectProperty (correspondenceSections q).HomotopyCategory := fun X =>
    IsFinal _ ((correspondenceEvaluation q 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv X))
  let R₁ {N : SSet.{u}} (q : N ⟶ (Δ[1] : SSet.{u})) :
      ObjectProperty (correspondenceSections q).HomotopyCategory := fun X =>
    IsCartesianEdge q (sectionOfVertex q (SSet.HomotopyCategory.objEquiv X))
  refine (isRecollement_sections_iff (Q₀ := R₀ W.projection) (Q₁ := R₁ W.projection) wa hp hW ha
    W.targetEquivalence (strictSectionIntervalCorrespondence p).targetEquivalence ta h₀ h₁
    (fun _ => Iff.rfl) fun _ => Iff.rfl).1 ?_
  refine (isRecollement_sections_iff (P₀ := R₀ (totalOver g).hom) (P₁ := R₁ (totalOver g).hom) wb
    (isCartesianFibration_totalOver g) hW hb
    W.targetEquivalence (correspondence g).targetEquivalence tb (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) fun _ => Iff.rfl).2 ?_
  exact isRecollement_sections_totalOver hA hD hg' (fun _ => Iff.rfl) fun _ => Iff.rfl

end HigherAlgebra.Recollements
