module

public import HigherAlgebra.Nerve.CostructuredArrowCones
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import HigherToposTheory.Chapter5.FactorizationSystems
-- Use the comparison of the comma simplicial set with a category of arrows.
import all HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
-- Use the lemmas on the join of two points and on comma simplicial sets, which are private there.
import all HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter5.Localizations

/-!
# Relative left Kan extensions along coreflective subcategories

Let `P` be a property of the objects of a category `D` such that every object `d` has a terminal
arrow `e d` from an object with the property `P`. We show that a diagram on the nerve of `D` is a
left Kan extension from the objects with the property `P` relative to `q` if and only if it sends
the arrows `e d` to `q`-coCartesian edges. If `q` is a coCartesian fibration, such extensions exist.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

variable {D : Type u} [SmallCategory D] {P : ObjectProperty (nerve D).HomotopyCategory} {a d : D}

variable (P) in
/-- The arrow `e : a ⟶ d` is a terminal object of the category of arrows to `d` from objects with
the property `P`. -/
structure IsTerminalArrow (e : a ⟶ d) : Prop where
  /-- The source has the property `P`. -/
  prop : objectsOf P a
  /-- Every arrow from an object with the property `P` factors uniquely through `e`. -/
  existsUnique : ∀ (x : D) (_ : objectsOf P x) (f : x ⟶ d), ∃! g : x ⟶ a, g ≫ e = f

private def arrowFunctor (ha : objectsOf P a) (e : a ⟶ d) :
    Pt.{u} ⥤ CostructuredArrow (objectsOf P).ι d :=
  (Functor.const _).obj (.mk (S := (objectsOf P).ι) (Y := (⟨a, ha⟩ : (objectsOf P).FullSubcategory))
    (show (objectsOf P).ι.obj ⟨a, ha⟩ ⟶ d from e))

/-- Two edges of a nerve with the same endpoints agree if there is only one arrow between them. -/
private theorem edge_eq_nerveEdge {a b : D} [Subsingleton (a ⟶ b)] (f : a ⟶ b)
    {k : (Δ[1] : SSet.{u}) ⟶ nerve D} (h₁ : stdSimplex.δ 1 ≫ k = SSet.const (nerveVertex a))
    (h₀ : stdSimplex.δ 0 ≫ k = SSet.const (nerveVertex b)) : k = nerveEdge f := by
  obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv k)
  obtain rfl : k = nerveEdge g := (Equiv.symm_apply_eq _).2 hg.symm |>.symm
  rw [Quasicategory.δ_one_nerveEdge] at h₁
  rw [Quasicategory.δ_zero_nerveEdge] at h₀
  obtain rfl : x = a := congrArg nerveEquiv (Quasicategory.const_vertex_injective h₁)
  obtain rfl : y = b := congrArg nerveEquiv (Quasicategory.const_vertex_injective h₀)
  rw [Subsingleton.elim g f]

private noncomputable def arrowPoint (ha : objectsOf P a) (e : a ⟶ d) :
    (Δ[0] : SSet.{u}) ⟶ commaLink P (nerveVertex d) :=
  SSet.const (nerveVertex pt) ≫ toLink (arrowFunctor ha e)

private theorem isCofinal_arrowPoint {e : a ⟶ d} (he : IsTerminalArrow P e) :
    IsCofinal (arrowPoint he.prop e) := by
  refine (isCofinal_of_isIso (SSet.const (nerveVertex pt) : (Δ[0] : SSet.{u}) ⟶ nerve Pt.{u})).comp
    (isCofinal_toLink ((isCofinal_nerveMap_iff _).2 fun X ↦ ?_))
  obtain ⟨⟨x, hx⟩, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨g, hg, hu⟩ := he.existsUnique x hx f
  refine isWeaklyContractible_nerve_of_isInitial
    (c := StructuredArrow.mk (Y := pt) (CostructuredArrow.homMk (ObjectProperty.homMk g) hg))
    (IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk (𝟙 _) ?_) fun Y m ↦ ?_)
  · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_)
    exact (Category.comp_id _).trans (hu _ (CostructuredArrow.w Y.hom)).symm
  · exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

private theorem map_arrowPoint (ha : objectsOf P a) (e : a ⟶ d) :
    simplicialJoinBifunctor.map (arrowPoint ha e ×ₘ 𝟙 Δ[0]) ≫
        linkEvaluation (fullSubcategory (nerve D) P).ι (SSet.yonedaEquiv.symm (nerveVertex d)) =
      (simplicialJoinStdIso 0 0).hom ≫ nerveEdge e := by
  let c : simplicialJoin Δ[0] Δ[0] ⟶ nerve (Join Pt.{u} Pt.{u}) :=
    simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ 𝟙 Δ[0]) ≫ joinPt Pt
  have h : simplicialJoinBifunctor.map (arrowPoint ha e ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (fullSubcategory (nerve D) P).ι (SSet.yonedaEquiv.symm (nerveVertex d)) =
        c ≫ nerveMap (joinFunctor (arrowFunctor ha e)) := by
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (toLink_evaluation (arrowFunctor ha e)))
    rw [← Category.assoc, ← Functor.map_comp]
    rfl
  have hc : c = (simplicialJoinStdIso 0 0).hom ≫
      nerveEdge (Join.edge pt pt : (Join.left pt : Join Pt.{u} Pt.{u}) ⟶ Join.right pt) := by
    rw [← Iso.inv_comp_eq]
    have hi (i : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ nerve (Join Pt.{u} Pt.{u})) :
        stdSimplex.δ 1 ≫ (simplicialJoinStdIso 0 0).inv ≫ i = simplicialJoinInl _ _ ≫ i ∧
        stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv ≫ i = simplicialJoinInr _ _ ≫ i := by
      rw [← simplicialJoinInl_stdSimplexZero_iso, ← simplicialJoinStdIso_zero_zero_inr]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, and_self]
    have : Subsingleton ((Join.left pt : Join Pt.{u} Pt.{u}) ⟶ Join.right pt) :=
      inferInstanceAs (Subsingleton PUnit)
    refine edge_eq_nerveEdge _ ((hi c).1.trans ?_) ((hi c).2.trans ?_)
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, inl_joinPt,
        SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, inr_joinPt]
      rfl
  rw [h, hc, Category.assoc, Quasicategory.nerveEdge_comp_nerveMap]
  rfl

variable {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S}

/-- The condition of a left Kan extension at `d` for a terminal arrow `e : a ⟶ d`. -/
theorem isRelativeColimitDiagram_inducedCommaCone_iff [InnerFibration q] {e : a ⟶ d}
    (he : IsTerminalArrow P e) (F : nerve D ⟶ X) :
    PointwiseKanExtension.IsRelativeColimitDiagram q (inducedCommaCone P F (nerveVertex d)) ↔
      IsCocartesianEdge q (nerveEdge e ≫ F) := by
  refine (isRelativeColimitDiagram_iff_relativeColimits q _).trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q
      (isCofinal_arrowPoint he) _).trans ?_)
  rw [← isRelativeColimitDiagram_iff_isCocartesianEdge]
  refine iff_of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram q) ?_)
  rw [← Category.assoc, map_arrowPoint, Category.assoc]

/-- Suppose that every object `d` has a terminal arrow `e d` from an object with the property `P`.
Then a diagram on the nerve is a left Kan extension from the objects with the property `P` relative
to `q` if and only if it sends the arrows `e d` to `q`-coCartesian edges. -/
theorem isPointwiseRelativeLeftKanExtension_iff_of_isTerminalArrow [InnerFibration q]
    {T : D → D} {e : ∀ d, T d ⟶ d} (he : ∀ d, IsTerminalArrow P (e d)) {F : nerve D ⟶ X}
    {G : nerve D ⟶ S} (hF : F ≫ q = G) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory (nerve D) P).ι ≫ F) q G F ↔
      ∀ d, IsCocartesianEdge q (nerveEdge (e d) ≫ F) := by
  refine ⟨fun h d ↦ (isRelativeColimitDiagram_inducedCommaCone_iff (he d) F).1 (h.pointwise _),
    fun h ↦ ⟨rfl, hF, fun x ↦ ?_⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d, nerveVertex d = x := ⟨nerveEquiv x, nerveEquiv.symm_apply_apply x⟩
  exact (isRelativeColimitDiagram_inducedCommaCone_iff (he d) F).2 (h d)

/-- If `q` is a coCartesian fibration and every object `d` has a terminal arrow from an object with
the property `P`, then diagrams on the objects with the property `P` have left Kan extensions
relative to `q`. -/
theorem exists_isPointwiseRelativeLeftKanExtension_of_isTerminalArrow
    (hq : IsCocartesianFibration q) {T : D → D} {e : ∀ d, T d ⟶ d}
    (he : ∀ d, IsTerminalArrow P (e d)) {F₀ : (fullSubcategory (nerve D) P : SSet.{u}) ⟶ X}
    {G : nerve D ⟶ S} (hF : F₀ ≫ q = (fullSubcategory (nerve D) P).ι ≫ G) :
    ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ q G F := by
  refine (exists_pointwiseRelativeLeftKanExtension_iff P F₀ q G
    hq.categoricalFibrations hF).2
      fun x ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, nerveVertex d = x := ⟨nerveEquiv x, nerveEquiv.symm_apply_apply x⟩
  let z := arrowPoint (he d).prop (e d)
  have hi : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
    stdSimplex.δ 1 := simplicialJoinInl_stdSimplexZero_iso
  have hz' : z ≫ linkProjection (fullSubcategory (nerve D) P).ι _ ≫ (fullSubcategory _ P).ι =
      stdSimplex.δ 1 ≫ nerveEdge (e d) := by
    rw [← hi, Category.assoc, ← map_arrowPoint (he d).prop,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      linkEvaluation_inl]
  have hz : (z ≫ linkProjection (fullSubcategory (nerve D) P).ι _ ≫ F₀) ≫ q =
      stdSimplex.δ 1 ≫ nerveEdge (e d) ≫ G := by
    rw [← Category.assoc (stdSimplex.δ 1), ← hz']
    simp only [Category.assoc, hF]
  obtain ⟨c, h₁, h₂, h₃⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).2
    (nerveEdge (e d) ≫ G) _ hz
  obtain ⟨k, hk, hk', hk''⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration q hq
    (isCofinal_arrowPoint (he d)) (linkProjection (fullSubcategory (nerve D) P).ι _ ≫ F₀)
    (inducedCommaCone P G (nerveVertex d)) (by
      rw [inducedCommaCone, ← Category.assoc, linkEvaluation_inl, Category.assoc, Category.assoc,
        hF]) ⟨(simplicialJoinStdIso 0 0).hom ≫ c, by rw [← Category.assoc, hi, h₁], by
      rw [Category.assoc, h₂, inducedCommaCone, ← Category.assoc, ← Category.assoc,
        map_arrowPoint], (isRelativeColimitDiagram_iff_isCocartesianEdge q c).2 h₃⟩
  exact ⟨k, hk, hk', (isRelativeColimitDiagram_iff_relativeColimits q _).2 hk''⟩

end HigherAlgebra.Nerve
