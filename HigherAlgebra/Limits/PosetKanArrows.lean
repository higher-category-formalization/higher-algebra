module

public import HigherAlgebra.Limits.PosetDiagrams
public import HigherAlgebra.Limits.TransformationsOnSieves
public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.PrecompositionFamilies
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
-- Reuse the private lemma `exists_extension_right`: homotopies extend into a right Kan extension.
import all HigherAlgebra.Limits.TransformationsOnSieves

/-!
# Arrows between Kan extensions of diagrams on partially ordered sets

Let `P` be a partially ordered set with a subset given by a predicate `Q`. A diagram on `P` is a
right Kan extension of its restriction to the subset exactly when its value at each `a` is the limit
over the elements of the subset above `a` (`isPointwiseRightKan_iff_isLimitOver`).

We extend arrows of diagrams from subsets of `P` to `P`. An arrow extends if its target is a right
Kan extension from the subset. It also extends from a lower set `R` contained in `Q` if its source
is a left Kan extension from `Q` and the values of its target are final on `Q` outside of `R`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Quasicategories
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsFinal simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {P : Type u} [PartialOrder P] {C : SSet.{u}}

/-- A predicate on a partially ordered set, as a property of the objects of its nerve. -/
abbrev vertexProperty (Q : P → Prop) : ObjectProperty (nerve P).HomotopyCategory :=
  fun x ↦ Q (nerveEquiv (SSet.HomotopyCategory.objEquiv x))

private theorem isFullInclusion_of_le_iff {A : Type u} [PartialOrder A] {j : A → P}
    (hj : Monotone j) (hj' : ∀ {a b}, j a ≤ j b → a ≤ b) {Q : P → Prop}
    (h : ∀ x, Q x ↔ ∃ a, j a = x) : IsFullInclusion hj.functor (vertexProperty Q) where
  full := ⟨fun f ↦ ⟨homOfLE (hj' (leOfHom f)), Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  injective _ _ h := le_antisymm (hj' (le_of_eq h)) (hj' (le_of_eq h.symm))
  property_iff := h

/-- The inclusion of a subset of a partially ordered set. -/
private theorem isFullInclusion_subset (Q : P → Prop) :
    IsFullInclusion (Subtype.mono_coe Q).functor (vertexProperty Q) :=
  isFullInclusion_of_le_iff (Subtype.mono_coe Q) (fun h ↦ h) fun x ↦ ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by
    rintro ⟨a, rfl⟩
    exact a.2⟩

variable [C.Quasicategory]

/-- A diagram on a partially ordered set is a right Kan extension of its restriction to the subset
given by `Q` exactly when its value at each `a` is the limit over the elements `x` with `a ≤ x` and
`Q x`. -/
theorem isPointwiseRightKan_iff_isLimitOver (Q : P → Prop) (X : nerve P ⟶ C) :
    IsPointwiseRightKan (vertexProperty Q) X ↔ ∀ a, IsLimitOver (fun x ↦ a ≤ x ∧ Q x) a X := by
  refine (nerveVertex_surjective.forall).trans (forall_congr' fun a ↦ ?_)
  have hR : ∀ x : P, a ≤ x ∧ Q x → a ≤ x := fun _ h ↦ h.1
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone hR
  rw [isLimitOver_iff_of_cone hR hl hr]
  exact isLimitDiagram_inducedRightCommaCone_iff (𝟭 P) (w := a)
    (i := (Subtype.mono_coe fun x : P ↦ a ≤ x ∧ Q x).functor) (fun x ↦ homOfLE x.2.1)
    (P := vertexProperty Q) (fun x ↦ x.2.2)
    (fun d f hd ↦ ⟨⟨d, leOfHom f, hd⟩, 𝟙 _, rfl, fun b g' _ ↦ ⟨homOfLE (leOfHom g'), rfl⟩⟩) hl hr X

omit [C.Quasicategory] in
private theorem curry_comp_pre {A B : SSet.{u}} (j : A ⟶ B) (h : B ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    curry h ≫ (pre j).app C = curry (j ▷ (Δ[1] : SSet.{u}) ≫ h) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pre_app, uncurry_curry]

/-- An arrow of diagrams on a subset extends to an arrow from `F` to `G` if `G` is a right Kan
extension from the subset. -/
theorem exists_isArrow_of_isPointwiseRightKan {Q : P → Prop} {F G : nerve P ⟶ C}
    (hG : IsPointwiseRightKan (vertexProperty Q) G)
    {f₀ : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve {x : P // Q x})).obj C}
    (h₀ : IsArrow f₀ (functionSpaceVertexEquiv _ C (subsetInclusion Q ≫ F))
      (functionSpaceVertexEquiv _ C (subsetInclusion Q ≫ G))) :
    ∃ f, IsArrow f (functionSpaceVertexEquiv _ C F) (functionSpaceVertexEquiv _ C G) ∧
      f ≫ (pre (subsetInclusion Q)).app C = f₀ := by
  obtain ⟨e, -, he⟩ := (isFullInclusion_subset Q).exists_iso_fullSubcategory
  rw [isArrow_functionSpaceVertexEquiv_iff] at h₀
  have he' (F : nerve P ⟶ C) : e.inv ≫ subsetInclusion Q ≫ F =
      (fullSubcategory (nerve P) (vertexProperty Q)).ι ≫ F := by
    rw [← Category.assoc]
    exact congrArg (· ≫ F) ((Iso.inv_comp_eq e).2 he.symm)
  let H₀ : SSet.Homotopy ((fullSubcategory (nerve P) (vertexProperty Q)).ι ≫ F)
      ((fullSubcategory (nerve P) (vertexProperty Q)).ι ≫ G) :=
    simplicialHomotopyOfCylinder (e.inv ▷ (Δ[1] : SSet.{u}) ≫ uncurry f₀)
      ((congrArg (e.inv ≫ ·) h₀.1).trans (he' F)) ((congrArg (e.inv ≫ ·) h₀.2).trans (he' G))
  obtain ⟨H, hH⟩ := exists_extension_right hG H₀
  refine ⟨curry H.h, ?_, ?_⟩
  · rw [isArrow_functionSpaceVertexEquiv_iff, uncurry_curry]
    exact ⟨H.h₀, H.h₁⟩
  · have h : subsetInclusion Q ▷ (Δ[1] : SSet.{u}) ≫ H.h =
        e.hom ▷ _ ≫ e.inv ▷ _ ≫ uncurry f₀ := by
      refine (congrArg (· ▷ (Δ[1] : SSet.{u}) ≫ H.h) he.symm).trans ?_
      refine (congrArg (· ≫ H.h) (comp_whiskerRight _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (e.hom ▷ (Δ[1] : SSet.{u}) ≫ ·) hH
    rw [curry_comp_pre, h, ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight,
      Category.id_comp, curry_uncurry]

/-- Let `R` be a lower set in the subset given by `Q`. An arrow of diagrams on `R` extends to an
arrow from `F` to `G` if `F` is a left Kan extension from `Q` and the values of `G` on `Q` outside
of `R` are final. -/
theorem exists_isArrow_of_isFinal {Q R : P → Prop} (hRQ : ∀ x, R x → Q x)
    (hR : ∀ x y, x ≤ y → Q x → R y → R x) {F G : nerve P ⟶ C}
    (hF : IsPointwiseLeftKan (vertexProperty Q) F)
    (hG : ∀ x, Q x → ¬ R x → IsFinal C (G.app _ (nerveVertex x)))
    {f₀ : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve {x : P // R x})).obj C}
    (h₀ : IsArrow f₀ (functionSpaceVertexEquiv _ C (subsetInclusion R ≫ F))
      (functionSpaceVertexEquiv _ C (subsetInclusion R ≫ G))) :
    ∃ f, IsArrow f (functionSpaceVertexEquiv _ C F) (functionSpaceVertexEquiv _ C G) ∧
      f ≫ (pre (subsetInclusion R)).app C = f₀ := by
  let k : {x : P // R x} → {x : P // Q x} := fun x ↦ ⟨x, hRQ x x.2⟩
  have hk : Monotone k := fun _ _ h ↦ h
  have hk' : IsFullInclusion hk.functor (vertexProperty fun x : {x : P // Q x} ↦ R x) :=
    isFullInclusion_of_le_iff hk (fun h ↦ h) fun x ↦ ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by
      rintro ⟨a, rfl⟩
      exact a.2⟩
  rw [isArrow_functionSpaceVertexEquiv_iff] at h₀
  obtain ⟨H, hH⟩ := (isFullInclusion_subset Q).exists_homotopy_of_isFinal hF hk'
    (fun {a b} f h ↦ hR a b (leOfHom f) a.2 h) (fun a ha ↦ hG a a.2 ha)
    (simplicialHomotopyOfCylinder (uncurry f₀) h₀.1 h₀.2)
  refine ⟨curry H.h, ?_, ?_⟩
  · rw [isArrow_functionSpaceVertexEquiv_iff, uncurry_curry]
    exact ⟨H.h₀, H.h₁⟩
  · rw [curry_comp_pre]
    exact (congrArg curry hH).trans (curry_uncurry f₀)

/-- The restriction of an arrow of diagrams to the subset given by `Q` is an equivalence if its
values on the subset are equivalences. -/
theorem isEquivalenceEdge_comp_pre {Q : P → Prop} {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve P)).obj C}
    (hf : ∀ x, Q x → IsEquivalenceEdge (f ≫ evalAtVertex (nerveVertex x) C)) :
    IsEquivalenceEdge (f ≫ (pre (fullSubcategory (nerve P) (vertexProperty Q)).ι).app C) := by
  rw [isEquivalenceEdge_iff_pointwise]
  rintro ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := nerveVertex_surjective x
  rw [← comp_evalAtVertex, Category.assoc, SliceClassification.pre_evaluation]
  exact hf x ((mem_fullSubcategory_obj_zero _ _).1 hx)

/-- Let `F` and `G` be left Kan extensions from the subset given by `Q`. An arrow from `F` to `G` is
an equivalence if its values on the subset are equivalences. -/
theorem isEquivalenceEdge_of_isPointwiseLeftKan {Q : P → Prop} {F G : nerve P ⟶ C}
    (hF : IsPointwiseLeftKan (vertexProperty Q) F) (hG : IsPointwiseLeftKan (vertexProperty Q) G)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve P)).obj C}
    (h : IsArrow f (functionSpaceVertexEquiv _ C F) (functionSpaceVertexEquiv _ C G))
    (hf : ∀ x, Q x → IsEquivalenceEdge (f ≫ evalAtVertex (nerveVertex x) C)) :
    IsEquivalenceEdge f := by
  obtain ⟨e, rfl⟩ := h.exists_edge
  let Φ := mapHomotopyCategory ((pre (fullSubcategory (nerve P) (vertexProperty Q)).ι).app C)
  have hΦ : IsIso (Φ.map (homMk e)) := by
    change IsIso (homMk (e.map _))
    rw [← isEquivalenceEdge_edge_iff, yonedaEquiv_symm_edge_map]
    exact isEquivalenceEdge_comp_pre hf
  rw [isEquivalenceEdge_edge_iff]
  have bij := fun {F G : nerve P ⟶ C} (hF : IsPointwiseLeftKan (vertexProperty Q) F) ↦
    CompactGlobalSectionsMate.bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan _ _ G hF
  obtain ⟨g, hg⟩ := (bij hG).2 (inv (Φ.map (homMk e)))
  change Φ.map g = _ at hg
  refine ⟨g, (bij hF).1 ?_, (bij hG).1 ?_⟩
  · change Φ.map (homMk e ≫ g) = Φ.map (𝟙 _)
    rw [Φ.map_comp, hg, IsIso.hom_inv_id, Φ.map_id]
  · change Φ.map (g ≫ homMk e) = Φ.map (𝟙 _)
    rw [Φ.map_comp, hg, IsIso.inv_hom_id, Φ.map_id]

/-- If `C` has finite colimits and the subset given by `Q` is finite, then every diagram `F` agrees
on the subset with a diagram that is a left Kan extension from the subset. -/
theorem exists_isPointwiseLeftKan_of_finite {Q : P → Prop} [Finite {x : P // Q x}]
    (hC : AdmitsFiniteColimits C) (F : nerve P ⟶ C) :
    ∃ G : nerve P ⟶ C, subsetInclusion Q ≫ G = subsetInclusion Q ≫ F ∧
      IsPointwiseLeftKan (vertexProperty Q) G := by
  refine (isFullInclusion_subset Q).exists_isPointwiseLeftKan _ fun d _ ↦ ?_
  let i : {x : {x : P // Q x} // x.1 ≤ d} → {x : P // Q x} := Subtype.val
  have hi : Monotone i := Subtype.mono_coe _
  let L : {x : {x : P // Q x} // x.1 ≤ d} ⥤
      CostructuredArrow (Subtype.mono_coe Q).functor d :=
    { obj x := .mk (Y := x.1) (homOfLE x.2)
      map f := CostructuredArrow.homMk f (Subsingleton.elim _ _) }
  have : (nerve {x : {x : P // Q x} // x.1 ≤ d}).Finite := FinitePosetAttachment.nerveFin
  obtain ⟨q, hq, hc⟩ := hC (nerve {x : {x : P // Q x} // x.1 ≤ d})
    (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ subsetInclusion Q ≫ F)
  refine ⟨_, _, L, fun x hx f ↦ ⟨⟨⟨x, hx⟩, leOfHom f⟩, 𝟙 _, Subsingleton.elim _ _,
    fun t g _ ↦ ⟨homOfLE (leOfHom g), Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩,
    q, hq, hc⟩

end HigherAlgebra.Limits
