module

public import HigherAlgebra.Pointed.FiberSequences
public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherAlgebra.Recollements.Reflections
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.AdjunctionContractibility
import HigherAlgebra.Quasicategory.ColocalizingSquare
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.FractureSquare
import HigherAlgebra.Stable.FullSubcategory
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalColimitsClassification

/-!
# Extension by zero in a recollement

Let the quasicategory `C` be a recollement of the full subcategories on `P₀` and `P₁`, with left
adjoints `L₀` and `L₁` of the inclusions. Suppose that the full subcategory on `P₀` has an initial
object `z`. Then `L₁` has a left adjoint `J`, and `J` is fully faithful. For every object `x` there
is a pullback square

```
J (L₁ x) ---> x
|             |
v             v
z ---------> L₀ x
```

whose right edge is the unit of `L₀` and whose top edge is the counit of `J`:
`IsRecollementWith.exists_leftAdjoint_isPullbackSquare`.

Let `Q` be the class of the objects `x` for which `L₀ x` is initial. The mapping spaces from objects
of `Q` to objects of `P₀` are weakly contractible.

* The pullback `K x` of `x ⟶ L₀ x` along `z ⟶ L₀ x` belongs to `Q`, since `L₀` preserves pullbacks.
  So the inclusion of the full subcategory on `Q` has a right adjoint `K` with counit
  `κ : K x ⟶ x`.
* The functor `L₁` inverts `κ`, since it carries the bottom edge of the square to an edge between
  final objects.
* The functor `K` inverts the unit `v : x ⟶ L₁ x`. By the fracture square, `v` is the top edge of a
  pullback square whose lower objects belong to `P₀`, so composition with `v` is an equivalence on
  mapping spaces from objects of `Q`.

Therefore `K` and `L₁` restrict to inverse equivalences between the full subcategories on `P₁` and
`Q`, and `J` is the composite of the first of them with the inclusion of the second subcategory.

If `C` is pointed, then `P₀` contains a zero object, and the square above is a fiber sequence:
`IsRecollementWith.exists_leftAdjoint_isFiberSequence`.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory hiding rightMappingSpace
open HigherToposTheory.SliceClassification
open HigherToposTheory.StronglySaturatedClasses
open HigherAlgebra.Pointed (IsFiberSequence)
open HigherAlgebra.Quasicategory (IsColocalizing)
open LeanFormalizations.Quasicategories (IsInitial IsPointed IsZero rightMappingSpace)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C : SSet.{u}} [C.Quasicategory] {P₀ P₁ : ObjectProperty C.HomotopyCategory}
  {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

private theorem isInitial_of_iso {A : SSet.{u}} [A.Quasicategory] {x y : A _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) (hx : IsInitial A x) :
    IsInitial A y :=
  (SimplicialMap.isHInitial_iff_isInitial y).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1
      ((SimplicialMap.isHInitial_iff_isInitial x).2 hx))

omit [C.Quasicategory] in
/-- A functor that inverts the components of a transformation identifies its two ends. -/
private theorem areHomotopic_comp {A D : SSet.{u}} [D.Quasicategory] {F G : A ⟶ C}
    (H : SSet.Homotopy F G) (E : C ⟶ D) (h : ∀ x, IsIso (homMk ((homEdge H x).map E))) :
    AreHomotopic (F ≫ E) (G ≫ E) := by
  refine areHomotopic_of_homotopy (homotopyPostcomp E H) fun x ↦ ?_
  rw [homEdge_homotopyPostcomp]
  exact h x

/-- Let `K` be a right adjoint of the inclusion of the full subcategory on `Q` with counit `κ`, and
let `L₁` be a left adjoint of the inclusion of the full subcategory on `P₁` with unit `v`. If `K`
inverts `v` and `L₁` inverts `κ`, then `K` restricted to `P₁` is a fully faithful left adjoint of
`L₁`. -/
private theorem isQuasicategoryLeftAdjoint_ι_comp {Q : ObjectProperty C.HomotopyCategory}
    {K : C ⟶ (fullSubcategory C Q : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι)
    (hK : IsQuasicategoryLeftAdjoint (fullSubcategory C Q).ι K)
    (v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι)
    (κ : SSet.Homotopy (K ≫ (fullSubcategory C Q).ι) (𝟙 C))
    (hv : ∀ x, IsIso (homMk ((homEdge v x).map K)))
    (hκ : ∀ x, IsIso (homMk ((homEdge κ x).map L₁))) :
    IsQuasicategoryLeftAdjoint ((fullSubcategory C P₁).ι ≫ K ≫ (fullSubcategory C Q).ι) L₁ ∧
      SimplicialMap.IsFullyFaithful ((fullSubcategory C P₁).ι ≫ K ≫ (fullSubcategory C Q).ι) ∧
      AreHomotopic (L₁ ≫ (fullSubcategory C P₁).ι ≫ K ≫ (fullSubcategory C Q).ι)
        (K ≫ (fullSubcategory C Q).ι) := by
  let i₁ := (fullSubcategory C P₁).ι
  let j := (fullSubcategory C Q).ι
  have a₁ : AreHomotopic (L₁ ≫ i₁ ≫ K) K := by
    have := (areHomotopic_comp v K hv).symm
    rwa [Category.assoc, Category.id_comp] at this
  have a₂ : AreHomotopic (K ≫ j ≫ L₁) L₁ := by
    have := areHomotopic_comp κ L₁ hκ
    rwa [Category.assoc, Category.id_comp] at this
  have b₁ : AreHomotopic (j ≫ K) (𝟙 _) :=
    hK.isFullyFaithful_iff_areHomotopic_id.1 (isFullyFaithful_fullSubcategory_ι _)
  have b₂ : AreHomotopic (i₁ ≫ L₁) (𝟙 _) :=
    hL.isFullyFaithful_right_iff_areHomotopic_id.1 (isFullyFaithful_fullSubcategory_ι _)
  have c₁ : AreHomotopic ((i₁ ≫ K) ≫ j ≫ L₁) (𝟙 _) := by
    have := (a₂.comp_left i₁).trans b₂
    simpa only [Category.assoc] using this
  have c₂ : AreHomotopic ((j ≫ L₁) ≫ i₁ ≫ K) (𝟙 _) := by
    have := (a₁.comp_left j).trans b₁
    simpa only [Category.assoc] using this
  have hG : SSet.categoricalEquivalences (i₁ ≫ K) :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨j ≫ L₁, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 c₁,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 c₂⟩
  have hJ : IsQuasicategoryLeftAdjoint (i₁ ≫ K ≫ j) L₁ := by
    refine hK.of_categoricalEquivalences hG (SSet.categoricalEquivalences.of_isIso (𝟙 C)) ?_ ?_
    · rw [Category.comp_id, Category.assoc]
      exact AreHomotopic.refl _
    · rwa [Category.id_comp]
  exact ⟨hJ, hJ.isFullyFaithful_iff_areHomotopic_id.2 (by
    simpa only [Category.assoc] using c₁), by simpa only [Category.assoc] using a₁.comp_right j⟩

/-- The class of the objects that `L₀` carries to initial objects. -/
private abbrev Q (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) :
    ObjectProperty C.HomotopyCategory :=
  fun X ↦ IsInitial (fullSubcategory C P₀ : SSet.{u})
    (L₀.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv X))

private theorem isWeaklyContractible_of_isInitial (h : IsRecollementWith L₀ L₁) {x y : C _⦋0⦌}
    (hx : Q L₀ (SSet.HomotopyCategory.mk x)) (hy : P₀ (SSet.HomotopyCategory.mk y)) :
    IsWeaklyContractible (rightMappingSpace x y) :=
  (Quasicategory.isWeaklyContractible_rightMappingSpace_iff_of_isQuasicategoryLeftAdjoint
    h.isLeftAdjoint_left x ⟨y, (mem_fullSubcategory_obj_zero P₀ y).2 hy⟩).1
      ((isWeaklyContractible_iff_shared _).2
        (Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial hx _))

private theorem Q_of_iso {x y : C _⦋0⦌}
    (e : SSet.HomotopyCategory.mk (L₀.app (op ⦋0⦌) x) ≅
      SSet.HomotopyCategory.mk (L₀.app (op ⦋0⦌) y)) (hx : Q L₀ (SSet.HomotopyCategory.mk x)) :
    Q L₀ (SSet.HomotopyCategory.mk y) :=
  isInitial_of_iso e hx

omit [C.Quasicategory] in
private theorem isIso_homMk_map_of_isEquivalenceEdge {D : SSet.{u}} [D.Quasicategory] (F : C ⟶ D)
    {x y : C _⦋0⦌} (e : Edge x y) {k : (Δ[1] : SSet.{u}) ⟶ C}
    (hk : SSet.yonedaEquiv.symm e.edge = k) (h : IsEquivalenceEdge (k ≫ F)) :
    IsIso (homMk (e.map F)) := by
  subst hk
  rw [← Quasicategories.yonedaEquiv_symm_edge_map] at h
  exact (Quasicategories.Represents.isEquivalenceEdge_iff ⟨e.map F, rfl, rfl⟩).1 h

/-- The pullback of the unit of `L₀` along the map from an initial object of the full subcategory on
`P₀`. -/
private theorem exists_isPullbackSquare (h : IsRecollementWith L₀ L₁)
    {z : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌}
    (hz : IsInitial (fullSubcategory C P₀ : SSet.{u}) z)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit) (x : C _⦋0⦌) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧
      squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge u x).edge ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z.val ∧
      Q L₀ (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  have := h.isClosedUnderIsomorphisms_left
  obtain ⟨g, hg₁, hg₀⟩ := hz.exists_hom (L₀.app (op ⦋0⦌) x)
  obtain ⟨w, xa, xb, σ, hσ, hs⟩ := exists_isPullbackSquare_isSquareWithSides
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op h.admitsFiniteLimits)
    (homEdge u x) ((Edge.mk g hg₁ hg₀).map (fullSubcategory C P₀).ι)
  obtain rfl : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = w :=
    (ConcreteCategory.congr_hom (congr_app hs.left.symm (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero xa)
  refine ⟨σ, hσ, hs.bottom.symm, (ConcreteCategory.congr_hom (congr_app hs.right.symm (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _), ?_⟩
  have h₁ := (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _
    ((congrArg (fun k ↦ IsEquivalenceEdge (k ≫ L₀)) hs.bottom).mp
      (Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu x))).1
    (h.isPullbackSquare_comp_left hσ)
  have h₂ : IsIso (homMk (xb.map L₀)) := isIso_homMk_map_of_isEquivalenceEdge L₀ xb hs.top h₁
  obtain ⟨i⟩ := Localization.nonempty_iso_of_isQuasicategoryLeftAdjoint h.isLeftAdjoint_left
    (Quasicategory.prop_fullSubcategory z)
  let φ := (isFullyFaithful_fullSubcategory_ι P₀).ordinary.some
  let i' : SSet.HomotopyCategory.mk z ≅
      SSet.HomotopyCategory.mk (L₀.app (op ⦋0⦌) z.val) := φ.preimageIso i
  exact Q_of_iso (asIso (homMk (xb.map L₀))).symm (isInitial_of_iso i' hz)

omit [C.Quasicategory] in
private theorem prop_vertex_of_squareRightEdge_eq
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} {x : C _⦋0⦌}
    {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (e : squareRightEdge τ = SSet.yonedaEquiv.symm (homEdge u x).edge) :
    P₀ (SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  have : τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = _ :=
    (ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (Quasicategories.edge_app_one _)
  exact this ▸ Quasicategory.prop_fullSubcategory (L₀.app _ x)

/-- The right adjoint `K` of the inclusion of the full subcategory on `Q`, with its counit. -/
private theorem exists_coreflection (h : IsRecollementWith L₀ L₁)
    {z : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌}
    (hz : IsInitial (fullSubcategory C P₀ : SSet.{u}) z)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit) :
    ∃ (K : C ⟶ (fullSubcategory C (Q L₀) : SSet.{u}))
      (κ : SSet.Homotopy (K ≫ (fullSubcategory C (Q L₀)).ι) (𝟙 C)),
      IsQuasicategoryLeftAdjoint (fullSubcategory C (Q L₀)).ι K ∧
      ∀ x, IsColocalizing (Q L₀) (homEdge κ x) ∧
        ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧
          σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z.val ∧
          squareTopEdge σ = SSet.yonedaEquiv.symm (homEdge κ x).edge ∧
          squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge u x).edge := by
  choose σ hσ e₁ e₂ e₃ using exists_isPullbackSquare h hz hu
  obtain ⟨K, κ, hK, hκ⟩ := Quasicategory.exists_rightAdjoint_of_isPullbackSquare (P := Q L₀)
    h.admitsPullbacks σ hσ
    (fun x ↦ (ConcreteCategory.congr_hom (congr_app (e₁ x) (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _)) e₃
    (fun x w hw ↦ isWeaklyContractible_of_isInitial h hw
      (e₂ x ▸ Quasicategory.prop_fullSubcategory z))
    fun x w hw ↦ isWeaklyContractible_of_isInitial h hw (prop_vertex_of_squareRightEdge_eq (e₁ x))
  refine ⟨K, κ, hK, fun x ↦ ⟨(hκ x).1, ?_⟩⟩
  obtain ⟨τ, hτ, ht, hr, hb⟩ := (hκ x).2
  exact ⟨τ, hτ, (ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (e₂ x), ht, hr.trans (e₁ x)⟩

/-- The functor `K` inverts the unit of `L₁`. -/
private theorem isIso_homMk_unit_map (h : IsRecollementWith L₀ L₁)
    {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit)
    {K : C ⟶ (fullSubcategory C (Q L₀) : SSet.{u})}
    (κ : SSet.Homotopy (K ≫ (fullSubcategory C (Q L₀)).ι) (𝟙 C))
    (hκ : ∀ x, IsColocalizing (Q L₀) (homEdge κ x)) (x : C _⦋0⦌) :
    IsIso (homMk ((homEdge v x).map K)) := by
  obtain ⟨u, hu⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_left
  have h₀ : P₀ (SSet.HomotopyCategory.mk
      ((fractureSquare u v x).app (op ⦋0⦌) (squareShapeVertex 0 1))) := by
    have : (fractureSquare u v x).app (op ⦋0⦌) (squareShapeVertex 0 1) = _ :=
      ConcreteCategory.congr_hom (congr_app (squareBottomEdge_fractureSquare u v x) (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)
    exact this ▸ Quasicategory.prop_fullSubcategory (L₀.app _ _)
  have h₁ : IsColocalizing (Q L₀) (homEdge v x) :=
    (h.isPullbackSquare_fractureSquare hu hv x).isColocalizing h.admitsPullbacks
      (fun w hw ↦ isWeaklyContractible_of_isInitial h hw h₀)
      (fun w hw ↦ isWeaklyContractible_of_isInitial h hw
        (prop_vertex_of_squareRightEdge_eq (squareRightEdge_fractureSquare u v x)))
      (squareTopEdge_fractureSquare u v x).symm
  exact isIso_homMk_of_fullSubcategory_ι ⟨Q L₀, rfl⟩ _ (h₁.isIso_homMk_map κ hκ)

/-- The functor `L₁` inverts every edge that is the top edge of a pullback square whose lower
vertices belong to `P₀`. -/
private theorem isIso_homMk_map_of_isPullbackSquare (h : IsRecollementWith L₀ L₁)
    {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hτ : IsPullbackSquare τ) {x y : C _⦋0⦌} (e : Edge x y)
    (ht : squareTopEdge τ = SSet.yonedaEquiv.symm e.edge)
    (h₀ : P₀ (SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁ : P₀ (SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsIso (homMk (e.map L₁)) := by
  obtain ⟨_, _, _, b, hs⟩ := Limits.exists_isSquareWithSides τ
  refine isIso_homMk_map_of_isEquivalenceEdge L₁ _ ht.symm
    ((isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ ?_).1 (h.isPullbackSquare_comp_right hτ))
  exact (congrArg (fun k ↦ IsEquivalenceEdge (k ≫ L₁)) hs.right).mp
    (h.isEquivalenceEdge_comp_right_of_isFinal b (h.isFinal_of_prop _ h₀) (h.isFinal_of_prop _ h₁))

/-- A recollement of a pointed quasicategory has a zero object of `C` in the class `P₀`. It is also
a zero object of the full subcategory. -/
theorem IsRecollementWith.exists_isZero (h : IsRecollementWith L₀ L₁) (hC : IsPointed C) :
    ∃ z : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌, IsZero C z.val ∧
      IsZero (fullSubcategory C P₀ : SSet.{u}) z := by
  have := h.isClosedUnderIsomorphisms_left
  obtain ⟨z, hz⟩ := hC
  have hz' := (Localization.isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint
    h.isLeftAdjoint_left).prop_of_isFinal hz.2
  exact ⟨⟨z, (mem_fullSubcategory_obj_zero P₀ z).2 hz'⟩, hz,
    Stable.isZero_of_isZero_fullSubcategory_ι hz⟩

/-- Let the full subcategory on `P₀` in a recollement have an initial object `z`. Then `L₁` has a
fully faithful left adjoint `J`. Its counit `δ` consists of edges that are colocalizing for the
objects in the essential image of `J`. For every object `x` there is a pullback square with the
vertices `J (L₁ x)`, `x`, `z` and `L₀ x`, whose top edge is the component of `δ` and whose right
edge is the component of the unit `u` of `L₀`. -/
theorem IsRecollementWith.exists_leftAdjoint_isPullbackSquare (h : IsRecollementWith L₀ L₁)
    {z : (fullSubcategory C P₀ : SSet.{u}) _⦋0⦌}
    (hz : IsInitial (fullSubcategory C P₀ : SSet.{u}) z)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit) :
    ∃ (J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C) (δ : SSet.Homotopy (L₁ ≫ J) (𝟙 C)),
      IsQuasicategoryLeftAdjoint J L₁ ∧ SimplicialMap.IsFullyFaithful J ∧
      ∀ x, IsColocalizing (essentialImageProperty J) (homEdge δ x) ∧
        ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ∧
          σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z.val ∧
          squareTopEdge σ = SSet.yonedaEquiv.symm (homEdge δ x).edge ∧
          squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge u x).edge := by
  obtain ⟨v, hv⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
  obtain ⟨K, κ, hK, hκ⟩ := exists_coreflection h hz hu
  choose hκ τ hτ e₀ ht hr using hκ
  obtain ⟨hJ, hJ', a⟩ := isQuasicategoryLeftAdjoint_ι_comp h.isLeftAdjoint_right hK v κ
    (isIso_homMk_unit_map h hv κ hκ) fun x ↦ isIso_homMk_map_of_isPullbackSquare h (hτ x) _ (ht x)
      (e₀ x ▸ Quasicategory.prop_fullSubcategory z) (prop_vertex_of_squareRightEdge_eq (hr x))
  obtain ⟨β, hβ⟩ := a.exists_homotopy
  obtain ⟨δ, hδ⟩ := exists_homotopy_comp β κ
  have hδ' (x) : IsColocalizing (Q L₀) (homEdge δ x) :=
    have : IsIso (homMk (homEdge β x)) := hβ x
    ((hκ x).comp_iff (hδ x)).1 (Quasicategory.isColocalizing_of_isIso_homMk _)
  refine ⟨_, δ, hJ, hJ', fun x ↦ ⟨fun w hw ↦ hδ' x w ?_, ?_⟩⟩
  · obtain ⟨y, ⟨i⟩⟩ := hw
    induction y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact Q_of_iso ((SSet.mapHomotopyCategory L₀).mapIso i)
      (Quasicategory.prop_fullSubcategory (K.app _ y.val))
  · obtain ⟨τ', hτ', ht', hr', hb'⟩ := (hκ x).exists_isPullbackSquare (hτ x) (ht x).symm (hδ' x)
      (Quasicategory.prop_fullSubcategory (K.app _ x))
      (Quasicategory.prop_fullSubcategory (K.app _ (L₁.app _ x).val))
    exact ⟨τ', hτ', (ConcreteCategory.congr_hom (congr_app hb' (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (e₀ x), ht', hr'.trans (hr x)⟩

/-- Suppose that the full subcategory on `P₀` in a recollement has an initial object. Then `L₁` has
a left adjoint, and every left adjoint of `L₁` is fully faithful. -/
theorem IsRecollementWith.exists_leftAdjoint_and_isFullyFaithful (h : IsRecollementWith L₀ L₁)
    (hz : ∃ z, IsInitial (fullSubcategory C P₀ : SSet.{u}) z) :
    (∃ J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint J L₁) ∧
      ∀ J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C, IsQuasicategoryLeftAdjoint J L₁ →
        SimplicialMap.IsFullyFaithful J := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨u, hu⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_left
  obtain ⟨J, -, hJ, hJ', -⟩ := h.exists_leftAdjoint_isPullbackSquare hz hu
  exact ⟨⟨J, hJ⟩, fun J' h' ↦ hJ'.of_areHomotopic (hJ.areHomotopic_leftAdjoint_of_universe h')⟩

/-- Let `C` be a recollement that is pointed. There is a transformation `δ` from the composite of
`L₁` with a fully faithful left adjoint `J` of `L₁` to the identity. For every object `x` there is a
fiber sequence `J (L₁ x) ⟶ x ⟶ L₀ x` whose maps are components of `δ` and of the unit of `L₀`. -/
theorem IsRecollementWith.exists_leftAdjoint_isFiberSequence (h : IsRecollementWith L₀ L₁)
    (hC : IsPointed C) {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι}
    (hu : u.IsUnit) :
    ∃ (J : (fullSubcategory C P₁ : SSet.{u}) ⟶ C) (δ : SSet.Homotopy (L₁ ≫ J) (𝟙 C)),
      IsQuasicategoryLeftAdjoint J L₁ ∧ SimplicialMap.IsFullyFaithful J ∧
      ∀ x, IsColocalizing (essentialImageProperty J) (homEdge δ x) ∧
        ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ ∧
          squareTopEdge σ = SSet.yonedaEquiv.symm (homEdge δ x).edge ∧
          squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge u x).edge := by
  obtain ⟨z, hz, hz'⟩ := h.exists_isZero hC
  obtain ⟨J, δ, hJ, hJ', hδ⟩ := h.exists_leftAdjoint_isPullbackSquare hz'.1 hu
  refine ⟨J, δ, hJ, hJ', fun x ↦ ⟨(hδ x).1, ?_⟩⟩
  obtain ⟨σ, hσ, e, ht, hr⟩ := (hδ x).2
  exact ⟨σ, ⟨e ▸ hz, hσ⟩, ht, hr⟩

end HigherAlgebra.Recollements
