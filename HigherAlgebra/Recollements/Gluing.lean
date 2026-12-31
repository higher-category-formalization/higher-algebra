module

public import HigherAlgebra.Quasicategory.ArrowTargetPullback
public import HigherAlgebra.Recollements.Reflections
import HigherAlgebra.Limits.PullbackSquareFamilies
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Localization.UnitFamilies
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.FullSubcategoryLift
import HigherAlgebra.Recollements.FractureSquare
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.UniversalColimitsClassification

/-!
# Gluing the two parts of a recollement

Let `C` be a recollement of the full subcategories on the classes `P₀` and `P₁`, with the
reflections `L₀` and `L₁`. An object `x` of `C` is the pullback of the cospan
`L₀ x ⟶ L₀ L₁ x ⟵ L₁ x`. The first arrow is the image under `L₀` of the unit of `L₁`, and the second
arrow is the unit of `L₀` at `L₁ x`. We show that `C` is equivalent to the quasicategory of such
cospans: `IsRecollementWith.categoricalEquivalences_gluingFunctor`.

An arrow `b ⟶ c` from an object of `P₁` to an object of `P₀` that `L₀` inverts is called a gluing
arrow here. A gluing arrow agrees with the unit of `L₀` at its source. So the gluing arrows form a
quasicategory that is equivalent to the full subcategory on `P₁`:
`categoricalEquivalences_gluingUnit`. The cospans above are the pairs of a gluing arrow `b ⟶ c` and
an arrow `a ⟶ c` of the full subcategory on `P₀`. They form the quasicategory
`arrowTargetPullback (gluingTarget P₁ L₀)`, and the gluing functor sends `x` to its cospan.

The gluing arrows occur instead of their sources for the following reason. The target of a gluing
arrow is a strict function of the arrow, and this makes the gluing functor strict in both parts.

The inverse functor sends a cospan to its pullback. One composite is the identity up to homotopy,
since the fracture square of `x` is a pullback square. For the other composite let `S` be the family
of the pullback squares of the cospans. The functor `L₁` inverts their upper edges, and `L₀`
inverts their vertical edges. Hence `S` is homotopic to the family of the fracture squares of its
corners. The restriction of the homotopy to the lower and the right edges is the homotopy that we
need.
-/

public noncomputable section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement (rcurry rcurry_runcurry runcurry
  runcurry_comp_left runcurry_rcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.SplitUniverseQuillen (intervalEdge_map)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherAlgebra.Quasicategory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C K : SSet.{u}} {P₀ P₁ : ObjectProperty C.HomotopyCategory}
  {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

/-- The arrows from an object of `P₁` to an object of `P₀` that `L₀` inverts. If `L₀` is a
reflection, then these are the components of its unit at the objects of `P₁`, up to equivalence. -/
@[expose] def gluingArrows (P₁ : ObjectProperty C.HomotopyCategory)
    (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory := fun x ↦
  let f := (SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv x)
  P₁ (mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))) ∧
    P₀ (mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) ∧ IsEquivalenceEdge (f ≫ L₀)

/-- The quasicategory of the arrows from an object of `P₁` to an object of `P₀` that `L₀` inverts.
-/
abbrev GluingArrows (P₁ : ObjectProperty C.HomotopyCategory)
    (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) : SSet.{u} :=
  fullSubcategory _ (gluingArrows P₁ L₀)

/-- The arrows of a cylinder are gluing arrows exactly when they start in `P₁`, end in `P₀` and are
inverted by `L₀`. -/
private theorem gluingArrows_iff (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (k : K _⦋0⦌) :
    gluingArrows P₁ L₀ (mk ((rcurry H).app (op ⦋0⦌) k)) ↔
      P₁ (mk ((SSet.ι₀ ≫ H).app (op ⦋0⦌) k)) ∧ P₀ (mk ((SSet.ι₁ ≫ H).app (op ⦋0⦌) k)) ∧
        IsEquivalenceEdge (intervalEdge k ≫ H ≫ L₀) := by
  have h : (SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv
      (mk ((rcurry H).app (op ⦋0⦌) k))) = intervalEdge k ≫ H :=
    rcurry_app H k
  dsimp only [gluingArrows]
  rw [h, Category.assoc, app_intervalEdge, app_intervalEdge]
  rfl

/-- A map to a full subcategory from its values. -/
private theorem exists_lift {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory) (g : K ⟶ X)
    (h : ∀ k : K _⦋0⦌, P (mk (g.app (op ⦋0⦌) k))) :
    ∃ f : K ⟶ (fullSubcategory X P : SSet.{u}), f ≫ (fullSubcategory X P).ι = g :=
  ((existsUnique_comp_fullSubcategory_ι_iff P g).2 h).exists

/-- The family of arrows of the inclusion of the gluing arrows. -/
private theorem gluingArrows_app (m : K ⟶ GluingArrows P₁ L₀) (k : K _⦋0⦌) :
    P₁ (mk ((m ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫ arrowEndpoint C 0).app (op ⦋0⦌) k)) ∧
      P₀ (mk ((m ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫
        arrowEndpoint C 1).app (op ⦋0⦌) k)) ∧
      IsEquivalenceEdge (intervalEdge k ≫
        runcurry (m ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι) ≫ L₀) := by
  have := (gluingArrows_iff (runcurry (m ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι)) k).1
    (by rw [rcurry_runcurry]; exact prop_fullSubcategory (m.app (op ⦋0⦌) k))
  rwa [ι₀_runcurry, ι₁_runcurry, Category.assoc, Category.assoc] at this

private theorem exists_gluingTarget : ∃ G : GluingArrows P₁ L₀ ⟶ (fullSubcategory C P₀ : SSet.{u}),
    G ≫ (fullSubcategory C P₀).ι =
      (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫ arrowEndpoint C 1 :=
  exists_lift _ _ fun k ↦ (gluingArrows_app (𝟙 _) k).2.1

/-- The target of a gluing arrow, as an object of the full subcategory on `P₀`. -/
def gluingTarget (P₁ : ObjectProperty C.HomotopyCategory)
    (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) :
    GluingArrows P₁ L₀ ⟶ (fullSubcategory C P₀ : SSet.{u}) :=
  exists_gluingTarget.choose

/-- The target of a gluing arrow, as an object of `C`. -/
@[reassoc]
private theorem gluingTarget_ι : gluingTarget P₁ L₀ ≫ (fullSubcategory C P₀).ι =
    (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫ arrowEndpoint C 1 :=
  exists_gluingTarget.choose_spec

private theorem exists_gluingSource : ∃ G : GluingArrows P₁ L₀ ⟶ (fullSubcategory C P₁ : SSet.{u}),
    G ≫ (fullSubcategory C P₁).ι =
      (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫ arrowEndpoint C 0 :=
  exists_lift _ _ fun k ↦ (gluingArrows_app (𝟙 _) k).1

/-- The source of a gluing arrow, as an object of the full subcategory on `P₁`. -/
def gluingSource (P₁ : ObjectProperty C.HomotopyCategory)
    (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) :
    GluingArrows P₁ L₀ ⟶ (fullSubcategory C P₁ : SSet.{u}) :=
  exists_gluingSource.choose

/-- The source of a gluing arrow, as an object of `C`. -/
@[reassoc]
private theorem gluingSource_ι : gluingSource P₁ L₀ ≫ (fullSubcategory C P₁).ι =
    (fullSubcategory _ (gluingArrows P₁ L₀)).ι ≫ arrowEndpoint C 0 :=
  exists_gluingSource.choose_spec

variable [C.Quasicategory] [P₀.IsClosedUnderIsomorphisms]
  {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit)

section
include hu

private theorem exists_gluingUnit : ∃ s : (fullSubcategory C P₁ : SSet.{u}) ⟶ GluingArrows P₁ L₀,
    s ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι =
      rcurry ((fullSubcategory C P₁).ι ▷ (Δ[1] : SSet.{u}) ≫ u.h) := by
  refine exists_lift _ _ fun b ↦ (gluingArrows_iff _ b).2 ⟨?_, ?_, ?_⟩
  · have : SSet.ι₀ ≫ (fullSubcategory C P₁).ι ▷ (Δ[1] : SSet.{u}) ≫ u.h =
        (fullSubcategory C P₁).ι := congrArg ((fullSubcategory C P₁).ι ≫ ·) u.h₀
    rw [this]
    exact prop_fullSubcategory b
  · have : SSet.ι₁ ≫ (fullSubcategory C P₁).ι ▷ (Δ[1] : SSet.{u}) ≫ u.h =
        ((fullSubcategory C P₁).ι ≫ L₀) ≫ (fullSubcategory C P₀).ι :=
      congrArg ((fullSubcategory C P₁).ι ≫ ·) u.h₁
    rw [this]
    exact prop_fullSubcategory (((fullSubcategory C P₁).ι ≫ L₀).app (op ⦋0⦌) b)
  · have := Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu
      ((fullSubcategory C P₁).ι.app (op ⦋0⦌) b)
    rw [SliceClassification.homEdge_yoneda] at this
    rwa [← Category.assoc, ← Category.assoc, intervalEdge_map]

variable (P₁) in
/-- The unit of `L₀` at the objects of `P₁`, as a functor to the gluing arrows. -/
def gluingUnit : (fullSubcategory C P₁ : SSet.{u}) ⟶ GluingArrows P₁ L₀ :=
  (exists_gluingUnit hu).choose

/-- The arrows of the functor `gluingUnit` are the components of the unit. -/
@[reassoc]
private theorem gluingUnit_ι : gluingUnit P₁ hu ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι =
    rcurry ((fullSubcategory C P₁).ι ▷ (Δ[1] : SSet.{u}) ≫ u.h) :=
  (exists_gluingUnit hu).choose_spec

/-- The target of the unit is the reflection. -/
@[reassoc]
theorem gluingUnit_target :
    gluingUnit P₁ hu ≫ gluingTarget P₁ L₀ = (fullSubcategory C P₁).ι ≫ L₀ := by
  rw [← cancel_mono (fullSubcategory C P₀).ι, Category.assoc, gluingTarget_ι, gluingUnit_ι_assoc,
    rcurry_eq_horizontalArrowDiagram, horizontalArrowDiagram_endpoint_one]
  exact congrArg ((fullSubcategory C P₁).ι ≫ ·) u.h₁

/-- The source of the unit at an object is the object. -/
@[reassoc]
private theorem gluingUnit_source : gluingUnit P₁ hu ≫ gluingSource P₁ L₀ = 𝟙 _ := by
  rw [← cancel_mono (fullSubcategory C P₁).ι, Category.assoc, gluingSource_ι, gluingUnit_ι_assoc,
    rcurry_eq_horizontalArrowDiagram, horizontalArrowDiagram_endpoint_zero, Category.id_comp]
  exact congrArg ((fullSubcategory C P₁).ι ≫ ·) u.h₀

/-- Every gluing arrow is the unit at its source, up to equivalence. -/
theorem areHomotopic_gluingSource_gluingUnit :
    AreHomotopic (gluingSource P₁ L₀ ≫ gluingUnit P₁ hu) (𝟙 (GluingArrows P₁ L₀)) := by
  refine AreHomotopic.of_comp_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) ?_
  have := Localization.areHomotopic_whiskerRight_comp_unit hu
    (runcurry (fullSubcategory _ (gluingArrows P₁ L₀)).ι) (fun k ↦ ?_) (fun k ↦ ?_)
  · have := (areHomotopic_curry_iff _ _).2 (this.symm.comp_left (β_ _ _).hom)
    change AreHomotopic (rcurry _) (rcurry _) at this
    rwa [rcurry_runcurry, ι₀_runcurry, ← gluingSource_ι, comp_whiskerRight,
      Category.assoc, rcurry_eq_horizontalArrowDiagram, horizontalArrowDiagram_comp,
      ← rcurry_eq_horizontalArrowDiagram, ← gluingUnit_ι hu, ← Category.assoc,
      ← Category.id_comp (fullSubcategory _ (gluingArrows P₁ L₀)).ι] at this
  · rw [ι₁_runcurry]
    exact (gluingArrows_app (𝟙 _) k).2.1
  · exact (gluingArrows_app (𝟙 _) k).2.2

/-- The functor from the objects of `P₁` to the gluing arrows is an equivalence. -/
theorem categoricalEquivalences_gluingUnit : SSet.categoricalEquivalences (gluingUnit P₁ hu) := by
  have := fullSubcategory_quasicategory (C := C) P₁
  refine (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨gluingSource P₁ L₀, ?_, ?_⟩
  · rw [gluingUnit_source]
  · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_gluingSource_gluingUnit hu)

include hu in
/-- The functor that sends a gluing arrow to its source is an equivalence onto the second part. -/
theorem categoricalEquivalences_gluingSource :
    SSet.categoricalEquivalences (gluingSource P₁ L₀) := by
  have := fullSubcategory_quasicategory (C := C) P₁
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  refine (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨gluingUnit P₁ hu, ?_, ?_⟩
  · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_gluingSource_gluingUnit hu)
  · rw [gluingUnit_source]

variable (v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι)

/-- The functor that sends `x` to the image `L₀ x ⟶ L₀ L₁ x` of the unit of `L₁`, together with the
unit `L₁ x ⟶ L₀ L₁ x` of `L₀`. -/
def gluingFunctor : C ⟶ arrowTargetPullback (gluingTarget P₁ L₀) :=
  liftCylinder (v.h ≫ L₀) (L₁ ≫ gluingUnit P₁ hu) (by
    rw [Category.assoc, gluingUnit_target]
    exact congrArg (· ≫ L₀) v.h₁)

/-- The source part of the gluing functor is `L₀`. -/
theorem gluingFunctor_source : gluingFunctor hu v ≫ arrowTargetPullbackSource _ = L₀ := by
  rw [gluingFunctor, liftCylinder_source, ← Category.assoc, v.h₀, Category.id_comp]

/-- The other part of the gluing functor is `L₁`. -/
theorem gluingFunctor_snd :
    gluingFunctor hu v ≫ pullback.snd _ _ = L₁ ≫ gluingUnit P₁ hu := by
  rw [gluingFunctor, liftCylinder_snd]

/-- The first part of the gluing functor consists of the images of the unit of `L₁` under `L₀`. -/
theorem gluingFunctor_fst :
    gluingFunctor hu v ≫ pullback.fst _ _ = rcurry (v.h ≫ L₀) := by
  rw [gluingFunctor, liftCylinder_fst]

/-- The lower edges of the fracture squares. -/
private theorem ι₁_fractureSquares : SSet.ι₁ ≫ v.h ▷ (Δ[1] : SSet.{u}) ≫ u.h =
    runcurry (gluingFunctor hu v ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι := by
  rw [gluingFunctor_fst, runcurry_rcurry]
  exact congrArg (v.h ≫ ·) u.h₁

/-- The right edges of the fracture squares. -/
private theorem ι₁_whiskerRight_fractureSquares :
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ v.h ▷ (Δ[1] : SSet.{u}) ≫ u.h =
      runcurry ((gluingFunctor hu v ≫ pullback.snd _ _) ≫
        (fullSubcategory _ (gluingArrows P₁ L₀)).ι) := by
  rw [gluingFunctor_snd, Category.assoc, gluingUnit_ι, runcurry_comp_left,
    runcurry_rcurry, ← Category.assoc, ← comp_whiskerRight, ← Category.assoc,
    ← comp_whiskerRight]
  exact congrArg (fun f ↦ f ▷ (Δ[1] : SSet.{u}) ≫ u.h) v.h₁

omit [C.Quasicategory] [P₀.IsClosedUnderIsomorphisms] hu in
/-- The two families of arrows of an object of the pullback, as cylinders in `C`. -/
private theorem ι₁_runcurry_eq (m : K ⟶ arrowTargetPullback (gluingTarget P₁ L₀)) :
    SSet.ι₁ ≫ runcurry (m ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι =
      SSet.ι₁ ≫ runcurry ((m ≫ pullback.snd _ _) ≫
        (fullSubcategory _ (gluingArrows P₁ L₀)).ι) := by
  rw [← Category.assoc, ι₁_runcurry_fst, Category.assoc, gluingTarget_ι, ι₁_runcurry,
    Category.assoc, Category.assoc]
  rfl

end

variable {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit)

section Exchange

variable {X : SSet.{u}} (H : ((K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X)

private theorem ι₀_lower :
    SSet.ι₀ ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ H = SSet.ι₁ ≫ SSet.ι₀ ≫ H :=
  congrArg (· ≫ H) (rfl : SSet.ι₀ ≫ (SSet.ι₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _) ▷ (Δ[1] : SSet.{u}) =
    SSet.ι₁ ≫ SSet.ι₀)

private theorem ι₁_lower :
    SSet.ι₁ ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ H = SSet.ι₁ ≫ SSet.ι₁ ≫ H :=
  congrArg (· ≫ H) (rfl : SSet.ι₁ ≫ (SSet.ι₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _) ▷ (Δ[1] : SSet.{u}) =
    SSet.ι₁ ≫ SSet.ι₁)

private theorem ι₀_right : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ H =
      SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₀ ≫ H :=
  congrArg (· ≫ H) (rfl : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) = SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₀)

private theorem ι₁_right : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ H =
      SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₁ ≫ H :=
  congrArg (· ≫ H) (rfl : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) = SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₁)

private theorem ι₁_lower_right : SSet.ι₁ ≫ exchangeCylinders K ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ H =
    SSet.ι₁ ≫ exchangeCylinders K ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ H :=
  congrArg (· ≫ H) (rfl : SSet.ι₁ ≫ exchangeCylinders K ≫
    (SSet.ι₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _) ▷ (Δ[1] : SSet.{u}) =
      SSet.ι₁ ≫ exchangeCylinders K ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}))

private theorem ι₀_exchangeCylinders (F : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X) :
    SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫ F = SSet.ι₀ ≫ F :=
  congrArg (· ≫ F) (rfl : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K = SSet.ι₀)

private theorem ι₁_exchangeCylinders (F : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X) :
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K ≫ F = SSet.ι₁ ≫ F :=
  congrArg (· ≫ F) (rfl : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ exchangeCylinders K = SSet.ι₁)

private theorem intervalEdge_lower (k : K _⦋0⦌) :
    intervalEdge k ≫ SSet.ι₀ ≫ exchangeCylinders K ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ H =
      intervalEdge ((SSet.ι₁ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
        ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k)) ≫ H := by
  have e (F : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X) :
      SSet.ι₀ ≫ exchangeCylinders K ≫ F = SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ F :=
    congrArg (· ≫ F) (rfl : SSet.ι₀ ≫ exchangeCylinders K = SSet.ι₀ ▷ (Δ[1] : SSet.{u}))
  rw [e, ← Category.assoc, intervalEdge_map, ← Category.assoc, intervalEdge_map]

private theorem ι₁_whiskerRight_whiskerRight (r : K ⟶ X)
    (F : (X ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X) :
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ r ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ F =
      r ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ F :=
  congrArg (· ≫ F) (rfl : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫
    r ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) =
      r ▷ (Δ[1] : SSet.{u}) ≫ SSet.ι₁ ▷ (Δ[1] : SSet.{u}))

end Exchange

omit [C.Quasicategory] [P₀.IsClosedUnderIsomorphisms] in
/-- A map to the pullback is determined by its two families of arrows. -/
private theorem liftCylinder_eq {m : K ⟶ arrowTargetPullback (gluingTarget P₁ L₀)}
    {a : K ⊗ (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P₀ : SSet.{u})} {b : K ⟶ GluingArrows P₁ L₀}
    (w : SSet.ι₁ ≫ a = b ≫ gluingTarget P₁ L₀) (h : a = runcurry (m ≫ pullback.fst _ _))
    (h' : b = m ≫ pullback.snd _ _) : liftCylinder a b w = m := by
  subst h h'
  exact liftCylinder_runcurry m

omit [P₀.IsClosedUnderIsomorphisms] in
/-- Two maps to the pullback are homotopic if they come from the lower and the right edges of
homotopic families of squares. -/
private theorem areHomotopic_of_squares {m m' : K ⟶ arrowTargetPullback (gluingTarget P₁ L₀)}
    {S S' : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C} (h : AreHomotopic S S')
    (h₁ : SSet.ι₁ ≫ S = runcurry (m ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι)
    (h₂ : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S = runcurry ((m ≫ pullback.snd _ _) ≫
      (fullSubcategory _ (gluingArrows P₁ L₀)).ι))
    (h₁' : SSet.ι₁ ≫ S' = runcurry (m' ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι)
    (h₂' : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S' = runcurry ((m' ≫ pullback.snd _ _) ≫
      (fullSubcategory _ (gluingArrows P₁ L₀)).ι)) : AreHomotopic m m' := by
  obtain ⟨H, hβ, h₀, h₀'⟩ : ∃ H : ((K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      (∀ k, IsEquivalenceEdge (intervalEdge k ≫ H)) ∧ SSet.ι₀ ≫ H = S ∧ SSet.ι₁ ≫ H = S' := by
    obtain ⟨β, hβ⟩ := h.exists_homotopy
    exact ⟨β.h, fun k ↦ (Localization.isEquivalenceEdge_iff_homEdge β k).2 (hβ k), β.h₀, β.h₁⟩
  have := fullSubcategory_quasicategory (C := C) P₀
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  -- The lower edges and the right edges of the homotopy.
  let A : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C := SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ H
  let B : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C :=
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ H
  have eA₀ : SSet.ι₀ ≫ A = runcurry (m ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι := by
    rw [← h₁, ← h₀, ← ι₀_lower]
  have eA₁ : SSet.ι₁ ≫ A = runcurry (m' ≫ pullback.fst _ _) ≫ (fullSubcategory C P₀).ι := by
    rw [← h₁', ← h₀', ← ι₁_lower]
  have eB₀ : SSet.ι₀ ≫ rcurry (exchangeCylinders K ≫ B) =
      (m ≫ pullback.snd _ _) ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι := by
    rw [rcurry_eq_horizontalArrowDiagram, ← horizontalArrowDiagram_comp,
      ← rcurry_eq_horizontalArrowDiagram, ← rcurry_runcurry ((m ≫ _) ≫ _), ← h₂, ← h₀,
      ← ι₀_right]
  have eB₁ : SSet.ι₁ ≫ rcurry (exchangeCylinders K ≫ B) =
      (m' ≫ pullback.snd _ _) ≫ (fullSubcategory _ (gluingArrows P₁ L₀)).ι := by
    rw [rcurry_eq_horizontalArrowDiagram, ← horizontalArrowDiagram_comp,
      ← rcurry_eq_horizontalArrowDiagram, ← rcurry_runcurry ((m' ≫ _) ≫ _), ← h₂', ← h₀',
      ← ι₁_right]
  obtain ⟨A', hA', a₀, a₁⟩ := SliceClassification.exists_cylinder_lift ⟨_, rfl⟩ A _ _ eA₀ eA₁
  obtain ⟨B', hB', b₀, b₁⟩ := SliceClassification.exists_cylinder_lift ⟨_, rfl⟩ _ _ _ eB₀ eB₁
  have w : SSet.ι₁ ≫ exchangeCylinders K ≫ A' = B' ≫ gluingTarget P₁ L₀ := by
    rw [← cancel_mono (fullSubcategory C P₀).ι, Category.assoc, Category.assoc, Category.assoc,
      hA', gluingTarget_ι, ← Category.assoc B', hB', rcurry_eq_horizontalArrowDiagram,
      horizontalArrowDiagram_endpoint_one, ← ι₁_lower_right]
  have := areHomotopic_liftCylinder _ w (fun k ↦ ?_) (fun k ↦ ?_)
  · rwa [comp_liftCylinder, comp_liftCylinder,
      liftCylinder_eq (m := m) _ ((ι₀_exchangeCylinders A').trans a₀) b₀,
      liftCylinder_eq (m := m') _ ((ι₁_exchangeCylinders A').trans a₁) b₁] at this
  · rw [← isEquivalenceEdge_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₀)]
    simp only [Category.assoc]
    rw [hA', intervalEdge_lower]
    exact hβ _
  · rw [← isEquivalenceEdge_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _),
      Category.assoc, hB']
    refine isEquivalenceEdge_comp_rcurry (fun k ↦ ?_) k
    rw [← Category.assoc, intervalEdge_map]
    exact hβ _

include hu hv in
/-- Let `S` be a family of pullback squares in a recollement whose lower edges lie in `P₀` and whose
right edges are gluing arrows. Then `S` is homotopic to the family of the fracture squares of its
corners. -/
private theorem areHomotopic_fractureSquares (h : IsRecollementWith L₀ L₁)
    (S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C)
    (hS : ∀ k, IsPullbackSquare (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S))
    (h₀ : ∀ k, P₀ (mk ((SSet.ι₁ ≫ S).app (op ⦋0⦌) k)))
    (h₁ : ∀ k, gluingArrows P₁ L₀ (mk ((rcurry
      (SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S)).app (op ⦋0⦌) k))) :
    AreHomotopic S (((SSet.ι₀ ≫ SSet.ι₀ ≫ S) ▷ (Δ[1] : SSet.{u}) ≫ v.h) ▷ (Δ[1] : SSet.{u}) ≫
      u.h) := by
  have := h.isClosedUnderIsomorphisms_right
  have top (k) : IsEquivalenceEdge (intervalEdge k ≫ (SSet.ι₀ ≫ S) ≫ L₁) := by
    have e₀ : SSet.ι₀ ≫ (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S) ≫ L₁ =
        intervalEdge k ≫ (SSet.ι₀ ≫ S) ≫ L₁ := rfl
    have e₁ : SSet.ι₁ ≫ (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S) ≫ L₁ =
        (intervalEdge k ≫ SSet.ι₁ ≫ S) ≫ L₁ := rfl
    rw [← e₀]
    refine (isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ ?_).1
      (h.isPullbackSquare_comp_right (hS k))
    rw [e₁]
    obtain ⟨e, he⟩ := Quasicategories.exists_edge_eq (intervalEdge k ≫ SSet.ι₁ ≫ S)
    rw [← he]
    have hv (s : (Δ[1] : SSet.{u}) _⦋0⦌) :=
      h.isFinal_of_prop _ (h₀ ((intervalEdge k).app (op ⦋0⦌) s))
    exact Localization.isEquivalenceEdge_comp_of_isFinal L₁ e
      (hv (SSet.stdSimplex.obj₀Equiv.symm 0)) (hv (SSet.stdSimplex.obj₀Equiv.symm 1))
  have left (k) : IsEquivalenceEdge (intervalEdge ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k) ≫ S ≫ L₀) := by
    refine (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _ ?_).1
      (h.isPullbackSquare_comp_left (hS k))
    have := ((gluingArrows_iff _ k).1 (h₁ k)).2.2
    exact this
  have a₁ := Localization.areHomotopic_whiskerRight_comp_unit hv (SSet.ι₀ ≫ S)
    (fun k ↦ ((gluingArrows_iff _ k).1 (h₁ k)).1) top
  refine (Localization.areHomotopic_whiskerRight_comp_unit hu S h₀
    (forall_vertex_cylinder left fun k ↦ ?_)).trans (a₁.whiskerRight_comp u.h)
  have := ((gluingArrows_iff _ k).1 (h₁ k)).2.2
  rw [Category.assoc, ← Category.assoc, intervalEdge_map] at this
  exact this

include hv in
/-- The quasicategory is glued from the two parts: the gluing functor of a recollement is a
categorical equivalence. -/
theorem IsRecollementWith.categoricalEquivalences_gluingFunctor (h : IsRecollementWith L₀ L₁) :
    SSet.categoricalEquivalences (gluingFunctor hu v) := by
  have := fullSubcategory_quasicategory (C := C) P₀
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  have := quasicategory_arrowTargetPullback (gluingTarget P₁ L₀)
  let T := arrowTargetPullback (gluingTarget P₁ L₀)
  -- The family of the pullback squares of all cospans.
  obtain ⟨S, hα, hβ, hS⟩ := Limits.exists_family_isPullbackSquare
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op h.admitsFiniteLimits)
    _ _ (ι₁_runcurry_eq (𝟙 T))
  refine (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨SSet.ι₀ ≫ SSet.ι₀ ≫ S,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_⟩
  · let F : (C ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C := v.h ▷ (Δ[1] : SSet.{u}) ≫ u.h
    have e₁ : SSet.ι₁ ≫ (gluingFunctor hu v) ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ S =
        SSet.ι₁ ≫ F := by
      refine (congrArg ((gluingFunctor hu v) ▷ (Δ[1] : SSet.{u}) ≫ ·) hα).trans ?_
      rw [ι₁_fractureSquares hu, Category.id_comp, ← Category.assoc, ← runcurry_comp_left]
    have e₂ : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫
        (gluingFunctor hu v) ▷ (Δ[1] : SSet.{u}) ▷ (Δ[1] : SSet.{u}) ≫ S =
          SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ F := by
      refine (congrArg ((gluingFunctor hu v) ▷ (Δ[1] : SSet.{u}) ≫ ·) hβ).trans ?_
      rw [ι₁_whiskerRight_fractureSquares hu, Category.id_comp, ← runcurry_comp_left,
        Category.assoc]
    have := Limits.areHomotopic_of_family_isPullbackSquare e₁ e₂ (fun x ↦ ?_)
      fun x ↦ ?_
    · have e : SSet.ι₀ ≫ SSet.ι₀ ≫ F = 𝟙 C :=
        (congrArg (fun f ↦ SSet.ι₀ ≫ v.h ≫ f) u.h₀).trans v.h₀
      rw [e] at this
      exact this
    · rw [← Category.assoc, ← comp_whiskerRight, intervalEdge_map]
      exact hS _
    · rw [← Category.assoc, ← comp_whiskerRight]
      exact h.isPullbackSquare_fractureSquare hu hv x
  · refine (areHomotopic_of_squares (areHomotopic_fractureSquares hu hv h S hS (fun k ↦ ?_)
      fun k ↦ ?_) hα hβ ?_ ?_).symm
    · rw [hα]
      exact prop_fullSubcategory _
    · rw [hβ, rcurry_runcurry]
      exact prop_fullSubcategory _
    · rw [comp_whiskerRight, Category.assoc, Category.assoc, runcurry_comp_left, Category.assoc,
        ← ι₁_fractureSquares hu]
      rfl
    · rw [comp_whiskerRight, Category.assoc, ι₁_whiskerRight_whiskerRight,
        ι₁_whiskerRight_fractureSquares hu, ← runcurry_comp_left]
      simp only [Category.assoc]

end HigherAlgebra.Recollements
