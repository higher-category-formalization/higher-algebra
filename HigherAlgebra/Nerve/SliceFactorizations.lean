module

public import HigherToposTheory.Chapter1.ReedyCategory
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Nerve.ReflectionHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
-- The isomorphism between the nerve of a slice and the slice of the nerve is private.
import all HigherToposTheory.Chapter6.SheafPlusUnit

/-!
# Factorizations and homotopies on slices of a nerve

Let `L` and `R` be the classes of a unique factorization system on a category `T`. Each object of a
slice of `T` has a reflection in the full subcategory of the objects whose structure map belongs to
`R`, and the unit belongs to `L`. We write this as a homotopy of the slice of the nerve of `T`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {T : Type u} [SmallCategory T]

private theorem exists_reflection (L R : MorphismProperty T) [L.ContainsIdentities]
    (hfac : ∀ {x y : T} (f : x ⟶ y), ∃ (z : T) (i : x ⟶ z) (a : z ⟶ y), L i ∧ R a ∧ i ≫ a = f)
    (hlift : ∀ {a b x y : T} (i : a ⟶ b) (p : x ⟶ y), L i → R p → HasUniqueLiftingProperty i p)
    (n : T) :
    ∃ r : StrictReflection (ObjectProperty.ι fun x : Over n ↦ R x.hom), ∀ x, L (r.unit x).left := by
  let P : ObjectProperty (Over n) := fun x ↦ R x.hom
  refine exists_strictReflection P.ι (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h)
    (fun {x : Over n} {z : P.FullSubcategory} (f : x ⟶ P.ι.obj z) ↦ L f.left) (fun x ↦ ?_)
    (fun d ↦ L.id_mem _) fun {x z} u hu y ↦ ?_
  · obtain ⟨z, i, a, hi, ha, h⟩ := hfac x.hom
    exact ⟨⟨Over.mk a, ha⟩, Over.homMk i h, hi⟩
  · have hl := hasUniqueLiftingProperty_iff.1 (hlift u.left y.obj.hom hu y.property)
    constructor
    · intro f g hfg
      have h : u.left ≫ f.hom.left = u.left ≫ g.hom.left := congrArg CommaMorphism.left hfg
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      have sq : CommSq (u.left ≫ f.hom.left) u.left y.obj.hom z.obj.hom := ⟨by simp⟩
      exact (hl sq).unique ⟨rfl, Over.w _⟩ ⟨h.symm, Over.w _⟩
    · intro g
      have sq : CommSq g.left u.left y.obj.hom z.obj.hom := ⟨by simp⟩
      obtain ⟨d, ⟨hd, hd'⟩, -⟩ := hl sq
      exact ⟨ObjectProperty.homMk (Over.homMk d hd'), Over.OverMorphism.ext hd⟩

private theorem cylinder_vertex {C D : Type u} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D}
    (α : F ⟶ G) (a : (nerve C) _⦋0⦌) :
    lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ nerveNatTransCylinder α =
      nerveEdge (α.app (a.obj 0)) :=
  SSet.yonedaEquiv.injective
    ((WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder α a).trans
      (Equiv.apply_symm_apply _ _).symm)

private theorem eq_nerveEdge (e : (Δ[1] : SSet.{u}) ⟶ nerve T) {x y : T} (f : x ⟶ y)
    (h : Arrow.mk f = ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)) : e = nerveEdge f := by
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.arrowEquiv.injective
  rw [← h]
  refine (rfl : Arrow.mk f = ComposableArrows.arrowEquiv (ComposableArrows.mk₁ f)).trans ?_
  exact congrArg (fun s : (nerve T) _⦋1⦌ ↦ ComposableArrows.arrowEquiv s)
    (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve T)) (ComposableArrows.mk₁ f)).symm

private theorem hom_inv_app {X Y : SSet.{u}} (e : X ≅ Y) (w : Y _⦋0⦌) :
    e.hom.app _ (e.inv.app _ w) = w :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) w

private theorem slice_edge (a : (nerve T) _⦋0⦌) (w : (nerve (Over (nerveEquiv a))) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ nerve T)) _⦋0⦌)
    (h : (CoveringSievePlus.nerveSliceIso a).hom.app _ v = w) :
    (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.const a) v).val =
      nerveEdge (nerveEquiv w).hom := by
  subst h
  exact eq_nerveEdge _ _ (CoveringSievePlus.nerveSliceIso_object_arrow a v)

/-- A map from a quasicategory to a slice of a nerve is an inner fibration. -/
theorem innerFibration_of_slice {K : SSet.{u}} [K.Quasicategory] {σ : (Δ[0] : SSet.{u}) ⟶ nerve T}
    (f : K ⟶ simplicialOvercategory σ) : InnerFibration f := by
  obtain ⟨a, rfl⟩ : ∃ a, σ = SSet.const a := by
    refine ⟨SSet.yonedaEquiv σ, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_const]
  let φ := CoveringSievePlus.nerveSliceIso a
  have h : InnerFibration (f ≫ φ.hom) := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  rw [innerFibration_iff] at h ⊢
  exact (MorphismProperty.cancel_right_of_respectsIso innerFibrations f φ.hom).1 h

/-- Let `L` and `R` be the classes of a unique factorization system on `T`, and let `σ` be an object
of `T`. There is a homotopy from the identity of the slice of the nerve of `T` over `σ` to a map
whose values are objects with structure map in `R`. The members of the homotopy are given by maps in
`L`. -/
theorem exists_slice_deformation (L R : MorphismProperty T) [L.ContainsIdentities]
    (hfac : ∀ {x y : T} (f : x ⟶ y), ∃ (z : T) (i : x ⟶ z) (a : z ⟶ y), L i ∧ R a ∧ i ≫ a = f)
    (hlift : ∀ {a b x y : T} (i : a ⟶ b) (p : x ⟶ y), L i → R p → HasUniqueLiftingProperty i p)
    (σ : (Δ[0] : SSet.{u}) ⟶ nerve T) :
    ∃ H : simplicialOvercategory σ ⊗ Δ[1] ⟶ simplicialOvercategory σ, ι₀ ≫ H = 𝟙 _ ∧
      (∀ z : (simplicialOvercategory σ) _⦋0⦌, ∃ (x y : T) (f : x ⟶ y), L f ∧
        lift (SSet.const z) (𝟙 _) ≫ H ≫ simplicialOvercategoryProjection σ = nerveEdge f) ∧
      ∀ z : (simplicialOvercategory σ) _⦋0⦌, ∃ (x y : T) (f : x ⟶ y), R f ∧
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryVertexEquiv σ ((ι₁ ≫ H).app _ z)).val = nerveEdge f := by
  obtain ⟨a, rfl⟩ : ∃ a, σ = SSet.const a := by
    refine ⟨SSet.yonedaEquiv σ, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_const]
  obtain ⟨r, hr⟩ := exists_reflection L R hfac hlift (nerveEquiv a)
  let φ := CoveringSievePlus.nerveSliceIso a
  have hv (r : StrictReflection (ObjectProperty.ι fun x : Over (nerveEquiv a) ↦ R x.hom))
      (y : (nerve (Over (nerveEquiv a))) _⦋0⦌) :
      R (nerveEquiv ((nerveMap (r.functor ⋙ ObjectProperty.ι _)).app _ y)).hom :=
    (r.obj (nerveEquiv y)).property
  have hφ : φ.inv ≫ simplicialOvercategoryProjection (SSet.const a) =
      nerveMap (Over.forget (nerveEquiv a)) := by
    rw [Iso.inv_comp_eq]
    exact (CoveringSievePlus.nerveSliceIso_overForget a).symm
  refine ⟨φ.hom ▷ _ ≫ nerveNatTransCylinder r.unitNatTrans ≫ φ.inv, ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_nerveNatTransCylinder]
    exact φ.hom_inv_id
  · refine ⟨_, _, _, hr (nerveEquiv (φ.hom.app _ z)), ?_⟩
    rw [Category.assoc, Category.assoc, hφ,
      CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc,
      cylinder_vertex, Quasicategory.nerveEdge_comp_nerveMap]
    rfl
  · let w := (nerveMap (r.functor ⋙ ObjectProperty.ι _)).app _ (φ.hom.app _ z)
    have hR : R (nerveEquiv w).hom := hv r (φ.hom.app _ z)
    have hw : (ι₁ ≫ φ.hom ▷ _ ≫ nerveNatTransCylinder r.unitNatTrans ≫ φ.inv).app _ z =
        φ.inv.app _ w := by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_nerveNatTransCylinder]
      rfl
    refine ⟨_, _, (nerveEquiv w).hom, hR, ?_⟩
    rw [hw]
    exact slice_edge a w _ (hom_inv_app φ w)

end HigherAlgebra.Nerve
