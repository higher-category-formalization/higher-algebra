module

public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
-- Reuse the private lemma that the ends and the values at the vertices determine a cylinder.
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
-- Reuse the private edges of a cylinder over the vertices and the squares between them.
import all HigherToposTheory.Chapter6.SlicePullbackProducts

/-!
# Cylinders with values in the nerve of a category

A cylinder on a simplicial set `D` with values in the nerve of a category `C` is determined by its
two ends and by its edges over the vertices of `D`. These edges are the components of a natural
transformation between the two functors from the homotopy category of `D` to `C`. We also show that
a natural isomorphism of such functors gives a cylinder on the coherent interval.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategory (homotopyCategoryToBase)
open HigherToposTheory (homMk_pairEdge_square nerveEdge nerve_cylinder_ext pairEdge unitInterval
  whiskerLeft_δ yonedaEquiv_symm_pairEdge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

noncomputable section

variable {C : Type u} [SmallCategory C] {D : SSet.{u}}

/-- The value of the functor on the class of an edge. -/
theorem homotopyCategoryToBase_map_homMk (b : D ⟶ nerve C) {x y : D _⦋0⦌} (e : Edge x y) :
    (homotopyCategoryToBase b).map (homMk e) = nerve.homEquiv (e.map b) :=
  Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _

/-- The canonical map to the nerve of the homotopy category. -/
private abbrev toNerve (D : SSet.{u}) : D ⟶ nerve D.HomotopyCategory :=
  nerveAdjunction.unit.app D

private theorem toNerve_comp_nerveMap_homotopyCategoryToBase (b : D ⟶ nerve C) :
    toNerve D ≫ nerveMap (homotopyCategoryToBase b) = b := by
  refine nerve_hom_ext_of_edges fun x ↦ ?_
  refine (congrArg ((nerveMap (homotopyCategoryToBase b)).app (op ⦋1⦌))
    (nerveAdjunction_unit_app_edge x)).trans ?_
  refine (nerveMap_app_mk₁ (homotopyCategoryToBase b) _).trans ?_
  exact (congrArg (fun f ↦ ComposableArrows.mk₁ f)
    (homotopyCategoryToBase_map_homMk b (Edge.mk' x))).trans
    ((nerve.mk₁_homEquiv_apply ((Edge.mk' x).map b)).trans (ComposableArrows.mk₁_hom _))

/-- The edges of a cylinder over the vertices of `D` are the components of a natural
transformation. -/
theorem exists_natTrans_of_cylinder {b a : D ⟶ nerve C} {β : D ⊗ Δ[1] ⟶ nerve C}
    (h₀ : ι₀ ≫ β = b) (h₁ : ι₁ ≫ β = a) :
    ∃ α : homotopyCategoryToBase b ⟶ homotopyCategoryToBase a,
      ∀ v : D _⦋0⦌, lift (SSet.const v) (𝟙 Δ[1]) ≫ β = nerveEdge (α.app (mk v)) := by
  subst h₀ h₁
  have hF {x y : nerve C _⦋0⦌} (e : Edge x y) :
      (homotopyCategoryToBase (𝟙 (nerve C))).map (homMk e) = nerve.homEquiv e :=
    homotopyCategoryToBase_map_homMk _ e
  refine ⟨Truncated.HomotopyCategory.mkNatTrans
    (fun v ↦ nerve.homEquiv (pairEdge β (.id v) unitInterval)) fun x y e ↦ ?_, fun v ↦ ?_⟩
  · have h := congrArg (homotopyCategoryToBase (𝟙 (nerve C))).map
      (homMk_pairEdge_square β (Edge.ofTruncated e) unitInterval)
    simp only [Functor.map_comp, hF] at h
    have h₀ := homotopyCategoryToBase_map_homMk (ι₀ ≫ β) (Edge.ofTruncated e)
    have h₁ := homotopyCategoryToBase_map_homMk (ι₁ ≫ β) (Edge.ofTruncated e)
    exact (congrArg (· ≫ _) h₀).trans (h.symm.trans (congrArg (_ ≫ ·) h₁.symm))
  · rw [← yonedaEquiv_symm_pairEdge]
    exact congrArg SSet.yonedaEquiv.symm
      ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).symm

/-- Two cylinders with values in a nerve are equal if they have the same ends and the same edges
over the vertices. -/
theorem cylinder_ext {β β' : D ⊗ Δ[1] ⟶ nerve C} (h₀ : ι₀ ≫ β = ι₀ ≫ β')
    (h₁ : ι₁ ≫ β = ι₁ ≫ β')
    (h : ∀ v : D _⦋0⦌, lift (SSet.const v) (𝟙 Δ[1]) ≫ β = lift (SSet.const v) (𝟙 Δ[1]) ≫ β') :
    β = β' :=
  nerve_cylinder_ext (Fin.forall_fin_two.2
    ⟨by rw [(whiskerLeft_δ D).2, Category.assoc, Category.assoc, h₁],
      by rw [(whiskerLeft_δ D).1, Category.assoc, Category.assoc, h₀]⟩) h

/-- A natural isomorphism between the functors of two maps to a nerve gives a cylinder on the
coherent interval. -/
theorem exists_coherentCylinder {b b' : D ⟶ nerve C}
    (θ : homotopyCategoryToBase b ≅ homotopyCategoryToBase b') :
    ∃ K : D ⊗ coherentIso.{u} ⟶ nerve C,
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K = b ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ K = b' ∧
      ∀ v : D _⦋0⦌, lift (SSet.const v) (𝟙 Δ[1]) ≫
        (D ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ K = nerveEdge (θ.hom.app (mk v)) := by
  let Φ : D.HomotopyCategory × WalkingIso.{u} ⥤ C :=
    Functor.uncurry.obj (WalkingIso.fromIso θ).flip
  let K₀ : nerve D.HomotopyCategory ⊗ coherentIso.{u} ⟶ nerve C :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦ Functor.prod' x.1 x.2 ⋙ Φ
      naturality := fun _ _ _ ↦ rfl }
  let K := (toNerve D ▷ coherentIso.{u}) ≫ K₀
  have hend (z : WalkingIso.{u}) : lift (𝟙 D) (SSet.const (ComposableArrows.mk₀ z)) ≫ K =
      toNerve D ≫ nerveMap ((𝟭 _).prod' ((Functor.const _).obj z) ⋙ Φ) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  refine ⟨K, ?_, ?_, fun v ↦ ?_⟩
  · refine ((hend _).trans ?_).trans (toNerve_comp_nerveMap_homotopyCategoryToBase b)
    refine congrArg (fun G ↦ toNerve D ≫ nerveMap G) ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
      simp only [Φ, Functor.comp_map]
      simp
      exact (Category.id_comp _).symm
  · refine ((hend _).trans ?_).trans (toNerve_comp_nerveMap_homotopyCategoryToBase b')
    refine congrArg (fun G ↦ toNerve D ≫ nerveMap G) ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
      simp only [Φ, Functor.comp_map]
      simp
      exact (Category.id_comp _).symm
  · have hv : (toNerve D).app _ v = ComposableArrows.mk₀ (mk v) :=
      ComposableArrows.ext₀ (HigherToposTheory.nerveAdjunction_unit_vertex v)
    have h : lift (SSet.const v) (𝟙 Δ[1]) ≫
        (D ◁ SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) ≫ K =
        lift (SSet.const (ComposableArrows.mk₀ (mk v)))
          (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) ≫ K₀ := by
      dsimp only [K]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp,
        ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hv]
    rw [h]
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
    refine (ComposableArrows.mk₁_hom (C := C) _).symm.trans ?_
    exact congrArg (fun f : (homotopyCategoryToBase b).obj (mk v) ⟶
      (homotopyCategoryToBase b').obj (mk v) ↦
      ComposableArrows.mk₁ f) (Eq.trans rfl ((congrArg (· ≫ θ.hom.app (mk v))
        ((homotopyCategoryToBase b).map_id (mk v))).trans (Category.id_comp _)))

end

end HigherAlgebra.Nerve
