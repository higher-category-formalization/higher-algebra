module

public import HigherAlgebra.ColoredOperad.OperatorsOfSymmetricMonoidal
public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# CoCartesian morphisms for a symmetric monoidal category

Consider the projection from the category of operators of a symmetric monoidal category to finite
pointed sets. A morphism is given by maps out of the tensor products along the ordered fibers of a
map of finite pointed sets. If these maps are isomorphisms, the morphism is strongly coCartesian.
Conversely, if the morphism is a coCartesian edge of the nerve, these maps are isomorphisms. For the
converse the morphism is compared with the morphism that is given by identity maps.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe w v u

namespace HigherAlgebra

open ListTensor FinitePointed

namespace ColoredOperad

namespace Operators

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A B : (ofSymmetricMonoidal.{w} C).Operators}

private theorem existsUnique_ofTensor_comp {D : (ofSymmetricMonoidal.{w} C).Operators}
    {α : A.1 ⟶ B.1} (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j) [∀ j, IsIso (f j)]
    (β : B.1 ⟶ D.1)
    (h : ∀ k, listTensor A.2 (fiberList (α ≫ β) k) ⟶ D.2 k) :
    ∃! m : ∀ k, listTensor B.2 (fiberList β k) ⟶ D.2 k,
      ofTensor α f ≫ ofTensor β m = ofTensor (α ≫ β) h := by
  have hi (k : ULift.{w} (Fin D.1.arity)) : IsIso (join A.2 f (fiberList β k)) := isIso_join f _
  refine ⟨fun k ↦ inv (join A.2 f (fiberList β k)) ≫
    permute A.2 _ _ (perm_fiberList_comp α β k).symm (nodup_fiberList _ k) ≫ h k, ?_, ?_⟩
  · refine (ofTensor_comp α f β _).trans (congrArg (ofTensor (α ≫ β)) (funext fun k ↦ ?_))
    rw [IsIso.hom_inv_id_assoc, permute_trans_assoc, permute_self, Category.id_comp]
  · intro m hm
    funext k
    have := congrFun (ofTensor_injective _ ((ofTensor_comp α f β m).symm.trans hm)) k
    rw [IsIso.eq_inv_comp, ← this, permute_trans_assoc, permute_self, Category.id_comp]

/-- A morphism is strongly coCartesian over finite pointed sets if its components are
isomorphisms. -/
theorem isStronglyCocartesian_ofTensor (α : A.1 ⟶ B.1)
    (f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j) [∀ j, IsIso (f j)] :
    (ofSymmetricMonoidal.{w} C).projection.IsStronglyCocartesian α (ofTensor α f) where
  toIsHomLift := IsHomLift.map (p := (ofSymmetricMonoidal.{w} C).projection) (ofTensor α f)
  universal_property' {D} β φ hφ := by
    let P := (ofSymmetricMonoidal.{w} C).projection
    obtain ⟨h, rfl⟩ := exists_ofTensor_eq φ (@IsHomLift.eq_of_isHomLift _ _ _ _ P A D _ φ hφ).symm
    obtain ⟨m, hm, hu⟩ := existsUnique_ofTensor_comp f β h
    refine ⟨ofTensor (A := B) (B := D) β m, ⟨IsHomLift.map (p := P) (ofTensor β m), hm⟩, ?_⟩
    rintro ψ ⟨hψ, h'⟩
    obtain ⟨m', rfl⟩ := exists_ofTensor_eq ψ (@IsHomLift.eq_of_isHomLift _ _ _ _ P B D _ ψ hψ).symm
    exact congrArg (ofTensor β) (hu m' h')

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A B : (ofSymmetricMonoidal.{max u v} C).Operators}

/-- If a morphism is a coCartesian edge of the nerve, its components are isomorphisms. -/
theorem isIso_of_isCocartesianEdge {α : A.1 ⟶ B.1}
    {f : ∀ j, listTensor A.2 (fiberList α j) ⟶ B.2 j}
    (h : IsCocartesianEdge
      (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection)
      (yonedaEquiv.symm (ComposableArrows.mk₁ (ofTensor α f)))) (j) : IsIso (f j) := by
  let P := (ofSymmetricMonoidal.{max u v} C).projection
  let c : A ⟶ of _ B.1 fun j ↦ listTensor A.2 (fiberList α j) :=
    ofTensor (B := of _ B.1 _) α fun j ↦ 𝟙 _
  have hc : P.IsStronglyCocartesian (P.map c) c :=
    isStronglyCocartesian_ofTensor (B := of _ B.1 fun j ↦ listTensor A.2 (fiberList α j)) α
      fun j ↦ 𝟙 _
  have : InnerFibration (nerveMap.{max u v, max u v} P) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, hk⟩ := Quasicategory.exists_invStruct_of_isCocartesianEdge
    (p := nerveMap.{max u v, max u v} P) (nerve.edgeMk (ofTensor α f)) (nerve.edgeMk c) h
    (Quasicategory.isCocartesianEdge_nerveMap P c)
    ((nerveMap_app_mk₁ P (ofTensor α f)).trans (nerveMap_app_mk₁ P c).symm)
  obtain ⟨κ, rfl⟩ := nerve.edgeMk_surjective k
  have hκ : P.map κ = 𝟙 B.1 := by
    refine Quasicategory.mk₁_injective ((nerveMap_app_mk₁ P _).symm.trans (hk.trans ?_))
    exact nerve.σ_zero_nerveEquiv_symm (C := FinitePointed.{max u v}) B.1
  have hi : IsIso κ := by
    obtain ⟨g, hg⟩ := nerve.edgeMk_surjective I.inv
    have h₁ := I.homInvId
    have h₂ := I.invHomId
    rw [← hg, ← nerve.edgeMk_id] at h₁ h₂
    exact ⟨g, (nerve.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩,
      (nerve.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩⟩
  obtain ⟨θ, rfl⟩ := exists_ofFamily_eq (X := B.2) κ hκ
  have hθ := (isIso_ofFamily_iff θ).1 hi j
  have e : ofTensor α f ≫ ofFamily θ = c := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨τ⟩
  have e' : f j ≫ θ j = 𝟙 _ :=
    congrFun (ofTensor_injective _ ((ofTensor_comp_ofFamily α f θ).symm.trans e)) j
  have : IsIso (f j ≫ θ j) := e' ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (θ j)

end Operators

end ColoredOperad

end HigherAlgebra
