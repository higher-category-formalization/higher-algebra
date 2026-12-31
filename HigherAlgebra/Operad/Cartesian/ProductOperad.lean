module

public import HigherAlgebra.Operad.Cartesian.SubsetDiagramFibers
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Quasicategory.EssentiallySmall
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.FiberProducts
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# The objects with product values form an ∞-operad

Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in a quasicategory `D` with
finite products. We show that the full subcategory of the objects with product values is an
∞-operad (`IsSubsetDiagramObject.isInfinityOperad_productObjects`). It is also a coCartesian
fibration, so it is a symmetric monoidal ∞-category. Its fiber over `⟨1⟩` is equivalent to `D`
(`IsSubsetDiagramObject.categoricalEquivalences_valueAt_univ`).

An object over `N` with product values is given by its values at the elements of `N`. The transport
along the map `ρ N i` does not change the value at `i`. So the Segal condition follows from the
description of the fibers.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ChosenSubset ρ)
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherToposTheory (AdmitsFiniteProducts AreHomotopic IsCocartesianEdge fullSubcategory
  nerveEdge nerveVertex)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {D E : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
  {ev : pullback q (nerveMap projection.{u}) ⟶ D}

/-- The universal diagram inverts the pair of a coCartesian edge and a map with full inverse
image. -/
theorem IsSubsetDiagramObject.isIso_pullbackArrow [D.Quasicategory]
    (h : IsSubsetDiagramObject q ev) {x y : E _⦋0⦌} {e : Edge x y}
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) {A B : ChosenSubset.{u}}
    {g : A ⟶ B} (hg : IsInverseImageMap g) (heg : EdgeOver q e (projection.map g)) :
    IsIso (pullbackArrow ev e g heg) := by
  revert heg
  refine hg.induction (motive := fun A g ↦ ∀ heg : EdgeOver q e (projection.map g),
    IsIso (pullbackArrow ev e g heg)) fun M f heg ↦ ?_
  exact (h.isCocartesianEdge_iff heg).1 he B.2

/-- **Transport along `ρ N i` keeps the value at `i`.** -/
private theorem areHomotopic_transport_comp_valueAt [D.Quasicategory]
    (h : IsSubsetDiagramObject q ev) {N : FinitePointed.{u}} (i : ULift.{u} (Fin N.arity))
    {F : nerveFiber ((fullSubcategory E (productObjects ev)).ι ≫ q) N ⟶
      nerveFiber ((fullSubcategory E (productObjects ev)).ι ≫ q) (.obj 1)}
    (hF : IsFiberTransport ((fullSubcategory E (productObjects ev)).ι ≫ q) (ρ N i) F) :
    AreHomotopic (valueAt (subsetPairsMap (fullSubcategory E (productObjects ev)).ι rfl ≫ ev) N {i})
      (F ≫ valueAt (subsetPairsMap (fullSubcategory E (productObjects ev)).ι rfl ≫ ev) (.obj 1)
        Set.univ) := by
  obtain ⟨H, h₀, h₁, hH, hc⟩ := hF
  have := h.quasicategory
  let W := fullSubcategory E (productObjects ev)
  let ev' : pullback (W.ι ≫ q) (nerveMap projection.{u}) ⟶ D := subsetPairsMap W.ι rfl ≫ ev
  have hg : nerveEdge (ofSingleton N i) ≫ nerveMap projection =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ρ N i)) :=
    nerveEdge_comp_nerveMap projection (ofSingleton N i)
  let G : nerveFiber (W.ι ≫ q) N ⊗ Δ[1] ⟶ pullback (W.ι ≫ q) (nerveMap projection.{u}) :=
    pullback.lift H (snd _ _ ≫ nerveEdge (ofSingleton N i))
      (hH.trans ((congrArg _ hg.symm).trans (Category.assoc _ _ _).symm))
  have hG₀ : ι₀ ≫ G = pullback.lift (nerveFiberι (W.ι ≫ q) N)
      (SSet.const (nerveVertex (ChosenSubset.mk N {i}))) (nerveFiberι_comp_eq _ _ _) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h₀]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ι₀_snd,
        SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hG₁ : ι₁ ≫ G = F ≫ pullback.lift (nerveFiberι (W.ι ≫ q) (.obj 1))
      (SSet.const (nerveVertex (ChosenSubset.mk (.obj 1) Set.univ)))
        (nerveFiberι_comp_eq _ _ _) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, h₁]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, SSet.comp_const,
        ← Category.assoc, ι₁_snd, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let K : SSet.Homotopy (valueAt ev' N {i}) (F ≫ valueAt ev' (.obj 1) Set.univ) :=
    { h := G ≫ ev'
      h₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev') hG₀).trans
        (valueAt_eq ev' N {i}).symm)
      h₁ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ev') hG₁).trans ((Category.assoc _ _ _).trans
          (congrArg (F ≫ ·) (valueAt_eq ev' (.obj 1) Set.univ).symm)))
      rel := by ext _ ⟨x, _⟩; exact x.property.elim }
  refine HigherToposTheory.SliceClassification.areHomotopic_of_homotopy K fun c ↦ ?_
  let e : Edge (W.toSSet.δ 1 (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 _) ≫ H)))
    (W.toSSet.δ 0 (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 _) ≫ H))) := Edge.mk' _
  have he' : SSet.yonedaEquiv.symm e.edge = lift (SSet.const c) (𝟙 _) ≫ H :=
    Equiv.symm_apply_apply _ _
  have he : EdgeOver (W.ι ≫ q) e (projection.map (ofSingleton N i)) := by
    apply SSet.yonedaEquiv.symm.injective
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ((congrArg (· ≫ _) he').trans
      ((Category.assoc _ _ _).trans ((congrArg _ hH).trans ?_)))
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    rfl
  have hiso : IsIso (pullbackArrow ev' e (ofSingleton N i) he) := by
    refine (isIso_pullbackArrow_subsetPairsMap_iff rfl e _ he).2 ?_
    refine h.isIso_pullbackArrow ?_ (isInverseImageMap_ofSingleton N i) _
    have h₂ := (h.isCocartesianEdge_productObjects_iff _).1 (hc c)
    rwa [← he', ← HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map] at h₂
  refine HigherToposTheory.isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv.symm.injective ?_) hiso
  refine (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ _).trans
    (Eq.trans ?_ (homEdge_yoneda K c).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ ev') ((yonedaEquiv_symm_pullbackEdge _ _ _).trans (pullback.hom_ext ?_ ?_))
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, he']
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- **The fiber over `⟨1⟩`.** The value at the subset of all elements is an equivalence from the
objects with product values over `⟨1⟩` to `D`. -/
theorem IsSubsetDiagramObject.categoricalEquivalences_valueAt_univ [D.Quasicategory]
    (h : IsSubsetDiagramObject q ev) (hD : AdmitsFiniteProducts D) :
    categoricalEquivalences (valueAt (subsetPairsMap (fullSubcategory E (productObjects ev)).ι rfl ≫
      ev) (.obj 1) Set.univ) := by
  have h₁ := h.categoricalEquivalences_piLift_valueAt hD (.obj 1)
  have hs : ∀ i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity), i = ⟨(0 : Fin 1)⟩ :=
    fun i ↦ ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  have : IsIso (Pi.π (fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity) ↦ D)
      ⟨(0 : Fin 1)⟩) :=
    ⟨Pi.lift fun _ ↦ 𝟙 D, Pi.hom_ext _ _ fun i ↦ by obtain rfl := hs i; simp, by simp⟩
  have h₂ := (categoricalEquivalences.cancel_right_of_respectsIso _
    (Pi.π _ ⟨(0 : Fin 1)⟩)).2 h₁
  rw [Limits.Pi.lift_comp_π] at h₂
  rwa [show (Set.univ : Set (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity))) = {⟨(0 : Fin 1)⟩}
    from Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun x _ ↦ hs x⟩]

/-- **The objects with product values form an ∞-operad** if `D` has finite products. -/
theorem IsSubsetDiagramObject.isInfinityOperad_productObjects [D.Quasicategory]
    [(fullSubcategory E (productObjects ev) : SSet.{u}).Quasicategory]
    (h : IsSubsetDiagramObject q ev) (hD : AdmitsFiniteProducts D) :
    IsInfinityOperad ((fullSubcategory E (productObjects ev)).ι ≫ q) := by
  refine (isInfinityOperad_iff_forall_categoricalEquivalences
    h.isCocartesianFibration_productObjects).2 fun N F hF ↦ ?_
  have h₁ := categoricalEquivalences_piMap (ι := ULift.{u} (Fin N.arity))
    (fun _ ↦ quasicategory_nerveFiber _ _) (fun _ ↦ ‹D.Quasicategory›) _
    fun _ ↦ h.categoricalEquivalences_valueAt_univ hD
  have := HigherToposTheory.quasicategory_pi_of_factors
    (C := fun _ : ULift.{u} (Fin N.arity) ↦ D) fun _ ↦ ‹D.Quasicategory›
  refine categoricalEquivalences.of_postcomp _ _ h₁
    ((HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic ?_).1
      (h.categoricalEquivalences_piLift_valueAt hD N))
  refine (HigherToposTheory.areHomotopic_pi_iff fun _ ↦ ‹D.Quasicategory›).2 fun i ↦ ?_
  rw [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  exact areHomotopic_transport_comp_valueAt h i (hF i)

end HigherAlgebra.Operad
