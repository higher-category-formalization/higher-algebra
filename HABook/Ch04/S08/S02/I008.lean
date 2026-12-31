module

public import HASpec.Ch04.S08.S02.I008
import all HigherAlgebra.Operad.HomotopyTensorProduct
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherAlgebra.Quasicategory.HomotopyCategoryFiber
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HABook

section Fiber

variable {B : Type u} [SmallCategory B] {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve B}
  {M N : B} {a : X _⦋0⦌}

/-- A vertical edge is invertible in the fiber precisely when its image is coCartesian. -/
private theorem fiber_isIso_iff_cocartesian
    {x y : (nerveFiber p M) _⦋0⦌} (e : Edge x y) :
    IsIso (homMk e) ↔ IsCocartesianEdge p (SSet.yonedaEquiv.symm (e.map (nerveFiberι p M)).edge) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let e' := e.map (nerveFiberι p M)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsIso (homMk e') := by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso _ _
    exact isCocartesianEdge_of_isIso_homMk p e'
  · exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).2
      (nonempty_invStruct_of_nerveFiber_edge e h)

/-- Cancellation against the fixed coCartesian lift gives the multiplication criterion. -/
private theorem multiplication_iff
    {x y : (nerveFiber p M) _⦋0⦌} (m : Edge x y)
    {c : Edge a ((nerveFiberι p M).app (op ⦋0⦌) x)}
    {μ : Edge a ((nerveFiberι p M).app (op ⦋0⦌) y)}
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm c.edge))
    (τ : Edge.CompStruct c (m.map (nerveFiberι p M)) μ) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm m.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm μ.edge) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  exact (isEquivalenceEdge_edge_iff m).trans
    ((fiber_isIso_iff_cocartesian m).trans (isCocartesianEdge_iff_of_compStruct τ hc))

/-- Naturality of the chosen transport identifies the section composite with the algebra's
unit triangle, up to the coCartesian lift of the base identity. -/
private theorem multiplication_section {f : M ⟶ N} {g : N ⟶ M} (hfg : f ≫ g = 𝟙 M)
    {x y : (nerveFiber p N) _⦋0⦌} {v : (nerveFiber p M) _⦋0⦌}
    {F : nerveFiber p N ⟶ nerveFiber p M} {K : nerveFiber p N ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ K = nerveFiberι p N) (h₁ : ι₁ ≫ K = F ≫ nerveFiberι p M)
    (hK : K ≫ p = snd _ _ ≫ HigherToposTheory.nerveEdge g)
    (hc : ∀ z : (nerveFiber p N) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const z) (𝟙 _) ≫ K))
    (d : Edge x y) (m : Edge (F.app (op ⦋0⦌) y) v)
    {l : Edge ((nerveFiberι p M).app (op ⦋0⦌) v) ((nerveFiberι p N).app (op ⦋0⦌) x)}
    {η : Edge ((nerveFiberι p M).app (op ⦋0⦌) v) ((nerveFiberι p N).app (op ⦋0⦌) y)}
    {c : Edge ((nerveFiberι p N).app (op ⦋0⦌) y) ((F ≫ nerveFiberι p M).app (op ⦋0⦌) y)}
    {μ : Edge ((nerveFiberι p N).app (op ⦋0⦌) y) ((nerveFiberι p M).app (op ⦋0⦌) v)}
    (hl : IsCocartesianLift p l f)
    (ec : SSet.yonedaEquiv.symm c.edge = lift (SSet.const y) (𝟙 _) ≫ K)
    (τ₁ : Edge.CompStruct l (d.map (nerveFiberι p N)) η)
    (τ₂ : Edge.CompStruct c (m.map (nerveFiberι p M)) μ)
    (hημ : homMk η ≫ homMk μ = 𝟙 _) :
    IsIso (homMk (d.map F) ≫ homMk m) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨cₓ, ecₓ⟩ := exists_edge_of_cylinder K h₀ h₁ x
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct l cₓ
  have hk : IsCocartesianEdge p (SSet.yonedaEquiv.symm k.edge) :=
    (isCocartesianEdge_iff_of_compStruct τ hl.2).1 (ecₓ ▸ hc x)
  have hk₀ : EdgeOver p k (𝟙 M) := hfg ▸ EdgeOver.comp τ hl.1 (edgeOver_of_cylinder hK ecₓ)
  have : IsIso (homMk k) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge k hk
      ⟨(Edge.InvStruct.invStructId _).ofEq ((nerve.σ₀_mk₀_eq M).trans hk₀.symm)⟩)
  obtain ⟨q, ⟨τq⟩⟩ := exists_compStruct (d.map F) m
  have hn := HigherAlgebra.Operad.homMk_map_comp_homMk_of_cylinder K h₀ h₁ d ecₓ ec
  have hd : (d.map F).map (nerveFiberι p M) = d.map (F ≫ nerveFiberι p M) :=
    Edge.ext rfl
  have h : homMk k ≫ homMk (q.map (nerveFiberι p M)) = 𝟙 _ := by
    rw [← homMk_comp_homMk τ, ← homMk_comp_homMk (τq.map (nerveFiberι p M))]
    simpa only [Category.assoc, hd] using
      calc
        homMk l ≫ (homMk cₓ ≫ homMk (d.map (F ≫ nerveFiberι p M))) ≫
            homMk (m.map (nerveFiberι p M))
            = homMk l ≫ (homMk (d.map (nerveFiberι p N)) ≫ homMk c) ≫
                homMk (m.map (nerveFiberι p M)) := by rw [← hn]
        _ = homMk η ≫ homMk μ := by
          simp only [Category.assoc]
          rw [reassoc_of% (homMk_comp_homMk τ₁), homMk_comp_homMk τ₂]
        _ = 𝟙 _ := hημ
  have : IsIso (homMk (q.map (nerveFiberι p M))) := isIso_of_hom_comp_eq_id _ h
  rw [homMk_comp_homMk τq]
  exact isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback p _) q

end Fiber

/-- In a slice mapping space, carrying a fixed edge to a coCartesian edge is invariant under
equivalence, including after restricting to a full subcategory of maps. -/
private theorem fixedEdge_isClosedUnderIsomorphisms {S X : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (P : ObjectProperty (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)).HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun A : (fullSubcategory _ P : SSet.{u}).HomotopyCategory ↦
        IsCocartesianEdge p (e ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p)
          (HomotopyCategory.objEquiv A).1).left)) where
  of_iso {A B} i hA := by
    have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
    have : (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    have : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
    let j := (mapHomotopyCategory (fullSubcategory _ P).ι).mapIso i
    obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso j
    exact (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e).mp hA

/-- Compose the images of two consecutive edges in the nerve. -/
private theorem homMk_nerve_comp {B : Type u} [SmallCategory B] {X : SSet.{u}}
    (A : nerve B ⟶ X) {M N K : B} (f : M ⟶ N) (g : N ⟶ K) :
    homMk ((nerve.edgeMk f).map A) ≫ homMk ((nerve.edgeMk g).map A) =
      homMk ((nerve.edgeMk (f ≫ g)).map A) :=
  homMk_comp_homMk (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map A)

private theorem edgeMap_nerve {B : Type u} [SmallCategory B] {X : SSet.{u}}
    (A : nerve B ⟶ X) {M N : B} (f : M ⟶ N) :
    SSet.yonedaEquiv.symm ((nerve.edgeMk f).map A).edge = nerveEdge f ≫ A :=
  (SSet.yonedaEquiv_symm_comp _ _).symm

/-- The image of the identity triangle supplies the algebra unit law. -/
private theorem section_unit_triangle {B : Type u} [SmallCategory B] {X : SSet.{u}}
    (A : nerve B ⟶ X) {M N : B} {f : M ⟶ N} {g : N ⟶ M} (hfg : f ≫ g = 𝟙 M)
    {x y : X _⦋0⦌} {η : Edge x y} {μ : Edge y x}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hy : y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N))
    (hη : SSet.yonedaEquiv.symm η.edge = nerveEdge f ≫ A)
    (hμ : SSet.yonedaEquiv.symm μ.edge = nerveEdge g ≫ A) :
    homMk η ≫ homMk μ = 𝟙 _ := by
  subst x y
  obtain rfl : η = (nerve.edgeMk f).map A :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hη.trans (edgeMap_nerve A f).symm))
  obtain rfl : μ = (nerve.edgeMk g).map A :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hμ.trans (edgeMap_nerve A g).symm))
  refine (homMk_nerve_comp A f g).trans ?_
  rw [hfg, nerve.edgeMk_id]
  have hid : (Edge.id ((nerveEquiv (C := B)).symm M)).map A =
      Edge.id (A.app (op ⦋0⦌) (nerveEquiv.symm M)) :=
    Edge.ext (SSet.σ_naturality_apply A (0 : Fin 1) (nerveEquiv.symm M))
  rw [hid]
  exact HomotopyCategory.homMk_id _

end HABook
