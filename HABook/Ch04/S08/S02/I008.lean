module

public import HASpec.Ch04.S08.S02.I008
-- The cylinder naturality lemma is internal to the homotopy tensor product module.
import all HigherAlgebra.Operad.HomotopyTensorProduct
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherAlgebra.Quasicategory.HomotopyCategoryFiber
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SheafStalks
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

section Projection

variable {B : Type u} [SmallCategory B] {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve B}
  {L M N : B}

/-- The comparison of two lifts belongs to the target fiber. -/
private theorem fiber_lift_comparison {a : X _⦋0⦌} {x y : (nerveFiber p M) _⦋0⦌}
    {f : L ⟶ M} {e : Edge a ((nerveFiberι p M).app (op ⦋0⦌) x)}
    {e' : Edge a ((nerveFiberι p M).app (op ⦋0⦌) y)}
    (he : IsCocartesianLift p e f) (he' : IsCocartesianLift p e' f) :
    ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, IsIso s ∧
      homMk e ≫ (mapHomotopyCategory (nerveFiberι p M)).map s = homMk e' := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨k, hki, ⟨τ⟩, hk'⟩ := he.exists_invStruct he'
  obtain ⟨s, hs⟩ := exists_nerveFiber_edge k hk'
  have hsk : s.map (nerveFiberι p M) = k := Edge.ext hs
  have : IsIso (homMk (s.map (nerveFiberι p M))) := by
    rw [hsk]
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hki
  refine ⟨homMk s, isIso_homMk_of_isPullback_point (IsPullback.of_hasPullback p _) s, ?_⟩
  rw [mapHomotopyCategory_map_homMk, hsk]
  exact homMk_comp_homMk τ

/-- Naturality of one inert projection compares the projected unit edge with the actual
unit edge in the one-input fiber. -/
private theorem compare_projection {f : L ⟶ N} {g : N ⟶ M}
    {x y : (nerveFiber p N) _⦋0⦌} {v w : (nerveFiber p M) _⦋0⦌} {a : X _⦋0⦌}
    {F : nerveFiber p N ⟶ nerveFiber p M} {K : nerveFiber p N ⊗ Δ[1] ⟶ X}
    (hF : IsEdgeTransport p (nerve.edgeMk g) F K) (d : Edge x y) (e : Edge v w)
    {l : Edge a ((nerveFiberι p N).app (op ⦋0⦌) x)}
    {η : Edge a ((nerveFiberι p N).app (op ⦋0⦌) y)}
    {r : Edge ((nerveFiberι p N).app (op ⦋0⦌) y) ((nerveFiberι p M).app (op ⦋0⦌) w)}
    {b : Edge a ((nerveFiberι p M).app (op ⦋0⦌) v)}
    (hl : IsCocartesianLift p l f) (hr : IsCocartesianLift p r g)
    (hb : IsCocartesianLift p b (f ≫ g))
    (τ : Edge.CompStruct l (d.map (nerveFiberι p N)) η)
    (hη : homMk η ≫ homMk r = homMk b ≫ homMk (e.map (nerveFiberι p M))) :
    ∃ (s : HomotopyCategory.mk v ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌) x))
      (t : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌) y)),
      IsIso s ∧ IsIso t ∧ s ≫ homMk (d.map F) = homMk e ≫ t := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨cₓ, ecₓ, bcₓ, hcₓ⟩ := hF.exists_edge x
  obtain ⟨cᵧ, ecᵧ, bcᵧ, hcᵧ⟩ := hF.exists_edge y
  obtain ⟨k, ⟨τk⟩⟩ := exists_compStruct l cₓ
  have hk : IsCocartesianLift p k (f ≫ g) :=
    ⟨EdgeOver.comp τk hl.1 bcₓ, (isCocartesianEdge_iff_of_compStruct τk hl.2).1 hcₓ⟩
  obtain ⟨s, hs, hs'⟩ := fiber_lift_comparison hb hk
  obtain ⟨t, ht, ht'⟩ := fiber_lift_comparison hr (show IsCocartesianLift p cᵧ g from ⟨bcᵧ, hcᵧ⟩)
  refine ⟨s, t, hs, ht, ?_⟩
  let U := mapHomotopyCategory (nerveFiberι p M)
  let π := homotopyCategoryToBase p
  have sq := isFiberInclusion_mapHomotopyCategory
    (M := M) (IsPullback.of_hasPullback p (SSet.const (ComposableArrows.mk₀ M)))
  have hnat := HigherAlgebra.Operad.homMk_map_comp_homMk_of_cylinder K
    hF.ι₀_comp hF.ι₁_comp d ecₓ ecᵧ
  have hd : homMk (d.map (F ≫ nerveFiberι p M)) = U.map (homMk (d.map F)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext rfl)
  change homMk (d.map (nerveFiberι p N)) ≫ homMk cᵧ =
    homMk cₓ ≫ homMk (d.map (F ≫ nerveFiberι p M)) at hnat
  erw [hd] at hnat
  have : π.IsStronglyCocartesian (f ≫ g) (homMk b) := hb.isStronglyCocartesian_homMk
  have hlift₁ : π.IsHomLift (𝟙 M) (U.map (s ≫ homMk (d.map F))) := sq.isHomLift_map _
  have hlift₂ : π.IsHomLift (𝟙 M) (U.map (homMk e ≫ t)) := sq.isHomLift_map _
  have eq : U.map (s ≫ homMk (d.map F)) = U.map (homMk e ≫ t) := by
    refine @Functor.IsStronglyCocartesian.ext _ _ _ _ π _ _ _ _ (f ≫ g) (homMk b)
      this _ _ (𝟙 M) _ _ hlift₁ hlift₂ ?_
    change homMk b ≫ U.map (s ≫ homMk (d.map F)) = homMk b ≫ U.map (homMk e ≫ t)
    erw [Functor.map_comp, Functor.map_comp, ← Category.assoc (homMk b), hs',
      ← homMk_comp_homMk τk, Category.assoc, ← hnat, reassoc_of% (homMk_comp_homMk τ),
      ← ht', ← Category.assoc (homMk η), hη, Category.assoc, mapHomotopyCategory_map_homMk]
    rfl
  exact (sq.existsUnique_map_eq _ hlift₁).unique rfl eq.symm

end Projection

section Symmetry

open CartesianMonoidalCategory (fst)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherAlgebra.FinitePointed (ρ toOne)


private def swapTwo : (FinitePointed.obj.{u} 2) ⟶ (FinitePointed.obj.{u} 2) :=
  ⟨Option.map fun i ↦ ⟨i.down.rev⟩, rfl⟩

private theorem swapTwo_ρ₀ : swapTwo ≫ ρ (FinitePointed.obj.{u} 2) ⟨0⟩ = ρ (FinitePointed.obj.{u} 2) ⟨1⟩ := by
  apply FinitePointed.hom_ext
  rintro (_ | ⟨i⟩)
  · rfl
  · fin_cases i <;> rfl

private theorem swapTwo_ρ₁ : swapTwo ≫ ρ (FinitePointed.obj.{u} 2) ⟨1⟩ = ρ (FinitePointed.obj.{u} 2) ⟨0⟩ := by
  apply FinitePointed.hom_ext
  rintro (_ | ⟨i⟩)
  · rfl
  · fin_cases i <;> rfl

private theorem swapTwo_toOne : swapTwo ≫ toOne (FinitePointed.obj.{u} 2) = toOne (FinitePointed.obj.{u} 2) := by
  apply FinitePointed.hom_ext
  rintro (_ | i) <;> rfl

private theorem transport_comp_areHomotopic {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsCocartesianFibration p) {M N K : FinitePointed.{u}}
    {f : M ⟶ N} {g : N ⟶ K} {h : M ⟶ K} (hfg : f ≫ g = h)
    {F : nerveFiber p M ⟶ nerveFiber p N} {G : nerveFiber p N ⟶ nerveFiber p K}
    {J : nerveFiber p M ⟶ nerveFiber p K} {Kf Kg Kh}
    (hf : IsEdgeTransport p (nerve.edgeMk f) F Kf)
    (hg : IsEdgeTransport p (nerve.edgeMk g) G Kg)
    (hh : IsEdgeTransport p (nerve.edgeMk h) J Kh) : AreHomotopic (F ≫ G) J := by
  have : InnerFibration p := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge
    p).1 hp).1
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g h).2 hfg
  obtain ⟨_, h⟩ := hf.exists_comp τ hg
  exact h.areHomotopic hp hh

/-- The two projections of the fixed Segal comparison give a categorical equivalence. -/
private theorem binary_segal_equivalence {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : HigherAlgebra.Operad.IsInfinityOperad p)
    {F₀ F₁ : nerveFiber p (FinitePointed.obj.{u} 2) ⟶ nerveFiber p (FinitePointed.obj.{u} 1)} {K₀ K₁}
    (h₀ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj.{u} 2) ⟨0⟩)) F₀ K₀)
    (h₁ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj.{u} 2) ⟨1⟩)) F₁ K₁) :
    SSet.categoricalEquivalences (lift F₀ F₁) := by
  let C := nerveFiber p (FinitePointed.obj.{u} 1)
  let F : ULift.{u} (Fin 2) → (nerveFiber p (FinitePointed.obj.{u} 2) ⟶ C) := fun i ↦ ![F₀, F₁] i.down
  have hP : SSet.categoricalEquivalences (Pi.lift F) :=
    (HigherAlgebra.Operad.isInfinityOperad_iff_forall_categoricalEquivalences hp).1 hop (FinitePointed.obj.{u} 2) F
      (fun ⟨i⟩ ↦ by
        fin_cases i
        · exact ⟨K₀, h₀.ι₀_comp, h₀.ι₁_comp, h₀.comp_eq, h₀.isCocartesianEdge⟩
        · exact ⟨K₁, h₁.ι₀_comp, h₁.ι₁_comp, h₁.comp_eq, h₁.isCocartesianEdge⟩)
  let π₀ := Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨0⟩
  let π₁ := Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨1⟩
  let J : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ≅ C ⊗ C :=
    ⟨lift π₀ π₁, Pi.lift (fun i ↦ ![fst C C, snd C C] i.down), by
      apply Pi.hom_ext
      rintro ⟨i⟩
      fin_cases i
      · simp [π₀]
      · simp [π₁], by
      apply CartesianMonoidalCategory.hom_ext
      · simp [π₀]
      · simp [π₁]⟩
  have eq : Pi.lift F ≫ J.hom = lift F₀ F₁ := by
    dsimp only [J]
    rw [CartesianMonoidalCategory.comp_lift]
    simp [F, π₀, π₁]
  rw [← eq]
  have : IsIso J.hom := J.isIso_hom
  exact SSet.categoricalEquivalences.comp_mem _ _ hP (SSet.categoricalEquivalences.of_isIso _)

/-- Transport along the transposition swaps the projections and fixes the active fold. -/
private theorem tensor_swap {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : HigherAlgebra.Operad.IsInfinityOperad p)
    {F₀ F₁ H : nerveFiber p (FinitePointed.obj.{u} 2) ⟶ nerveFiber p (FinitePointed.obj.{u} 1)} {K₀ K₁ K}
    (h₀ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj.{u} 2) ⟨0⟩)) F₀ K₀)
    (h₁ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj.{u} 2) ⟨1⟩)) F₁ K₁)
    (hH : IsEdgeTransport p (nerve.edgeMk (toOne (FinitePointed.obj.{u} 2))) H K)
    {T : nerveFiber p (FinitePointed.obj.{u} 1) ⊗ nerveFiber p (FinitePointed.obj.{u} 1) ⟶ nerveFiber p (FinitePointed.obj.{u} 1)}
    (hT : AreHomotopic (lift F₀ F₁ ≫ T) H) :
    AreHomotopic (lift (snd _ _) (fst _ _) ≫ T) T := by
  obtain ⟨W, _, hW⟩ := exists_isEdgeTransport hp (nerve.edgeMk swapTwo)
  have h₀' := transport_comp_areHomotopic hp swapTwo_ρ₀ hW h₀ h₁
  have h₁' := transport_comp_areHomotopic hp swapTwo_ρ₁ hW h₁ h₀
  have hH' := transport_comp_areHomotopic hp swapTwo_toOne hW hH hH
  have hS := AreHomotopic.lift h₀' h₁'
  erw [← CartesianMonoidalCategory.comp_lift] at hS
  have hcomm : lift F₀ F₁ ≫ lift (snd _ _) (fst _ _) = lift F₁ F₀ := by
    rw [CartesianMonoidalCategory.comp_lift]
    simp
  apply ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (binary_segal_equivalence hp hop h₀ h₁)).areHomotopic_of_comp
  rw [← Category.assoc, hcomm]
  exact (hS.symm.comp_right T).trans (by
    erw [Category.assoc]
    exact (hT.comp_left W).trans (hH'.trans hT.symm))

end Symmetry

section Algebra

open HigherAlgebra.FinitePointed (IsInert ρ toOne)


private def insertOne : (FinitePointed.obj.{u} 1) ⟶ (FinitePointed.obj.{u} 2) :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

private def dropOne : (FinitePointed.obj.{u} 1) ⟶ (FinitePointed.obj.{u} 0) :=
  ⟨fun _ ↦ none, rfl⟩

private theorem insertOne_fold : insertOne ≫ toOne (FinitePointed.obj.{u} 2) = 𝟙 (FinitePointed.obj.{u} 1) := by
  apply FinitePointed.hom_ext
  rintro (_ | i)
  · rfl
  · obtain rfl := FinitePointed.eq_up_zero i
    rfl

private theorem insertOne_ρ₀ : insertOne ≫ ρ (FinitePointed.obj.{u} 2) ⟨0⟩ = 𝟙 (FinitePointed.obj.{u} 1) := by
  apply FinitePointed.hom_ext
  rintro (_ | i)
  · rfl
  · obtain rfl := FinitePointed.eq_up_zero i
    rfl

private theorem insertOne_ρ₁ : insertOne ≫ ρ (FinitePointed.obj.{u} 2) ⟨1⟩ = dropOne ≫ toOne (FinitePointed.obj.{u} 0) := by
  apply FinitePointed.hom_ext
  rintro (_ | i) <;> rfl

private def algebraEdge {X : SSet.{u}} (A : FinitePointed.nerve.{u} ⟶ X)
    {M N : FinitePointed.{u}} (f : M ⟶ N) {x y : X _⦋0⦌}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hy : y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N)) : Edge x y :=
  ((nerve.edgeMk f).map A).ofEq hx.symm hy.symm

private theorem algebraEdge_map {X : SSet.{u}} (A : FinitePointed.nerve.{u} ⟶ X)
    {M N : FinitePointed.{u}} (f : M ⟶ N) {x y : X _⦋0⦌}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hy : y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N)) :
    SSet.yonedaEquiv.symm (algebraEdge A f hx hy).edge = nerveEdge f ≫ A := edgeMap_nerve A f

private theorem algebraEdge_comp {X : SSet.{u}} (A : FinitePointed.nerve.{u} ⟶ X)
    {L M N : FinitePointed.{u}} {f : L ⟶ M} {g : M ⟶ N} {h : L ⟶ N} (hfg : f ≫ g = h)
    {x y z : X _⦋0⦌}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ L))
    (hy : y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hz : z = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N)) :
    homMk (algebraEdge A f hx hy) ≫ homMk (algebraEdge A g hy hz) =
      homMk (algebraEdge A h hx hz) := by
  subst x y z
  exact (homMk_nerve_comp A f g).trans (by subst h; rfl)

private theorem algebraEdge_isCocartesianLift {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (A : FinitePointed.nerve.{u} ⟶ X) (hA : A ≫ p = 𝟙 _)
    (hA' : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N), IsInert f →
      IsCocartesianEdge p (nerveEdge f ≫ A))
    {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsInert f) {x y : X _⦋0⦌}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hy : y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N)) :
    IsCocartesianLift p (algebraEdge A f hx hy) f := by
  refine ⟨?_, (algebraEdge_map A f hx hy).symm ▸ hA' f hf⟩
  exact ConcreteCategory.congr_hom (congr_app hA (op ⦋1⦌)) (nerve.edgeMk f).edge

end Algebra

/-- The natural comparisons of the inert projections identify the two arrows after tensoring,
up to isomorphism at each end. -/
private theorem tensor_map_isIso_iff {C D : SSet.{u}} [C.Quasicategory]
    {F₀ F₁ H : D ⟶ C} {T : C ⊗ C ⟶ C}
    (hH : HigherToposTheory.AreHomotopic (lift F₀ F₁ ≫ T) H)
    {x y : D _⦋0⦌} (d : Edge x y) {a b b' : C _⦋0⦌} (e : Edge b b')
    (s₀ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (F₀.app (op ⦋0⦌) x))
    (s₁ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk (F₁.app (op ⦋0⦌) x))
    (t₀ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (F₀.app (op ⦋0⦌) y))
    (t₁ : HomotopyCategory.mk b' ⟶ HomotopyCategory.mk (F₁.app (op ⦋0⦌) y))
    [IsIso s₀] [IsIso s₁] [IsIso t₀] [IsIso t₁]
    (h₀ : s₀ ≫ homMk (d.map F₀) = t₀)
    (h₁ : s₁ ≫ homMk (d.map F₁) = homMk e ≫ t₁) :
    IsIso (homMk (d.map H)) ↔
      IsEquivalenceEdge (lift (SSet.const a) (SSet.yonedaEquiv.symm e.edge) ≫ T) := by
  let G := Truncated.HomotopyCategory.BinaryProduct.inverse
    ((truncation 2).obj C) ((truncation 2).obj C) ⋙ mapHomotopyCategory T
  let s := CategoryTheory.Prod.mkHom s₀ s₁
  let t := CategoryTheory.Prod.mkHom t₀ t₁
  let v := CategoryTheory.Prod.mkHom (homMk (d.map F₀)) (homMk (d.map F₁))
  let w := CategoryTheory.Prod.mkHom (𝟙 (HomotopyCategory.mk a)) (homMk e)
  have hsq : s ≫ v = w ≫ t := by
    apply Prod.ext
    · exact h₀.trans (Category.id_comp t₀).symm
    · exact h₁
  have : IsIso s := (CategoryTheory.isIso_prod_iff _ _).2 ⟨‹IsIso s₀›, ‹IsIso s₁›⟩
  have : IsIso t := (CategoryTheory.isIso_prod_iff _ _).2 ⟨‹IsIso t₀›, ‹IsIso t₁›⟩
  have hs : IsIso (G.map s) := Functor.map_isIso _ _
  have ht : IsIso (G.map t) := Functor.map_isIso _ _
  have hf : IsIso (G.map v) ↔ IsIso (G.map w) := by
    rw [← isIso_comp_left_iff (G.map s), ← isIso_comp_right_iff (G.map w) (G.map t),
      ← Functor.map_comp, ← Functor.map_comp, hsq]
  obtain ⟨j⟩ := hH.nonempty_mapHomotopyCategory_iso
  have hj := j.hom.naturality (homMk d)
  simp only [mapHomotopyCategory_map_homMk] at hj
  have heq : G.map v = homMk (d.map (lift F₀ F₁ ≫ T)) := by
    change (mapHomotopyCategory T).map
      ((Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map v) = _
    dsimp only [v]
    erw [Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk,
      mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext rfl)
  have hd : IsIso (homMk (d.map H)) ↔ IsIso (G.map v) := by
    refine ((isIso_comp_left_iff (j.hom.app (HomotopyCategory.mk x)) _).symm.trans ?_)
    exact (congrArg IsIso hj.symm).to_iff.trans
      ((isIso_comp_right_iff _ (j.hom.app (HomotopyCategory.mk y))).trans
        (congrArg IsIso heq.symm).to_iff)
  let wEdge : Edge (X := C ⊗ C) (a, b) (a, b') := (Edge.id a).tensor e
  have hw : G.map w = homMk (wEdge.map T) := by
    change (mapHomotopyCategory T).map
      ((Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map w) = _
    dsimp only [w]
    erw [Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_id_homMk,
      mapHomotopyCategory_map_homMk]
    rfl
  have hmap : SSet.yonedaEquiv.symm (wEdge.map T).edge =
      lift (SSet.const a) (SSet.yonedaEquiv.symm e.edge) ≫ T := by
    refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (· ≫ T) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · erw [CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_eq.2
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map f.op a) (Subsingleton.elim _ _))
    · erw [CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_symm_comp]
      rfl
  rw [← hmap]
  exact hd.trans (hf.trans ((congrArg IsIso hw).to_iff.trans (isEquivalenceEdge_edge_iff _).symm))

/-- Higher Algebra, Definition 4.8.2.8 and the unit characterization on p. 718. -/
public theorem idempotentCommutativeAlgebra : HASpec.idempotentCommutativeAlgebra.{u} := by
  unfold HASpec.idempotentCommutativeAlgebra
  intro inert ρ β ι₁₂ one isInfinityOperad inertEdge isOperadMap isOperadCocartesianFibration
    Fun map CAlg fiber inc induced isUnit X hX p hpOp C isIdemProp CAlgIdem
  have hp : HigherToposTheory.IsCocartesianFibration p := hpOp.1
  have hop' : HigherAlgebra.Operad.IsInfinityOperad (p ≫ 𝟙 _) := hpOp.2
  have hop : HigherAlgebra.Operad.IsInfinityOperad p :=
    (congrArg (fun q : X ⟶ FinitePointed.nerve.{u} ↦
      (show Prop from HigherAlgebra.Operad.IsInfinityOperad q)) (Category.comp_id p)).mp hop'
  have ip : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration (Over.mk p).hom := ip
  have : (Fun (𝟙 FinitePointed.nerve.{u}) p).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (CAlg p : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  refine ⟨fixedEdge_isClosedUnderIsomorphisms p _ _, HigherToposTheory.fullSubcategory_quasicategory _,
    ?_⟩
  intro A unit A₁ a₂ T eq₁ eq₂ _ F₀ F₁ H Hβ hF₀ hF₁ β₀ β₁ hβ hβc hT
    A₀ e m x₁₂ d_id eFac mFac dFac eMap
  obtain ⟨c₀, u₀, hc₀, hc₀base, hu₀, ⟨τu⟩⟩ := eFac
  obtain ⟨c₂, μ₂, hc₂, hμ₂, ⟨τm⟩⟩ := mFac
  obtain ⟨d₁₂, a₁₂, hd₁₂, hd₁₂base, ha₁₂, ⟨τd⟩⟩ := dFac
  have hmul := (isEquivalenceEdge_edge_iff m).trans
    ((fiber_isIso_iff_cocartesian m).trans
      (isCocartesianEdge_iff_of_compStruct τm (hc₂ ▸ hβc a₂)))
  have hmIdem : IsEquivalenceEdge (SSet.yonedaEquiv.symm m.edge) ↔
      isIdemProp (HomotopyCategory.mk A) := by
    change _ ↔ IsCocartesianEdge p (nerveEdge (β (FinitePointed.obj 2)) ≫ map A.1)
    rw [← hμ₂]
    exact hmul
  have hsection : IsIso (homMk (d_id.map H) ≫ homMk m) :=
    multiplication_section (f := insertOne) (g := FinitePointed.toOne (FinitePointed.obj 2))
      insertOne_fold β₀ β₁ hβ hβc d_id m ⟨hd₁₂base, hd₁₂⟩ hc₂ τd τm
      (section_unit_triangle (map A.1) insertOne_fold eq₁ eq₂ ha₁₂ hμ₂)
  refine ⟨hmIdem, hsection, ?_⟩
  let S := map A.1
  have hS : isOperadMap (𝟙 FinitePointed.nerve.{u}) p S :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 A.2
  have hS' {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : FinitePointed.IsInert f) :
      IsCocartesianEdge p (nerveEdge f ≫ S) := by
    apply (hS.2 (nerveEdge f) ⟨⟨M, N, f, Category.comp_id _, hf⟩, ?_⟩).2
    exact (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
      fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩
  let r₀ := algebraEdge S (ρ (FinitePointed.obj 2) ⟨0⟩) eq₂ eq₁
  let r₁ := algebraEdge S (ρ (FinitePointed.obj 2) ⟨1⟩) eq₂ eq₁
  let b := algebraEdge S dropOne eq₁ (rfl : A₀ = _)
  have hr₀ : IsCocartesianLift p r₀ (ρ (FinitePointed.obj 2) ⟨0⟩) :=
    algebraEdge_isCocartesianLift S hS.1 hS' _ (FinitePointed.isInert_ρ _ ⟨0⟩) eq₂ eq₁
  have hr₁ : IsCocartesianLift p r₁ (ρ (FinitePointed.obj 2) ⟨1⟩) :=
    algebraEdge_isCocartesianLift S hS.1 hS' _ (FinitePointed.isInert_ρ _ ⟨1⟩) eq₂ eq₁
  have hb := algebraEdge_isCocartesianLift S hS.1 hS' dropOne
    (fun i ↦ i.down.elim0) eq₁ (rfl : A₀ = _)
  have ha : a₁₂ = algebraEdge S insertOne eq₁ eq₂ :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (ha₁₂.trans (algebraEdge_map S _ eq₁ eq₂).symm))
  have hu : u₀ = algebraEdge S (β (FinitePointed.obj 0)) rfl eq₁ :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hu₀.trans (algebraEdge_map S _ rfl eq₁).symm))
  have h₀ : homMk a₁₂ ≫ homMk r₀ =
      homMk (Edge.id ((inc p one).app (op ⦋0⦌) A₁)) ≫ homMk ((Edge.id A₁).map (inc p one)) := by
    -- The retained input projects to the identity of the algebra.
    have h := section_unit_triangle S insertOne_ρ₀ eq₁ eq₂ ha₁₂ (algebraEdge_map S _ eq₂ eq₁)
    erw [h, HomotopyCategory.homMk_id, Category.id_comp]
    erw [← mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨b', ⟨τb⟩⟩ := exists_compStruct b c₀
  have hb' : IsCocartesianLift p b' (insertOne ≫ ρ (FinitePointed.obj 2) ⟨1⟩) := by
    erw [insertOne_ρ₁]
    exact ⟨EdgeOver.comp τb hb.1 hc₀base, (isCocartesianEdge_iff_of_compStruct τb hb.2).1 hc₀⟩
  have h₁ : homMk a₁₂ ≫ homMk r₁ = homMk b' ≫ homMk (e.map (inc p one)) := by
    rw [← homMk_comp_homMk τb, Category.assoc, homMk_comp_homMk τu]
    exact (congrArg (fun q ↦ homMk q ≫ homMk r₁) ha).trans
      ((algebraEdge_comp S insertOne_ρ₁ eq₁ eq₂ eq₁).trans
        ((algebraEdge_comp S rfl eq₁ (rfl : A₀ = _) eq₁).symm.trans
          (congrArg (fun q ↦ homMk b ≫ homMk q) hu.symm)))
  obtain ⟨K₀, k₀, k₀', k₀p, k₀c⟩ := hF₀
  obtain ⟨K₁, k₁, k₁', k₁p, k₁c⟩ := hF₁
  let h₀tr : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj 2) ⟨0⟩)) F₀ K₀ :=
    ⟨k₀, k₀', k₀p, k₀c⟩
  let h₁tr : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj 2) ⟨1⟩)) F₁ K₁ :=
    ⟨k₁, k₁', k₁p, k₁c⟩
  let hβtr : IsEdgeTransport p (nerve.edgeMk (β (FinitePointed.obj 2))) H Hβ :=
    ⟨β₀, β₁, hβ, hβc⟩
  have hid : IsCocartesianLift p (Edge.id ((inc p one).app (op ⦋0⦌) A₁))
      (insertOne ≫ ρ (FinitePointed.obj 2) ⟨0⟩) := by
    erw [insertOne_ρ₀]
    have : IsIso (homMk (Edge.id ((inc p one).app (op ⦋0⦌) A₁))) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact ⟨EdgeOver.id (nerveFiber_over A₁), isCocartesianEdge_of_isIso_homMk p _⟩
  obtain ⟨s₀, t₀, hs₀, ht₀, hn₀⟩ :=
    compare_projection h₀tr d_id (Edge.id A₁) ⟨hd₁₂base, hd₁₂⟩ hr₀ hid τd h₀
  obtain ⟨s₁, t₁, hs₁, ht₁, hn₁⟩ :=
    compare_projection h₁tr d_id e ⟨hd₁₂base, hd₁₂⟩ hr₁ hb' τd h₁
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hn₀
  have hright := tensor_map_isIso_iff hT d_id e s₀ s₁ t₀ t₁ hn₀ hn₁
  have hleft : IsEquivalenceEdge (lift eMap (SSet.const A₁) ≫ T) ↔
      IsEquivalenceEdge (lift (SSet.const A₁) eMap ≫ T) := by
    have hswap := (tensor_swap hp hop h₀tr h₁tr hβtr hT).comp_left (lift (SSet.const A₁) eMap)
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst] at hswap
    exact HigherToposTheory.isEquivalenceEdge_iff_of_areHomotopic hswap
  have he : IsIso (homMk (d_id.map H)) ↔ IsIso (homMk m) := by
    constructor
    · intro hi
      exact IsIso.of_isIso_comp_left (homMk (d_id.map H)) (homMk m)
    · intro hi
      exact IsIso.of_isIso_comp_right (homMk (d_id.map H)) (homMk m)
  have hright' : isIdemProp (HomotopyCategory.mk A) ↔
      IsEquivalenceEdge (lift (SSet.const A₁) eMap ≫ T) :=
    hmIdem.symm.trans ((isEquivalenceEdge_edge_iff m).trans (he.symm.trans hright))
  exact ⟨fun h ↦ ⟨hright'.1 h, hleft.2 (hright'.1 h)⟩, fun h ↦ hright'.2 h.1⟩

end HABook
