module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.FiberFinalObjects
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import HigherAlgebra.Quasicategory.MappingSpaceProductSigma
import HigherAlgebra.Quasicategory.TransportRelativeLimits
import HigherToposTheory.Chapter5.PresentableFibrations
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.CartesianFibrations

/-!
# Cartesian edges and mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. An edge
`e : x ⟶ y` over `r` is `p`-Cartesian if and only if composition with `e` is an equivalence from the
mapping spaces to `x` over `f` to the mapping spaces to `y` over `f ≫ r`. In the language of
decompositions of mapping spaces, `e` is a decomposition with one member.

Let `p` be a coCartesian fibration and `z` a final object of the fiber over `N`. Then all mapping
spaces to `z` over a morphism with target `N` are contractible. In other words, they decompose along
the empty family. Members of a decomposition with contractible mapping spaces can be left out
(`IsMappingSpaceProduct.of_option`).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  homotopyOfCoherentCylinder)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve C}
  {M N R : C}

/-- An edge is Cartesian if and only if composition with it is an equivalence on the mapping spaces
over each morphism. -/
theorem isCartesianEdge_iff_isMappingSpaceProduct {x y : X _⦋0⦌} {e : Edge x y} {r : N ⟶ R}
    (he : EdgeOver p e r) :
    IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ (z : X _⦋0⦌) (M : C) (f : M ⟶ N), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
        IsMappingSpaceProduct p (fun _ : PUnit.{u + 1} ↦ r) f z x (fun _ ↦ y) fun _ ↦ e := by
  have h (k : (Δ[1] : SSet.{u}) ⟶ X) : 𝟙 _ ≫ k = k := Category.id_comp k
  exact trivialKanFibrations_relativeComparison_iff_isMappingSpaceProduct (k := stdSimplex.δ 0)
    (l := stdSimplex.δ 1) (a := fun _ ↦ 𝟙 _) (by
      rw [stdSimplex.δ_one_eq_const]
      exact LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialVertex 1)
    (Cofan.IsColimit.mk _ (fun c ↦ c.inj PUnit.unit) (fun c j ↦ Category.id_comp _)
      fun c m hm ↦ (Category.id_comp m).symm.trans (hm PUnit.unit))
    (fun _ ↦ e) (fun _ ↦ 𝟙 _) (fun _ ↦ Category.comp_id _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))
    (fun _ ↦ h _) (fun _ ↦ he) he.source

/-- Two Cartesian edges over the same morphism with the same target differ by an isomorphism of the
homotopy category that lies over the identity. -/
theorem exists_isIso_homMk_of_isCartesianEdge {x x' y : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y}
    {r : N ⟶ R} (he : EdgeOver p e r) (he' : EdgeOver p e' r)
    (hc : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hc' : IsCartesianEdge p (SSet.yonedaEquiv.symm e'.edge)) :
    ∃ k : Edge x x', EdgeOver p k (𝟙 N) ∧ IsIso (homMk k) ∧ homMk k ≫ homMk e' = homMk e := by
  rw [isCartesianEdge_iff_isMappingSpaceProduct he] at hc
  rw [isCartesianEdge_iff_isMappingSpaceProduct he'] at hc'
  obtain ⟨k, hk, τ⟩ := (hc' x N (𝟙 N) he.source).exists_edge (fun _ ↦ e) fun _ ↦ by simpa
  obtain ⟨l, hl, σ⟩ := (hc x' N (𝟙 N) he'.source).exists_edge (fun _ ↦ e') fun _ ↦ by simpa
  have hτ := nonempty_compStruct_iff.1 (τ PUnit.unit)
  have hσ := nonempty_compStruct_iff.1 (σ PUnit.unit)
  refine ⟨k, hk, ⟨homMk l, ?_, ?_⟩, hτ⟩
  · obtain ⟨m, hm⟩ := exists_compStruct k l
    rw [nonempty_compStruct_iff.1 hm, ← homMk_id]
    refine (hc x N (𝟙 N) he.source).homMk_eq (by simpa using hk.comp hm.some hl)
      (EdgeOver.id he.source) fun _ ↦ ?_
    rw [← nonempty_compStruct_iff.1 hm, Category.assoc, hσ, hτ, homMk_id, Category.id_comp]
  · obtain ⟨m, hm⟩ := exists_compStruct l k
    rw [nonempty_compStruct_iff.1 hm, ← homMk_id]
    refine (hc' x' N (𝟙 N) he'.source).homMk_eq (by simpa using hl.comp hm.some hk)
      (EdgeOver.id he'.source) fun _ ↦ ?_
    rw [← nonempty_compStruct_iff.1 hm, Category.assoc, hτ, hσ, homMk_id, Category.id_comp]

/-- The mapping spaces to an object decompose along its degenerate edge. -/
theorem isMappingSpaceProduct_id {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    (f : M ⟶ N) {z : X _⦋0⦌} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) :
    IsMappingSpaceProduct p (fun _ : PUnit.{u + 1} ↦ 𝟙 N) f z x (fun _ ↦ x) fun _ ↦ Edge.id x := by
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  refine (isCartesianEdge_iff_isMappingSpaceProduct (EdgeOver.id hx)).1 ?_ z M f hz
  rw [HigherToposTheory.yonedaEquiv_symm_id_edge]
  exact HigherToposTheory.isPCartesianEdge_const p x

/-- A map between simplicial sets that lift against all monomorphisms is a homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_of_rlp_terminal {A B : SSet.{u}} (f : A ⟶ B)
    (hA : (monomorphisms SSet.{u}).rlp (terminal.from A))
    (hB : (monomorphisms SSet.{u}).rlp (terminal.from B)) : HasSimplicialHomotopyInverse f := by
  have := hA (⊥ : B.Subcomplex).ι (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι (terminal.from A)
    (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hA
    (f := f ≫ sq.lift) (g := 𝟙 A) rfl (terminalIsTerminal.hom_ext _ _)
  obtain ⟨H', h₀', h₁', -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hB
    (f := sq.lift ≫ f) (g := 𝟙 B) rfl (terminalIsTerminal.hom_ext _ _)
  exact ⟨sq.lift, ⟨homotopyOfCoherentCylinder H h₀ h₁⟩, ⟨homotopyOfCoherentCylinder H' h₀' h₁'⟩⟩

/-- A decomposition of mapping spaces can be reindexed along a bijection. -/
theorem IsMappingSpaceProduct.comp_equiv {J J' : Type u} (ε : J ≃ J') {R : J' → C}
    {r : ∀ j, N ⟶ R j} {f : M ⟶ N} {x y : X _⦋0⦌} {z : J' → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (h : IsMappingSpaceProduct p r f x y z e) :
    IsMappingSpaceProduct p (fun j ↦ r (ε j)) f x y (fun j ↦ z (ε j)) fun j ↦ e (ε j) := by
  refine IsMappingSpaceProduct.of_equiv ε.symm ?_
  have H (g : J' → J') (hg : g = id) :
      IsMappingSpaceProduct p (fun j ↦ r (g j)) f x y (fun j ↦ z (g j)) fun j ↦ e (g j) := by
    subst hg
    exact h
  exact H (fun j ↦ ε (ε.symm j)) (funext ε.apply_symm_apply)

/-- The composite of an isomorphism over the identity with a Cartesian edge is Cartesian. The
composite is taken in the homotopy category. -/
theorem isCartesianEdge_of_isIso_homMk_comp {x x' y : X _⦋0⦌} {k : Edge x x'} {e' : Edge x' y}
    {e : Edge x y} {r : N ⟶ R} (hk : EdgeOver p k (𝟙 N)) (hk' : IsIso (homMk k))
    (he' : EdgeOver p e' r) (hc : IsCartesianEdge p (SSet.yonedaEquiv.symm e'.edge))
    (h : homMk k ≫ homMk e' = homMk e) : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 h
  have he : EdgeOver p e r := by simpa using hk.comp τ he'
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).1 hk'
  refine (isCartesianEdge_iff_isMappingSpaceProduct he).2 fun z M f hz ↦ ?_
  have h₁ : IsMappingSpaceProduct p (fun _ : PUnit.{u + 1} ↦ 𝟙 N) f z x (fun _ ↦ x') fun _ ↦ k :=
    (isMappingSpaceProduct_id hk.source f hz).of_invStruct (fun _ ↦ EdgeOver.id hk.source)
      (fun _ ↦ hk) (fun _ ↦ I) (fun _ ↦ hk) fun _ ↦ Edge.CompStruct.idComp k
  have h₂ := h₁.sigma (fun _ ↦ (isCartesianEdge_iff_isMappingSpaceProduct he').1 hc z M _ hz)
    (fun _ ↦ hk) (fun _ _ ↦ he') fun _ _ ↦ τ
  simp only [Category.id_comp] at h₂
  exact h₂.comp_equiv (Equiv.uniqueSigma fun _ : PUnit.{u + 1} ↦ PUnit.{u + 1}).symm

/-- Let `p` be a coCartesian fibration and `z` a final object of the fiber over `N`. Then the
mapping spaces to `z` over a morphism with target `N` decompose along the empty family, that is,
they are contractible. -/
theorem isMappingSpaceProduct_of_isFinal_fiber (hp : IsCocartesianFibration p)
    {z : (pullback p (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ nerve C)) _⦋0⦌}
    (hz : IsFinal _ z) {J : Type u} [IsEmpty J] {R : J → C} (r : ∀ j, N ⟶ R j) (f : M ⟶ N)
    {w : X _⦋0⦌} (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ M) {y : J → X _⦋0⦌}
    (e : ∀ j, Edge ((pullback.fst p _).app (op ⦋0⦌) z) (y j)) :
    IsMappingSpaceProduct p r f w ((pullback.fst p _).app (op ⦋0⦌) z) y e := by
  let B (j : J) : SSet.{u} := strictFiber p (ComposableArrows.mk₀ (R j))
  let F : strictFiber p (ComposableArrows.mk₀ N) ⟶ ∏ᶜ B := Pi.lift fun j ↦ isEmptyElim j
  obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_discreteCone (J := J)
    ((pullback.fst p _).app (op ⦋0⦌) z) (fun j ↦ isEmptyElim j) fun j ↦ isEmptyElim j
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc (fun j ↦ isEmptyElim j)
    (fun j ↦ isEmptyElim j) ?_).1 ((isRelativeLimitDiagram_iff_of_isEdgeTransport (J := J) hp
      (g := fun j ↦ isEmptyElim j) (F := F) (H := fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j) z
      hc fun j ↦ isEmptyElim j).2 fun x ↦ ?_) w M f hw
  · exact strictFiber_over z
  · have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
    have := quasicategory_pullback_const p (ComposableArrows.mk₀ N)
    have : (∏ᶜ B).Quasicategory := ⟨fun _ _ _ _ _ ↦
      ⟨Pi.lift fun j ↦ isEmptyElim j, Pi.hom_ext _ _ fun j ↦ isEmptyElim j⟩⟩
    refine hasSimplicialHomotopyInverse_of_rlp_terminal _
      ((LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1
        hz _)
      ((LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1
        (fun n g _ ↦ ⟨Pi.lift fun j ↦ isEmptyElim j, Pi.hom_ext _ _ fun j ↦ isEmptyElim j⟩) _)

/-- Suppose that the mapping spaces to `y` decompose along a family of edges, and that the mapping
spaces to the target of the edge with index `none` are contractible. Then the mapping spaces to `y`
decompose along the other edges. -/
theorem IsMappingSpaceProduct.of_option {J : Type u} {R : Option J → C} {r : ∀ j, N ⟶ R j}
    {f : M ⟶ N} {x y : X _⦋0⦌} {z : Option J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (h : IsMappingSpaceProduct p r f x y z e) (he : ∀ j, EdgeOver p (e j) (r j))
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (h₀ : IsMappingSpaceProduct p (fun _ : PEmpty.{u + 1} ↦ 𝟙 (R none)) (f ≫ r none) x (z none)
      (fun _ ↦ z none) fun _ ↦ Edge.id (z none)) :
    IsMappingSpaceProduct p (fun j ↦ r (some j)) f x y (fun j ↦ z (some j))
      fun j ↦ e (some j) := by
  let L (j : Option J) : Type u := j.elim PEmpty.{u + 1} fun _ ↦ PUnit.{u + 1}
  have h' (j) : IsMappingSpaceProduct p (fun _ : L j ↦ 𝟙 (R j)) (f ≫ r j) x (z j) (fun _ ↦ z j)
      fun _ ↦ Edge.id (z j) := by
    cases j with
    | none => exact h₀
    | some j => exact isMappingSpaceProduct_id (he _).target _ hx
  have H := h.sigma h' he (fun j _ ↦ EdgeOver.id (he j).target)
    fun j _ ↦ Edge.CompStruct.compId (e j)
  simp only [Category.comp_id] at H
  exact H.comp_equiv (Equiv.ofBijective (fun j ↦ (⟨some j, PUnit.unit⟩ : Σ j, L j))
    ⟨fun i j h ↦ Option.some_injective _ (congrArg Sigma.fst h), by
      rintro ⟨- | j, l⟩
      · exact l.elim
      · exact ⟨j, rfl⟩⟩)

end HigherAlgebra.Quasicategory
