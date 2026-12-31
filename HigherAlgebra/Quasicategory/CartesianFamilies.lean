module

public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.SlicePullbackComparison

/-!
# Transport functors of a Cartesian fibration

Let `p : X ⟶ S` be a Cartesian fibration, let `g` be an edge of `S` from `s` to `t` and let
`G : X_t ⟶ X_s` be a functor associated to `g`. By definition `G` comes with a family of Cartesian
edges over `g` from the objects `G(x)` to the objects `x`.

Conversely, let `h` be a family of Cartesian edges over `g` that is indexed by a simplicial set `B`.
The sources of the edges are a diagram `F₀ : B ⟶ X_s` and the targets are a diagram
`F₁ : B ⟶ X_t`. We show that `F₀` is equivalent to the composite of `F₁` and `G`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} {g : (Δ[1] : SSet.{u}) ⟶ S}

private theorem edgeEndpointFiberIso_inv_fst (i : Fin 2) :
    (SimplicialCorrespondence.edgeEndpointFiberIso p g i).inv ≫ pullback.fst _ _ ≫
      pullback.fst p g = pullback.fst _ _ := by
  rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]

/-- A functor associated to an edge `g` of the base of a Cartesian fibration is the source of a
family of Cartesian edges over `g` whose target is the identity. -/
theorem exists_cartesianFamily_of_isAssociatedRight (hp : IsCartesianFibration p)
    {G : strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶
      strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    (hG : (IntervalCorrespondence.ofEdge p g).IsAssociatedRight G) :
    ∃ h : strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⊗ Δ[1] ⟶ X,
      h ≫ p = snd _ _ ≫ g ∧ ι₀ ≫ h = G ≫ pullback.fst _ _ ∧ ι₁ ≫ h = pullback.fst _ _ ∧
        ∀ x, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ h) := by
  obtain ⟨H, h₀, h₁, h₂, hH⟩ :
      ∃ H : strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⊗ Δ[1] ⟶ pullback p g,
        ι₀ ≫ H = G ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p g 0).inv ≫
          pullback.fst _ _ ∧
        ι₁ ≫ H = (SimplicialCorrespondence.edgeEndpointFiberIso p g 1).inv ≫ pullback.fst _ _ ∧
        H ≫ pullback.snd p g = snd _ _ ∧
        ∀ x, IsCartesianEdge (pullback.snd p g) (lift (SSet.const x) (𝟙 _) ≫ H) :=
    hG.elim fun H hH ↦ ⟨H.hom, H.atSource, H.atTarget, H.over, hH⟩
  refine ⟨H ≫ pullback.fst p g, ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₂]
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc, edgeEndpointFiberIso_inv_fst]
  · rw [← Category.assoc, h₁, Category.assoc, edgeEndpointFiberIso_inv_fst]
  · rw [← Category.assoc]
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p g) _).1 (hH x)

/-- Two families of Cartesian edges over `g` with the same target have equivalent sources. In
`SliceClassification.areHomotopic_source_of_isCartesianEdge` the sources are equivalent as functors
to the total space; here they are equivalent as functors to the fiber, and the base is any
simplicial set. -/
theorem areHomotopic_of_cartesianFamilies (hp : IsCartesianFibration p) {B : SSet.{u}}
    {h h' : B ⊗ Δ[1] ⟶ X} (hh : h ≫ p = snd _ _ ≫ g) (hh' : h' ≫ p = snd _ _ ≫ g)
    (ht : ι₁ ≫ h = ι₁ ≫ h') (hc : ∀ x, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ h))
    (hc' : ∀ x, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ h'))
    {F F' : B ⟶ strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    (hF : ι₀ ≫ h = F ≫ pullback.fst _ _) (hF' : ι₀ ≫ h' = F' ≫ pullback.fst _ _) :
    AreHomotopic F F' := by
  have := hp.innerFibration
  obtain ⟨-, T, -, -, -, -, h₀, h₁, hT⟩ := exists_fiberPullbackComparison hp g h h' hh hh' ht hc'
  refine areHomotopic_of_pointwise_isIso T (pullback.hom_ext (h₀.trans hF) ?_)
    (pullback.hom_ext (h₁.trans hF') ?_) fun x ↦ (hT x).2 (hc x)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Let `G` be a functor associated to an edge `g` of the base of a Cartesian fibration. A family of
Cartesian edges over `g` with source `F₀` and target `F₁` gives an equivalence between `F₀` and the
composite of `F₁` and `G`. -/
theorem areHomotopic_comp_of_isAssociatedRight (hp : IsCartesianFibration p)
    {G : strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶
      strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    (hG : (IntervalCorrespondence.ofEdge p g).IsAssociatedRight G) {B : SSet.{u}}
    {h : B ⊗ Δ[1] ⟶ X} (hh : h ≫ p = snd _ _ ≫ g)
    (hc : ∀ x, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ h))
    {F₀ : B ⟶ strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    {F₁ : B ⟶ strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))}
    (h₀ : ι₀ ≫ h = F₀ ≫ pullback.fst _ _) (h₁ : ι₁ ≫ h = F₁ ≫ pullback.fst _ _) :
    AreHomotopic F₀ (F₁ ≫ G) := by
  obtain ⟨k, hk, hk₀, hk₁, hkc⟩ := exists_cartesianFamily_of_isAssociatedRight hp hG
  refine areHomotopic_of_cartesianFamilies hp hh (h' := (F₁ ▷ Δ[1]) ≫ k) ?_ ?_ hc (fun x ↦ ?_) h₀ ?_
  · rw [Category.assoc, hk, whiskerRight_snd_assoc]
  · rw [ι₁_comp_assoc, hk₁, h₁]
  · have hx : lift (SSet.const x) (𝟙 _) ≫ (F₁ ▷ Δ[1]) =
        lift (SSet.const (F₁.app (op ⦋0⦌) x)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, hx]
    exact hkc _
  · rw [ι₀_comp_assoc, hk₀, Category.assoc]

end HigherAlgebra.Quasicategory
