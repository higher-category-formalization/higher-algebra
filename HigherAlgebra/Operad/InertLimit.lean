module

public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Families of inert edges as relative limits

Let `p` be a map from a quasicategory to the nerve of the category of finite pointed sets. Suppose
that inert morphisms have coCartesian lifts and that mapping spaces over `N` decompose along the
morphisms `ρ N i`.

Let `g i : N ⟶ K i` be inert morphisms that identify the set of ordinary elements of `N` with the
disjoint union of those of the `K i`. Then mapping spaces to an object `x` over `N` decompose along
coCartesian lifts of the `g i` (`isMappingSpaceProduct_of_isInert`). It follows that a cone over a
discrete diagram whose legs are such lifts is a limit relative to `p`
(`isRelativeLimitDiagram_of_isInertEdge`). For a fibration of ∞-operads such a cone is also a limit
relative to the fibration (`IsOperadFibration.isRelativeLimitDiagram_of_isInertEdge`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (nerveEdge simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {X Y : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}} {J : Type u}
  {N : FinitePointed.{u}} {K : J → FinitePointed.{u}} {g : ∀ i, N ⟶ K i} {x : X _⦋0⦌}

/-- Let `g i : N ⟶ K i` be inert morphisms that identify the set of ordinary elements of `N` with
the disjoint union of those of the `K i`. Then mapping spaces to an object over `N` decompose along
coCartesian lifts of the `g i`. -/
theorem isMappingSpaceProduct_of_isInert (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p)
    (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin N.arity))
    (hg : ∀ i, IsInert (g i)) (hα : ∀ s, (g s.1).toFun (some (α s)) = some s.2)
    {y : J → X _⦋0⦌} {e : ∀ i, Edge x (y i)} (he : ∀ i, IsCocartesianLift p (e i) (g i))
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) {M : FinitePointed.{u}} (f : M ⟶ N)
    {z : X _⦋0⦌} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) :
    IsMappingSpaceProduct p g f z x y e := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  choose w d hd using fun i j ↦
    h₁ (K i) _ (ρ (K i) j) (FinitePointed.isInert_ρ (K i) j) (y i) (he i).1.target
  choose c τ using fun i j ↦ exists_compStruct (e i) (d i j)
  have hr (s : Σ i, ULift.{u} (Fin (K i).arity)) : g s.1 ≫ ρ (K s.1) s.2 = ρ N (α s) :=
    comp_ρ_eq (hg s.1) (hα s)
  have hc (s : Σ i, ULift.{u} (Fin (K i).arity)) :
      IsCocartesianLift p (c s.1 s.2) (g s.1 ≫ ρ (K s.1) s.2) :=
    ⟨(he s.1).1.comp (τ s.1 s.2).some (hd s.1 s.2).1,
      (isCocartesianEdge_iff_of_compStruct (τ s.1 s.2).some (he s.1).2).1 (hd s.1 s.2).2⟩
  refine .of_sigma (t := fun i ↦ ρ (K i)) (c := c) (.of_equiv α.symm ?_)
    (fun i ↦ h₂ M (K i) (f ≫ g i) z (y i) hz (he i).1.target (w i) (d i) (hd i))
    (fun i ↦ (he i).1) (fun i j ↦ (hd i j).1) fun i j ↦ (τ i j).some
  have hr' (j) : g (α.symm j).1 ≫ ρ (K (α.symm j).1) (α.symm j).2 = ρ N j :=
    (hr _).trans (congrArg (ρ N) (α.apply_symm_apply j))
  rw [show (fun j ↦ g (α.symm j).1 ≫ ρ (K (α.symm j).1) (α.symm j).2) = ρ N from funext hr']
  exact h₂ M N f z x hz hx _ _ fun j ↦ hr' j ▸ hc (α.symm j)

omit [X.Quasicategory] in
/-- If an inert edge lies over a morphism, then this morphism is inert. -/
private theorem isInert_of_isInertEdge {M N : FinitePointed.{u}} {g : M ⟶ N}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsInertEdge p e) (hg : e ≫ p = nerveEdge g) : IsInert g := by
  obtain ⟨⟨M', N', f, hf, hi⟩, -⟩ := he
  have h : Arrow.mk f = Arrow.mk g := ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective (hf.symm.trans hg))
  have key (a : Arrow FinitePointed.{u}) (ha : Arrow.mk f = a) : IsInert a.hom := ha ▸ hi
  exact key _ h

/-- Let `g i : N ⟶ K i` be morphisms that identify the set of ordinary elements of `N` with the
disjoint union of those of the `K i`. Consider a cone over a discrete diagram whose cone point `x`
lies over `N` and whose legs are inert edges over the `g i`. This cone is a limit relative
to `p`. -/
theorem isRelativeLimitDiagram_of_isInertEdge (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p)
    (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin N.arity))
    (hα : ∀ s, (g s.1).toFun (some (α s)) = some s.2)
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hc : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x)
    (hl : ∀ i, IsInertEdge p (discreteConeLeg i ≫ c))
    (hg : ∀ i, (discreteConeLeg i ≫ c) ≫ p = nerveEdge (g i)) : IsRelativeLimitDiagram p c := by
  have hs (i : J) : stdSimplex.δ 1 ≫ discreteConeLeg i ≫ c = SSet.const x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) (δ_one_discreteConeLeg i)).trans hc)
  let e (i : J) : Edge x (X.δ 0 (SSet.yonedaEquiv (discreteConeLeg i ≫ c))) :=
    Edge.mk (SSet.yonedaEquiv (discreteConeLeg i ≫ c))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hs, SSet.yonedaEquiv_const]) rfl
  have he (i) : SSet.yonedaEquiv.symm (e i).edge = discreteConeLeg i ≫ c :=
    Equiv.symm_apply_apply _ _
  have he' (i) : IsCocartesianLift p (e i) (g i) :=
    ⟨(symm_edge_comp_eq_nerveEdge_iff (e i) (g i)).1 ((congrArg (· ≫ p) (he i)).trans (hg i)),
      (he i).symm ▸ (hl i).2⟩
  exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc (fun i ↦ (he i).symm)
    (fun i ↦ (he' i).1) hx).2 fun z M f hz ↦
      isMappingSpaceProduct_of_isInert h₁ h₂ α (fun i ↦ isInert_of_isInertEdge (hl i) (hg i)) hα he'
        hx f hz

/-- Let `F : X ⟶ Y` be a fibration of ∞-operads. A cone in `X` over a discrete diagram whose legs
are inert edges is a limit relative to `F` if the legs lie over morphisms `g i : N ⟶ K i` that
identify the set of ordinary elements of `N` with the disjoint union of those of the `K i`. -/
theorem IsOperadFibration.isRelativeLimitDiagram_of_isInertEdge [Y.Quasicategory]
    {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y} (hF : IsOperadFibration p q F)
    (hp₁ : HasInertLifts p) (hp₂ : HasSegalMappingSpaces p) (hq₁ : HasInertLifts q)
    (hq₂ : HasSegalMappingSpaces q)
    (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin N.arity))
    (hα : ∀ s, (g s.1).toFun (some (α s)) = some s.2)
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hc : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x)
    (hl : ∀ i, IsInertEdge p (discreteConeLeg i ≫ c))
    (hg : ∀ i, (discreteConeLeg i ≫ c) ≫ p = nerveEdge (g i)) : IsRelativeLimitDiagram F c := by
  obtain ⟨⟨rfl, hF'⟩, hF''⟩ := hF
  have : InnerFibration F := hF''.innerFibration
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine (isRelativeLimitDiagram_iff_comp F q ?_).2
    (Operad.isRelativeLimitDiagram_of_isInertEdge hp₁ hp₂ α hα hx hc hl hg)
  refine Operad.isRelativeLimitDiagram_of_isInertEdge (x := F.app _ x) (g := g) hq₁ hq₂ α hα hx
    ?_ (fun i ↦ ?_) fun i ↦ ?_
  · rw [← Category.assoc, hc, SSet.const_comp]
  · simpa only [Category.assoc] using hF' _ (hl i)
  · rw [← hg i]
    simp only [Category.assoc]

end HigherAlgebra.Operad
