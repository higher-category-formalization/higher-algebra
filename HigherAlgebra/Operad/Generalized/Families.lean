module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Families of ∞-operads

Let `C` be a quasicategory. A `C`-family of ∞-operads is a categorical fibration
`p : O ⟶ C ⊗ N(Fin∗)` with the following properties.

* Inert morphisms have `p`-coCartesian lifts inside the fibers over the objects of `C`
  (`HasFiberwiseInertLifts`).
* If an object `x` over `(c, N)` has inert edges over the morphisms `ρ N i` inside the fiber over
  `c`, then `x` is a product relative to `p` with these edges (`HasInertRelativeProducts`).
* The fiber over each object of `C` is an ∞-operad (`HasOperadFibers`).

An edge of `O` is inert if it is `p`-coCartesian, its image in `N(Fin∗)` is inert, and its image in
`C` is an equivalence (`IsFamilyInertEdge`).

The projection of `C ⊗ N(Fin∗)` to itself is a `C`-family of ∞-operads (`isOperadFamily_id`). The
total space of a family is a quasicategory, and its degenerate edges are inert.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge simplicialLeftCone
  simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {X Y C O : SSet.{u}}

/-- A simplicial set that is isomorphic over `N(Fin∗)` to an ∞-operad is an ∞-operad. -/
theorem IsInfinityOperad.of_isIso [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (h : IsInfinityOperad p) {q : Y ⟶ FinitePointed.nerve.{u}} (k : Y ⟶ X) [IsIso k]
    (hk : k ≫ p = q) : ∃ _ : Y.Quasicategory, IsInfinityOperad q := by
  obtain ⟨hY, hY', -⟩ := IsInfinityOperad.of_isPullback_nerve
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hk]⟩ : IsPullback k q p (𝟙 _)) h
    isInfinityOperad_id
  rw [Category.comp_id] at hY'
  exact ⟨hY, hY'⟩

variable (p : O ⟶ C ⊗ FinitePointed.nerve.{u})

/-- An edge of a family of ∞-operads over `C` is inert if it is coCartesian, its image in `N(Fin∗)`
is inert, and its image in `C` is an equivalence. -/
def IsFamilyInertEdge (e : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
  IsCocartesianEdge p e ∧
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge f ∧ IsInert f) ∧
    IsEquivalenceEdge (e ≫ p ≫ fst C FinitePointed.nerve.{u})

/-- Inert morphisms have coCartesian lifts with given source inside the fibers over `C`. -/
def HasFiberwiseInertLifts : Prop :=
  ∀ (c₀ : C _⦋0⦌) (M N : FinitePointed.{u}) (α : M ⟶ N), IsInert α → ∀ x : O _⦋0⦌,
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
    (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ O,
      stdSimplex.δ 1 ≫ e = SSet.const x ∧
      e ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
      e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge α ∧
      IsCocartesianEdge p e

/-- Inert edges over the morphisms `ρ N i` with common source `x` inside a fiber over `C` come from
exactly one cone with cone point `x`, and this cone is a limit relative to `p`. -/
def HasInertRelativeProducts : Prop :=
  ∀ (c₀ : C _⦋0⦌) (N : FinitePointed.{u}) (x : O _⦋0⦌)
      (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)),
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
    (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
    (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧
      f i ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
      f i ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge (ρ N i) ∧
      IsFamilyInertEdge p (f i)) →
    (∃! c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O,
      simplicialLeftConePoint.app _ ≫ c = SSet.const x ∧ ∀ i, discreteConeLeg i ≫ c = f i) ∧
    ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O,
      (simplicialLeftConePoint.app _ ≫ c = SSet.const x ∧ ∀ i, discreteConeLeg i ≫ c = f i) →
      IsRelativeLimitDiagram p c

/-- The fiber of a simplicial set over `C ⊗ N(Fin∗)` over an object of `C`. It is reducibly equal to
`HigherToposTheory.vertexFibre (p ≫ fst C _) c₀`, so lemmas for either form apply to both. -/
noncomputable abbrev familyFiber (c₀ : C _⦋0⦌) : SSet.{u} :=
  pullback (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)

/-- The projection of the fiber over an object of `C` to `N(Fin∗)`. -/
noncomputable abbrev familyFiberMap (c₀ : C _⦋0⦌) :
    familyFiber p c₀ ⟶ FinitePointed.nerve.{u} :=
  pullback.fst _ _ ≫ p ≫ snd C FinitePointed.nerve.{u}

/-- The fiber over each object of `C` is an ∞-operad. -/
def HasOperadFibers : Prop :=
  ∀ c₀ : C _⦋0⦌, ∃ _ : (familyFiber p c₀).Quasicategory, IsInfinityOperad (familyFiberMap p c₀)

/-- A categorical fibration `p : O ⟶ C ⊗ N(Fin∗)` is a **`C`-family of ∞-operads** if inert
morphisms have coCartesian lifts inside the fibers over `C`, inert edges over the morphisms `ρ N i`
form products relative to `p`, and the fibers over `C` are ∞-operads. -/
def IsOperadFamily : Prop :=
  IsCategoricalFibration p ∧ HasFiberwiseInertLifts p ∧ HasInertRelativeProducts p ∧
    HasOperadFibers p

variable {p}

/-- The condition on inert edges over the morphisms `ρ N i`, in terms of relative products. -/
theorem hasInertRelativeProducts_iff : HasInertRelativeProducts p ↔
    ∀ (c₀ : C _⦋0⦌) (N : FinitePointed.{u}) (x : O _⦋0⦌)
      (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)),
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
    (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
    (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧
      f i ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
      f i ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge (ρ N i) ∧
      IsFamilyInertEdge p (f i)) → IsRelativeProduct p x f :=
  ⟨fun h c₀ N x f hx hN hf ↦ by
      obtain ⟨⟨c, hc, -⟩, h⟩ := h c₀ N x f hx hN hf
      exact ⟨c, hc.1, hc.2, h c hc⟩,
    fun h c₀ N x f hx hN hf ↦ ⟨existsUnique_discreteCone x f fun i ↦ (hf i).1,
      fun _ hc ↦ (isRelativeProduct_iff hc.1 hc.2).1 (h c₀ N x f hx hN hf)⟩⟩

private theorem isCocartesianEdge_id (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCocartesianEdge (𝟙 X) e :=
  (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun n d c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

variable (C) in
/-- The identity of `C ⊗ N(Fin∗)` is a `C`-family of ∞-operads. -/
theorem isOperadFamily_id : IsOperadFamily (𝟙 (C ⊗ FinitePointed.nerve.{u})) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun c₀ M N α _ x hx hM ↦ ?_,
    hasInertRelativeProducts_iff.2 fun _ _ x f _ _ hf ↦ ?_, fun c₀ ↦ ?_⟩
  · refine ⟨lift (SSet.const c₀) (nerveEdge α), ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, b⟩ := x
      obtain rfl : a = c₀ := hx
      obtain rfl : b = ComposableArrows.mk₀ M := hM
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, SSet.comp_const]
        rfl
      · rw [Category.assoc, lift_snd]
        exact δ_one_nerveEdge α
    · rw [Category.id_comp, lift_fst]
    · rw [Category.id_comp, lift_snd]
    · exact isCocartesianEdge_id _
  · obtain ⟨c, hc, -⟩ := existsUnique_discreteCone x f fun i ↦ (hf i).1
    exact ⟨c, hc.1, hc.2, isRelativeLimitDiagram_id _⟩
  · have h : pullback.fst (𝟙 (C ⊗ FinitePointed.nerve.{u}) ≫ fst C FinitePointed.nerve.{u})
        (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) ≫ fst C FinitePointed.nerve.{u} =
          SSet.const c₀ := by
      simpa only [Category.id_comp, SSet.comp_const] using pullback.condition
        (f := 𝟙 _ ≫ fst C FinitePointed.nerve.{u}) (g := (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))
    have h' : familyFiberMap (𝟙 (C ⊗ FinitePointed.nerve.{u})) c₀ =
        pullback.fst _ _ ≫ snd C FinitePointed.nerve.{u} := by
      exact congrArg (_ ≫ ·) (Category.id_comp _)
    have : IsIso (familyFiberMap (𝟙 (C ⊗ FinitePointed.nerve.{u})) c₀) := by
      refine ⟨pullback.lift (lift (SSet.const c₀) (𝟙 _)) (stdSimplex.isTerminalObj₀.from _) ?_,
        pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          (stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩
      · rw [Category.id_comp, lift_fst, SSet.comp_const]
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_fst, SSet.comp_const,
          Category.id_comp, h]
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_snd, Category.comp_id,
          Category.id_comp, h']
      · rw [h', pullback.lift_fst_assoc, lift_snd]
    exact isInfinityOperad_id.of_isIso (familyFiberMap _ c₀) (Category.comp_id _)

section

variable [C.Quasicategory]

private theorem quasicategory_prod : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
  quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})

/-- The source of a categorical fibration to `C ⊗ N(Fin∗)` is a quasicategory. -/
theorem quasicategory_of_isCategoricalFibration_prod (h : IsCategoricalFibration p) :
    O.Quasicategory := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration h
  have := quasicategory_prod (C := C)
  exact quasicategory_of_innerFibration p

/-- The total space of a family of ∞-operads is a quasicategory. -/
theorem IsOperadFamily.quasicategory (h : IsOperadFamily p) : O.Quasicategory :=
  quasicategory_of_isCategoricalFibration_prod h.1

/-- The degenerate edges of a family of ∞-operads are inert. -/
theorem IsOperadFamily.isFamilyInertEdge_const (h : IsOperadFamily p) (x : O _⦋0⦌) :
    IsFamilyInertEdge p (SSet.const x) := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration h.1
  have := quasicategory_prod (C := C)
  obtain ⟨M, N, f, hf, hf'⟩ := const_mem_inertEdges
    ((p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x)
  refine ⟨(HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x), ⟨M, N, f, ?_, hf'⟩, ?_⟩
  · rw [SSet.const_comp]
    exact hf
  · rw [SSet.const_comp]
    exact HigherToposTheory.isEquivalenceEdge_const _

end

end HigherAlgebra.Operad
