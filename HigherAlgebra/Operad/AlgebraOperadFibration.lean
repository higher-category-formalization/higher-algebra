module

public import HigherAlgebra.Operad.Bifunctor
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.PreoperadMonoidal
import HigherAlgebra.Operad.RelativeCocartesianEdge
import HigherAlgebra.Operad.SmashWeakEquivalences
import HigherAlgebra.Quasicategory.CocartesianExponentials
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.ProductEdges
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation

/-!
# The ∞-operad of algebras over a bifunctor

Let `f : P × Q ⟶ R` be a bifunctor of ∞-operads and `u : X ⟶ R` a fibration of ∞-operads. We
consider a map `π : A ⟶ P` and a map `E : A × Q ⟶ X` over `f` with the following universal property
(`IsUniversalAlgebraFamily`): maps `K ⟶ A` over `P` correspond to the maps `K × Q ⟶ X` over `f` that
preserve inert edges of `Q` at each vertex of `K`. So a vertex of `A` over `v` is a map `Q ⟶ X` over
`f(v, -)` that preserves inert edges.

* `A` is an ∞-operad and `π` is a fibration of ∞-operads (`exists_isOperadFibration`).
* An edge `α` of `A` is inert if and only if its image in `P` is inert and `E(α, x)` is inert for
  every object `x` of `Q` over `⟨1⟩` (`isInertEdge_iff`).
* If `u` is a coCartesian fibration, then so is `π` (`isCocartesianFibration`), and an edge `α` of
  `A` is `π`-coCartesian if and only if `E(α, x)` is `u`-coCartesian for every object `x` of `Q`
  over `⟨1⟩` (`isCocartesianEdge_iff`).

For the first statement we mark the edges `α` of `A` with inert image such that `E(α, β)` is inert
for every inert edge `β`. Then a lifting problem for `π` against a trivial cofibration `K ⟶ L` of
∞-preoperads is the same as a lifting problem for `u` against the marked smash product of `K ⟶ L`
with `Q`. This product is a trivial cofibration, and `u` is a fibration in the model structure for
∞-operads. Hence `π` is a fibration in the model structure, and the marked edges of `A` are its
inert edges. The reduction to objects over `⟨1⟩` is
`IsOperadBifunctor.isCocartesianEdge_of_forall_one`. The statements on coCartesian fibrations follow
from the lifting properties of `u` for families of edges indexed by `Q`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherAlgebra.FinitePointed (IsInert smashFunctor)
open HigherAlgebra.Operad.SmashPattern (POp baseMap)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration MarkedSSet MarkedSSetOver
  yonedaEquiv_symm_id_edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {A P Q R X : SSet.{u}}

/-- Let `f : P × Q ⟶ R` and `u : X ⟶ R` be maps. The map `E : A × Q ⟶ X` over `f` is the universal
family of algebras over `P` if maps `K ⟶ A` over `P` correspond to the maps `K × Q ⟶ X` over `f`
that send every pair of a vertex of `K` and an inert edge of `Q` to an inert edge of `X`. -/
structure IsUniversalAlgebraFamily (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) (f : P ⊗ Q ⟶ R) (u : X ⟶ R) (π : A ⟶ P)
    (E : A ⊗ Q ⟶ X) : Prop where
  /-- The universal family lies over `f`. -/
  comp_eq : E ≫ u = π ▷ Q ≫ f
  /-- The universal family preserves inert edges of `Q` at each vertex of `A`. -/
  isInertEdge (v : A _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ Q) :
    IsInertEdge q β → IsInertEdge s (lift (SSet.const v) β ≫ E)
  /-- Every family with these two properties comes from a unique map to `A` over `P`. -/
  existsUnique {K : SSet.{u}} (k : K ⟶ P) (F : K ⊗ Q ⟶ X) : F ≫ u = k ▷ Q ≫ f →
    (∀ (v : K _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ Q),
      IsInertEdge q β → IsInertEdge s (lift (SSet.const v) β ≫ F)) →
    ∃! h : K ⟶ A, h ≫ π = k ∧ h ▷ Q ≫ E = F

namespace IsUniversalAlgebraFamily

variable {q : Q ⟶ FinitePointed.nerve.{u}} {s : X ⟶ FinitePointed.nerve.{u}} {f : P ⊗ Q ⟶ R}
  {u : X ⟶ R} {π : A ⟶ P} {E : A ⊗ Q ⟶ X}

/-- Two maps to the base of the universal family are equal if they agree over `P` and give the same
family. -/
theorem hom_ext (hE : IsUniversalAlgebraFamily q s f u π E) {K : SSet.{u}} {g h : K ⟶ A}
    (h₁ : g ≫ π = h ≫ π) (h₂ : g ▷ Q ≫ E = h ▷ Q ≫ E) : g = h := by
  refine (hE.existsUnique (h ≫ π) (h ▷ Q ≫ E) ?_ fun v β hβ ↦ ?_).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
  · rw [Category.assoc, hE.comp_eq, comp_whiskerRight, Category.assoc]
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hE.isInertEdge _ β hβ

variable [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory]
  {p : P ⟶ FinitePointed.nerve.{u}} {r : R ⟶ FinitePointed.nerve.{u}}

/-- The marked simplicial set on `A`. An edge `α` is marked if its image in `P` is inert and the
universal family sends `(α, β)` to an inert edge for every inert edge `β`. -/
private def markedFamily (hE : IsUniversalAlgebraFamily q s f u π E)
    (p : P ⟶ FinitePointed.nerve.{u}) : POp.{u} :=
  ⟨MarkedSSetOver.mk ⟨A, {α | IsInertEdge p (α ≫ π) ∧ ∀ β : (Δ[1] : SSet.{u}) ⟶ Q,
      IsInertEdge q β → IsInertEdge s (lift α β ≫ E)}, fun v ↦ ⟨by
        rw [SSet.const_comp]
        exact (marked_naturalPreoperad p).le ((naturalPreoperad p).obj.left.const_mem _),
        hE.isInertEdge v⟩⟩ (π ≫ p),
    fun α hα ↦ by
      change α ≫ π ≫ p ∈ _
      rw [← Category.assoc]
      exact hα.1.1⟩

/-- The projection to `P` is a marked map. -/
private def markedFamilyMap (hE : IsUniversalAlgebraFamily q s f u π E)
    (p : P ⟶ FinitePointed.nerve.{u}) : hE.markedFamily p ⟶ naturalPreoperad p :=
  ObjectProperty.homMk (Over.homMk ⟨π, fun hα ↦ Or.inl hα.1⟩ (MarkedSSet.hom_ext rfl))

/-- The universal family is a marked map. -/
private noncomputable def markedFamilyEval (hE : IsUniversalAlgebraFamily q s f u π E)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u) :
    preoperadProductOver smashFunctor smashInert (hE.markedFamily p) (naturalPreoperad q) ⟶
      naturalPreoperad s :=
  ObjectProperty.homMk (Over.homMk ⟨E, fun {e} he ↦ by
    obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff _ _ e).1 he
    exact Or.inl (h₁.2 _ ((marked_naturalPreoperad q).le h₂))⟩ (MarkedSSet.hom_ext (by
      change E ≫ s = ((π ≫ p) ⊗ₘ q) ≫ baseMap smashFunctor
      rw [← hu.1.1, ← Category.assoc, hE.comp_eq, Category.assoc, hf.1, ← Category.assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp])))

/-- The marked simplicial set on `A` is a marked ∞-operad and `π` is a categorical fibration. -/
private theorem isMarkedOperad_and_isCategoricalFibration
    (hE : IsUniversalAlgebraFamily q s f u π E) (hp : IsInfinityOperad p)
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u) :
    IsMarkedOperad (hE.markedFamily p) ∧
      HigherToposTheory.SimplicialMap.IsCategoricalFibration π := by
  obtain ⟨M, hC, hW, -, -, -, -, hfib⟩ := exists_modelCategory.{u}
  let := M
  refine (hfib (hE.markedFamilyMap p) (isMarkedOperad_naturalPreoperad hp)).1 ?_
  have hu' : Fibration (naturalPreoperadMap hu.1) :=
    (hfib _ (isMarkedOperad_naturalPreoperad hr)).2 ⟨isMarkedOperad_naturalPreoperad hs, hu.2⟩
  let f' : preoperadProductOver smashFunctor smashInert (naturalPreoperad p) (naturalPreoperad q) ⟶
      naturalPreoperad r :=
    ObjectProperty.homMk (Over.homMk ⟨f, fun {e} he ↦ by
      obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff _ _ e).1 he
      exact Or.inl (hf.2 _ _ ((marked_naturalPreoperad p).le h₁)
        ((marked_naturalPreoperad q).le h₂))⟩ (MarkedSSet.hom_ext hf.1))
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L i hi
  obtain ⟨hi, hi'⟩ := (mem_trivialCofibrations_iff i).1 hi
  let i' := preoperadProductMap smashFunctor smashInert i (𝟙 (naturalPreoperad q))
  have : Cofibration i' := by
    rw [cofibration_iff, hC] at hi ⊢
    have : Mono i.hom.left.hom := hi
    change Mono (i.hom.left.hom ⊗ₘ 𝟙 Q)
    rw [tensorHom_id]
    exact ((tensorRight Q).map_mono i.hom.left.hom :)
  have : WeakEquivalence i' := (hW _).2
    (simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_left smashFunctor smashAction
      i (naturalPreoperad q) ((hW i).1 hi'))
  refine ⟨fun {g k} sq ↦ ?_⟩
  let i₀ : K.obj.left.obj ⟶ L.obj.left.obj := i.hom.left.hom
  let g₀ : K.obj.left.obj ⟶ A := g.hom.left.hom
  let k₀ : L.obj.left.obj ⟶ P := k.hom.left.hom
  have sq₀ : g₀ ≫ π = i₀ ≫ k₀ := congrArg (fun j ↦ j.hom.left.hom) sq.w
  -- The transposed lifting problem.
  have sq' : CommSq (preoperadProductMap smashFunctor smashInert g (𝟙 _) ≫
      hE.markedFamilyEval hf hu) i' (naturalPreoperadMap hu.1)
      (preoperadProductMap smashFunctor smashInert k (𝟙 _) ≫ f') := ⟨MarkedOver.hom_ext (by
    change ((g₀ ⊗ₘ 𝟙 Q) ≫ E) ≫ u = (i₀ ⊗ₘ 𝟙 Q) ≫ (k₀ ⊗ₘ 𝟙 Q) ≫ f
    rw [tensorHom_id, tensorHom_id, tensorHom_id, Category.assoc, hE.comp_eq,
      ← comp_whiskerRight_assoc, sq₀, comp_whiskerRight_assoc])⟩
  let F : L.obj.left.obj ⊗ Q ⟶ X := sq'.lift.hom.left.hom
  have hF₁ : (i₀ ⊗ₘ 𝟙 Q) ≫ F = (g₀ ⊗ₘ 𝟙 Q) ≫ E :=
    congrArg (fun j ↦ j.hom.left.hom) sq'.fac_left
  have hF₂ : F ≫ u = (k₀ ⊗ₘ 𝟙 Q) ≫ f := congrArg (fun j ↦ j.hom.left.hom) sq'.fac_right
  rw [tensorHom_id, tensorHom_id] at hF₁
  rw [tensorHom_id] at hF₂
  have hF {α : (Δ[1] : SSet.{u}) ⟶ L.obj.left.obj} (hα : α ∈ L.obj.left.marked)
      {β : (Δ[1] : SSet.{u}) ⟶ Q} (hβ : IsInertEdge q β) : IsInertEdge s (lift α β ≫ F) :=
    (marked_naturalPreoperad s).le (sq'.lift.hom.left.map_mem
      ((MarkedSSet.mem_tensorObj_marked_iff _ _ _).2 ⟨hα, Or.inl hβ⟩))
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := hE.existsUnique k₀ F hF₂
    fun v _ hβ ↦ hF (L.obj.left.const_mem v) hβ
  have h₃ : i₀ ≫ h = g₀ := hE.hom_ext (by rw [Category.assoc, h₁, sq₀])
    (by rw [comp_whiskerRight, Category.assoc, h₂, hF₁])
  refine ⟨⟨⟨ObjectProperty.homMk (Over.homMk ⟨h, fun {α} hα ↦ ⟨?_, fun β hβ ↦ ?_⟩⟩
    (MarkedSSet.hom_ext ?_)), MarkedOver.hom_ext h₃, MarkedOver.hom_ext h₁⟩⟩⟩
  · change IsInertEdge p ((α ≫ h) ≫ π)
    rw [Category.assoc, h₁]
    exact (marked_naturalPreoperad p).le (k.hom.left.map_mem hα)
  · have := hF hα hβ
    rwa [← h₂, lift_whiskerRight_assoc] at this
  · change h ≫ π ≫ p = _
    rw [← Category.assoc, h₁]
    exact hom_comp k

/-! ### The ∞-operad of algebras -/

/-- The base of the universal family is an ∞-operad, and its projection to `P` is a fibration of
∞-operads. -/
theorem exists_isOperadFibration (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u) :
    ∃ _ : A.Quasicategory, IsInfinityOperad (π ≫ p) ∧ IsOperadFibration (π ≫ p) p π := by
  obtain ⟨⟨hA, h, hm⟩, hπ⟩ := hE.isMarkedOperad_and_isCategoricalFibration hp hr hs hf hu
  exact ⟨hA, h, ⟨rfl, fun α hα ↦ (hm.ge hα).1⟩, hπ⟩

/-- An edge `α` of the base of the universal family is inert if and only if its image in `P` is
inert and the universal family sends `(α, β)` to an inert edge for every inert edge `β`. -/
theorem isInertEdge_iff_forall_isInertEdge (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u)
    (α : (Δ[1] : SSet.{u}) ⟶ A) :
    IsInertEdge (π ≫ p) α ↔ IsInertEdge p (α ≫ π) ∧
      ∀ β : (Δ[1] : SSet.{u}) ⟶ Q, IsInertEdge q β → IsInertEdge s (lift α β ≫ E) := by
  obtain ⟨⟨_, _, hm⟩, -⟩ := hE.isMarkedOperad_and_isCategoricalFibration hp hr hs hf hu
  exact (Set.ext_iff.1 hm α).symm

/-- The universal family is a bifunctor of ∞-operads. -/
theorem isOperadBifunctor (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u) :
    IsOperadBifunctor (baseMap smashFunctor) (π ≫ p) q s E := by
  refine ⟨?_, fun α β hα hβ ↦
    ((hE.isInertEdge_iff_forall_isInertEdge hp hr hs hf hu α).1 hα).2 β hβ⟩
  rw [← hu.1.1, ← Category.assoc, hE.comp_eq, Category.assoc, hf.1, ← Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

omit [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory] in
/-- The image in `R` of a value of the universal family. -/
private theorem lift_comp_eq (hE : IsUniversalAlgebraFamily q s f u π E)
    (α : (Δ[1] : SSet.{u}) ⟶ A) (β : (Δ[1] : SSet.{u}) ⟶ Q) :
    (lift α β ≫ E) ≫ u = lift (α ≫ π) β ≫ f := by
  rw [Category.assoc, hE.comp_eq, lift_whiskerRight_assoc]

/-- Constant edges are inert. -/
private theorem isInertEdge_const {Z : SSet.{u}} [Z.Quasicategory]
    (t : Z ⟶ FinitePointed.nerve.{u}) (z : Z _⦋0⦌) : IsInertEdge t (SSet.const z) := by
  rw [← yonedaEquiv_symm_id_edge]
  exact isInertEdge_of_invStruct t ⟨Edge.InvStruct.invStructId z⟩

/-- An edge `α` of the base of the universal family is inert if and only if its image in `P` is
inert and the universal family sends `(α, x)` to an inert edge for every object `x` over `⟨1⟩`. -/
theorem isInertEdge_iff (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hr : IsInfinityOperad r)
    (hs : IsInfinityOperad s) (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f)
    (hu : IsOperadFibration s r u) (α : (Δ[1] : SSet.{u}) ⟶ A) :
    IsInertEdge (π ≫ p) α ↔ IsInertEdge p (α ≫ π) ∧
      ∀ x : Q _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsInertEdge s (lift α (SSet.const x) ≫ E) := by
  rw [hE.isInertEdge_iff_forall_isInertEdge hp hr hs hf hu]
  refine and_congr_right fun hα ↦ ⟨fun h x _ ↦ h _ (isInertEdge_const q x), fun h β hβ ↦ ?_⟩
  obtain ⟨_, hA, -⟩ := hE.exists_isOperadFibration hp hr hs hf hu
  refine isInertEdge_lift_comp E α β ?_ (hE.isInertEdge _ β hβ)
  -- The image in `R` is inert, so it is enough that the edge is `u`-coCartesian.
  generalize Q.δ 1 (SSet.yonedaEquiv β) = x
  have hR : IsInertEdge r ((lift α (SSet.const x) ≫ E) ≫ u) := by
    rw [hE.lift_comp_eq]
    exact hf.2 _ _ hα (isInertEdge_const q x)
  have hE' := hE.isOperadBifunctor hp hr hs hf hu
  exact (hu.isInertEdge_iff _).2 ⟨hE'.isCocartesianEdge_of_forall_one hu hA.1 hq.1 hs.1 hs.2.1 α
    (fun y hy ↦ ((hu.isInertEdge_iff _).1 (h y hy)).1) x
    (hu.exists_isCocartesianEdge hs.1 _ hR), hR⟩

/-! ### CoCartesian fibrations -/

omit [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory] in
/-- Let `u` be a coCartesian fibration. A family over a horn `Λ[n, 0]` whose first edge is
`u`-coCartesian at each vertex of `Q` extends to a family over the simplex with a given image. -/
private theorem exists_horn_extension (hu : IsCocartesianFibration u) (n : ℕ)
    (F : (Λ[0 + n + 2, 0] : SSet.{u}) ⊗ Q ⟶ X) (G : (Δ[0 + n + 2] : SSet.{u}) ⊗ Q ⟶ R)
    (w : F ≫ u = (horn (0 + n + 2) 0).ι ▷ Q ≫ G)
    (hF : ∀ x : Q _⦋0⦌, IsCocartesianEdge u
      (lift (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) (SSet.const x) ≫ F)) :
    ∃ L : (Δ[0 + n + 2] : SSet.{u}) ⊗ Q ⟶ X, (horn (0 + n + 2) 0).ι ▷ Q ≫ L = F ∧ L ≫ u = G := by
  -- Transpose to maps into the simplicial set of maps from `Q` to `X`.
  let c {K Z : SSet.{u}} (F : K ⊗ Q ⟶ Z) : K ⟶ (ihom Q).obj Z :=
    MonoidalClosed.curry ((β_ K Q).inv ≫ F)
  have hc {K K' Z : SSet.{u}} (g : K' ⟶ K) (F : K ⊗ Q ⟶ Z) : c (g ▷ Q ≫ F) = g ≫ c F := by
    simp only [c, ← MonoidalClosed.curry_natural_left]
    rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_inv_naturality_right]
  have hc' {K Z Z' : SSet.{u}} (F : K ⊗ Q ⟶ Z) (g : Z ⟶ Z') : c (F ≫ g) = c F ≫ (ihom Q).map g := by
    simp only [c, ← MonoidalClosed.curry_natural_right, Category.assoc]
  have hi {K Z : SSet.{u}} {F G : K ⊗ Q ⟶ Z} (h : c F = c G) : F = G :=
    (cancel_epi _).1 (MonoidalClosed.curry_injective h)
  have hs {K Z : SSet.{u}} (l : K ⟶ (ihom Q).obj Z) : ∃ F : K ⊗ Q ⟶ Z, c F = l :=
    ⟨(β_ K Q).hom ≫ MonoidalClosed.uncurry l, by
      simp only [c, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]⟩
  have sq : CommSq (c F) (horn (0 + n + 2) 0).ι ((ihom Q).map u) (c G) := ⟨by rw [← hc', w, hc]⟩
  have he : IsCocartesianEdge ((ihom Q).map u)
      (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ c F) := by
    refine (isCocartesianEdge_ihom_map_iff hu Q _).2 fun x ↦ ?_
    have := hF x
    rwa [← hc, HigherToposTheory.comp_evalAtVertex, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_braiding_inv_assoc, lift_whiskerRight_assoc, Category.id_comp]
  obtain ⟨⟨l, h₁, h₂⟩⟩ :=
    (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he n sq rfl
  obtain ⟨L, rfl⟩ := hs l
  exact ⟨L, hi (by rw [hc, h₁]), hi (by rw [hc', h₂])⟩

omit [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory] in
/-- If `u` is a coCartesian fibration, then an edge of the base of the universal family is
coCartesian if its value at each object of `Q` is `u`-coCartesian. -/
theorem isCocartesianEdge_of_forall (hE : IsUniversalAlgebraFamily q s f u π E)
    (hu : IsCocartesianFibration u) (α : (Δ[1] : SSet.{u}) ⟶ A)
    (hα : ∀ x : Q _⦋0⦌, IsCocartesianEdge u (lift α (SSet.const x) ≫ E)) :
    IsCocartesianEdge π α := by
  refine (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun n d c sq hd ↦ ?_
  obtain ⟨L, h₁, h₂⟩ := exists_horn_extension hu n (d ▷ Q ≫ E) (c ▷ Q ≫ f)
    (by rw [Category.assoc, hE.comp_eq, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc])
    fun x ↦ by
      rw [lift_whiskerRight_assoc, hd]
      exact hα x
  -- The extension preserves inert edges, because all vertices of the simplex lie in the horn.
  obtain ⟨h, ⟨h₃, h₄⟩, -⟩ := hE.existsUnique c L h₂ fun v β hβ ↦ by
    obtain ⟨v, rfl⟩ : ∃ v', (horn (0 + n + 2) 0).ι.app (op ⦋0⦌) v' = v :=
      ⟨⟨v, by rw [horn_obj_zero]; trivial⟩, rfl⟩
    rw [← SSet.const_comp, ← lift_whiskerRight_assoc, h₁, lift_whiskerRight_assoc, SSet.const_comp]
    exact hE.isInertEdge _ β hβ
  exact ⟨⟨⟨h, hE.hom_ext (by rw [Category.assoc, h₃, sq.w])
    (by rw [comp_whiskerRight, Category.assoc, h₄, h₁]), h₃⟩⟩⟩

/-- A vertex of `Δ[1]` is the source or the target of the nondegenerate edge. -/
private theorem exists_eq_δ (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    v = (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)) ∨
      v = (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
    Category.comp_id, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Q.Quasicategory] [X.Quasicategory] in
/-- If `u` is a coCartesian fibration, then every edge of `P` has a lift with a given source whose
value at each object of `Q` is `u`-coCartesian. -/
private theorem exists_lift (hE : IsUniversalAlgebraFamily q s f u π E)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u)
    (hu' : IsCocartesianFibration u) (g : (Δ[1] : SSet.{u}) ⟶ P) (a : (Δ[0] : SSet.{u}) ⟶ A)
    (ha : a ≫ π = stdSimplex.δ (1 : Fin 2) ≫ g) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ A, stdSimplex.δ (1 : Fin 2) ≫ α = a ∧ α ≫ π = g ∧
      ∀ x : Q _⦋0⦌, IsCocartesianEdge u (lift α (SSet.const x) ≫ E) := by
  have : InnerFibration u :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hu.2
  obtain ⟨F, hF₀, hF₁, hF⟩ := HigherToposTheory.MarkedSSet.exists_cocartesian_lift_leftCylinder hu'
    (lift (stdSimplex.isTerminalObj₀.from Q ≫ a) (𝟙 Q) ≫ E) (g ▷ Q ≫ f) (by
      rw [Category.assoc, hE.comp_eq, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
        Category.assoc, Category.assoc, ha])
  have h₀ : stdSimplex.δ (1 : Fin 2) ▷ Q ≫ F = a ▷ Q ≫ E := by
    have e {Z : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ Z) :
        snd Δ[0] Q ≫ lift (stdSimplex.isTerminalObj₀.from Q ≫ b) (𝟙 Q) = b ▷ Q := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, whiskerRight_fst, ← Category.assoc]
        exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [Category.assoc, lift_snd, whiskerRight_snd, Category.comp_id]
    rw [← e, Category.assoc, hF₀, ← Category.assoc, e]
  -- The family preserves inert edges at the first vertex, and hence also at the second one.
  have hv₀ (β : (Δ[1] : SSet.{u}) ⟶ Q) (hβ : IsInertEdge q β) : IsInertEdge s
      (lift (SSet.const ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))) β ≫ F) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
      ← stdSimplex.δ_one_eq_const, ← lift_whiskerRight_assoc, h₀, lift_whiskerRight_assoc,
      ← SSet.yonedaEquiv.symm_apply_apply a, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact hE.isInertEdge _ β hβ
  have hv₁ (β : (Δ[1] : SSet.{u}) ⟶ Q) (hβ : IsInertEdge q β) : IsInertEdge s
      (lift (SSet.const ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)))) β ≫ F) := by
    refine (hu.isInertEdge_iff _).2 ⟨?_, ?_⟩
    · have h := isCocartesianEdge_lift_const_iff (p := u) F (Edge.mk' (SSet.yonedaEquiv (𝟙 _)))
        (Edge.mk' (SSet.yonedaEquiv β)) (by
          rw [Edge.mk'_edge, SSet.yonedaEquiv.symm_apply_apply]
          exact ((hu.isInertEdge_iff _).1 (hv₀ β hβ)).1)
      have h' := isCocartesianEdge_const_lift_iff (p := u) F (Edge.mk' (SSet.yonedaEquiv (𝟙 _)))
        (Edge.mk' (SSet.yonedaEquiv β)) (by
          rw [Edge.mk'_edge, SSet.yonedaEquiv.symm_apply_apply]
          exact hF _)
      rw [Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv.symm_apply_apply,
        SSet.yonedaEquiv.symm_apply_apply] at h h'
      exact h'.2 (h.1 (hF _))
    · rw [Category.assoc, hF₁, lift_whiskerRight_assoc, SSet.const_comp]
      exact hf.2 _ _ (isInertEdge_const p _) hβ
  obtain ⟨α, ⟨h₁, h₂⟩, -⟩ := hE.existsUnique g F hF₁ fun v β hβ ↦ by
    obtain rfl | rfl := exists_eq_δ v
    · exact hv₀ β hβ
    · exact hv₁ β hβ
  refine ⟨α, hE.hom_ext (by rw [Category.assoc, h₁, ha])
    (by rw [comp_whiskerRight, Category.assoc, h₂, h₀]), h₁, fun x ↦ ?_⟩
  have := hF x
  rwa [← h₂, lift_whiskerRight_assoc, Category.id_comp] at this

/-- Let `u` be a fibration of ∞-operads that is a coCartesian fibration. Then the projection of the
base of the universal family to `P` is a coCartesian fibration. -/
theorem isCocartesianFibration (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f) (hu : IsOperadFibration s r u)
    (hu' : IsCocartesianFibration u) : IsCocartesianFibration π := by
  obtain ⟨_, -, -, hπ⟩ := hE.exists_isOperadFibration hp hr hs hf hu
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge π).2
    ⟨hπ.innerFibration, fun g a ha ↦ ?_⟩
  obtain ⟨α, h₁, h₂, h⟩ := hE.exists_lift hf hu hu' g a ha
  exact ⟨α, h₁, h₂, hE.isCocartesianEdge_of_forall hu' α h⟩

/-- Let `u` be a fibration of ∞-operads that is a coCartesian fibration. An edge `α` of the base of
the universal family is coCartesian if and only if the universal family sends `(α, x)` to a
`u`-coCartesian edge for every object `x` over `⟨1⟩`. -/
theorem isCocartesianEdge_iff (hE : IsUniversalAlgebraFamily q s f u π E)
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (hr : IsInfinityOperad r)
    (hs : IsInfinityOperad s) (hf : IsOperadBifunctor (baseMap smashFunctor) p q r f)
    (hu : IsOperadFibration s r u) (hu' : IsCocartesianFibration u)
    (α : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCocartesianEdge π α ↔
      ∀ x : Q _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsCocartesianEdge u (lift α (SSet.const x) ≫ E) := by
  obtain ⟨_, hA, -, hπ⟩ := hE.exists_isOperadFibration hp hr hs hf hu
  have : InnerFibration π := hπ.innerFibration
  have : InnerFibration u :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hu.2
  refine ⟨fun hα x _ ↦ ?_, fun h ↦ hE.isCocartesianEdge_of_forall hu' α fun x ↦ ?_⟩
  · -- Compare `α` with a lift whose values are `u`-coCartesian.
    obtain ⟨α', h₁, h₂, h⟩ := hE.exists_lift hf hu hu' (α ≫ π) (stdSimplex.δ (1 : Fin 2) ≫ α)
      (Category.assoc _ _ _)
    have hα' := hE.isCocartesianEdge_of_forall hu' α' h
    obtain ⟨v, w, α, rfl⟩ : ∃ (v w : A _⦋0⦌) (d : Edge v w), SSet.yonedaEquiv.symm d.edge = α :=
      ⟨_, _, Edge.mk' (SSet.yonedaEquiv α), SSet.yonedaEquiv.symm_apply_apply α⟩
    obtain ⟨w', α', rfl⟩ : ∃ (w' : A _⦋0⦌) (d : Edge v w'), SSet.yonedaEquiv.symm d.edge = α' := by
      refine ⟨_, Edge.mk (SSet.yonedaEquiv α') ?_ rfl, SSet.yonedaEquiv.symm_apply_apply α'⟩
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, α.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h₂
    obtain ⟨k, hk, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge α' α hα' hα
      (SSet.yonedaEquiv.symm.injective h₂)
    -- Evaluate the comparison at `x`.
    let e : A ⟶ X := lift (𝟙 A) (SSet.const x) ≫ E
    have he (a : (Δ[1] : SSet.{u}) ⟶ A) : lift a (SSet.const x) ≫ E = a ≫ e := by
      rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hx := h x
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k.map e)).2
      (hk.map fun I ↦ I.map e)
    rw [he, SSet.yonedaEquiv_symm_comp] at hx ⊢
    exact (isCocartesianEdge_iff_of_compStruct (τ.map e) hx).1
      (isCocartesianEdge_of_isIso_homMk u (k.map e))
  · refine (hE.isOperadBifunctor hp hr hs hf hu).isCocartesianEdge_of_forall_one hu hA.1 hq.1 hs.1
      hs.2.1 α h x ?_
    obtain ⟨a, h₁, h₂, ha⟩ :=
      ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge u).1 hu').2
        ((lift α (SSet.const x) ≫ E) ≫ u) (stdSimplex.δ (1 : Fin 2) ≫ lift α (SSet.const x) ≫ E)
        (Category.assoc _ _ _)
    exact ⟨a, h₁, h₂, ha⟩

end IsUniversalAlgebraFamily

end HigherAlgebra.Operad
