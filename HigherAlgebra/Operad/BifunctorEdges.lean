module

public import HigherAlgebra.Operad.Bifunctor
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.RelativeCocartesianEdge
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.ProductEdges
import HigherToposTheory.Chapter1.DegenerateEdgeMaps

/-!
# Edges in the image of a bifunctor of ∞-operads

Let `E : P × Q ⟶ X` be a bifunctor of ∞-operads and `u : X ⟶ R` a fibration of ∞-operads. For an
edge `α` of `P` and an object `x` of `Q` we ask whether the edge `E(α, x)` is `u`-coCartesian.
Suppose that this holds for all objects `x` over `⟨1⟩`. Then it holds for every object `x` for which
the image of `E(α, x)` in `R` has a `u`-coCartesian lift with the correct source
(`IsOperadBifunctor.isCocartesianEdge_of_forall_one`).

The object `x` over `⟨n⟩` has inert edges to objects `x j` over `⟨1⟩`, and the target of `α` has
inert edges `c i` to objects over `⟨1⟩`. The smash product of the morphisms under these edges is
again one of the morphisms `ρ`. So it is enough to consider the composites of `E(α, x)` with the
edges `E(c i, x ⟶ x j)`, and these are composites of `E(α, x j)` with inert edges.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HomotopicalAlgebra
open MonoidalCategory Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ smashFunctor smashPair)
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherToposTheory (IsCocartesianEdge nerveEdge yonedaEquiv_symm_id_edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The smash product of `ρ M i` and `ρ N j` is the morphism `ρ` of the pair `(i, j)`. -/
private theorem smashFunctor_map_ρ (M N : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity))
    (j : ULift.{u} (Fin N.arity)) :
    smashFunctor.map (CategoryTheory.Prod.mkHom (ρ M i) (ρ N j)) =
      ρ (smashFunctor.obj (M, N)) (smashPair (i, j)) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  | some k =>
    obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective k
    refine (FinitePointed.smashFunctor_map_pair _ _ a b).trans ?_
    change ((if some a = some i then some ⟨(0 : Fin 1)⟩ else none).bind fun x ↦
      (if some b = some j then some ⟨(0 : Fin 1)⟩ else none).map fun y ↦ smashPair (x, y)) =
        if some (smashPair (a, b)) = some (smashPair (i, j)) then some ⟨(0 : Fin 1)⟩ else none
    simp only [Option.some.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp only [ha, hb, ↓reduceIte, and_self,
      and_false, false_and, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none]
    exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))

/-- A constant edge of an ∞-category over `N(Fin∗)` is inert. -/
theorem isInertEdge_const {Z : SSet.{u}} [Z.Quasicategory]
    (t : Z ⟶ FinitePointed.nerve.{u}) (z : Z _⦋0⦌) : IsInertEdge t (SSet.const z) := by
  rw [← yonedaEquiv_symm_id_edge]
  exact isInertEdge_of_invStruct t ⟨Edge.InvStruct.invStructId z⟩

variable {P Q X R : SSet.{u}}

variable {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
  {s : X ⟶ FinitePointed.nerve.{u}} {r : R ⟶ FinitePointed.nerve.{u}} {E : P ⊗ Q ⟶ X} {u : X ⟶ R}

/-- The value of `E` at a pair of edges lies over the smash product of the morphisms. -/
private theorem edgeOver_tensor_map (hE : E ≫ s = (p ⊗ₘ q) ≫ baseMap smashFunctor) {v w : P _⦋0⦌}
    {a : Edge v w} {x y : Q _⦋0⦌} {b : Edge x y} {M M' N N' : FinitePointed.{u}} {f : M ⟶ M'}
    {g : N ⟶ N'} (ha : EdgeOver p a f) (hb : EdgeOver q b g) :
    EdgeOver s (Edge.map (X := P ⊗ Q) (a.tensor b) E)
      (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  have h := ConcreteCategory.congr_hom (congr_app hE (op ⦋1⦌)) (a.tensor b).edge
  refine h.trans ?_
  change (baseMap smashFunctor).app (op ⦋1⦌) (p.app _ a.edge, q.app _ b.edge) = _
  rw [show p.app _ a.edge = _ from ha, show q.app _ b.edge = _ from hb]
  change (nerveMap smashFunctor.{u}).app _ ((HigherToposTheory.nerveProdComparison _ _).app _ _) = _
  refine (congrArg _ (HigherToposTheory.nerveProdComparison_app _ _ _ (_, _))).trans ?_
  exact ComposableArrows.ext₁ rfl rfl (by
    change smashFunctor.map (CategoryTheory.Prod.mkHom f g) =
      𝟙 _ ≫ smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

variable [P.Quasicategory] [Q.Quasicategory] [X.Quasicategory] [R.Quasicategory]

/-- Let `E : P × Q ⟶ X` be a bifunctor of ∞-operads and `u` a fibration of ∞-operads. Let `α` be an
edge of `P` such that `E(α, y)` is `u`-coCartesian for all objects `y` over `⟨1⟩`. Then `E(α, x)` is
`u`-coCartesian for every object `x` such that the image of `E(α, x)` has a `u`-coCartesian lift
with the same source. -/
theorem IsOperadBifunctor.isCocartesianEdge_of_forall_one
    (hE : IsOperadBifunctor (baseMap smashFunctor) p q s E) (hu : IsOperadFibration s r u)
    (hp : HasInertLifts p) (hq : HasInertLifts q) (h₁ : HasInertLifts s)
    (h₂ : HasSegalMappingSpaces s) (α : (Δ[1] : SSet.{u}) ⟶ P)
    (hα : ∀ y : Q _⦋0⦌, q.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsCocartesianEdge u (lift α (SSet.const y) ≫ E)) (x : Q _⦋0⦌)
    (hx : ∃ a : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ lift α (SSet.const x) ≫ E ∧
        a ≫ u = (lift α (SSet.const x) ≫ E) ≫ u ∧ IsCocartesianEdge u a) :
    IsCocartesianEdge u (lift α (SSet.const x) ≫ E) := by
  have : InnerFibration u :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hu.2
  obtain ⟨v, w, α, rfl⟩ : ∃ (v w : P _⦋0⦌) (d : Edge v w), SSet.yonedaEquiv.symm d.edge = α :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv α), SSet.yonedaEquiv.symm_apply_apply α⟩
  -- The values of `E` at pairs of inert edges are `u`-coCartesian.
  have key (a : (Δ[1] : SSet.{u}) ⟶ P) (b : (Δ[1] : SSet.{u}) ⟶ Q) (ha : IsInertEdge p a)
      (hb : IsInertEdge q b) : IsCocartesianEdge u (lift a b ≫ E) :=
    ((hu.isInertEdge_iff _).1 (hE.2 _ _ ha hb)).1
  obtain ⟨a, ha₀, hau, ha⟩ := hx
  obtain ⟨y', a, rfl⟩ : ∃ (y' : X _⦋0⦌) (d : Edge (E.app (op ⦋0⦌) (v, x)) y'),
      SSet.yonedaEquiv.symm d.edge = a := by
    refine ⟨_, Edge.mk (SSet.yonedaEquiv a) ?_ rfl, SSet.yonedaEquiv.symm_apply_apply a⟩
    rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map, Edge.δ_one_yonedaEquiv_symm] at ha₀
    rw [← stdSimplex.yonedaEquiv_δ_comp, ha₀, Equiv.apply_symm_apply]
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) w)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) x)
  choose w' c hc using fun i ↦ hp M _ (ρ M i) (isInert_ρ M i) w hM
  choose y b hb using fun j ↦ hq N _ (ρ N j) (isInert_ρ N j) x hN
  have hc' (i) := isInertEdge_iff.2 ⟨_, _, _, isInert_ρ M i, hc i⟩
  have hb' (j) := isInertEdge_iff.2 ⟨_, _, _, isInert_ρ N j, hb j⟩
  choose d hd using fun i ↦ exists_compStruct α (c i)
  let e : ULift.{u} (Fin (smashFunctor.obj (M, N)).arity) ≃ _ :=
    (smashPair (m := M.arity) (n := N.arity)).symm
  rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map, SSet.yonedaEquiv_symm_comp,
    SSet.yonedaEquiv_symm_comp] at hau
  rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map]
  refine (hu.isCocartesianEdge_iff_forall_ρ h₁ h₂ ha (SSet.yonedaEquiv.symm.injective hau)
    (N := smashFunctor.obj (M, N))
    (c := fun k ↦ Edge.map (X := P ⊗ Q) ((c (e k).1).tensor (b (e k).2)) E)
    (d := fun k ↦ Edge.map (X := P ⊗ Q) ((d (e k).1).tensor (b (e k).2)) E) ?_
    (fun k ↦ ⟨?_, ?_⟩) fun k ↦ Edge.CompStruct.map (X := P ⊗ Q)
      ((hd (e k).1).some.tensor (Edge.CompStruct.idComp _)) E).2 fun k ↦ ?_
  · exact (edgeOver_tensor_map hE.1 (EdgeOver.id hM) (EdgeOver.id hN)).source
  · have := edgeOver_tensor_map hE.1 (hc (e k).1).1 (hb (e k).2).1
    rw [smashFunctor_map_ρ] at this
    exact this.trans (congrArg (fun k ↦ ComposableArrows.mk₁ (ρ (smashFunctor.obj (M, N)) k))
      (Equiv.apply_symm_apply smashPair k))
  · rw [symm_tensor_map]
    exact (hE.2 _ _ (hc' _) (hb' _)).2
  · -- The composite is `E(v, x ⟶ x j)` followed by `E(α, x j)` and an inert edge.
    rw [symm_tensor_map]
    refine (isCocartesianEdge_lift_const_iff E _ _ (key _ _ (isInertEdge_const p v) (hb' _))).1 ?_
    have h := hα _ (hb (e k).2).1.target
    have h' := key _ _ (hc' (e k).1) (isInertEdge_const q (y (e k).2))
    rw [← yonedaEquiv_symm_id_edge, ← symm_tensor_map] at h h' ⊢
    exact (isCocartesianEdge_iff_of_compStruct (Edge.CompStruct.map (X := P ⊗ Q)
      ((hd (e k).1).some.tensor (Edge.CompStruct.idComp (Edge.id _))) E) h).1 h'

end HigherAlgebra.Operad
