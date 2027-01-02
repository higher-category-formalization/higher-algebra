module

public import HigherAlgebra.ColoredOperad.Simplicial.Nerve
public import HigherAlgebra.SimplicialCategory.NerveFiberwiseCocartesian
import HigherAlgebra.ColoredOperad.Simplicial.Fibrant
import HigherAlgebra.SimplicialSet.DegreewiseBijections
import HigherAlgebra.SimplicialSet.ProductSimplices
import HigherToposTheory.Chapter6.KanSuspensionDelooping

/-!
# Simplicial colored operads whose operadic nerve is a coCartesian fibration

Let `S` be a fibrant simplicial colored operad. Composition with a family of operations gives maps
`precomp` between the simplicial sets of operations of `S`. If each finite family of colors over
each map of finite pointed sets has a family of operations for which these maps are weak
equivalences, then the operadic nerve is a coCartesian fibration over `N(Fin_*)`
(`isCocartesianFibration_operadicNerveProjection`).
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.CoherentNerve (baseMap constSimplex toNerve)
open HigherAlgebra.FinitePointed (Fiber sigmaFiberComp)
open HigherAlgebra.SimplicialCategory
open scoped Simplicial

universe v

namespace HigherAlgebra.SimplicialColoredOperad

variable {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
  (S : SimplicialColoredOperad O Mul)

/-- Composition with a fixed family of operations on the inside. -/
@[expose] def precomp {I J : Type v} [Finite I] [Finite J] {F : J → Type v} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (X : I → O) {Y : J → O} (Z : O)
    (a : ∀ j, (Mul (F j) (fun i ↦ X (e ⟨j, i⟩)) (Y j)) _⦋0⦌) : Mul J Y Z ⟶ Mul I X Z where
  app n := ↾fun b ↦ S.comp e (fun _ _ ↦ rfl) (fun j ↦ constSimplex (a j) n) b
  naturality m n s := ConcreteCategory.hom_ext _ _ fun b ↦ by
    refine Eq.trans ?_ (S.map_comp s e (fun _ _ ↦ rfl) (fun j ↦ constSimplex (a j) m) b).symm
    exact congrArg (fun c ↦ S.comp e (fun _ _ ↦ rfl) c ((Mul J Y Z).map s b))
      (funext fun j ↦ (map_constSimplex (a j) s.unop).symm)

variable {S}

/-- The operations on the fiber of `g` over `k`. -/
private abbrev fiberOps (A B : S.operators) (g : A.1 ⟶ B.1) (k : ULift.{v} (Fin B.1.arity)) :
    SSet.{v} :=
  Mul (Fiber g k) (fun i ↦ A.2 i.1) (B.2 k)

/-- A family of operations on the fibers of `g` gives a map of families of colors over `g`. -/
private noncomputable def ofFiberwise (A B : S.operators) (g : A.1 ⟶ B.1) :
    ∏ᶜ fiberOps A B g ⟶ (homFiber S.forget (A := A) (B := B) g : SSet.{v}) where
  app n := ↾fun z ↦ ⟨⟨g, fun k ↦ (Limits.Pi.π (fiberOps A B g) k).app n z⟩, rfl⟩
  naturality m n s := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (congrArg (Sigma.mk g) (funext fun k ↦ ?_))
    exact NatTrans.naturality_apply (Limits.Pi.π (fiberOps A B g) k) s z

private theorem ofFiberwise_bijective (A B : S.operators) (g : A.1 ⟶ B.1)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((ofFiberwise A B g).app n) := by
  refine ⟨fun x y h ↦ piMk_ext fun k ↦ ?_, ?_⟩
  · have h' : (Sigma.mk (β := fun α : A.1 ⟶ B.1 ↦ ∀ k, (fiberOps A B α k).obj n) g
        fun k ↦ (Limits.Pi.π (fiberOps A B g) k).app n x) =
          ⟨g, fun k ↦ (Limits.Pi.π (fiberOps A B g) k).app n y⟩ := congrArg Subtype.val h
    exact congrFun (eq_of_heq (Sigma.mk.inj h').2) k
  · rintro ⟨⟨g, x⟩, rfl⟩
    exact ⟨piMk (K := fiberOps A B g) x, Subtype.ext
      (congrArg (Sigma.mk g) (funext fun k ↦ π_app_piMk (K := fiberOps A B g) x k))⟩

/-- Composition with a family `a` of operations is a weak equivalence on the maps of families of
colors over `g` if this holds on each fiber of `g`. -/
theorem weakEquivalence_precompFiberMap (hS : S.IsFibrant) {A B D : S.operators}
    (a : (A ⟶[SSet.{v}] B) _⦋0⦌) (g : B.1 ⟶ D.1)
    (h : ∀ k, simplicialGeometricWeakEquivalences (S.precomp (sigmaFiberComp a.1 g k)
      (fun i ↦ A.2 i.1) (D.2 k) fun j ↦ a.2 j.1)) :
    simplicialGeometricWeakEquivalences (precompFiberMap S.forget a g) := by
  let p (k) : fiberOps B D g k ⟶ fiberOps A D (a.1 ≫ g) k := S.precomp (sigmaFiberComp a.1 g k)
    (fun i ↦ A.2 i.1) (D.2 k) fun j ↦ a.2 j.1
  have h' := simplicialGeometricWeakEquivalences_piMap_of_kan (fun _ ↦ hS _ _ _)
    (fun _ ↦ hS _ _ _) p h
  have := isIso_of_bijective _ (ofFiberwise_bijective B D g)
  have := isIso_of_bijective _ (ofFiberwise_bijective A D (a.1 ≫ g))
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (ofFiberwise B D g)) (asIso (ofFiberwise A D (a.1 ≫ g))) ?_)).1 h'
  ext n z
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.map_π p k) n) z).symm

/-- If each finite family of colors over each map `α` of finite pointed sets has a family of
operations over `α` such that composition with it gives weak equivalences, then the operadic nerve
is a coCartesian fibration over `N(Fin_*)`. -/
theorem isCocartesianFibration_operadicNerveProjection (hS : S.IsFibrant)
    (h : ∀ (A : S.operators) (N : FinitePointed.{v}) (α : A.1 ⟶ N),
      ∃ (Y : ULift.{v} (Fin N.arity) → O)
        (a : ∀ k, (Mul (Fiber α k) (fun i ↦ A.2 i.1) (Y k)) _⦋0⦌),
        ∀ (T : FinitePointed.{v}) (g : N ⟶ T) (Z : O) (k : ULift.{v} (Fin T.arity)),
          simplicialGeometricWeakEquivalences (S.precomp (sigmaFiberComp α g k)
            (fun i ↦ A.2 i.1) Z fun j ↦ a j.1)) :
    IsCocartesianFibration S.operadicNerveProjection := by
  refine isCocartesianFibration_toNerve S.forget hS.kanComplex_map fun A N α ↦ ?_
  obtain ⟨Y, a, h⟩ := h A N α
  exact ⟨⟨N, Y⟩, ⟨α, a⟩, rfl, fun D g ↦
    weakEquivalence_precompFiberMap hS (A := A) (B := ⟨N, Y⟩) ⟨α, a⟩ g fun k ↦ h _ g _ k⟩

end HigherAlgebra.SimplicialColoredOperad
