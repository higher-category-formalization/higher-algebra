module

public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter4.FiniteProductDiagrams

/-!
# Monoid objects parametrized by an ∞-operad

Lurie, Higher Algebra (September 2017), Definition 2.4.2.1, p. 293.
For a direct sum in the operad the functor must turn its projections into a product cone
in the target. We compare that test with the actual inert simplices over the projections
of a finite pointed set. This gives restriction along operad maps. The product test is also
the lax Cartesian condition of 2.4.1.1 used in Proposition 2.4.2.5.
-/

@[expose] public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y C : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {M : X ⟶ C} {F : X ⟶ Y}

open FinitePointed (ρ)

/-- HA 2.4.2.1. For an ∞-operad over the pointed nerve, every direct sum must become a
product via its specified legs. Arity zero is included. -/
def IsOperadMonoid (p : X ⟶ FinitePointed.nerve.{u}) (M : X ⟶ C) : Prop :=
  ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
    (s : X _⦋0⦌) (e : ∀ i, Edge s (z i)), IsDirectSum p z s e →
    ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X,
      simplicialLeftConePoint.app _ ≫ c = SSet.const s →
      (∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm (e i).edge) →
        IsLimitDiagram (c ≫ M)

/-- An equivalent test using just the inert legs in the total simplicial set and their
images in the base. Every choice of legs is tested. -/
theorem isOperadMonoid_iff_projections :
    IsOperadMonoid p M ↔ ∀ (N : FinitePointed.{u}) (s : X _⦋0⦌),
      p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
      ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X,
        simplicialLeftConePoint.app _ ≫ c = SSet.const s →
        (∀ i, IsInertEdge p (discreteConeLeg i ≫ c)) →
        (∀ i, discreteConeLeg i ≫ c ≫ p = nerveEdge (ρ N i)) →
          IsLimitDiagram (c ≫ M) := by
  constructor
  · intro h N s hs c hc hi hp
    let z := fun i ↦ X.δ 0 (SSet.yonedaEquiv (discreteConeLeg i ≫ c))
    let e : ∀ i, Edge s (z i) := fun i ↦
      Edge.mk (SSet.yonedaEquiv (discreteConeLeg i ≫ c)) (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg, hc,
          SSet.yonedaEquiv_const]) rfl
    have he (i) : SSet.yonedaEquiv.symm (e i).edge = discreteConeLeg i ≫ c :=
      Equiv.symm_apply_apply _ _
    apply h N z s e _ c hc (fun i ↦ (he i).symm)
    refine ⟨hs, fun i ↦ ⟨(symm_edge_comp_eq_nerveEdge_iff (e i) _).1 ?_, ?_⟩⟩
    · rw [he, Category.assoc, hp]
    · rw [he]
      exact (hi i).2
  · intro h N z s e hd c hc he
    refine h N s hd.1 c hc (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [he]
      exact isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hd.2 i⟩
    · rw [← Category.assoc, he]
      exact (symm_edge_comp_eq_nerveEdge_iff (e i) _).2 (hd.2 i).1

/-- Restriction along a map of ∞-operads preserves monoid objects. -/
theorem IsOperadMonoid.comp {G : Y ⟶ C} (hG : IsOperadMonoid q G)
    (hF : IsOperadMap p q F) : IsOperadMonoid p (F ≫ G) := by
  rw [isOperadMonoid_iff_projections] at hG ⊢
  intro N s hs c hc hi hp
  have hs' : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) s) = ComposableArrows.mk₀ N :=
    (congrArg (fun k : X ⟶ FinitePointed.nerve ↦ k.app (op ⦋0⦌) s) hF.1).trans hs
  suffices IsLimitDiagram ((c ≫ F) ≫ G) by
    exact (congrArg (fun t : simplicialLeftCone (nerve (Discrete (ULift.{u}
      (Fin N.arity)))) ⟶ C ↦ IsLimitDiagram t) (Category.assoc c F G)).mp this
  refine hG N _ hs' (c ≫ F) ?_ (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [← Category.assoc, hc, SSet.const_comp]
  · rw [← Category.assoc]
    exact hF.2 _ (hi i)
  · rw [Category.assoc c, hF.1, hp]

/-- Functors preserving finite product diagrams act on values of monoid objects. -/
theorem IsOperadMonoid.postcomp {D : SSet.{u}} {G : C ⟶ D} (hM : IsOperadMonoid p M)
    (hG : PreservesFiniteProductDiagrams G) : IsOperadMonoid p (M ≫ G) := by
  intro N z s e hd c hc he
  have h := hG (ULift.{u} (Fin N.arity)) (c ≫ M) (hM N z s e hd c hc he)
  exact (congrArg (fun t : simplicialLeftCone (nerve (Discrete (ULift.{u}
    (Fin N.arity)))) ⟶ D ↦ IsLimitDiagram t) (Category.assoc c M G)).mp h

/-- The assertion of the definition always has a concrete cone to test. Each specified
projection becomes exactly the corresponding leg, including its endpoints. -/
theorem IsOperadMonoid.product {N : FinitePointed.{u}}
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s : X _⦋0⦌} {e : ∀ i, Edge s (z i)}
    (hM : IsOperadMonoid p M) (hd : IsDirectSum p z s e) :
    ∃! c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C,
      (simplicialLeftConePoint.app _ ≫ c = SSet.const (M.app (op ⦋0⦌) s) ∧
        ∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm ((e i).map M).edge) ∧
          IsLimitDiagram c := by
  have src (i) : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (e i).edge = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, (e i).src_eq, yonedaEquiv_const]
  obtain ⟨c, ⟨hc, he⟩, _⟩ := existsUnique_discreteCone s _ src
  have hp : simplicialLeftConePoint.app _ ≫ c ≫ M = SSet.const (M.app (op ⦋0⦌) s) := by
    rw [← Category.assoc, hc, SSet.const_comp]
  have hl (i) : discreteConeLeg i ≫ c ≫ M = SSet.yonedaEquiv.symm ((e i).map M).edge := by
    rw [← Category.assoc, he, SSet.yonedaEquiv_symm_comp]
    rfl
  refine ⟨c ≫ M, ⟨⟨hp, hl⟩, hM N z s e hd c hc he⟩, ?_⟩
  intro d h
  have hr (i) : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm ((e i).map M).edge =
      SSet.const (M.app (op ⦋0⦌) s) := by
    rw [← hl, ← Category.assoc, δ_one_discreteConeLeg, hp]
  exact (existsUnique_discreteCone _ _ hr).unique h.1 ⟨hp, hl⟩

/-- In an ∞-operad the legs can be found for every object. This gives the product cone in
the target without requiring a chosen direct sum as extra input. -/
theorem IsOperadMonoid.exists_product [X.Quasicategory] (hM : IsOperadMonoid p M)
    (hp : IsInfinityOperad p) {N : FinitePointed.{u}} {s : X _⦋0⦌}
    (hs : p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N) :
    ∃ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge s (z i)),
      (∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (FinitePointed.obj 1)) ∧
      IsDirectSum p z s e ∧
      ∃ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C,
        simplicialLeftConePoint.app _ ≫ c = SSet.const (M.app (op ⦋0⦌) s) ∧
        (∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm ((e i).map M).edge) ∧
          IsLimitDiagram c := by
  obtain ⟨z, e, hz, hd⟩ := hp.1.exists_isDirectSum hs
  obtain ⟨c, ⟨⟨hc, he⟩, hl⟩, _⟩ := hM.product hd
  exact ⟨z, e, hz, hd, c, hc, he, hl⟩

/-- The empty product forces the image of each nullary object to be final, even when
the target has no other products. -/
theorem IsOperadMonoid.isFinal [C.Quasicategory] (hM : IsOperadMonoid p M)
    {s : X _⦋0⦌} (hs : p.app (op ⦋0⦌) s = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    LeanFormalizations.Quasicategories.IsFinal C (M.app (op ⦋0⦌) s) := by
  let J := ULift.{u} (Fin 0)
  let z : J → X _⦋0⦌ := fun _ ↦ s
  let e : ∀ i, Edge s (z i) := fun i ↦ Fin.elim0 i.down
  have h : IsDirectSum (N := FinitePointed.obj 0) p z s e :=
    ⟨hs, fun i ↦ Fin.elim0 i.down⟩
  obtain ⟨c, ⟨⟨hc, _⟩, hl⟩, _⟩ := hM.product h
  have hJ : Limits.IsInitial (nerve (Discrete J)) :=
    SSet.isInitialOfNotNonempty (by
      rintro ⟨x⟩
      exact Fin.elim0 (x.obj 0).as.down)
  have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hJ c).1 hl
  change LeanFormalizations.Quasicategories.IsFinal C
    (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)) at hfin
  rwa [hc, SSet.yonedaEquiv_const] at hfin

/-- For the commutative operad the condition reduces to the ordinary pointed projections.
This is the product assertion at the start of HA 2.4.2.3. -/
theorem isOperadMonoid_comm_iff {A : FinitePointed.nerve.{u} ⟶ C} :
    IsOperadMonoid (𝟙 FinitePointed.nerve.{u}) A ↔
      ∀ (N : FinitePointed.{u})
        (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
          FinitePointed.nerve.{u}),
        simplicialLeftConePoint.app _ ≫ c = SSet.const (ComposableArrows.mk₀ N) →
        (∀ i, discreteConeLeg i ≫ c = nerveEdge (ρ N i)) → IsLimitDiagram (c ≫ A) := by
  rw [isOperadMonoid_iff_projections]
  constructor
  · intro h N c hc he
    refine h N _ rfl c hc (fun i ↦ ?_) (fun i ↦ by rw [← Category.assoc, Category.comp_id, he])
    obtain ⟨z, e, _, hd⟩ := isInfinityOperad_id.1.exists_isDirectSum
      (N := N) (s := ComposableArrows.mk₀ N) rfl
    have hleg := (symm_edge_comp_eq_nerveEdge_iff (e i) _).2 (hd.2 i).1
    rw [Category.comp_id] at hleg
    rw [he, ← hleg]
    exact isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hd.2 i⟩
  · intro h N s hs c hc _ he
    change s = ComposableArrows.mk₀ N at hs
    subst s
    apply h N c hc
    intro i
    simpa only [Category.comp_id] using he i

/-- The object condition on the genuine functor ∞-category. -/
noncomputable def operadMonoidProperty (p : X ⟶ FinitePointed.nerve.{u}) (C : SSet.{u}) :
    ObjectProperty ((ihom X).obj C).HomotopyCategory := fun F ↦
  IsOperadMonoid p ((SSet.functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv F))

/-- HA 2.4.2.1. The full simplicial subset spanned by the operadic monoids. -/
noncomputable def operadMonoidSubcomplex (p : X ⟶ FinitePointed.nerve.{u}) (C : SSet.{u}) :
    ((ihom X).obj C).Subcomplex :=
  fullSubcategory _ (operadMonoidProperty p C)

/-- A vertex belongs to the full subcategory precisely when its functor is an O-monoid. -/
theorem mem_operadMonoidSubcomplex_zero (p : X ⟶ FinitePointed.nerve.{u})
    (v : ((ihom X).obj C) _⦋0⦌) :
    v ∈ (operadMonoidSubcomplex p C).obj (op ⦋0⦌) ↔
      IsOperadMonoid p ((SSet.functionSpaceVertexEquiv X C).symm v) :=
  mem_fullSubcategory_obj_zero _ v

/-- The full subcategory includes a simplex if and only if each of its vertex functors is
an operadic monoid. No condition is imposed on the intervening transformations. -/
theorem mem_operadMonoidSubcomplex (p : X ⟶ FinitePointed.nerve.{u})
    {n : SimplexCategoryᵒᵖ} (a : ((ihom X).obj C).obj n) :
    a ∈ (operadMonoidSubcomplex p C).obj n ↔ ∀ v : ⦋0⦌ ⟶ n.unop,
      IsOperadMonoid p ((SSet.functionSpaceVertexEquiv X C).symm (((ihom X).obj C).map v.op a)) :=
  mem_fullSubcategory_obj _ a

/-- An actual functor belongs to the full subcategory exactly when it passes the cone test. -/
theorem isOperadMonoid_iff_mem :
    IsOperadMonoid p M ↔
      SSet.functionSpaceVertexEquiv X C M ∈ (operadMonoidSubcomplex p C).obj (op ⦋0⦌) := by
  rw [mem_operadMonoidSubcomplex_zero, Equiv.symm_apply_apply]

/-- The category of O-monoids is an ∞-category whenever the target is one. -/
instance quasicategory_operadMonoidSubcomplex [C.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) :
    (operadMonoidSubcomplex p C : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory (operadMonoidProperty p C)

/-- Restrict the whole full subcategory, including its transformations, along an operad map. -/
noncomputable def restrictOperadMonoids (C : SSet.{u}) (hF : IsOperadMap p q F) :
    (operadMonoidSubcomplex q C : SSet.{u}) ⟶ (operadMonoidSubcomplex p C : SSet.{u}) :=
  Subcomplex.lift ((operadMonoidSubcomplex q C).ι ≫ (pre F).app C)
    (range_le_fullSubcategory_of_vertices (operadMonoidProperty p C) _ fun v ↦ by
      have hv := (mem_operadMonoidSubcomplex_zero q v.val).1 v.property
      change IsOperadMonoid p ((SSet.functionSpaceVertexEquiv X C).symm
        (((pre F).app C).app (op ⦋0⦌) v.val))
      obtain ⟨G, he⟩ := (SSet.functionSpaceVertexEquiv Y C).surjective v.val
      rw [← he, SSet.functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      rw [← he, Equiv.symm_apply_apply] at hv
      exact hv.comp hF)

/-- The underlying functor on the ambient functor categories is actual precomposition. -/
theorem restrictOperadMonoids_ι (C : SSet.{u}) (hF : IsOperadMap p q F) :
    restrictOperadMonoids C hF ≫ (operadMonoidSubcomplex p C).ι =
      (operadMonoidSubcomplex q C).ι ≫ (pre F).app C :=
  Subcomplex.lift_ι _ _

end HigherAlgebra.Operad
