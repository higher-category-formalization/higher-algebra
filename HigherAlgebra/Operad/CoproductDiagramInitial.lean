module

public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Operad.CoproductDiagramLifting
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# The objects over `⟨0⟩` in the family of coproduct diagrams

An object of the family of coproduct diagrams over `⟨0⟩` is an empty family of objects. We show that
it is initial (`isInitial_family`): no finite pointed set with a chosen ordinary element maps
to `⟨0⟩`, so a diagram on the boundary of a simplex with first vertex over `⟨0⟩` extends without a
condition. The same is true in every quasicategory over `N(Fin∗)` that is equivalent to the family
(`isInitial_of_classify`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput)
open FinitePointed.ChosenInput

variable {C : SSet.{u}}

private theorem false_of_section {T : SSet.{u}} {a : T ⟶ FinitePointed.nerve.{u}}
    {g : T ⟶ nerve ChosenInput.{u}} (h : a = g ≫ nerveMap projection) (t : T _⦋0⦌)
    (ht : a.app (op ⦋0⦌) t = ComposableArrows.mk₀ (FinitePointed.obj 0)) : False := by
  subst h
  have h₁ : ((g.app (op ⦋0⦌) t).obj 0).1 = FinitePointed.obj 0 :=
    congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) ht
  generalize (g.app (op ⦋0⦌) t).obj 0 = A at h₁
  obtain ⟨M, i⟩ := A
  obtain rfl : M = FinitePointed.obj 0 := h₁
  exact i.down.elim0

/-- Every object over `⟨0⟩` of the family of diagrams in `C` is initial, since `⟨0⟩` has no ordinary
element. -/
theorem isInitial_family (C : SSet.{u}) {x : (family C).left _⦋0⦌}
    (hx : (family C).hom.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsInitial (family C).left x := by
  refine isInitial_iff_boundary.2 fun n f hf ↦ ?_
  have h₀ : IsInitial FinitePointed.nerve.{u}
      (ComposableArrows.mk₀ (FinitePointed.obj 0) : FinitePointed.nerve.{u} _⦋0⦌) :=
    (HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial _).2
      ⟨FinitePointed.zero_isZero_obj.isInitial⟩
  obtain ⟨b, hb⟩ := isInitial_iff_boundary.1 h₀ n (f ≫ (family C).hom)
    ((congrArg ((family C).hom.app (op ⦋0⦌)) hf).trans hx)
  have hb₀ : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      ComposableArrows.mk₀ (FinitePointed.obj 0) :=
    (ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌))
      (LeanFormalizations.Quasicategories.boundaryFirstVertex n)).trans
      ((congrArg ((family C).hom.app (op ⦋0⦌)) hf).trans hx)
  have key (d : ℕ) (x : Δ[d] ⟶ Δ[n + 1]) (γ : Δ[d] ⟶ nerve ChosenInput.{u})
      (h : x ≫ b = γ ≫ nerveMap projection) : ∃ y, y ≫ ∂Δ[n + 1].ι = x := by
    by_cases hs : SSet.yonedaEquiv x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _
    · exact ⟨SSet.yonedaEquiv.symm ⟨_, hs⟩, by
        rw [SSet.yonedaEquiv_symm_comp]
        exact SSet.yonedaEquiv.symm_apply_apply x⟩
    · rw [mem_boundary_iff_notMem_range] at hs
      push Not at hs
      obtain ⟨i, hi⟩ := hs 0
      refine (false_of_section h (stdSimplex.obj₀Equiv.symm i) ((congrArg (b.app (op ⦋0⦌)) ?_).trans
        hb₀)).elim
      obtain ⟨α, rfl⟩ := stdSimplex.map_surjective x
      refine stdSimplex.obj₀Equiv.injective ?_
      rw [Equiv.apply_symm_apply]
      exact hi
  obtain ⟨l, hl, -⟩ := exists_lift_of_sections (∂Δ[n + 1].ι) b f hb.symm
    (fun d x γ h ↦ .inl (key d x γ h))
    (fun g hg ↦ (false_of_section hg _ hb₀).elim) fun g hg ↦ (false_of_section hg _ hb₀).elim
  exact ⟨l, hl⟩

/-- Let `q'` be an object over the nerve of finite pointed sets that classifies diagrams in `C`. If
the quasicategory `X` over the nerve of finite pointed sets is equivalent to `q'`, then every object
of `X` over `⟨0⟩` is initial. -/
theorem isInitial_of_classify [C.Quasicategory] {X Y : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} {q' : Y ⟶ FinitePointed.nerve.{u}}
    (e : ∀ K : Over FinitePointed.nerve.{u},
      (K ⟶ Over.mk q') ≃ (pullback K.hom (nerveMap projection) ⟶ C))
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk q'),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g)
    {F : X ⟶ Y} (hF : F ≫ q' = q)
    (h : HigherToposTheory.SimplicialMap.IsCategoricalEquivalence F) {x : X _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) : IsInitial X x := by
  obtain ⟨θ, -⟩ := exists_iso_family e he
  have hθ : θ.hom.left ≫ (family C).hom = q' := Over.w θ.hom
  refine (HigherToposTheory.ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences
    (f := F ≫ θ.hom.left) (MorphismProperty.comp_mem _ _ _
      ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).1 h)
        (categoricalEquivalences.of_isIso _)) x).2 (isInitial_family C (Eq.trans ?_ hx))
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, hθ, hF]

end HigherAlgebra.Operad.CoproductDiagrams
