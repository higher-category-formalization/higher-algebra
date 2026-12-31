module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Limits.RestrictionAlongInclusion
import HigherAlgebra.Quasicategories.LocalizationMorphisms

/-!
# Diagrams on the subsets of a set with product values

Let `A` be a finite set and let `D` be a quasicategory with finite products. A functor on the
opposite of the ordered set of the subsets of `A` has product values if its value at each subset `S`
is the product of its values at the subsets `{a}` for `a ∈ S`. Such a functor is a right Kan
extension of its restriction to the subsets with one element. Hence restriction to these subsets is
a trivial Kan fibration from the functors with product values to the families of objects of `D`
indexed by `A`.
-/

public section

open CategoryTheory HigherAlgebra.Nerve HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors)
open HigherToposTheory.PointwiseKanExtension
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {A : Type u} {D : SSet.{u}}

/-- The inclusion of `{s}` into `S`, as an arrow of the opposite category. -/
def singletonArrow {S : Set A} (s : S) : op S ⟶ op {s.1} :=
  (homOfLE (Set.singleton_subset_iff.2 s.2)).op

/-- The value of `F` at each subset is the product of its values at the subsets with one element. -/
@[expose] def HasProductValues [D.Quasicategory] (F : nerve (Set A)ᵒᵖ ⟶ D) : Prop :=
  ∀ S : Set A, ExhibitsProduct fun s : S ↦
    homMk ((nerve.edgeMk (singletonArrow s)).map F)

variable (A) in
/-- The functor that sends an element to the subset with this element. -/
@[expose] def singletonFunctor : Discrete A ⥤ (Set A)ᵒᵖ :=
  Discrete.functor fun a ↦ op {a}

/-- The property to be a subset with one element. -/
private def isSingleton : ObjectProperty (nerve (Set A)ᵒᵖ).HomotopyCategory :=
  fun x ↦ ∃ a, op {a} = (HomotopyCategory.objEquiv x).obj 0

private theorem isFullInclusion_singletonFunctor :
    IsFullInclusion (singletonFunctor A) isSingleton where
  full := ⟨fun f ↦ ⟨eqToHom (Discrete.ext (Set.mem_singleton_iff.1
    (Set.singleton_subset_iff.1 (leOfHom f.unop))).symm), Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  injective _ _ h := Discrete.ext (Set.singleton_injective (op_injective h))
  property_iff _ := ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a.as, ha⟩⟩

/-- The functors with product values are the right Kan extensions. -/
private theorem isPointwiseRightKan_iff [D.Quasicategory] (F : nerve (Set A)ᵒᵖ ⟶ D) :
    IsPointwiseRightKan isSingleton F ↔ HasProductValues F := by
  have h (S : Set A) : IsLimitDiagram (inducedRightCommaCone isSingleton F (nerveVertex (op S))) ↔
      ExhibitsProduct fun s : S ↦ homMk ((nerve.edgeMk (singletonArrow s)).map F) := by
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_discreteCone (X := nerve (Set A)ᵒᵖ)
      (nerveVertex (op S))
      (fun s : S ↦ SSet.yonedaEquiv.symm (nerve.edgeMk (singletonArrow s)).edge)
      fun s ↦ (Edge.δ_one_yonedaEquiv_symm _).trans (SSet.yonedaEquiv_symm_zero _)
    refine (isLimitDiagram_inducedRightCommaCone_iff (W := (Set A)ᵒᵖ) (J := 𝟭 _) (A := Discrete S)
      (w := op S) (i := Discrete.functor fun s : S ↦ op {s.1}) (η := fun s ↦ singletonArrow s.as)
      (h := c) ?_ ?_ ?_ ?_ F).trans ?_
    · exact fun s ↦ ⟨s.as.1, rfl⟩
    · rintro _ f ⟨a, rfl⟩
      refine ⟨⟨⟨a, Set.singleton_subset_iff.1 (leOfHom f.unop)⟩⟩, 𝟙 _, Subsingleton.elim _ _,
        fun b g _ ↦ ⟨eqToHom (Discrete.ext (Subtype.ext ?_)), Subsingleton.elim _ _⟩⟩
      exact (Set.mem_singleton_iff.1 (Set.singleton_subset_iff.1 (leOfHom g.unop))).symm
    · exact hc
    · refine (nonempty_isColimit_discreteVertex S).some.hom_ext fun ⟨s⟩ ↦ ?_
      have hs : discreteVertex s ≫ simplicialLeftConeDiagram.app _ ≫ c =
          SSet.const (nerveVertex (op {s.1})) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) (δ_zero_discreteConeLeg s).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ 0 ≫ ·) (hc' s)).trans
            (Edge.δ_zero_yonedaEquiv_symm _))))
      exact hs.trans ((SSet.const_comp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))).symm
    · refine isProductDiagram_iff_exhibitsProduct (x := F.app _ (nerveVertex (op S))) ?_ fun s ↦ ?_
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (SSet.const_comp _ _))
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hc' s)).trans
          (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ F).symm)
  refine ⟨fun hF S ↦ (h S).1 (hF _), fun hF x ↦ ?_⟩
  obtain ⟨S, rfl⟩ : ∃ S, nerveVertex (op S) = x := ⟨(x.obj 0).unop, ComposableArrows.ext₀ rfl⟩
  exact (h S).2 (hF S)

/-- The limit that gives the value of the right Kan extension at a subset exists. -/
private theorem hasLimitAt [Finite A] [D.Quasicategory] (hD : AdmitsFiniteProducts D)
    (F : nerve (Discrete A) ⟶ D) (S : Set A) :
    HasLimitAt (singletonFunctor A) (op S) isSingleton F := by
  let L : Discrete S ⥤ StructuredArrow (op S) (singletonFunctor A) :=
    Discrete.functor fun s ↦ StructuredArrow.mk (S := op S) (T := singletonFunctor A)
      (Y := ⟨s.1⟩) (show op S ⟶ (singletonFunctor A).obj ⟨s.1⟩ from singletonArrow s)
  obtain ⟨g, hg, hg'⟩ := hD S (nerveMap (L ⋙ StructuredArrow.proj _ _) ≫ F)
  refine ⟨Discrete S, inferInstance, L, ?_, g, hg, hg'⟩
  rintro _ ⟨a, rfl⟩ f
  refine ⟨⟨⟨a, Set.singleton_subset_iff.1 (leOfHom f.unop)⟩⟩, 𝟙 _, Subsingleton.elim _ _,
    fun b g _ ↦ ⟨eqToHom (Discrete.ext (Subtype.ext ?_)), Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact (Set.mem_singleton_iff.1 (Set.singleton_subset_iff.1 (leOfHom g.unop))).symm

/-- **Diagrams with product values are families of objects.** Let `D` be a quasicategory with finite
products and let `A` be a finite set. Restriction to the subsets with one element is a trivial Kan
fibration from the functors with product values on the subsets of `A` to the families of objects of
`D` indexed by `A`. -/
theorem trivialKanFibrations_restrictFunctors_singletonFunctor [Finite A] [D.Quasicategory]
    (hD : AdmitsFiniteProducts D) :
    trivialKanFibrations (restrictFunctors (E := D) (P := HasProductValues) (Q := fun _ ↦ True)
      (nerveMap (singletonFunctor A)) fun _ _ ↦ trivial) :=
  isFullInclusion_singletonFunctor.trivialKanFibrations_restrictFunctors_right
    (fun F ↦ (isPointwiseRightKan_iff F).symm.trans (and_iff_left trivial).symm)
    fun F _ S _ ↦ hasLimitAt hD F S.unop

end HigherAlgebra.Limits
