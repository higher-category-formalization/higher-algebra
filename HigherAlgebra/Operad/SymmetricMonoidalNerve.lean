module

public import HigherAlgebra.ColoredOperad.OperatorsOfSymmetricMonoidal
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.ColoredOperad.CocartesianOfSymmetricMonoidal
import HigherAlgebra.ColoredOperad.OperatorsProducts
import HigherAlgebra.Operad.OfColoredOperad
import HigherAlgebra.Quasicategory.NerveCocartesianFibration
import HigherAlgebra.Quasicategory.NerveFiberIso

/-!
# The symmetric monoidal ∞-category of a symmetric monoidal category

Let `C` be a symmetric monoidal category. The nerve of its category of operators, with the
projection to the nerve of the category of finite pointed sets, is a symmetric monoidal ∞-category.
This means that it is a coCartesian fibration (`isCocartesianFibration_nerveMap_projection`) and an
∞-operad. The fiber over `⟨1⟩` is isomorphic to the nerve of `C`.

A coCartesian lift of a map `α` of finite pointed sets with source `A` has the tensor products of
the objects of `A` along the fibers of `α` as its target, with identity maps as components. An
object over `⟨1⟩` is one object of `C`, and a morphism over the identity of `⟨1⟩` is one morphism
of `C`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration)
open scoped Simplicial

universe v u

namespace HigherAlgebra.ColoredOperad

open FinitePointed ListTensor Operators

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The nerve of the category of operators of a symmetric monoidal category is a coCartesian
fibration over the nerve of the category of finite pointed sets. -/
theorem isCocartesianFibration_nerveMap_projection : IsCocartesianFibration
    (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection) :=
  isCocartesianFibration_nerveMap _ fun A N α ↦
    ⟨of _ N fun j ↦ listTensor A.2 (fiberList α j),
      ofTensor (B := of _ N fun j ↦ listTensor A.2 (fiberList α j)) α fun _ ↦ 𝟙 _,
      isStronglyCocartesian_ofTensor (B := of _ N fun j ↦ listTensor A.2 (fiberList α j)) α _⟩

/-- An object of `C` as an object over `⟨1⟩`. -/
private noncomputable def toFiberOne :
    C ⥤ (ofSymmetricMonoidal.{max u v} C).projection.Fiber (FinitePointed.obj 1) where
  obj X := ⟨single _ X, rfl⟩
  map f := ⟨ofFamily (S := FinitePointed.obj 1) fun _ ↦ f,
    IsHomLift.map (p := (ofSymmetricMonoidal.{max u v} C).projection) (ofFamily _)⟩
  map_id _ := Subtype.ext ofFamily_id
  map_comp f g := Subtype.ext (ofFamily_comp (fun _ ↦ f) fun _ ↦ g).symm

private instance : (toFiberOne C).Faithful where
  map_injective h := congrFun (ofFamily_injective (congrArg Subtype.val h)) ⟨0⟩

private instance : (toFiberOne C).Full where
  map_surjective {X Y} g := by
    obtain ⟨φ, hφ⟩ := exists_ofFamily_eq (X := fun _ ↦ X) (Y := fun _ ↦ Y) g.1
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (ofSymmetricMonoidal.{max u v} C).projection
        (single _ X) (single _ Y) (𝟙 _) g.1 g.2).symm
    refine ⟨φ ⟨0⟩, Subtype.ext (Eq.trans (congrArg ofFamily (funext fun j ↦ ?_)) hφ)⟩
    rw [eq_up_zero j]

private theorem bijective_toFiberOne_obj : Function.Bijective (toFiberOne C).obj := by
  refine ⟨fun X Y h ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · have h' : single (ofSymmetricMonoidal.{max u v} C) X = single _ Y := congrArg Subtype.val h
    exact congrFun (eq_of_heq (Sigma.mk.inj h').2) ⟨0⟩
  · obtain ⟨X, rfl⟩ := exists_eq_single (C := ofSymmetricMonoidal.{max u v} C) (A := A) hA
    exact ⟨X, rfl⟩

/-- Let `C` be a symmetric monoidal category. The nerve of its category of operators is a symmetric
monoidal ∞-category, that is, a coCartesian fibration and an ∞-operad over the nerve of the category
of finite pointed sets. Its fiber over `⟨1⟩` is isomorphic to the nerve of `C`. The isomorphism
sends a morphism `f` of `C` to `f` as a morphism between families with one object. -/
theorem isSymmetricMonoidal_nerve_and_exists_iso :
    (IsCocartesianFibration
        (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection) ∧
      Operad.IsInfinityOperad
        (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection)) ∧
    ∃ e : (nerve C : SSet.{max u v}) ≅
        nerveFiber (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection)
          (FinitePointed.obj 1),
      ∀ {X Y : C} (f : X ⟶ Y), (e.hom ≫ nerveFiberι _ _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (ofFamily (S := FinitePointed.obj 1) fun _ ↦ f) := by
  refine ⟨⟨isCocartesianFibration_nerveMap_projection C,
    isInfinityOperad_nerveMap_projection.{u, v, max u v} _⟩, ?_⟩
  obtain ⟨e, he⟩ := exists_iso_nerveFiber (toFiberOne C) (bijective_toFiberOne_obj C)
  refine ⟨e, fun f ↦ (he (op ⦋1⦌) (ComposableArrows.mk₁ f)).trans ?_⟩
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end HigherAlgebra.ColoredOperad
