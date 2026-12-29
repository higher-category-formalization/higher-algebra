module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Functors that identify a category with a fiber

Let `π : E ⥤ B` be a functor and `S` an object of `B`. A functor `U : H ⥤ E` satisfies
`IsFiberInclusion π S U` if it identifies `H` with the fiber of `π` over `S`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {E : Type u₁} [Category.{v₁} E] {H : Type u₂} [Category.{v₂} H]

/-- The functor `U` identifies `H` with the fiber of `π` over `S`: with the objects over `S` and the
maps over the identity of `S`. -/
structure IsFiberInclusion {B : Type*} [Category* B] (π : E ⥤ B) (S : B) (U : H ⥤ E) : Prop where
  /-- The images of the maps of `H` lie over the identity of `S`. -/
  isHomLift_map {x y : H} (φ : x ⟶ y) : π.IsHomLift (𝟙 S) (U.map φ)
  /-- Every object over `S` is the image of an object of `H`. -/
  exists_obj_eq {w : E} (hw : π.obj w = S) : ∃ x, U.obj x = w
  /-- Every map over the identity of `S` is the image of exactly one map of `H`. -/
  existsUnique_map_eq {x y : H} (k : U.obj x ⟶ U.obj y) (hk : π.IsHomLift (𝟙 S) k) :
    ∃! φ, U.map φ = k

end HigherAlgebra
