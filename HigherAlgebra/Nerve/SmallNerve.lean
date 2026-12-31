module

public import HigherAlgebra.Limits.RestrictionAlongInclusion

/-!
# Nerves of small categories in a larger universe

For a category `J` in the lowest universe, `smallNerve J` is the nerve of the copy of `J` in a given
universe. This file translates statements on functors, full subcategories and Kan extensions from
this copy to `J`.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {J J' : Type} [SmallCategory J] [SmallCategory J'] {j : J' ⥤ J} {P : ObjectProperty J}
  {C : SSet.{u}} [C.Quasicategory]

/-- The nerve of `J` in the universe `u`. -/
abbrev smallNerve (J : Type) [SmallCategory J] : SSet.{u} := nerve (AsSmall.{u} J)

/-- The functor between the copies in the universe `u`. -/
abbrev smallFunctor (j : J' ⥤ J) : AsSmall.{u} J' ⥤ AsSmall.{u} J :=
  AsSmall.down ⋙ j ⋙ AsSmall.up

/-- The map of nerves given by a functor. -/
abbrev smallNerveMap (j : J' ⥤ J) : smallNerve.{u} J' ⟶ smallNerve.{u} J :=
  nerveMap (smallFunctor j)

/-- A property of the objects of `J` as a property of the vertices of the nerve. -/
abbrev smallProperty (P : ObjectProperty J) : ObjectProperty (smallNerve.{u} J).HomotopyCategory :=
  fun x ↦ P (AsSmall.down.obj ((HomotopyCategory.objEquiv x).obj 0))

/-- The map in the homotopy category given by an arrow of `J`. -/
noncomputable abbrev smallHom (F : smallNerve.{u} J ⟶ C) {a b : J} (f : a ⟶ b) :=
  (homotopyCategoryFunctor F).map (AsSmall.up.map f)

/-- Identities go to identities. -/
theorem smallHom_id (F : smallNerve.{u} J ⟶ C) (a : J) : smallHom F (𝟙 a) = 𝟙 _ :=
  (homotopyCategoryFunctor F).map_id (AsSmall.up.obj a)

/-- Compositions go to compositions. -/
theorem smallHom_comp (F : smallNerve.{u} J ⟶ C) {a b c : J} (f : a ⟶ b) (g : b ⟶ c) :
    smallHom F (f ≫ g) = smallHom F f ≫ smallHom F g :=
  (homotopyCategoryFunctor F).map_comp (AsSmall.up.map f) (AsSmall.up.map g)

/-- Isomorphisms go to isomorphisms. -/
theorem isIso_smallHom (F : smallNerve.{u} J ⟶ C) {a b : J} (f : a ⟶ b) [IsIso f] :
    IsIso (smallHom F f) := by
  have : IsIso (AsSmall.up.map f : (AsSmall.up.obj a : AsSmall.{u} J) ⟶ AsSmall.up.obj b) :=
    inferInstance
  exact inferInstanceAs (IsIso ((homotopyCategoryFunctor F).map _))

/-- Restriction along a functor `j` and the maps in the homotopy category. -/
theorem isIso_smallHom_smallNerveMap_comp_iff (j : J' ⥤ J) (F : smallNerve.{u} J ⟶ C) {a b : J'}
    (f : a ⟶ b) : IsIso (smallHom (smallNerveMap j ≫ F) f) ↔ IsIso (smallHom F (j.map f)) :=
  isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ _ _

/-- An inclusion of a full subcategory gives such an inclusion in the universe `u`. -/
theorem isFullInclusion_smallFunctor [j.Full] [j.Faithful] (hj : Function.Injective j.obj)
    (hP : ∀ d, P d ↔ ∃ a, j.obj a = d) :
    IsFullInclusion (smallFunctor.{u} j) (smallProperty P) where
  full := ⟨fun f ↦ ⟨⟨j.preimage f.down⟩, ULift.ext (j.map_preimage f.down)⟩⟩
  faithful := ⟨fun h ↦ ULift.ext (j.map_injective (congrArg ULift.down h))⟩
  injective _ _ h := ULift.ext (hj (congrArg ULift.down h))
  property_iff d := (hP (ULift.down d)).trans
    ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, ULift.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨ULift.down a, congrArg ULift.down ha⟩⟩

/-- The inclusion between two full subcategories is an inclusion of a full subcategory. -/
theorem isFullInclusion_ιOfLE {Q Q' : ObjectProperty J} (h : Q ≤ Q') :
    IsFullInclusion (smallFunctor.{u} (ObjectProperty.ιOfLE h))
      (smallProperty fun a ↦ Q a.obj) :=
  isFullInclusion_smallFunctor
    (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext (congrArg (fun x ↦ x.obj) h))
    fun d ↦ ⟨fun hd ↦ ⟨⟨d.obj, hd⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

/-- A unique factorization through one arrow in `J` gives such a factorization in the universe
`u`. -/
theorem existsUnique_smallFunctor {d : J} (X : CostructuredArrow j d)
    (hX : ∀ x, P x → ∀ f : x ⟶ d, ∃! g : x ⟶ j.obj X.left, g ≫ X.hom = f)
    (x : AsSmall.{u} J) (hx : objectsOf (smallProperty P) x) (f : x ⟶ AsSmall.up.obj d) :
    ∃! g : x ⟶ (smallFunctor j).obj (AsSmall.up.obj X.left), g ≫ AsSmall.up.map X.hom = f := by
  obtain ⟨g, hg, hu⟩ := hX (ULift.down x) hx (ULift.down f)
  exact ⟨⟨g⟩, ULift.ext hg, fun g' hg' ↦ ULift.ext (hu (ULift.down g') (congrArg ULift.down hg'))⟩

end HigherAlgebra.Nerve
