module

public import HigherAlgebra.Operad.OperadMap
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveCocartesianEdges

/-!
# Finite pointed sets with marked elements

Let `FinitePointed.Marked` be the category of finite pointed sets with a set of marked ordinary
elements. A morphism is a map of pointed sets such that an ordinary element of the target is marked
if and only if a marked element goes to it. So the marked elements of the target are determined by
the map and the marked elements of the source.

The nerve of the functor `FinitePointed.Marked.forget` to finite pointed sets is an ∞-operad
(`Operad.isInfinityOperad_nerveMap_forget`). Its underlying ∞-category has the two objects given by
an unmarked and a marked element, and no morphism between them. The functor
`FinitePointed.Marked.unmark` that removes all marks gives an endomorphism of this ∞-operad. It is
not equivalent to the identity.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- A finite pointed set with a set of marked ordinary elements. -/
structure Marked : Type u where
  /-- The finite pointed set. -/
  base : FinitePointed.{u}
  /-- The marked elements. -/
  marks : Set (ULift.{u} (Fin base.arity))

namespace Marked

/-- The map `f` sends the elements of `S` to elements of `T` or to the basepoint, and every element
of `T` is the image of an element of `S`. -/
def MapsOnto {M N : FinitePointed.{u}} (f : M ⟶ N) (S : Set (ULift.{u} (Fin M.arity)))
    (T : Set (ULift.{u} (Fin N.arity))) : Prop :=
  ∀ i, i ∈ T ↔ ∃ j ∈ S, f.toFun (some j) = some i

variable {L M N : FinitePointed.{u}} {f : L ⟶ M} {g : M ⟶ N} {S : Set (ULift.{u} (Fin L.arity))}
  {T : Set (ULift.{u} (Fin M.arity))} {U : Set (ULift.{u} (Fin N.arity))}

/-- The identity maps every set of ordinary elements onto itself. -/
theorem mapsOnto_id (S : Set (ULift.{u} (Fin L.arity))) : MapsOnto (𝟙 L) S S := fun i ↦
  ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨_, hj, h⟩ ↦ Option.some.inj h ▸ hj⟩

/-- If `f` maps `S` onto `T`, then `f ≫ g` maps `S` onto `U` if and only if `g` maps `T` onto
`U`. -/
theorem MapsOnto.comp_iff (hf : MapsOnto f S T) : MapsOnto (f ≫ g) S U ↔ MapsOnto g T U := by
  refine forall_congr' fun k ↦ iff_congr Iff.rfl ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
  · change g.toFun (f.toFun (some j)) = some k at h
    cases hi : f.toFun (some j) with
    | none => rw [hi, g.map_point] at h; cases h
    | some i => exact ⟨i, (hf i).2 ⟨j, hj, hi⟩, hi ▸ h⟩
  · obtain ⟨j, hj, h'⟩ := (hf i).1 hi
    exact ⟨j, hj, (congrArg g.toFun h').trans h⟩

instance : SmallCategory Marked.{u} where
  Hom A B := {f : A.base ⟶ B.base // MapsOnto f A.marks B.marks}
  id A := ⟨𝟙 _, mapsOnto_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp_iff.2 g.2⟩

/-- The functor that forgets the marked elements. -/
def forget : Marked.{u} ⥤ FinitePointed.{u} where
  obj A := A.base
  map f := f.1

/-- The functor that removes all marks. -/
def unmark : Marked.{u} ⥤ Marked.{u} where
  obj A := ⟨A.base, ∅⟩
  map f := ⟨f.1, fun _ ↦ ⟨fun h ↦ h.elim, fun ⟨_, h, _⟩ ↦ h.elim⟩⟩

/-- Every morphism of finite pointed sets with marked elements is strongly coCartesian. -/
instance isStronglyCocartesian_forget {A B : Marked.{u}} (φ : A ⟶ B) :
    forget.IsStronglyCocartesian (forget.map φ) φ where
  universal_property' {C} g ψ _ := by
    have h : φ.1 ≫ g = ψ.1 := IsHomLift.eq_of_isHomLift forget (forget.map φ ≫ g) ψ
    let χ : B ⟶ C := ⟨g, φ.2.comp_iff.1 (h ▸ ψ.2)⟩
    exact ⟨χ, ⟨IsHomLift.map (p := forget) χ, Subtype.ext h⟩,
      fun χ' ⟨_, _⟩ ↦ Subtype.ext (IsHomLift.eq_of_isHomLift forget g χ').symm⟩

/-- The morphism `ρ N i` maps `T` onto the set that contains the ordinary element of `⟨1⟩` if and
only if `T` contains `i`. -/
theorem mapsOnto_ρ (T : Set (ULift.{u} (Fin N.arity))) (i : ULift.{u} (Fin N.arity)) :
    MapsOnto (ρ N i) T {_x | i ∈ T} := fun k ↦
  ⟨fun h ↦ ⟨i, h, (comp_ρ_toFun_eq_some_iff (𝟙 N) i k _).2 rfl⟩,
    fun ⟨_, hj, h⟩ ↦ Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N) i k _).1 h) ▸ hj⟩

/-- The condition on `f` can be checked after composition with the morphisms `ρ N i`. -/
theorem mapsOnto_of_comp_ρ (f : M ⟶ N) {T : Set (ULift.{u} (Fin M.arity))}
    {U : Set (ULift.{u} (Fin N.arity))} (h : ∀ i, MapsOnto (f ≫ ρ N i) T {_x | i ∈ U}) :
    MapsOnto f T U := fun i ↦
  (h i ⟨0⟩).trans (exists_congr fun _ ↦ and_congr_right fun _ ↦ comp_ρ_toFun_eq_some_iff f i _ _)

end Marked

end FinitePointed

namespace Operad

open FinitePointed (Marked ρ)

/-- The nerve of the category of finite pointed sets with marked elements is an ∞-operad. -/
theorem isInfinityOperad_nerveMap_forget : IsInfinityOperad (nerveMap.{u, u} Marked.forget) := by
  refine isInfinityOperad_nerveMap _ (fun A N f _ ↦ ?_) (fun B ↦ ?_) (fun N z hz ↦ ?_)
  · let φ : A ⟶ ⟨N, {i | ∃ j ∈ A.marks, f.toFun (some j) = some i}⟩ := ⟨f, fun _ ↦ Iff.rfl⟩
    exact ⟨_, φ, Marked.isStronglyCocartesian_forget φ⟩
  · let e (i) : B ⟶ ⟨FinitePointed.obj 1, {_x | i ∈ B.marks}⟩ :=
      ⟨ρ _ i, Marked.mapsOnto_ρ _ i⟩
    refine ⟨_, e, fun i ↦ Marked.isStronglyCocartesian_forget (e i), fun A f g hg ↦ ?_⟩
    have hg' (i) : f ≫ ρ _ i = (g i).1 :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ Marked.forget A ⟨FinitePointed.obj 1, _⟩ _ (g i) (hg i)
    let h : A ⟶ B := ⟨f, Marked.mapsOnto_of_comp_ρ f fun i ↦ by rw [hg' i]; exact (g i).2⟩
    exact ⟨h, ⟨IsHomLift.map (p := Marked.forget) h, fun i ↦ Subtype.ext (hg' i)⟩,
      fun h' ⟨_, _⟩ ↦ Subtype.ext (IsHomLift.eq_of_isHomLift Marked.forget f h').symm⟩
  · have hz' (i) : ∃ U, z i = ⟨FinitePointed.obj 1, U⟩ := by
      have hi := hz i
      generalize z i = b at hi ⊢
      obtain ⟨b, U⟩ := b
      obtain rfl : b = _ := hi
      exact ⟨U, rfl⟩
    choose U hU using hz'
    obtain rfl : z = fun i ↦ ⟨FinitePointed.obj 1, U i⟩ := funext hU
    let e (i) : (⟨N, {i | ⟨0⟩ ∈ U i}⟩ : Marked) ⟶ ⟨FinitePointed.obj 1, U i⟩ :=
      ⟨ρ _ i, fun k ↦ by
        rw [← Marked.mapsOnto_ρ {i | ⟨0⟩ ∈ U i} i k, FinitePointed.eq_up_zero k]
        rfl⟩
    exact ⟨_, e, rfl, fun i ↦ Marked.isStronglyCocartesian_forget (e i)⟩

/-- Removing all marks is a map of ∞-operads. -/
theorem isOperadMap_nerveMap_unmark :
    IsOperadMap (nerveMap.{u, u} Marked.forget) (nerveMap.{u, u} Marked.forget)
      (nerveMap.{u, u} Marked.unmark) := by
  refine ⟨rfl, fun e he ↦ ⟨he.1, ?_⟩⟩
  obtain ⟨x, hx⟩ := SSet.yonedaEquiv.symm.surjective (e ≫ nerveMap.{u, u} Marked.unmark)
  obtain ⟨A, B, φ, rfl⟩ := ComposableArrows.mk₁_surjective x
  exact hx ▸ Quasicategory.isCocartesianEdge_nerveMap Marked.forget φ

end Operad

end HigherAlgebra
