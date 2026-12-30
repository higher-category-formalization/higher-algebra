module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Locally presentable categories from corepresentable functors

Let `C` be a category with small colimits and let `T i` be a small family of corepresentable
functors from `C` to types that preserve `κ`-filtered colimits. If the family is jointly faithful
and jointly reflects isomorphisms, then `C` is locally `κ`-presentable. The corepresenting objects
form a strong generator.
-/

public section

open CategoryTheory Limits

universe t w v u

namespace HigherAlgebra

/-- A category with small colimits is locally `κ`-presentable if a small family of corepresentable
functors that preserve `κ`-filtered colimits is jointly faithful and jointly reflects
isomorphisms. -/
theorem isCardinalLocallyPresentable_of_isCorepresentable {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] [LocallySmall.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {ι : Type t} [Small.{w} ι] (T : ι → C ⥤ Type v) [∀ i, (T i).IsCorepresentable]
    [∀ i, (T i).IsCardinalAccessible κ]
    (hfaithful : ∀ {X Y : C} (f g : X ⟶ Y), (∀ i x, (T i).map f x = (T i).map g x) → f = g)
    (hiso : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, Function.Bijective ((T i).map f)) → IsIso f) :
    IsCardinalLocallyPresentable C κ := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  let r (i : ι) := (T i).corepresentableBy
  have hmap {X Y : C} (f : X ⟶ Y) (i : ι) (g : (T i).coreprX ⟶ X) :
      (T i).map f ((r i).homEquiv g) = (r i).homEquiv (g ≫ f) := ((r i).homEquiv_comp f g).symm
  refine ⟨.ofObj fun i => (T i).coreprX, inferInstance,
    ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => hfaithful f g fun i x => ?_,
      fun X Y f _ h => hiso f fun i => ⟨fun x y hxy => ?_, fun y => ?_⟩⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := (r i).homEquiv.surjective x
    rw [hmap, hmap, h _ (.mk i)]
  · obtain ⟨x, rfl⟩ := (r i).homEquiv.surjective x
    obtain ⟨y, rfl⟩ := (r i).homEquiv.surjective y
    rw [hmap, hmap] at hxy
    rw [(cancel_mono f).1 ((r i).homEquiv.injective hxy)]
  · obtain ⟨y, rfl⟩ := (r i).homEquiv.surjective y
    obtain ⟨x, rfl⟩ := h _ (.mk i) y
    exact ⟨_, hmap f i x⟩
  · rintro _ ⟨i⟩
    exact Functor.isCardinalAccessible_of_natIso (r i).toIso.symm κ

end HigherAlgebra
