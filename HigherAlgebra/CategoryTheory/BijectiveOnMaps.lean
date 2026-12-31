module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.HomCongr

/-!
# Functors that are bijective on the maps between two objects

Whether a functor is bijective on the maps from `X` to `Y` depends only on the isomorphism classes
of `X` and `Y`, and it can be checked after fully faithful functors.
-/

public section

open CategoryTheory

namespace HigherAlgebra

variable {D E : Type*} [Category* D] [Category* E]

/-- A functor is bijective on the maps from `X` to `Y` if and only if it is bijective on the maps
between two objects that are isomorphic to `X` and `Y`. -/
theorem bijective_map_iff_of_iso (F : D ⥤ E) {X X' Y Y' : D} (e : X ≅ X') (e' : Y ≅ Y') :
    Function.Bijective (F.map : (X ⟶ Y) → _) ↔ Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  rw [← (e.homCongr e').bijective_comp, ← ((F.mapIso e).homCongr (F.mapIso e')).comp_bijective]
  exact iff_of_eq (congrArg _ (funext fun φ ↦ (F.map_homCongr e e' φ).symm))

/-- Consider a square of functors that commutes up to isomorphism, with fully faithful functors `G`
and `G'`. Then `F` is bijective on the maps from `X` to `Y` if and only if `F'` is bijective on the
maps from the value of `G` at `X` to its value at `Y`. -/
theorem bijective_map_iff_of_comp_iso {D' E' : Type*} [Category* D'] [Category* E'] {F : D ⥤ E}
    {F' : D' ⥤ E'} {G : D ⥤ D'} {G' : E ⥤ E'} [G.Full] [G.Faithful] [G'.Full] [G'.Faithful]
    (e : G ⋙ F' ≅ F ⋙ G') (X Y : D) :
    Function.Bijective (F.map : (X ⟶ Y) → _) ↔
      Function.Bijective (F'.map : (G.obj X ⟶ G.obj Y) → _) := by
  rw [← (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective_comp,
    ← (Functor.FullyFaithful.ofFullyFaithful G').homEquiv.comp_bijective,
    ← ((e.app X).homCongr (e.app Y)).comp_bijective]
  exact iff_of_eq (congrArg _ (funext fun φ ↦ by
    simpa [Functor.FullyFaithful.homEquiv] using (NatIso.naturality_1 e φ).symm))

end HigherAlgebra
