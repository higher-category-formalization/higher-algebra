module

public import HigherToposTheory.Chapter4.Idempotents
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# The disjoint union of a category and a point

For a category `C` we define the category `WithIsolatedPoint C` with one more object, which has only
the identity morphism. Its nerve is the coproduct of the nerve of `C` and a point
(`nonempty_isColimit_nerve`).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (nerveVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

/-- The objects of the category `C` and one more object. Up to isomorphism this is the category
`C ⊕ Discrete PUnit` of Mathlib. There a morphism of `C` is wrapped in `ULift`. Here a morphism
between objects of `C` is a morphism of `C` by definition, so the restriction of a functor given by
`desc` to `C` is the given functor by definition. -/
inductive WithIsolatedPoint (C : Type u) : Type u
  /-- An object of `C`. -/
  | of (c : C) : WithIsolatedPoint C
  /-- The additional object. -/
  | isolated : WithIsolatedPoint C

namespace WithIsolatedPoint

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- There are no morphisms between objects of `C` and the additional object. -/
def Hom (a b : WithIsolatedPoint C) : Type u :=
  match a, b with
  | of a, of b => a ⟶ b
  | isolated, isolated => PUnit
  | of _, isolated => PEmpty
  | isolated, of _ => PEmpty

/-- The disjoint union of `C` and a category with one morphism. -/
instance : SmallCategory (WithIsolatedPoint C) where
  Hom := Hom
  id
    | of a => 𝟙 a
    | isolated => PUnit.unit
  comp {a b c} f g := match a, b, c, f, g with
    | of _, of _, of _, f, g => CategoryStruct.comp (obj := C) f g
    | isolated, isolated, isolated, _, _ => PUnit.unit
  id_comp {a b} f := match a, b, f with
    | of _, of _, f => Category.id_comp (obj := C) f
    | isolated, isolated, _ => rfl
  comp_id {a b} f := match a, b, f with
    | of _, of _, f => Category.comp_id (obj := C) f
    | isolated, isolated, _ => rfl
  assoc {a b c d} f g h := match a, b, c, d, f, g, h with
    | of _, of _, of _, of _, f, g, h => Category.assoc (obj := C) f g h
    | isolated, isolated, isolated, isolated, _, _, _ => rfl

/-- The inclusion of `C`. -/
@[simps obj]
def incl (C : Type u) [SmallCategory C] : C ⥤ WithIsolatedPoint C where
  obj := of
  map f := f

/-- The functor given by a functor on `C` and an object. -/
def desc (F : C ⥤ D) (d : D) : WithIsolatedPoint C ⥤ D where
  obj
    | of c => F.obj c
    | isolated => d
  map {a b} f := match a, b, f with
    | of _, of _, f => F.map f
    | isolated, isolated, _ => 𝟙 d
  map_id
    | of c => F.map_id c
    | isolated => rfl
  map_comp {a b c} f g := match a, b, c, f, g with
    | of _, of _, of _, f, g => F.map_comp f g
    | isolated, isolated, isolated, _, _ => (Category.id_comp _).symm

private theorem incl_faithful : (incl C).Faithful := ⟨fun h ↦ h⟩

private theorem exists_comp_incl {n : ℕ} (F : ComposableArrows (WithIsolatedPoint C) n) {c : C}
    (h : F.obj 0 = of c) : ∃ G : ComposableArrows C n, G ⋙ incl C = F := by
  have key (i) : ∃ c, F.obj i = (incl C).obj c := by
    have f := F.map (homOfLE (Fin.zero_le i))
    rw [h] at f
    cases hi : F.obj i with
    | of c => exact ⟨c, rfl⟩
    | isolated => rw [hi] at f; exact f.elim
  choose c hc using key
  have := incl_faithful (C := C)
  have full : (incl C).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
  refine ⟨{ obj := c
            map {i j} f := (incl C).preimage (eqToHom (hc i).symm ≫ F.map f ≫ eqToHom (hc j))
            map_id i := (incl C).map_injective (by simp)
            map_comp f g := (incl C).map_injective (by simp) }, ?_⟩
  exact CategoryTheory.Functor.ext (fun i ↦ (hc i).symm) fun i j f ↦ by simp

private theorem eq_const {n : ℕ} (F : ComposableArrows (WithIsolatedPoint C) n)
    (h : F.obj 0 = isolated) : F = (Functor.const _).obj isolated := by
  have key (i) : F.obj i = isolated := by
    have f := F.map (homOfLE (Fin.zero_le i))
    rw [h] at f
    cases hi : F.obj i with
    | of c => rw [hi] at f; exact f.elim
    | isolated => rfl
  have hs (f g : (isolated : WithIsolatedPoint C) ⟶ isolated) : f = g := rfl
  exact CategoryTheory.Functor.ext key fun i j f ↦ by
    rw [← cancel_epi (eqToHom (key i).symm), ← cancel_mono (eqToHom (key j))]
    exact hs _ _

/-- The nerve of `WithIsolatedPoint C` is the coproduct of the nerve of `C` and a point. -/
theorem nonempty_isColimit_nerve (C : Type u) [SmallCategory C] : Nonempty (IsColimit
    (BinaryCofan.mk (nerveMap (incl C))
      (SSet.const (nerveVertex isolated) : (Δ[0] : SSet.{u}) ⟶ nerve (WithIsolatedPoint C)))) := by
  have := incl_faithful (C := C)
  have hm : Mono (nerveMap (incl C)) :=
    HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun _ _ h ↦ of.inj h
  refine ⟨evaluationJointlyReflectsColimits _ fun n ↦
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ _).obj n) _ _).symm (Nonempty.some ?_)⟩
  refine (Types.binaryCofan_isColimit_iff _).2 ⟨?_, ?_, ?_, ?_⟩
  · exact (mono_iff_injective _).1 (inferInstanceAs (Mono ((nerveMap (incl C)).app n)))
  · intro a b _
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
    exact OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  · rw [Set.disjoint_left]
    rintro _ ⟨G, rfl⟩ ⟨t, ht⟩
    have h : (isolated : WithIsolatedPoint C) = of (G.obj 0) := congrArg (fun F ↦ F.obj 0) ht
    cases h
  · refine codisjoint_iff.2 (Set.eq_univ_iff_forall.2 fun F ↦ ?_)
    cases h : F.obj 0 with
    | of c => exact .inl (exists_comp_incl F h)
    | isolated => exact .inr ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        (eq_const F h).symm⟩

end WithIsolatedPoint

end HigherAlgebra.Nerve
