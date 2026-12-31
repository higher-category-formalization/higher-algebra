module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.Homology.BoundedDerivedCategory

/-!
# The derived category and the nerve of complexes of projective objects

Let `A` be an abelian category with enough projective objects. We consider the differential graded
nerve of the bounded below chain complexes of projective objects of `A`. We prove that its homotopy
category is equivalent to the full subcategory of the derived category of `A` on the objects whose
homology is bounded below.

The homotopy category of the nerve is a full subcategory of the homotopy category of chain
complexes. The functor from there to the derived category is fully faithful on bounded below
complexes of projective objects. Projective replacements give its essential image.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.Homology
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A] [HasDerivedCategory.{w} A]
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- The homotopy category of the nerve of the bounded below complexes of projective objects has a
fully faithful functor to the derived category. It sends an edge to the morphism of its chain map.
Its essential image consists of the objects given by bounded below chain complexes, which are the
objects whose homology vanishes in all sufficiently large cohomological degrees. -/
theorem exists_fullyFaithful_functor_derivedCategory :
    ∃ G : M.toSSet.HomotopyCategory ⥤ DerivedCategory A, G.Full ∧ G.Faithful ∧
      (∀ X, G.essImage X ↔
        ∀ᶠ n : ℤ in Filter.atTop, IsZero ((DerivedCategory.homologyFunctor A n).obj X)) ∧
      (∀ X, G.essImage X ↔ ∃ K : ChainComplex A ℤ, boundedBelow A K ∧
        Nonempty ((chainComplexToDerived A).obj K ≅ X)) ∧
      ∀ (s t : M.toSSet _⦋0⦌) (E : M.toSSet.Edge s t),
        Arrow.mk (G.map (SSet.HomotopyCategory.homMk E)) =
          Arrow.mk ((chainComplexToDerived A).map
            (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map
              (M.edgeEquivFullChainMap s t E).hom)) := by
  obtain ⟨F, hF, hF', -, hobj, hK, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let T := projectiveComplexesToDerived A
  have hT {X X' Y Y'} (hX : X = X') (hY : Y = Y')
      (h : Function.Bijective (T.map : (X' ⟶ Y') → _)) :
      Function.Bijective (T.map : (X ⟶ Y) → _) := by
    subst hX hY
    exact h
  have hb (s t : M.toSSet.HomotopyCategory) :
      Function.Bijective (T.map : (F.obj s ⟶ F.obj t) → _) :=
    hT (hobj s.as.as) (hobj t.as.as) (projectiveComplexesToDerived_map_bijective
      (M.vertex s.as.as).property (M.vertex t.as.as).obj)
  have key (X : DerivedCategory A) : (F ⋙ T).essImage X ↔ ∃ K : ChainComplex A ℤ,
      boundedBelow A K ∧ Nonempty ((chainComplexToDerived A).obj K ≅ X) := by
    constructor
    · rintro ⟨s, ⟨i⟩⟩
      obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (M.vertex s.as.as).property
      exact ⟨((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (M.vertex s.as.as).obj,
        (boundedBelow_iff _).2 ⟨a, fun n hn => (isProjective A).ι.map_isZero (ha n hn)⟩,
        ⟨T.mapIso (eqToIso (hobj s.as.as).symm) ≪≫ i⟩⟩
    · rintro ⟨K, h, ⟨i⟩⟩
      obtain ⟨P, hP, ⟨j⟩⟩ := exists_projective_iso_derived h
      obtain ⟨s, hs⟩ := (hK P).2 hP
      exact ⟨s, ⟨T.mapIso (eqToIso hs) ≪≫ j ≪≫ i⟩⟩
  refine ⟨F ⋙ T, ⟨fun {s t} f => ?_⟩, ⟨fun {s t} f g h => F.map_injective ((hb s t).1 h)⟩,
    fun X => (key X).trans (exists_boundedBelow_iso_iff X), key,
    fun s t E => congrArg T.mapArrow.obj (hmap s t E)⟩
  obtain ⟨g, rfl⟩ := (hb s t).2 f
  obtain ⟨g, rfl⟩ := F.map_surjective g
  exact ⟨g, rfl⟩

end HigherAlgebra.DGCategory.NerveModel
