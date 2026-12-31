module

public import HigherAlgebra.Operad.MarkedElements
public import HigherAlgebra.Operad.RelativeAlgebras
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Relative algebras and algebras differ in general

Let `r : O ⟶ N(Fin∗)` be an ∞-operad. The only map from `O` to `O` over `O` is the identity. So the
∞-category of algebras over `O` from `O` to `O` has exactly one object. The ∞-category of all maps
of ∞-operads from `O` to `O` can have several objects that are not equivalent. Then it is not
equivalent to the ∞-category of algebras over `O`
(`not_exists_categoricalEquivalence_algebraSubcomplex`).

An example is the ∞-operad of finite pointed sets with marked elements. The identity and the map
that removes all marks are not equivalent, because there is no morphism from an unmarked element to
a marked element (`not_exists_categoricalEquivalence_marked`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherAlgebra.FinitePointed (Marked)
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})

/-- The identity is the only map from `O` to `O` over `O`. -/
theorem subsingleton_relativeAlgebraSubcomplex_id_id :
    Subsingleton ((relativeAlgebraSubcomplex r (𝟙 O) (𝟙 O) : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun s t ↦ Subtype.ext ((overMappingSpaceVertexEquiv _ _).injective
    (Over.OverMorphism.ext ?_))⟩
  have h (F : Over.mk (𝟙 O) ⟶ Over.mk (𝟙 O)) : F.left = 𝟙 O :=
    (Category.comp_id _).symm.trans (Over.w F)
  exact (h _).trans (h _).symm

variable {r}

/-- If there is a map of ∞-operads `F : O ⟶ O` and an object `x` without an edge from `F x` to `x`,
then the ∞-category of algebras over `O` from `O` to `O` is not equivalent to the ∞-category of all
maps of ∞-operads from `O` to `O`. -/
theorem not_exists_categoricalEquivalence_algebraSubcomplex [O.Quasicategory] {F : O ⟶ O}
    (hF : IsOperadMap (𝟙 O ≫ r) (𝟙 O ≫ r) F) (x : O _⦋0⦌)
    (hx : IsEmpty (Edge (F.app (op ⦋0⦌) x) x)) :
    ¬∃ G : (relativeAlgebraSubcomplex r (𝟙 O) (𝟙 O) : SSet.{u}) ⟶
      (algebraSubcomplex (𝟙 O ≫ r) (𝟙 O ≫ r) : SSet.{u}), categoricalEquivalences G := by
  rintro ⟨G, hG⟩
  have := ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    G).2 hG).isEquivalence_mapHomotopyCategory
  have hs := subsingleton_relativeAlgebraSubcomplex_id_id r
  obtain ⟨a, ha, ha'⟩ := isOperadMap_iff_exists_mem.1 hF
  obtain ⟨b, hb, hb'⟩ := isOperadMap_iff_exists_mem.1 (IsOperadMap.id (𝟙 O ≫ r))
  obtain ⟨s, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory G)
    (HomotopyCategory.mk ⟨a, ha⟩)
  obtain ⟨t, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory G)
    (HomotopyCategory.mk ⟨b, hb⟩)
  induction s using SSet.HomotopyCategory.rec with
  | mk s =>
  induction t using SSet.HomotopyCategory.rec with
  | mk t =>
  obtain rfl := hs.elim s t
  have k := (mapHomotopyCategory (algebraSubcomplex (𝟙 O ≫ r) (𝟙 O ≫ r)).ι).mapIso (i.symm ≪≫ j)
  have : (Over.mk (𝟙 O ≫ r)).left.Quasicategory := ‹O.Quasicategory›
  obtain ⟨H, -, -⟩ := exists_homotopy_of_iso (F := a) (G := b) k
  have e := HigherToposTheory.SliceClassification.homEdge H x
  rw [ha', hb'] at e
  exact hx.elim e

/-- For the ∞-operad `O` of finite pointed sets with marked elements, the ∞-category of algebras
over `O` from `O` to `O` is not equivalent to the ∞-category of all maps of ∞-operads from `O` to
`O`. -/
theorem not_exists_categoricalEquivalence_marked :
    ¬∃ G : (relativeAlgebraSubcomplex (nerveMap.{u, u} Marked.forget) (𝟙 _) (𝟙 _) : SSet.{u}) ⟶
      (algebraSubcomplex (𝟙 _ ≫ nerveMap.{u, u} Marked.forget)
        (𝟙 _ ≫ nerveMap.{u, u} Marked.forget) : SSet.{u}), categoricalEquivalences G := by
  let A : Marked.{u} := ⟨FinitePointed.obj 1, Set.univ⟩
  refine not_exists_categoricalEquivalence_algebraSubcomplex (F := nerveMap.{u, u} Marked.unmark)
    (by rw [Category.id_comp]; exact isOperadMap_nerveMap_unmark) (nerveEquiv.symm A) ⟨fun e ↦ ?_⟩
  have e' : Edge (X := nerve Marked.{u}) (nerveEquiv.symm (Marked.unmark.obj A))
    (nerveEquiv.symm A) := e.ofEq (nerveMap_app_mk₀ Marked.unmark A) rfl
  obtain ⟨g, -⟩ := nerve.edgeMk_surjective e'
  obtain ⟨_, h, -⟩ := (g.2 ⟨0⟩).1 trivial
  exact h

end HigherAlgebra.Operad
