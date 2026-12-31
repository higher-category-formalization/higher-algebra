module

public import HigherAlgebra.GappedObjects.Basic
public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-!
# Boundary maps of gapped objects

Let `F` be a gapped object with values `F (i, j)`. For `i ≤ j ≤ k` the square of `F (i, j)`,
`F (i, k)`, `F (j, j)` and `F (j, k)` is a cofiber sequence. So it has a boundary map from
`F (j, k)` to the suspension of `F (i, j)`. We show that the boundary maps are natural in the
triple `i ≤ j ≤ k`. For `i ≤ j ≤ k ≤ l` the composite of the boundary map of `j ≤ k ≤ l` with the
suspension of the boundary map of `i ≤ j ≤ k` is zero.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}}

/-- The morphism of the homotopy category between two values of a functor on pairs. -/
@[expose] def valueHom (F : nerve (OrderedPairs I) ⟶ C) {p q : OrderedPairs I} (h : p ≤ q) :
    mk (F.app _ (nerveEquiv.symm p)) ⟶ mk (F.app _ (nerveEquiv.symm q)) :=
  homMk ((nerve.edgeMk (homOfLE h)).map F)

/-- The morphism of a value to itself is the identity. -/
theorem valueHom_refl [C.Quasicategory] (F : nerve (OrderedPairs I) ⟶ C) (p : OrderedPairs I) :
    valueHom F (le_refl p) = 𝟙 _ :=
  (CohomologyProductFunctoriality.homotopyCategoryFunctor F).map_id p

variable (F : nerve (OrderedPairs I) ⟶ C) {i j k i' j' k' l : I}

/-- The squares of a functor on pairs are functorial in the triple `i ≤ j ≤ k`. -/
theorem hasSquareMap_cornerSquare (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k') :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C (cornerSquare F hij hjk))
      (SSet.functionSpaceVertexEquiv _ C (cornerSquare F hij' hjk'))
      (valueHom F (p := ⟨(i, j), hij⟩) (q := ⟨(i', j'), hij'⟩) ⟨hi, hj⟩)
      (valueHom F (p := ⟨(j, k), hjk⟩) (q := ⟨(j', k'), hjk'⟩) ⟨hj, hk⟩) := by
  let α : (OrderedPairs.corners hij hjk).monotone.functor ⟶
      (OrderedPairs.corners hij' hjk').monotone.functor :=
    { app p := homOfLE (by
        refine ⟨?_, ?_⟩
        · change (if _ then i else j) ≤ if _ then i' else j'
          split_ifs <;> assumption
        · change (if _ then j else k) ≤ if _ then j' else k'
          split_ifs <;> assumption)
      naturality _ _ _ := Subsingleton.elim _ _ }
  have key (a : Fin 2) {p q : OrderedPairs I} (h : p ≤ q)
      (hp : OrderedPairs.corners hij hjk ⟨(a, a)⟩ = p)
      (hq : OrderedPairs.corners hij' hjk' ⟨(a, a)⟩ = q) :
      Represents (lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫
        squareIsoNerve.hom ▷ Δ[1] ≫ nerveNatTransCylinder α ≫ F) (valueHom F h) := by
    refine ⟨_, (SSet.yonedaEquiv_symm_comp _ F).symm.trans ?_, rfl⟩
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    refine nerve_hom_ext_of_vertices fun x => ?_
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    subst hp hq
    have w {G : SquarePoset.{u} ⥤ OrderedPairs I} {ι : nerve SquarePoset.{u} ⟶ nerve _ ⊗ Δ[1]}
        (hG : ι ≫ nerveNatTransCylinder α = nerveMap G) :
        ((ι ≫ nerveNatTransCylinder α).app (op ⦋0⦌)
          (squareIsoNerve.hom.app _ (squareShapeVertex a a))).obj 0 = G.obj ⟨(a, a)⟩ := by
      rw [hG]; fin_cases a <;> rfl
    fin_cases b
    exacts [(w (ι₀_nerveNatTransCylinder α)).symm, (w (ι₁_nerveNatTransCylinder α)).symm]
  refine hasSquareMap_iff_exists_represents.2
    ⟨squareIsoNerve.hom ▷ Δ[1] ≫ nerveNatTransCylinder α ≫ F, ?_, ?_, key 0 _ rfl rfl,
      key 1 _ rfl rfl⟩
  · exact (SSet.ι₀_comp_assoc _ _).trans (congrArg (squareIsoNerve.hom ≫ · ≫ F)
      (ι₀_nerveNatTransCylinder α))
  · exact (SSet.ι₁_comp_assoc _ _).trans (congrArg (squareIsoNerve.hom ≫ · ≫ F)
      (ι₁_nerveNatTransCylinder α))

variable [C.Quasicategory] {F} {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The morphism `d` from `F (j, k)` to the suspension of `F (i, j)` is the boundary map of the
square of `i ≤ j ≤ k`. -/
abbrev IsBoundary (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (F : nerve (OrderedPairs I) ⟶ C) (hij : i ≤ j) (hjk : j ≤ k)
    (d : mk (F.app _ (OrderedPairs.vertex hjk)) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (OrderedPairs.vertex hij)))) : Prop :=
  IsBoundaryMap (F.app _ (OrderedPairs.vertex hij)) (cornerSquare F hij hjk)
    (σ.app _ (F.app _ (OrderedPairs.vertex hij)))
    (S := (suspension σ).app _ (F.app _ (OrderedPairs.vertex hij))) d

namespace IsGapped

/-- A gapped object has exactly one boundary map for every triple `i ≤ j ≤ k`. -/
theorem existsUnique_isBoundary (hF : IsGapped F) (hσ : IsSuspensionSection σ) (hij : i ≤ j)
    (hjk : j ≤ k) : ∃! d, IsBoundary σ F hij hjk d :=
  ((isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk).existsUnique_hasSquareMap
    (hσ.isSuspensionSquare _).toIsZeroSquare (cornerSquare_app F hij hjk 0 0)
    (cornerSquare_app F hij hjk 1 1) _

/-- The boundary maps of a gapped object are natural in the triple `i ≤ j ≤ k`. -/
theorem valueHom_comp_eq (hF : IsGapped F) (hσ : IsSuspensionSection σ) {hij : i ≤ j}
    {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'} (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k') {d d'}
    (h : IsBoundary σ F hij hjk d) (h' : IsBoundary σ F hij' hjk' d') :
    valueHom F (p := ⟨(j, k), hjk⟩) (q := ⟨(j', k'), hjk'⟩) ⟨hj, hk⟩ ≫ d' =
      d ≫ (mapHomotopyCategory (suspension σ)).map
        (valueHom F (p := ⟨(i, j), hij⟩) (q := ⟨(i', j'), hij'⟩) ⟨hi, hj⟩) :=
  IsBoundaryMap.comp_eq_comp ((isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk)
    (hσ.isSuspensionSquare _).toIsZeroSquare h h'
    (hasSquareMap_cornerSquare F hij hjk hij' hjk' hi hj hk) (hσ.hasSquareMap _)

/-- The composite of the boundary map of `j ≤ k ≤ l` with the suspension of the boundary map of
`i ≤ j ≤ k` factors through a zero object, so it is zero. -/
theorem comp_map_eq_zero [Limits.HasZeroMorphisms C.HomotopyCategory] (hF : IsGapped F)
    (hσ : IsSuspensionSection σ) [(mapHomotopyCategory (suspension σ)).IsEquivalence]
    {hij : i ≤ j} {hjk : j ≤ k} {hkl : k ≤ l} {d d'} (h : IsBoundary σ F hjk hkl d)
    (h' : IsBoundary σ F hij hjk d') : d ≫ (mapHomotopyCategory (suspension σ)).map d' = 0 := by
  let T := mapHomotopyCategory (suspension σ)
  obtain ⟨e, he, -⟩ := hF.existsUnique_isBoundary hσ (hij.trans hjk) hkl
  obtain ⟨e', he', -⟩ := hF.existsUnique_isBoundary hσ (le_refl i) (hij.trans hjk)
  have h₁ := hF.valueHom_comp_eq hσ hij le_rfl le_rfl he h
  have h₂ := hF.valueHom_comp_eq hσ le_rfl hij le_rfl he' h'
  have h₁ := (Category.id_comp d).symm.trans
    ((congrArg (· ≫ d) (valueHom_refl F _).symm).trans h₁)
  have hz : Limits.IsZero (T.obj (T.obj (mk (F.app _ (OrderedPairs.vertex (le_refl i)))))) :=
    T.map_isZero (T.map_isZero (isZero_homotopyCategory (hF.1 i)))
  rw [h₁, Category.assoc, ← Functor.map_comp, h₂, Functor.map_comp, ← Category.assoc,
    show e ≫ T.map e' = 0 from hz.eq_of_tgt _ _, Limits.zero_comp]

end IsGapped

end HigherAlgebra.GappedObjects
