module

public import HigherAlgebra.FilteredObjects.ExtensionByZero
public import HigherAlgebra.FilteredObjects.SkeletonColimits
public import HigherAlgebra.GappedObjects.FilteredObjects
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.FilteredObjects.ExtensionByZeroExistence
import HigherAlgebra.FilteredObjects.SimplicialObjects
import HigherAlgebra.GappedObjects.Fibers
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Limits.TransformationLifting
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Transformations which isolate one layer of a filtered object

Let `F` be associated to a simplicial object `X` of a stable quasicategory, and let the gapped
object `Y` be an extension of the sequence `n ↦ F(n, [-1])`, continued by zero to the negative
integers. For `0 ≤ i` we find another simplicial object `X'`, with `F'` and `Y'` as above, and
compatible transformations from `F'` to `F` and from `Y'` to `Y` such that
* the transformation is an isomorphism `Y'(i, i + 1) ≅ Y(i, i + 1)`, and
* the values `Y'(h, i + 1)` are zero for `h < i`

(`exists_isolated_layer`). In particular the boundary map from `Y'(i, i + 1)` to the suspension of
`Y'(i - 1, i)` is an isomorphism. So a natural statement about the layer `Y(i, i + 1)` can be
reduced to the layer before it.

For the proof we take the fiber `Z` of the transformation from `Y` to its restriction along the map
which sends `i` to `i + 1` and fixes all other elements. The sequence of the values of `Z` belongs
to a simplicial object `X'` by the Dold-Kan correspondence, and we lift the transformation from `Z`
to the functors `F'` and `F`.

A transformation from `F'` to `F` induces a natural transformation of simplicial objects of the
homotopy category (`IsAssociated.exists_natTrans`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {X X' : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F F' : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}

/-- The object `m` of the simplex category as the pair `(n, [m])`. -/
private abbrev simplexPair {n m : ℕ} (h : m ≤ n) : nonemptyPairs.FullSubcategory :=
  ⟨(n, op ⦋m⦌), h⟩

private theorem map_edge_eq (Y : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    {a b : nonemptyPairs.FullSubcategory} (f : a ⟶ b) :
    (mapHomotopyCategory (smallNerveMap toSimplex ≫ Y)).map
        (homMk (nerve.edgeMk (AsSmall.up.map f))) =
      (homotopyCategoryFunctor Y).map (AsSmall.up.map (toSimplex.map f)) :=
  congrArg homMk (Edge.ext (congrArg (Y.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- A family of maps on the pairs `(n, [m])` which is natural is independent of `n`. -/
private theorem exists_natTrans_of_pairs {A : Type*} [Category* A] {G G' : SimplexCategoryᵒᵖ ⥤ A}
    (t : ∀ {n m : ℕ}, m ≤ n → (G.obj (op ⦋m⦌) ⟶ G'.obj (op ⦋m⦌)))
    (ht : ∀ {n n' m m' : ℕ} (h : m ≤ n) (h' : m' ≤ n') (_ : n ≤ n') (f : ⦋m'⦌ ⟶ ⦋m⦌),
      G.map f.op ≫ t h' = t h ≫ G'.map f.op) :
    ∃ τ : G ⟶ G', ∀ m : ℕ, τ.app (op ⦋m⦌) = t (le_refl m) := by
  have ht' {n m : ℕ} (h : m ≤ n) : t h = t (le_refl m) := by
    simpa using ht (le_refl m) h h (𝟙 _)
  refine ⟨{ app m := t (le_refl m.unop.len), naturality := ?_ }, fun m ↦ rfl⟩
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
  have h := ht (le_max_left a b) (le_max_right a b) le_rfl f.unop
  rwa [ht' (le_max_left a b), ht' (le_max_right a b)] at h

/-- Let `F` and `F'` be associated to `X` and `X'`. The components of a transformation from `F` to
`F'` at the pairs `(m, [m])` form a natural transformation from `X` to `X'` in the homotopy
category. -/
theorem IsAssociated.exists_natTrans (hF : IsAssociated X F) (hF' : IsAssociated X' F')
    (α : SSet.Homotopy F F') :
    ∃ τ : AsSmall.up ⋙ homotopyCategoryFunctor X ⟶ AsSmall.up ⋙ homotopyCategoryFunctor X',
      ∀ m : ℕ, Represents (sliceRight α.h (nerveEquiv.symm (AsSmall.up.obj
        (nonemptyInclusion.obj ⟨(m, op ⦋m⦌), le_refl m⟩)))) (τ.app (op ⦋m⦌)) := by
  obtain ⟨β, hβ⟩ : ∃ β : SSet.Homotopy (smallNerveMap toSimplex ≫ X) (smallNerveMap toSimplex ≫ X'),
      β.h = smallNerveMap nonemptyInclusion ▷ Δ[1] ≫ α.h := by
    rw [← hF.1, ← hF'.1]
    exact ⟨homotopyPrecomp _ α, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_pairs
    (G := AsSmall.up ⋙ homotopyCategoryFunctor X) (G' := AsSmall.up ⋙ homotopyCategoryFunctor X')
    (fun h ↦ natTransComponent (natTransHom β) (nerveEquiv.symm (AsSmall.up.obj (simplexPair h))))
    fun h h' hn f ↦ by
      let g : simplexPair h ⟶ simplexPair h' := ObjectProperty.homMk (homOfLE hn, f.op)
      have := natTransComponent_naturality (natTransHom β) (homMk (nerve.edgeMk (AsSmall.up.map g)))
      exact (congrArg (· ≫ natTransComponent (natTransHom β) _) (map_edge_eq X g)).symm.trans
        (this.trans (congrArg (natTransComponent (natTransHom β) _ ≫ ·) (map_edge_eq X' g)))
  refine ⟨τ, fun m ↦ ?_⟩
  rw [hτ]
  refine ⟨homEdge β (nerveEquiv.symm (AsSmall.up.obj (simplexPair (le_refl m)))), ?_,
    (natTransComponent_natTransHom β _).symm⟩
  refine (homEdge_yoneda β _).trans ?_
  rw [hβ]
  exact (sliceRight_tensorHom_comp (smallNerveMap.{u} nonemptyInclusion) (𝟙 _) α.h _).trans
    ((Category.id_comp _).trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- Every sequence in a stable quasicategory is equivalent to the filtered object of a simplicial
object. -/
private theorem exists_isAssociated_areHomotopic (hC : IsStable C) (E : smallNerve.{u} ℕ ⟶ C) :
    ∃ (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
      (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C),
      IsAssociated X F ∧ AreHomotopic (smallNerveMap row ≫ F) E := by
  obtain ⟨Φ, hΦ⟩ := exists_isDoldKanFunctor hC
  have := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (hΦ.categoricalEquivalences hC)
  let X₀ := (mapHomotopyCategory Φ).objPreimage (functorHomotopyObj E)
  obtain ⟨X, hX⟩ := (functionSpaceVertexEquiv _ C).surjective (HomotopyCategory.objEquiv X₀)
  obtain ⟨F, hF⟩ := exists_isAssociated hC.admitsFiniteColimits X
  refine ⟨X, F, hF, (hΦ.areHomotopic_row_comp hC X F hF.1 hF.2).trans ?_⟩
  rw [hX, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine Quotient.sound ⟨?_⟩
  rw [Equiv.apply_symm_apply]
  exact (mapHomotopyCategory Φ).objObjPreimageIso (functorHomotopyObj E)

/-- Every gapped object which is zero at the pairs `(⊥, n)` with `n < 0` is equivalent to the gapped
object of a simplicial object. -/
private theorem exists_extension_isIso (hC : IsStable C)
    {Z : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C} (hZ : IsGapped Z)
    (hZ' : IsZeroOnNegatives (pairsFromBot _ ≫ Z)) :
    ∃ (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
      (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) (D : nerve (ULift.{u} ℤ) ⟶ C)
      (Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C), IsAssociated X F ∧
        IsExtensionByZero (smallNerveMap row ≫ F) D ∧ IsExtension D Y ∧
          ∃ H : SSet.Homotopy Y Z, IsIso (natTransHom H) := by
  obtain ⟨X, F, hF, h⟩ := exists_isAssociated_areHomotopic hC
    (sequenceToInt ≫ pairsFromBot _ ≫ Z)
  obtain ⟨D, hD⟩ := exists_isExtensionByZero hC.1 (smallNerveMap row ≫ F)
  obtain ⟨Y, hY⟩ := exists_isExtension hC D
  obtain ⟨H₀, hH₀⟩ : ∃ H : SSet.Homotopy (sequenceToInt ≫ D) (sequenceToInt ≫ pairsFromBot _ ≫ Z),
      IsIso (natTransHom H) := by
    rw [hD.sequenceToInt_comp]
    rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h
    obtain ⟨e⟩ := Quotient.exact h
    obtain ⟨H, hH⟩ := exists_natTransHom_eq (f := smallNerveMap row ≫ F) e.hom
    exact ⟨H, hH ▸ e.isIso_hom⟩
  obtain ⟨H₁, -, hH₁⟩ := exists_homotopy_whiskerRight_eq
    (trivialKanFibrations_sequenceToInt hC.1) (fun n hn ↦ hD.isZero hn) hZ' H₀
  obtain ⟨H₁, hH₁⟩ : ∃ H : SSet.Homotopy (pairsFromBot _ ≫ Y) (pairsFromBot _ ≫ Z),
      IsIso (natTransHom H) := by
    rw [hY.2]
    exact ⟨H₁, hH₁ hH₀⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_whiskerRight_eq (R := IsGapped)
    (trivialKanFibrations_pairsFromBot hC) hY.1 hZ H₁
  exact ⟨X, F, D, Y, hF, hD, hY, H, hH hH₁⟩

/-- Let `Y` be the gapped object of a simplicial object `X`, and let `0 ≤ i`. Then there is a
simplicial object `X'` with gapped object `Y'` and a transformation from `Y'` to `Y` which is an
isomorphism at `(i, i + 1)`, such that `Y'` is zero at `(h, i + 1)` for all integers `h < i`. The
transformation agrees with a transformation from `F'` to `F` on the terms `F'(n, [-1])`. -/
theorem exists_isolated_layer (hC : IsStable C) {D : nerve (ULift.{u} ℤ) ⟶ C}
    {Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C} (hF : IsAssociated X F)
    (hD : IsExtensionByZero (smallNerveMap row ≫ F) D) (hY : IsExtension D Y) {i j : ℤ}
    (hi : 0 ≤ i) (hj : i + 1 = j) :
    ∃ (X' : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
      (F' : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) (D' : nerve (ULift.{u} ℤ) ⟶ C)
      (Y' : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C), IsAssociated X' F' ∧
        IsExtensionByZero (smallNerveMap row ≫ F') D' ∧ IsExtension D' Y' ∧
          (∀ (h : ℤ) (_ : h < i) (hh : ((⟨h⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ)) ≤
              (⟨j⟩ : ULift.{u} ℤ)), IsZero C (Y'.app (op ⦋0⦌) (OrderedPairs.vertex hh))) ∧
          ∃ (α : SSet.Homotopy F' F) (β : SSet.Homotopy Y' Y),
            smallNerveMap row ▷ Δ[1] ≫ α.h = (sequenceToInt ≫ pairsFromBot _) ▷ Δ[1] ≫ β.h ∧
              ∀ (hh : ((⟨i⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ)) ≤ (⟨j⟩ : ULift.{u} ℤ)),
                IsIso (natTransComponent (natTransHom β) (OrderedPairs.vertex hh)) := by
  let I := WithBot (ULift.{u} ℤ)
  let ι (n : ℤ) : I := (⟨n⟩ : ULift.{u} ℤ)
  have hι {m n : ℤ} : ι m ≤ ι n ↔ m ≤ n := WithBot.coe_le_coe
  have hι' {m n : ℤ} (h : m ≠ n) : ι m ≠ ι n := fun e ↦
    h (le_antisymm (hι.1 e.le) (hι.1 e.ge))
  have hij : ι i ≤ ι j := hι.2 (by lia)
  have hn {x : I} (h : ι i ≤ x) (h' : x ≠ ι i) : ι j ≤ x := by
    obtain ⟨n, rfl⟩ : ∃ n, ι n = x := by
      induction x with
      | none => exact absurd (le_antisymm h bot_le) h'.symm
      | some n => exact ⟨n.down, rfl⟩
    have := hι.1 h
    have : n ≠ i := fun e ↦ h' (e ▸ rfl)
    exact hι.2 (by lia)
  let c : I →o I := ⟨fun x ↦ if x = ι i then ι j else x, fun x y h ↦ by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact hn (hx ▸ h) hy
    · exact h.trans (hy ▸ hij)
    · exact h⟩
  have hc : ∀ x, x ≤ c x := fun x ↦ by
    by_cases hx : x = ι i
    · exact (hx ▸ hij).trans_eq (ite_eq_left hx).symm
    · exact (ite_eq_right hx).ge
  have hc' {x : I} (hx : x ≠ ι i) : c x = x := ite_eq_right hx
  obtain ⟨Z, H, hZ, h₁, h₂⟩ := hY.1.exists_fiber_map hC c hc
  have h₃ {x y : I} (h : x ≤ y) (hx : x ≠ ι i) (hy : y ≠ ι i) :
      IsZero C (Z.app (op ⦋0⦌) (OrderedPairs.vertex h)) :=
    h₂ _ (ComposableArrows.ext₀ (Subtype.ext (Prod.ext (hc' hx) (hc' hy))))
  obtain ⟨X', F', D', Y', hF', hD', hY', K, hK⟩ := exists_extension_isIso hC hZ
    fun n hn ↦ h₃ bot_le WithBot.bot_ne_coe (hι' (by lia))
  obtain ⟨β, hβ⟩ := exists_natTransHom_eq (natTransHom K ≫ natTransHom H)
  have hK' := (isIso_iff_isIso_natTransComponent _).1 hK
  refine ⟨X', F', D', Y', hF', hD', hY', fun h hh hh' ↦ ?_, ?_⟩
  · have := hK' (OrderedPairs.vertex hh')
    exact isZero_of_nonempty_iso (h₃ hh' (hι' hh.ne) (hι' (by lia)))
      ⟨(asIso (natTransComponent (natTransHom K) (OrderedPairs.vertex hh'))).symm⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : SSet.Homotopy (smallNerveMap row ≫ F') (smallNerveMap row ≫ F),
      γ.h = (sequenceToInt ≫ pairsFromBot _) ▷ Δ[1] ≫ β.h := by
    rw [← hD.sequenceToInt_comp, ← hD'.sequenceToInt_comp, ← hY.2, ← hY'.2]
    exact ⟨homotopyPrecomp (sequenceToInt ≫ pairsFromBot _) β, rfl⟩
  obtain ⟨α, hα, -⟩ := exists_homotopy_whiskerRight_eq (trivialKanFibrations_restrict_row hC)
    hF'.isSkeletal hF.isSkeletal γ
  refine ⟨α, β, hα.trans hγ, fun hh ↦ ?_⟩
  have := hK' (OrderedPairs.vertex hh)
  have := h₁ (OrderedPairs.vertex hh) ((congrArg (fun x ↦ IsZero C (Y.app (op ⦋0⦌) x))
    (ComposableArrows.ext₀ (Subtype.ext (Prod.ext (ite_eq_left rfl) (hc' (hι' (by lia))))))).mpr
      (hY.1.1 (ι j)))
  rw [hβ, natTransComponent_comp]
  infer_instance

end HigherAlgebra.FilteredObjects
