module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.Stable.ExtVanishing
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.CategoryTheory.BijectiveOnMaps
import HigherAlgebra.DGCategory.Nerve.DerivedHeartFunctor
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.DGCategory.Nerve.ProjectiveCells
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.FullyFaithfulTExact

/-!
# Recognition of the derived quasicategory

Let `A` be an abelian category with enough projective objects and let `M` be the nerve of the
bounded below complexes of projective objects of `A`. Let `C` be a stable quasicategory with a left
complete t-structure and let `i` be an equivalence from `A` to the homotopy category of its heart.
Let `F` be a t-exact functor from `M` to `C` whose restriction to the heart is given by `i`.

We show that `F` is fully faithful if and only if the extensions of positive degree in `C` of a
projective object of `A` by any object of `A` vanish. It is enough that every object of `A` has a
monomorphism to an object for which these extensions vanish. If `F` is fully faithful, then its
essential image consists of the objects that lie in `C≥-n` for some `n`.

The criterion for fully faithful t-exact functors applies with the projective cells of `M`, which
are the projective objects of `A` as complexes that are concentrated in degree zero. The
functor `F` is bijective on the maps between objects of the heart, because its restriction to the
heart is fully faithful. The extensions of positive degree of a projective cell by an object of the
heart vanish in `M`.

## Main results

* `HigherAlgebra.DGCategory.NerveModel.isFullyFaithful_tfae`
* `HigherAlgebra.DGCategory.NerveModel.essImage_iff_exists_shift`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Pointed HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}
  {C : SSet.{max u v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {F : M.toSSet ⟶ C}
  {i : A ≌ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory}

/-- The object of `C` given by an object `X` of `A`, for an equivalence `i` from `A` to the homotopy
category of the heart of a t-structure on `C`. -/
abbrev heartObj (i : A ≌ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)
    (X : A) : C.HomotopyCategory :=
  (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).obj (i.functor.obj X)

section

variable (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
    ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
  (α : Nonempty (mapHomotopyCategory
    (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ mapHomotopyCategory F ≅
      mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H ⋙
        i.functor ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι))

omit [EnoughProjectives A] [C.Quasicategory] in
include α in
/-- The value of `F` at an object of the heart. -/
private theorem nonempty_iso_heartObj {x : M.toSSet _⦋0⦌}
    (hx : (M.connective ⊓ M.coconnective) (SSet.HomotopyCategory.mk x)) :
    Nonempty (SSet.HomotopyCategory.mk (F.app _ x) ≅
      heartObj i (H.obj (SSet.HomotopyCategory.mk x))) :=
  let x' : (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective) : SSet) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  ⟨α.some.app (SSet.HomotopyCategory.mk x')⟩

omit [C.Quasicategory] in
include hH α in
/-- Every object of `C` given by an object `X` of `A` is the value of `F` at an object of the heart
with homology `X`. -/
private theorem exists_iso_heartObj (X : A) :
    ∃ x : M.toSSet _⦋0⦌, (M.connective ⊓ M.coconnective) (SSet.HomotopyCategory.mk x) ∧
      Nonempty (SSet.HomotopyCategory.mk (F.app _ x) ≅ heartObj i X) := by
  have := isEquivalence_heart_homology hH
  let E := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H
  obtain ⟨x, ⟨e⟩⟩ : ∃ x, Nonempty (E.obj (SSet.HomotopyCategory.mk x) ≅ X) :=
    ⟨_, ⟨E.objObjPreimageIso X⟩⟩
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
  obtain ⟨j⟩ := nonempty_iso_heartObj α hx
  exact ⟨x.1, hx, ⟨j ≪≫ (mapHomotopyCategory _).mapIso (i.functor.mapIso e)⟩⟩

omit [EnoughProjectives A] [C.Quasicategory] in
include hH α in
/-- For a projective object `X` this holds with a projective cell. -/
private theorem exists_cell_iso
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j) (X : A) [hX : Projective X] :
    ∃ k, Nonempty (SSet.HomotopyCategory.mk (F.app _ (j.app (op ⦋0⦌) k)) ≅ heartObj i X) := by
  let k : CategoryTheory.nerve (isProjective A).FullSubcategory _⦋0⦌ := ComposableArrows.mk₀ ⟨X, hX⟩
  obtain ⟨e⟩ := hj.nonempty_homology_iso hH
  obtain ⟨e'⟩ := nonempty_iso_heartObj α (hj.mem_heart (SSet.HomotopyCategory.mk k))
  exact ⟨k, ⟨e' ≪≫ (mapHomotopyCategory _).mapIso
    (i.functor.mapIso (e.app (SSet.HomotopyCategory.mk k)))⟩⟩

include hH α in
/-- The functor `F` is bijective on the maps between objects of the heart. -/
private theorem bijective_map_heart {X Y : M.toSSet.HomotopyCategory}
    (hX : (M.connective ⊓ M.coconnective) X) (hY : (M.connective ⊓ M.coconnective) Y) :
    Function.Bijective ((mapHomotopyCategory F).map : (X ⟶ Y) → _) := by
  have := M.quasicategory
  let J := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι
  have := isEquivalence_heart_homology hH
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  let x' : (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective) : SSet) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hX⟩
  let y' : (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective) : SSet) _⦋0⦌ :=
    ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hY⟩
  exact (bijective_map_iff_of_comp_iso (F := (J ⋙ H) ⋙ i.functor) (G := J)
    (G' := mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) α.some
    (SSet.HomotopyCategory.mk x') (SSet.HomotopyCategory.mk y')).1
      (Functor.FullyFaithful.ofFullyFaithful ((J ⋙ H) ⋙ i.functor)).homEquiv.bijective

variable (hC : IsStable C) (h : IsTStructure P Q) (hc : IsLeftComplete Q)
  (hF : IsTExact M.connective M.coconnective P Q F)

include hH α hC hF in
/-- If `F` is fully faithful, then the extensions of positive degree of a projective object of `A`
vanish in `C`, because they vanish in `M`. -/
private theorem extVanishes_of_isFullyFaithful (hf : SimplicialMap.IsFullyFaithful F) (X Y : A)
    [Projective X] {n : ℤ} (hn : 0 < n) : ExtVanishes n (heartObj i X) (heartObj i Y) := by
  have := M.quasicategory
  have hM := M.isStable_of_projective
  obtain ⟨j, hj, -⟩ := M.existsUnique_isDegreeZeroInclusion
  obtain ⟨k, hk⟩ := exists_cell_iso hH α hj X
  obtain ⟨y, hy, hy'⟩ := exists_iso_heartObj hH α Y
  have h := hj.extVanishes k hy.1 hn
  obtain ⟨s, hs, hs₀⟩ := hM.exists_isSuspensionFamily (j.app _ k) 0
  obtain ⟨t, ht, rfl⟩ := hM.exists_isSuspensionFamily y 0
  rw [← hs₀] at h hk
  rw [extVanishes_iff hM hs ht ⟨Iso.refl _⟩ ⟨Iso.refl _⟩] at h
  rw [extVanishes_iff hC (hs.map hM hC hF.1) (ht.map hM hC hF.1) hk hy']
  exact hf.ordinary.some.homEquiv.subsingleton_congr.1 h

include hH α hC h hc hF in
/-- **Recognition of the derived quasicategory.** Let `F` be a t-exact functor from `M` to a stable
quasicategory `C` with a left complete t-structure, whose restriction to the heart is given by an
equivalence `i` from `A` to the homotopy category of the heart of `C`. The following are equivalent.

* The functor `F` is fully faithful.
* All extensions of positive degree in `C` of a projective object of `A` by an object of `A` vanish.
* For every projective object `X` and every object `Y` of `A` there is a monomorphism from `Y` to an
  object `Z` such that all extensions of positive degree in `C` of `X` by `Z` vanish. -/
theorem isFullyFaithful_tfae :
    [SimplicialMap.IsFullyFaithful F,
      ∀ X Y : A, Projective X → ∀ n > 0, ExtVanishes n (heartObj i X) (heartObj i Y),
      ∀ X Y : A, Projective X → ∃ (Z : A) (m : Y ⟶ Z), Mono m ∧
        ∀ n > 0, ExtVanishes n (heartObj i X) (heartObj i Z)].TFAE := by
  have := M.quasicategory
  have hM := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  tfae_have 1 → 2 := fun hf X Y _ n hn ↦ extVanishes_of_isFullyFaithful hH α hC hF hf X Y hn
  tfae_have 2 → 3 := fun h X Y hX ↦ ⟨Y, 𝟙 Y, inferInstance, h X Y hX⟩
  tfae_have 3 → 2 := by
    intro h₃ X Y hX n hn
    let x := SSet.HomotopyCategory.objEquiv (i.functor.obj X)
    have : Projective (SSet.HomotopyCategory.mk x) := (i.map_projective_iff X).2 hX
    refine h.extVanishes_of_exists_mono hC (x := x)
      (fun y ↦ ?_) (SSet.HomotopyCategory.objEquiv (i.functor.obj Y)) hn
    obtain ⟨Z, m, hm, hZ⟩ := h₃ X (i.inverse.obj (SSet.HomotopyCategory.mk y)) hX
    let φ : SSet.HomotopyCategory.mk y ⟶ i.functor.obj Z :=
      i.counitInv.app (SSet.HomotopyCategory.mk y) ≫ i.functor.map m
    have hφ : Mono φ := mono_comp _ _
    exact ⟨SSet.HomotopyCategory.objEquiv (i.functor.obj Z), φ, hφ, hZ⟩
  tfae_have 2 → 1 := by
    intro h₂
    obtain ⟨j, hj, -⟩ := M.existsUnique_isDegreeZeroInclusion
    obtain ⟨e⟩ := hj.nonempty_homology_iso hH
    refine hF.isFullyFaithful_of_cells
      (K := fun X ↦ ∃ k, SSet.HomotopyCategory.mk (j.app _ k) = X) hM hC hT h
      M.isLeftComplete_coconnective hc (fun X ↦ ?_) ?_ (fun x hx ↦ ?_) ?_ ?_ ?_
    · obtain ⟨n, hn⟩ := exists_shift_connective X
      exact ⟨-n, hn⟩
    · rintro _ ⟨k, rfl⟩
      exact (hj.mem_heart (SSet.HomotopyCategory.mk k)).1
    · obtain ⟨k, z, f, g, hfg, hz⟩ := hj.exists_hasFiberSequence hx
      exact ⟨_, z, f, g, hfg, ⟨k, rfl⟩, hz⟩
    · rintro _ Y ⟨k, rfl⟩ hY
      exact bijective_map_heart hH α (hj.mem_heart (SSet.HomotopyCategory.mk k)) hY
    · rintro _ Y ⟨k, rfl⟩ hY n hn
      exact hj.extVanishes k hY.1 hn
    · rintro _ Y ⟨k, rfl⟩ hY n hn
      induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
      have hX : Projective (H.obj (SSet.HomotopyCategory.mk (j.app _ k))) :=
        Projective.of_iso (e.app (SSet.HomotopyCategory.mk k)).symm (k.obj 0).property
      obtain ⟨s, hs, hs₀⟩ := hC.exists_isSuspensionFamily (F.app _ (j.app _ k)) 0
      obtain ⟨t, ht, ht₀⟩ := hC.exists_isSuspensionFamily (F.app _ y) 0
      have h₃ := h₂ _ (H.obj (SSet.HomotopyCategory.mk y)) hX n hn
      rw [extVanishes_iff hC hs ht
        (hs₀ ▸ nonempty_iso_heartObj α (hj.mem_heart (SSet.HomotopyCategory.mk k)))
        (ht₀ ▸ nonempty_iso_heartObj α hY)] at h₃
      exact (extVanishes_iff hC hs ht ⟨eqToIso (congrArg _ hs₀)⟩ ⟨eqToIso (congrArg _ ht₀)⟩).2 h₃
  tfae_finish

include hH α hC h hc hF in
/-- **The essential image.** Let `F` be a fully faithful t-exact functor from `M` to a stable
quasicategory `C` with a left complete t-structure, whose restriction to the heart is given by an
equivalence from `A` to the homotopy category of the heart of `C`. Then the essential image of `F`
consists of the objects that lie in `C≥-n` for some `n`. -/
theorem essImage_iff_exists_shift (hf : SimplicialMap.IsFullyFaithful F) (Y : C.HomotopyCategory) :
    (mapHomotopyCategory F).essImage Y ↔ ∃ n : ℤ, shift P (-n) Y := by
  have := M.quasicategory
  have hM := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  refine (hF.essImage_iff_exists_shift hM hC hT h M.isLeftComplete_coconnective hc
    (fun X ↦ ?_) hf (fun Y hY ↦ ?_) Y).trans
      ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by rwa [neg_neg]⟩, fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩⟩
  · obtain ⟨n, hn⟩ := exists_shift_connective X
    exact ⟨-n, hn⟩
  · induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    let y' : (fullSubcategory C (P ⊓ Q) : SSet) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hY⟩
    obtain ⟨x, hx, ⟨e⟩⟩ := exists_iso_heartObj hH α (i.inverse.obj (SSet.HomotopyCategory.mk y'))
    exact ⟨SSet.HomotopyCategory.mk x, ⟨e ≪≫
      (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).mapIso
      (i.counitIso.app (SSet.HomotopyCategory.mk y'))⟩⟩

end

end HigherAlgebra.DGCategory.NerveModel
