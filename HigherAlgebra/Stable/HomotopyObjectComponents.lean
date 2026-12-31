module

public import HigherAlgebra.Stable.HeartFunctors
public import Mathlib.CategoryTheory.Yoneda
import all HigherAlgebra.Stable.HeartExactness
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationSequence

/-!
# Maps from a connective object to the zeroth homotopy object

Let `S` be connective and suppose that every map from `S` to an object in degrees `≥ 1` is
zero in the homotopy category. A functor corepresented by `S` takes the two natural maps
`X ← τ≥0 X → π₀ X` to isomorphisms. For the first map this follows from the universal property
of the connective cover. For the second map, both its fiber and the suspension of its fiber
are in degrees `≥ 1`, so the result follows from exactness.
-/

open CategoryTheory HigherToposTheory
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Stable

/-- Test invertibility under a corepresentable functor by postcomposition. -/
private theorem isIso_map_of_bijective_postcomp {D : Type*} [Category* D] {F : D ⥤ Type v}
    {S X Y : D} (hF : F.CorepresentableBy S) {f : X ⟶ Y}
    (hf : Function.Bijective fun φ : S ⟶ X ↦ φ ≫ f) : IsIso (F.map f) := by
  rw [isIso_iff_bijective]
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mp
    ((hF.homEquiv (Y := Y)).bijective.comp (hf.comp (hF.homEquiv (Y := X)).symm.bijective))
  exact (hF.homEquiv_comp f _).trans (congrArg (F.map f) (Equiv.apply_symm_apply _ x))

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- A reflection to the second class is inverted by a corepresentable functor if every map
from the corepresenting object to an object of the first class vanishes. -/
private theorem IsTruncationPair.isIso_map_of_corepresentable (hC : IsStable C)
    (h : IsTruncationPair P Q) {S : C _⦋0⦌}
    (hvan : ∀ x : C _⦋0⦌, P (mk x) → Subsingleton (mk S ⟶ mk x))
    {F : C.HomotopyCategory ⥤ Type v} (hF : F.CorepresentableBy (mk S))
    {X Y : C.HomotopyCategory} {u : X ⟶ Y} (hy : Q Y)
    (hu : ∀ Z, Q Z → Function.Bijective fun φ : Y ⟶ Z ↦ u ≫ φ) : IsIso (F.map u) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x
  obtain ⟨e, he⟩ := exists_iso_of_comp_bijective hb hy (w := homMk g) (fun Z hZ ↦ by
    induction Z using SSet.HomotopyCategory.rec with
    | mk z => exact h.bijective_homMk_comp hC hfg ha hb hZ) hu
  obtain ⟨_⟩ := hC.hasFiniteProducts_and_nonempty_preadditive.2
  have hg : IsIso (F.map (homMk g)) := by
    apply isIso_map_of_bijective_postcomp hF
    constructor
    · intro φ ψ heq
      apply sub_eq_zero.mp
      obtain ⟨χ, hχ⟩ := hfg.exists_comp_eq (φ := φ - ψ) (by
        rw [Preadditive.sub_comp, sub_eq_zero.mpr heq])
      rw [← hχ, (hvan a ha).elim χ 0, Limits.zero_comp]
    · obtain ⟨c, δ, hgδ, hs⟩ := hfg.exists_rotate hC
      exact fun φ ↦ hgδ.exists_comp_eq ((hvan c (h.left_of_isSuspension hs ha)).elim _ 0)
  rw [← he, F.map_comp]
  infer_instance

/-- A functor corepresented by a connective object with no nonzero maps to objects in
degrees `≥ 1` is naturally isomorphic to its composite with the zeroth homotopy object
functor and the inclusion of the heart. -/
public theorem IsDoubleTruncation.nonempty_iso_comp_of_corepresentable (hC : IsStable C)
    (h : IsTStructure P Q) {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}
    (hπ : IsDoubleTruncation P Q π₀) {S : C _⦋0⦌} (hS : P (mk S))
    (hvan : ∀ x : C _⦋0⦌, shift P 1 (mk x) → Subsingleton (mk S ⟶ mk x))
    {F : C.HomotopyCategory ⥤ Type v} (hF : F.CorepresentableBy (mk S)) :
    Nonempty (F ≅ mapHomotopyCategory π₀ ⋙
      mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι ⋙ F) := by
  obtain ⟨R, a, u, -, ha, hu⟩ := hπ.exists_roof
  have ia : IsIso (Functor.whiskerRight a F) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun X ↦ isIso_map_of_bijective_postcomp hF (ha X _ hS)
  have iu : IsIso (Functor.whiskerRight u F) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    apply (h.isTruncationPair_right hC).isIso_map_of_corepresentable hC hvan hF _ (hu X)
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact ((mem_fullSubcategory_obj_zero (P ⊓ Q) _).1 (π₀.app _ x).2).2
  exact ⟨(asIso (Functor.whiskerRight a F)).symm ≪≫ asIso (Functor.whiskerRight u F)⟩

end HigherAlgebra.Stable
