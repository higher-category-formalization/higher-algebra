module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.TStructureLocalization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension

/-!
# Restriction of a t-structure along a fully faithful exact functor

Let `F : C ⟶ D` be a fully faithful exact functor between stable quasicategories, and let `(P, Q)`
be a t-structure on `D`. If every object of `Q` is equivalent to an object in the image of `F`,
then the preimages of `P` and `Q` are a t-structure on `C`. For an object `x` of `C`, the map from
`F x` to its truncation in `Q[-1]` comes from a map in `C`, and `F` carries the fiber of that map to
the truncation of `F x` in `P`.

The file also shows that a functor to a stable quasicategory that has a left adjoint is exact. So
the result applies to a fully faithful right adjoint.
-/

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Pointed
open SSet.HomotopyCategory (homMk mk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `C` be a stable quasicategory. A functor from a quasicategory to `C` that has a left adjoint
is exact. -/
theorem IsExact.of_isQuasicategoryLeftAdjoint {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsStable C) {F : C ⟶ D} {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint F G) : IsExact G := by
  have hz (x : D _⦋0⦌) (hx : LeanFormalizations.Quasicategories.IsZero D x) :
      LeanFormalizations.Quasicategories.IsZero C (G.app _ x) :=
    isZero_of_isFinal hC.1.choose_spec (h.isFinal_map hx.2)
  refine ⟨hz, fun σ hσ ↦ ⟨hz _ hσ.1, ?_⟩⟩
  have key := h.isLimitDiagram_comp (horn22LeftConeIsoSquare.hom ≫ σ) hσ.2
  rw [Category.assoc] at key
  exact key

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}

/-- The preimages of the two halves of a t-structure under a fully faithful exact functor are a
t-structure if the image of the functor contains the coconnective objects. -/
theorem IsTStructure.inverseImage_of_fullyFaithful (hC : IsStable C) (hD : IsStable D)
    (hF : IsExact F) [(SSet.mapHomotopyCategory F).Full] [(SSet.mapHomotopyCategory F).Faithful]
    {P Q : ObjectProperty D.HomotopyCategory} (h : IsTStructure P Q)
    (hQ : Q ≤ (SSet.mapHomotopyCategory F).essImage) :
    IsTStructure (P.inverseImage (SSet.mapHomotopyCategory F))
      (Q.inverseImage (SSet.mapHomotopyCategory F)) := by
  have hT := h.isTruncationPair_left hD
  have := h.1
  have := h.2.1
  have hQ' : shift Q (-1) ≤ (SSet.mapHomotopyCategory F).essImage := h.2.2.2.1.2.trans hQ
  have pair : IsTruncationPair (P.inverseImage (SSet.mapHomotopyCategory F))
      ((shift Q (-1)).inverseImage (SSet.mapHomotopyCategory F)) := by
    refine ⟨⟨fun i hX ↦ P.prop_of_iso ((SSet.mapHomotopyCategory F).mapIso i) hX⟩,
      ⟨fun i hX ↦ hT.isClosedUnderIsomorphisms_right.of_iso
        ((SSet.mapHomotopyCategory F).mapIso i) hX⟩,
      fun hxy hx ↦ hT.left_of_isSuspension (hxy.map hC hD hF) hx,
      fun hxy hy ↦ hT.right_of_isSuspension (hxy.map hC hD hF) hy,
      fun {x y} hx hy ↦ ?_, fun x ↦ ?_⟩
    · have hs := hT.subsingleton_hom hx hy
      exact ⟨fun f g ↦ (SSet.mapHomotopyCategory F).map_injective (@Subsingleton.elim _ hs _ _)⟩
    · obtain ⟨a, b, f, g, hfg, ha, hb⟩ := hT.exists_hasFiberSequence (F.app _ x)
      obtain ⟨b', ⟨i⟩⟩ := hQ' _ hb
      induction b' using SSet.HomotopyCategory.rec with | mk b' => ?_
      obtain ⟨g', hg'⟩ := exists_edge_of_homotopyCategory_hom
        ((SSet.mapHomotopyCategory F).preimage (X := mk x) (Y := mk b') (homMk g ≫ i.inv))
      obtain ⟨a', f', hf'⟩ := hC.exists_hasFiberSequence_left g'
      refine ⟨a', b', f', g', hf', ?_, hT.isClosedUnderIsomorphisms_right.of_iso i.symm hb⟩
      have hm : homMk (g'.map F) = homMk g ≫ i.inv :=
        (congrArg (SSet.mapHomotopyCategory F).map hg').trans
          ((SSet.mapHomotopyCategory F).map_preimage _)
      obtain ⟨σ, _, _, _, hσ, hs⟩ := hfg
      obtain ⟨τ, _, _, _, hτ, ht⟩ := hf'.map hF
      obtain ⟨k⟩ := nonempty_iso_of_isFiberSequence hσ hτ hs ht (Iso.refl _) i.symm
        (hm.symm.trans (Category.id_comp _).symm)
      exact P.prop_of_iso k ha
  have key := isTStructure_of_isTruncationPair hC pair
  rwa [shift_inverseImage hC hD hF hT.isClosedUnderIsomorphisms_right,
    shift_shift hD h.2.1, neg_add_cancel, shift_zero hD h.2.1] at key

end HigherAlgebra.Stable
