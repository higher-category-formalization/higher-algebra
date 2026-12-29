module

public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.SquareCancellation
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Biproducts in the homotopy category of a stable quasicategory

The homotopy category of a stable quasicategory has a zero object and binary biproducts. The product
`P` of `X` and `Y` is a pullback over a zero object. Two cancellations of pullback squares show that
the square with the sides `0 ⟶ X ⟶ P` and `0 ⟶ Y ⟶ P` is a pullback square as well. By stability it
is a pushout square, so `P` is also the coproduct of `X` and `Y`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherToposTheory
open HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The homotopy category of a stable quasicategory has binary biproducts. -/
theorem IsStable.hasBinaryBiproducts [HasZeroMorphisms C.HomotopyCategory] (hC : IsStable C) :
    HasBinaryBiproducts C.HomotopyCategory := by
  refine ⟨fun X Y => ?_⟩
  induction X using SSet.HomotopyCategory.rec with | _ X
  induction Y using SSet.HomotopyCategory.rec with | _ Y
  obtain ⟨z, hz⟩ := hC.1
  have hz' := Pointed.isZero_homotopyCategory_mk hz
  have edge {a b : C _⦋0⦌} (f : mk a ⟶ mk b) : ∃ e : Edge a b, homMk e = f :=
    exists_edge_of_homotopyCategory_hom f
  have hid (a : C _⦋0⦌) : IsIso (homMk (Edge.id a)) := by
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  obtain ⟨xz, -⟩ := edge (0 : mk X ⟶ mk z)
  obtain ⟨yz, -⟩ := edge (0 : mk Y ⟶ mk z)
  obtain ⟨zy, -⟩ := edge (0 : mk z ⟶ mk Y)
  -- the product of `X` and `Y`
  obtain ⟨P, p, q, R, hR, hR'⟩ := hC.exists_isPullbackSquare xz yz
  obtain ⟨l⟩ := hR.nonempty_isLimit_binaryFan hR' hz.2
  -- the inclusion of `X` is a pullback of `0 ⟶ Y`
  obtain ⟨O, hO⟩ := SliceClassification.exists_square_of_comp_eq (Edge.id X) xz xz (Edge.id z)
    (hz'.eq_of_tgt _ _)
  obtain ⟨i, L, hL, hip, hL'⟩ := exists_isSquareWithSides_of_paste hO hR' hR
    (bc := zy) (hz'.eq_of_src _ _)
  have hiq : homMk i ≫ homMk q = 0 := by
    rw [hL.homMk_comp_eq, hz'.eq_of_tgt (homMk xz) 0, zero_comp]
  have hL' : IsPullbackSquare L :=
    hL'.2 ((isPullbackSquare_swap O).1 (hO.swap.isPullbackSquare_of_isIso (hid X) (hid z)))
  -- the inclusions of `X` and `Y` have a pullback square over a zero object
  obtain ⟨χ, hχp, hχq⟩ := BinaryFan.IsLimit.lift' l 0 (𝟙 (mk Y))
  obtain ⟨j, rfl⟩ := edge χ
  obtain ⟨O', hO'⟩ := SliceClassification.exists_square_of_comp_eq (Edge.id z) zy zy (Edge.id Y)
    (hz'.eq_of_src _ _)
  obtain ⟨zx, M, hM, -, hM'⟩ := exists_isSquareWithSides_of_paste hO' hL.swap
    ((isPullbackSquare_swap L).2 hL') (bc := j)
    (hχq.trans (SSet.HomotopyCategory.homMk_id Y).symm)
  have hM' : IsPullbackSquare M := hM'.2
    ((isPullbackSquare_swap O').1 (hO'.swap.isPullbackSquare_of_isIso (hid z) (hid Y)))
  obtain ⟨l'⟩ := nonempty_isColimit_binaryCofan
    ((hC.isPushoutSquare_iff_isPullbackSquare M).2 hM') hM hz.1
  exact ⟨⟨{
    bicone := {
      pt := mk P
      fst := homMk p
      snd := homMk q
      inl := homMk i
      inr := homMk j
      inl_fst := hip.trans (SSet.HomotopyCategory.homMk_id X)
      inl_snd := hiq
      inr_fst := hχp
      inr_snd := hχq }
    isBilimit := ⟨l, l'⟩ }⟩⟩

end HigherAlgebra.Stable
