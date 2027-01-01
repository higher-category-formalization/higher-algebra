module

public import HASpec.Ch03.S04.S01.I003
import HigherAlgebra.Module.OperadicModuleTildeAlgebras
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

open CategoryTheory HigherAlgebra HigherAlgebra.Operad
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (intervalMax trivialKanFibrations)
open LeanFormalizations.Quasicategories (IsPointed)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HABook

/-- Higher Algebra 3.4.1.3. Restriction along the interval identifies algebras in
the operadic module category with arrows of algebras. -/
public theorem operadicModuleTildeAlgebras : HASpec.operadicModuleTildeAlgebras.{u} := by
  intro O C _ _ r q s v0 v1 ArrO KO OPointed e₀ e₁ ePointed O₁ coherent pushforward
    fiberPreservesInert FunOver mapOver Alg hr hcoh hs hq MMod πM evM hevM hpush
    ModTilde inertEdgeModTilde FunModTilde mapModTilde AlgModTilde evMT sSec hsSec γO hγO
    hγ₁ Xdom toPair toMMod toC toFunOver θRaw
  have : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hr' : IsInfinityOperad r := hr
  have hs' : IsInfinityOperad (q ≫ r) := hs
  have hq' : IsOperadFibration (q ≫ r) r q := hq
  have hp : IsPushforward (KO : SSet.{u}) e₀ e₁ q MMod πM evM hevM := hpush
  have hθ : categoricalEquivalences (thetaKO (q := q) hr' sSec hsSec γO hγO hγ₁) := by
    rw [← sectionM_comp_res₁ γO hr' (q := q) sSec hsSec hγO hγ₁]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_sectionM γO hq'.2)
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _
          (trivialKanFibrations_res₁ hr' hs' hq' hcoh.1 sSec hsSec γO hγO hγ₁)))
  have hiso {X Y : SSet.{u}} (e : X ≅ Y) := SSet.categoricalEquivalences.of_isIso e.hom
  exact ⟨(algModTildeIsoAlgKO hp).hom ≫ thetaKO (q := q) hr' sSec hsSec γO hγO hγ₁ ≫
    (algM1IsoArrowAlg r q).hom, thetaKO_recovers_thetaRaw hr' hp sSec hsSec γO hγO hγ₁,
    categoricalEquivalences.comp_mem _ _ (hiso (algModTildeIsoAlgKO hp))
      (categoricalEquivalences.comp_mem _ _ hθ (hiso (algM1IsoArrowAlg r q)))⟩

end HABook
