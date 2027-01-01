module

public import HASpec.Ch03.S04.S03.I001
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.OperadicModuleLimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Module
open HigherAlgebra.Module.OperadicModuleTildeAlgebras HigherAlgebra.Operad
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherToposTheory.SimplicialMap
open Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra 3.4.3.1. Over a constant unary source, operadic module cones with a prescribed
algebra cone have relative limits detected by evaluation at the identity. -/
public theorem operadicModuleRelativeLimits : HASpec.operadicModuleRelativeLimits.{u} := by
  delta HASpec.operadicModuleRelativeLimits
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ _ diagO hdiag hdiag0 δMMod ModOC ψ δ K p p₀ hp X hX hp₀ hExists
  have hflat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : FunOver.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : (Alg : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have hsnd : categoricalFibrations (snd (Alg : SSet.{u}) O) :=
    categoricalFibrations.of_isPullback
      (.of_is_product' (tensorProductIsBinaryProduct (Alg : SSet.{u}) O) terminalIsTerminal)
      ((quasicategory_iff_categoricalFibrations_terminal_from (Alg : SSet.{u})).1 inferInstance)
  let : InnerFibration (snd (Alg : SSet.{u}) O) :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hsnd)
  let : ((Alg : SSet.{u}) ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd (Alg : SSet.{u}) O)
  exact HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
    hr hs hq hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O) hφπ
    diagO hdiag p p₀ hp X hX hp₀ hExists

end HABook
