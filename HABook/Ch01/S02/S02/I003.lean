module

public import HASpec.Ch01.S02.S02.I003
import HigherAlgebra.GappedObjects.ChainComplex
import HigherAlgebra.Pointed.SquareHomotopies
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.TriangleRectangles
import HigherAlgebra.Stable.SuspensionUnit
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.2.3. The boundary maps are natural, so the composite of two of them
factors through the suspension of a zero object. The shifted boundary maps are the differentials of
the chain complex. -/
theorem gapChainComplex : HASpec.gapChainComplex.{u} := by
  intro C _ Square vertex ZeroCorners Stable Squares at_ SuspensionSection LoopSection hC
    Represents' Induces Boundary h s t hs ht susp loop T L power shift F hF pair val map sq
  have hSt : IsStable C := by
    refine ⟨h.1, fun f => ⟨?_, ?_⟩, fun σ hσ => and_congr_right fun _ => h.2.2 σ hσ⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).1
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).2
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x => ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩
  have ht : IsLoopSection t :=
    isLoopSection_iff.2 ⟨ht.1, fun x => ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩
  have hF : IsGapped F := hF
  have : (mapHomotopyCategory (suspension s)).IsEquivalence :=
    hSt.isEquivalence_mapHomotopyCategory_suspension hs
  obtain ⟨-, ⟨pa⟩⟩ := hs.hasFiniteProducts_and_nonempty_preadditive hSt.1 hSt.hasCofiber
  obtain ⟨η, hη⟩ := hSt.exists_suspensionUnit hs ht
  have : (mapHomotopyCategory (loopFunctor t)).IsEquivalence := by
    have := Functor.isEquivalence_of_iso η
    exact Functor.isEquivalence_of_comp_left (mapHomotopyCategory (suspension s))
      (mapHomotopyCategory (loopFunctor t))
  choose δ hδ hδ' using fun (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) =>
    hF.existsUnique_isBoundary (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hs hij hjk
  have hc (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) : IsCofiberSequence (sq hij hjk) :=
    (isGapped_iff_isCofiberSequence F).1 hF _ _ _ hij hjk
  have hat (r : C ⟶ Squares) (Y : C _⦋0⦌) :
      SSet.functionSpaceVertexEquiv _ C (at_ r Y) = r.app _ Y := Equiv.apply_symm_apply _ _
  have hv (Y : C _⦋0⦌) (a : Fin 2) : vertex (at_ s Y) a a =
      (evalAtVertex (squareShapeVertex a a) C).app _ (s.app _ Y) :=
    (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans (congrArg _ (hat s Y))
  refine ⟨fun n => hc _ _ _ (sub_one_lt n).le (lt_add_one n).le, pa, η, δ, ?_⟩
  intro carry X d
  obtain ⟨hd, hK⟩ := hF.exists_chainComplex hs η
    (fun n => δ (n - 1 - 1) (n - 1) n (sub_one_lt _).le (sub_one_lt n).le)
    fun n => hδ _ _ _ _ _
  refine ⟨fun Y e => ?_, fun i j k hij hjk e => ?_, fun n => ⟨?_, ?_, ?_⟩, hd, hK⟩
  · have key := hasSquareMap_id_iff_exists_homotopy (σ := at_ s Y) (τ := at_ t (susp.app _ Y))
      (X' := loop.app _ (susp.app _ Y)) (S := susp.app _ Y) (φ := e)
    rw [hat, hat] at key
    refine Iff.trans ?_ (key.symm.trans (hη Y e))
    refine exists_congr fun N => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hv Y 1]
    rfl
  · have key := (hc i j k hij hjk).isBoundaryMap_iff_exists_rectangle (hSt.hasCofiber _)
      (X := val i j hij) (Z := val j k hjk) (cornerSquare_app F hij hjk 0 0)
      (cornerSquare_app F hij hjk 1 1) (hs.isSuspensionSquare (val i j hij)) (h := e)
    refine Iff.trans ?_ (key.symm.trans ⟨hδ' _ _ _ _ _ e, fun h => h ▸ hδ _ _ _ _ _⟩)
    refine exists_congr fun P => exists_congr fun W => exists_congr fun k => exists_congr fun θ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_left fun _ => ?_
    have key := hasSquareMap_iff_exists_homotopy (σ := at_ s (val i j hij))
      (τ := outerSquareInclusion ≫ P) (X := val i j hij) (S := susp.app _ (val i j hij)) (θ := θ)
    rw [hat] at key
    refine Iff.trans ?_ key.symm
    have h₀ := (hv (val i j hij) 0).trans (hs.isSuspensionSquare (val i j hij)).zero_zero
    constructor
    · rintro ⟨N, n₀, n₁, n, g, hg, hθ⟩
      exact ⟨N, g, n₀, n₁, h₀ ▸ n, hg.symm, hθ⟩
    · rintro ⟨N, g, n₀, n₁, n, hg, hθ⟩
      exact ⟨N, n₀, n₁, h₀.symm ▸ n, g, hg.symm, hθ⟩
  · have key := hF.valueHom_comp_eq hs (show (⟨n - 2⟩ : ULift.{u} ℤ) ≤ ⟨n - 1⟩ from
      ULift.up_le.2 (by omega)) le_rfl le_rfl
      (hδ (n - 2) n (n + 1) (by omega) (by omega)) (hδ (n - 1) n (n + 1) (by omega) (by omega))
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (valueHom_refl F _).symm).trans key)
  · have key := hF.valueHom_comp_eq hs le_rfl (show (⟨n - 2⟩ : ULift.{u} ℤ) ≤ ⟨n - 1⟩ from
      ULift.up_le.2 (by omega)) le_rfl
      (hδ (n - 2) (n - 2) n (by omega) (by omega)) (hδ (n - 2) (n - 1) n (by omega) (by omega))
    have key := congrArg T.map key
    rwa [Functor.map_comp, Functor.map_comp] at key
  · have hz {Y : hC} (h : Limits.IsZero Y) : Limits.IsZero (T.obj Y) :=
      (mapHomotopyCategory (suspension s)).map_isZero h
    exact hz (hz (isZero_homotopyCategory (hF.1 ⟨n - 2⟩)))

end HABook
