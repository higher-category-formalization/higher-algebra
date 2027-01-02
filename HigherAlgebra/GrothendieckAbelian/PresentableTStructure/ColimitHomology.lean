module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.GrothendieckAbelian.FilteredColimitQuasiIso
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.Presentability
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.TStructure
import HigherAlgebra.Limits.UniverseLift
import HigherAlgebra.ModelCategory.CofibrantLocalization
import HigherAlgebra.ModelCategory.HomotopyColimitRecognition
import HigherAlgebra.ModelCategory.StrictRepresentatives
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Homology of colimits in the derived ∞-category

Let `A` be a Grothendieck abelian category, and let `J` be a small category such that colimits of
shape `J` in `A` are exact. We show that a colimit of shape `J` in `D(A)` has no homology in degree
`k` if the objects of the diagram have no homology in degree `k`.

The diagram is represented by a strict diagram of complexes. The colimit of this strict diagram is a
homotopy colimit, because colimits of shape `J` preserve quasi-isomorphisms. Its homology is the
colimit of the homology of the complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory HomotopicalAlgebra
open HigherAlgebra.DGCategory HigherAlgebra.ModelCategory HigherAlgebra.UniverseLift
open SSet.HomotopyCategory (mk)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A]

section Strict

variable {J : Type w} [SmallCategory J]
  [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- A strict colimit of shape `J` is a homotopy colimit if colimits of shape `J` are exact. -/
private theorem isHomotopyColimit_of_isColimit [ModelCategory (ChainComplex A ℤ)]
    (hW : weakEquivalences (ChainComplex A ℤ) = HomologicalComplex.quasiIso A (.down ℤ))
    (hM : IsCombinatorialModelCategory.{w} (ChainComplex A ℤ)) {F : J ⥤ ChainComplex A ℤ}
    {c : Cocone F} (hc : IsColimit c) : IsHomotopyColimit c := by
  have := hM.isLocallyPresentable
  obtain ⟨I, P, _, _, -, -, hI, hP⟩ := hM.exists_generators
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hP F
  have := isStableUnderColimitsOfShape_quasiIso A (.down ℤ) J
  refine ⟨R, ?_⟩
  rw [weakEquivalence_iff, hW]
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := HomologicalComplex.quasiIso A (.down ℤ)) (J := J) _ _ _ _ (colimit.isColimit R.diagram)
    hc R.hom (fun j ↦ hW ▸ (weakEquivalence_iff _).1
      ((diagramWeakEquivalences_iff _).1 R.weakEquivalence j))
    _ fun j ↦ R.ι_comparison c j

/-- Let colimits of shape `J` in `A` be exact. If the objects of a diagram of shape `J` in `D(A)`
have no homology in degree `k`, then its colimit has no homology in degree `k`. The colimit may be
taken in a universe lift of `D(A)`. -/
theorem isZero_homology_of_isColimitDiagram [IsGrothendieckAbelian.{w} A]
    {Q : ObjectProperty (ChainComplex A ℤ)}
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel)
    {q : simplicialJoin (nerve (AsSmall.{max u v} J)) Δ[0] ⟶
      (SSet.uliftFunctor.{w, max u v}).obj M.toSSet} (hq : IsColimitDiagram q) {k : ℤ}
    (h : ∀ j, IsZero ((M.vertex ((simplicialJoinInl _ _ ≫ q).app (.op ⦋0⦌)
      j).down).obj.homology k)) :
    IsZero ((M.vertex (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q)).down).obj.homology k) := by
  have := M.quasicategory
  have : ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨L, hL, hLH⟩ := exists_isLocalizationAt_quasiIso_homology.{w} hQ M
  obtain ⟨MC, hcof, hweq, -, -, hcomb⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun n => ⟨n + 1, by simp⟩)
  let := MC
  have hC (X : ChainComplex A ℤ) : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, hcof]
    exact ((initialIsInitial (C := ChainComplex A ℤ)).isZero).mono _
  have hL' := isLocalizationAt_cofibrantObject_of_forall_isCofibrant hC (L := L) (by
    have h : (fun (x y : nerve (ChainComplex A ℤ) _⦋0⦌) (e : SSet.Edge x y) ↦ WeakEquivalence
        (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)) =
        fun x y e ↦ QuasiIso (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge) :=
      funext₃ fun _ _ _ ↦ by rw [weakEquivalence_iff, hweq]; rfl
    exact h ▸ hL)
  obtain ⟨F, hF⟩ := exists_strictDiagram hcomb hL' (I := J) (simplicialJoinInl _ _ ≫ q)
  -- The strict colimit is a colimit in the ∞-category.
  let c : Cocone F :=
    { pt := ⟨colimit (F ⋙ CofibrantObject.ι), hC _⟩
      ι :=
        { app j := ObjectProperty.homMk (colimit.ι (F ⋙ CofibrantObject.ι) j)
          naturality _ _ f := ObjectProperty.hom_ext _
            ((colimit.cocone (F ⋙ CofibrantObject.ι)).ι.naturality f) } }
  have hc : IsColimit (CofibrantObject.ι.mapCocone c) :=
    (colimit.isColimit (F ⋙ CofibrantObject.ι)).ofIsoColimit (Cocone.ext (Iso.refl _) fun _ ↦
      Category.comp_id _)
  have hq' := (isHomotopyColimit_iff_isColimitDiagram hcomb c hL').1
    (isHomotopyColimit_of_isColimit hweq hcomb hc)
  have hbase := (congrArg (AreHomotopic · (simplicialJoinInl _ _ ≫ q))
    (nerveCoconeDiagram_inl_assoc ((AsSmall.up : CofibrantObject (ChainComplex A ℤ) ⥤ _).mapCocone
      (c.whisker (AsSmall.down : AsSmall.{max u v} J ⥤ J)))
      ((nerveAsSmallIso.{max u v, v, w} (CofibrantObject (ChainComplex A ℤ))).inv ≫
        (SSet.uliftFunctor.{w, max u v}).map (nerveMap CofibrantObject.ι ≫ L)))).mpr hF
  have hqq' := areHomotopic_of_isColimitDiagram_of_areHomotopic_base hq' hq hbase
  have hLH' (s : ComposableArrows (ChainComplex A ℤ) 0) :
      Nonempty ((M.vertex (L.app (.op ⦋0⦌) s)).obj.homology k ≅ (s.obj 0).homology k) := by
    have hs : ComposableArrows.mk₀ (s.obj 0) = s := ComposableArrows.ext₀ rfl
    exact hs ▸ hLH (s.obj 0) k
  -- The homology of the strict colimit is the colimit of the homology.
  have hj (j : J) : IsZero ((F.obj j).obj.homology k) := by
    obtain ⟨e⟩ := nonempty_iso_of_areHomotopic hF (ComposableArrows.mk₀ (AsSmall.up.obj j))
    exact ((h _).of_iso (nonempty_homology_iso ⟨e⟩ k).some).of_iso
      (hLH' (ComposableArrows.mk₀ (AsSmall.up.{w, w, max u v}.obj j) ⋙ AsSmall.down ⋙ F ⋙
        CofibrantObject.ι)).some.symm
  have hz : IsZero ((colimit (F ⋙ CofibrantObject.ι)).homology k) := by
    have := preservesColimitsOfShape_homologyFunctor A (.down ℤ) J k
    have hc' := isColimitOfPreserves (HomologicalComplex.homologyFunctor A (.down ℤ) k)
      (colimit.isColimit (F ⋙ CofibrantObject.ι))
    exact (IsZero.iff_id_eq_zero _).2 (hc'.hom_ext fun j ↦ (hj j).eq_of_src _ _)
  obtain ⟨e⟩ := nonempty_iso_of_areHomotopic hqq'
    (SSet.yonedaEquiv (simplicialJoinInr (nerve (AsSmall.{max u v} J)) Δ[0]))
  let d := (AsSmall.up : CofibrantObject (ChainComplex A ℤ) ⥤ AsSmall.{w} _).mapCocone
    (c.whisker (AsSmall.down : AsSmall.{max u v} J ⥤ J))
  have hd : (nerveCoconeDiagram d).app (.op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr _ _)) =
      nerveEquiv.symm d.pt :=
    (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr d)).trans (Equiv.apply_symm_apply _ _)
  let g := (nerveAsSmallIso.{max u v, v, w} (CofibrantObject (ChainComplex A ℤ))).inv ≫
    (SSet.uliftFunctor.{w, max u v}).map (nerveMap CofibrantObject.ι ≫ L)
  have e' : mk (L.app (.op ⦋0⦌) (nerveEquiv.symm d.pt ⋙ AsSmall.down ⋙ CofibrantObject.ι)) ≅
      mk ((SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q)).down) :=
    eqToIso (congrArg (fun z ↦ mk (g.app (.op ⦋0⦌) z).down) hd.symm) ≪≫ e
  exact (hz.of_iso (hLH' _).some).of_iso (nonempty_homology_iso ⟨e'.symm⟩ k).some

end Strict

end HigherAlgebra.GrothendieckAbelian
