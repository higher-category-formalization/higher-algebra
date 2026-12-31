module

public import HigherAlgebra.FilteredObjects.ConnectiveColimit
public import HigherAlgebra.Stable.FilteredObjectConvergence
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Limits.SequentialColimits
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Stable.TruncationColimits
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Homotopy objects of the colimit of a sequence

Let `C` be a stable quasicategory with a t-structure. Suppose that `C` has sequential colimits and
that the class of coconnective objects is closed under them. Let `d` be a colimit cone on a sequence
in `C`, and let the gapped object `Y` over the integers with a new least element be an extension of
the sequence by zero. We prove that the objects of degree `-n` of the spectral object of `Y` at the
pairs `(⊥, m)` have the homotopy object `π n` of the cone point as colimit
(`exists_isColimit_column_of_sequence`).

The functor `π n` preserves sequential colimits. This gives the statement for the natural numbers
`m`, and they are cofinal in the integers.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.FilteredObjects

/-- The two forms of the nerve of the natural numbers are isomorphic. In particular there is a
cofinal map between them. -/
theorem isCofinal_sequenceShape_smallNerve : ∃ i : sequenceShape.{u} ⟶ smallNerve.{u} ℕ,
    IsCofinal i := by
  let F : ULift.{u} ℕ ⥤ AsSmall.{u} ℕ :=
    (Monotone.functor (f := ULift.down) fun _ _ h ↦ h : ULift.{u} ℕ ⥤ ℕ) ⋙ AsSmall.up
  let G : AsSmall.{u} ℕ ⥤ ULift.{u} ℕ :=
    AsSmall.down ⋙ Monotone.functor (f := ULift.up) fun _ _ h ↦ h
  have : IsIso (nerveMap F) := ⟨nerveMap G, rfl, rfl⟩
  exact ⟨nerveMap F, isCofinal_of_isIso _⟩

/-- The legs of the cone of a functor to a category of arrows are the arrows. -/
private theorem joinConeLeg_costructuredCone_comp {C : SSet.{u}}
    (d : smallNerve.{u} (WithTop ℕ) ⟶ C) (k : AsSmall.{u} ℕ) :
    SSet.yonedaEquiv.symm (joinConeLeg (costructuredCone natArrowsToTop.{u} ≫ d)
      (nerveEquiv.symm k)).edge =
        nerveEdge (AsSmall.up.map
          (homOfLE (le_top : ((AsSmall.down.obj k : ℕ) : WithTop ℕ) ≤ ⊤))) ≫ d := by
  refine (congrArg _ (SSet.yonedaEquiv_comp
    (joinConeLegMap _ ≫ costructuredCone natArrowsToTop.{u}) d)).trans
    ((SSet.yonedaEquiv_symm_comp _ _).symm.trans (congrArg (· ≫ d) (congrArg _ ?_)))
  let e := joinConeLeg (costructuredCone natArrowsToTop.{u}) (nerveEquiv.symm k)
  have h₀ : (nerve (AsSmall.{u} (WithTop ℕ))).δ 1 e.edge =
      nerveVertex (AsSmall.up.obj ((AsSmall.down.obj k : ℕ) : WithTop ℕ)) := by
    rw [e.src_eq, inl_costructuredCone]
    exact ComposableArrows.ext₀ rfl
  have h₁ : (nerve (AsSmall.{u} (WithTop ℕ))).δ 0 e.edge = nerveVertex (AsSmall.up.obj ⊤) := by
    rw [e.tgt_eq, inr_costructuredCone]
    exact SSet.yonedaEquiv_const _
  exact ComposableArrows.ext₁ (congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) h₀)
    (congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) h₁)
    (ULift.ext (Subsingleton.elim _ _))

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ]

/-- Homotopy objects of a sequential colimit, for a shape that is isomorphic to the nerve of the
natural numbers. -/
private theorem preservesColimitsOfShape_smallNerve (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape sequenceShape C) (hQ : StableUnderColimitsOfShape Q sequenceShape)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) (n : ℤ) :
    ∃ f : C ⟶ nerve A, PreservesColimitsOfShape (smallNerve.{max w v} ℕ) f ∧
      Nonempty (mapHomotopyCategory f ⋙ nerveHomotopyCategoryFunctor A ≅
        CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙ heartFunctor π₀ e) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 fun f ↦ (hC.2.1 f).1
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  obtain ⟨j, hj⟩ := isCofinal_sequenceShape_smallNerve.{max w v}
  refine ⟨(shiftFunctor σ τ (-n) ≫ π₀) ≫ e, .of_isCofinal hj
    (.comp (IsHomotopyObjectFunctor.preservesColimitsOfShape hC h hK hQ (n := n)
      ⟨σ, τ, π₀, hσ, hτ, hπ, rfl⟩) (.of_categoricalEquivalences he)), ⟨?_⟩⟩
  have hfe : mapHomotopyCategory ((shiftFunctor σ τ (-n) ≫ π₀) ≫ e) =
      mapHomotopyCategory (shiftFunctor σ τ (-n)) ⋙ mapHomotopyCategory (π₀ ≫ e) :=
    (congrArg mapHomotopyCategory (Category.assoc _ _ _)).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))
  exact eqToIso (congrArg (· ⋙ nerveHomotopyCategoryFunctor A) hfe) ≪≫
    Functor.isoWhiskerRight i.symm (heartFunctor π₀ e)

variable [Abelian A] [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  {D : nerve (ULift.{max w v} ℤ) ⟶ C}
  {Y : nerve (OrderedPairs (WithBot (ULift.{max w v} ℤ))) ⟶ C}
  {d : smallNerve.{max w v} (WithTop ℕ) ⟶ C}

/-- Let `d` be a colimit cone on a sequence with cone point `y`, and let the gapped object `Y` be an
extension of the sequence by zero. In the spectral object of `Y`, the objects of degree `-n` at the
pairs `(⊥, m)` have the colimit `π n y`, with the maps given by the maps `l m` of the cone. -/
theorem exists_isColimit_column_of_sequence (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape sequenceShape C) (hQ : StableUnderColimitsOfShape Q sequenceShape)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hY : IsExtension D Y) (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι)
    {b : ∀ a b : OrderedPairs (WithBot (ULift.{max w v} ℤ)), a.1.2 = b.1.1 →
      (mk (Y.app _ (nerveEquiv.symm b)) ⟶
        (mapHomotopyCategory (suspension σ)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
    (hb : ∀ {i j k : WithBot (ULift.{max w v} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary σ Y hij hjk (b ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
    (hD : IsExtensionByZero (smallNerveMap natToTop ≫ d) D)
    (hd : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) d) {y : C _⦋0⦌}
    {l : ∀ m : ℤ, mk (Y.app (op ⦋0⦌) (nerveEquiv.symm (pairFromBot ⟨m⟩))) ⟶ mk y}
    (hl : ∀ k : ℕ, Represents (nerveEdge (AsSmall.up.map
      (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) (l k)) (n : ℤ) :
    ∃ w, Nonempty (IsColimit (Cocone.mk ((heartFunctor π₀ e).obj ((mk y)⟦-n⟧))
      { app m := (heartFunctor π₀ e).map ((l m)⟦-n⟧'), naturality := w } :
        Cocone (((hY.1.spectralObject hσ H b hb).homology (heartFunctor π₀ e)).column intToWithBot
          (fun _ ↦ bot_le) (-n)))) := by
  obtain ⟨hY, rfl⟩ := hY
  have hy : d.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj ⊤)) = y := by
    obtain ⟨x, hx, -⟩ := hl 0
    have h₀ : (smallNerve.{max w v} (WithTop ℕ)).δ 0
        (SSet.yonedaEquiv (nerveEdge (AsSmall.up.map
          (homOfLE (le_top : ((0 : ℕ) : WithTop ℕ) ≤ ⊤))))) = nerveVertex (AsSmall.up.obj ⊤) := by
      refine (congrArg ((smallNerve (WithTop ℕ)).δ 0) (Equiv.apply_symm_apply _ _)).trans ?_
      exact ComposableArrows.ext₀ rfl
    rw [← x.tgt_eq, SSet.yonedaEquiv.symm_apply_eq.1 hx, SSet.yonedaEquiv_comp, ← h₀]
    exact ConcreteCategory.congr_hom (d.naturality (SimplexCategory.δ (0 : Fin 2)).op) _
  let K := costructuredCone natArrowsToTop.{max w v} ≫ d
  have hK' : IsColimitDiagram K := (isColimitDiagram_inducedCommaCone_iff
    isFullInclusion_natToTop.property hasInitialFactorizations_natArrowsToTop d).1
      ((isPointwiseLeftKan_iff_forall d).1 hd _ (not_not.2 rfl))
  have hy' : colimitConeApex K = y := by
    refine Eq.trans ?_ hy
    refine (HigherToposTheory.colimitConeApex_comp_app _ d).trans (congrArg _ ?_)
    exact (congrArg SSet.yonedaEquiv (inr_costructuredCone _)).trans (SSet.yonedaEquiv_const _)
  subst hy'
  let X := sequenceToInt ≫ pairsFromBot (ULift.{max w v} ℤ) ≫ Y
  have hX : simplicialJoinInl _ _ ≫ K = X := by
    refine Eq.trans ?_ hD.sequenceToInt_comp.symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d) (inl_costructuredCone _))
  obtain ⟨f, hf, ⟨i⟩⟩ :=
    preservesColimitsOfShape_smallNerve.{v, w} (e := e) hC h hK hQ hπ he hσ ι n
  obtain ⟨w, ⟨hc⟩⟩ := exists_isColimit_of_iso i (hf K hK') hX
    (l := fun k ↦ l (AsSmall.down.obj k : ℕ))
    fun k ↦ (congrArg (Represents · _) (joinConeLeg_costructuredCone_comp d k)).mpr (hl _)
  let Z := ((hY.spectralObject hσ H b hb).homology (heartFunctor π₀ e)).column intToWithBot
    (fun _ ↦ bot_le) (-n)
  have hw {j j' : ℤ} (hj : j ≤ j') : Z.map (homOfLE hj) ≫ (heartFunctor π₀ e).map ((l j')⟦-n⟧') =
      (heartFunctor π₀ e).map ((l j)⟦-n⟧') :=
    heartFunctor_map_comp_to_cone_point.{v, w} hD hl hj
  let c : Cocone Z := Cocone.mk _
    { app m := (heartFunctor π₀ e).map ((l m)⟦-n⟧')
      naturality _ _ g := (hw (leOfHom g)).trans (Category.comp_id _).symm }
  have hT : Monotone (Nat.cast : ℕ → ℤ) := Nat.mono_cast
  let T : AsSmall.{max w v} ℕ ⥤ ℤ := AsSmall.down ⋙ hT.functor
  let j : homotopyCategoryFunctor X ⋙ CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙
      heartFunctor π₀ e ≅ T ⋙ Z :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun φ ↦ (heartFunctor π₀ e).map (φ⟦-n⟧'))
        (congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext (congrArg (Y.app _)
          (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))))
  have : hT.functor.Final := hT.final_functor_iff.2 fun m ↦ ⟨m.toNat, Int.self_le_toNat m⟩
  have : (AsSmall.down : AsSmall.{max w v} ℕ ⥤ ℕ).IsEquivalence :=
    (AsSmall.equiv.{0, 0, max w v} (C := ℕ)).isEquivalence_inverse
  have : T.Final := inferInstance
  refine ⟨c.ι.naturality, ⟨(Functor.Final.isColimitWhiskerEquiv T c) ?_⟩⟩
  refine (IsColimit.precomposeHomEquiv j _) (hc.ofIsoColimit (Cocone.ext (Iso.refl _) fun k ↦ ?_))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end HigherAlgebra.FilteredObjects
