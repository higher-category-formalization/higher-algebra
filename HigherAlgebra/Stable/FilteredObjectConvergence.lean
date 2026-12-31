module

public import HigherAlgebra.GappedObjects.FilteredObjects
public import HigherAlgebra.GappedObjects.SpectralObject
public import HigherAlgebra.Homology.SpectralSequenceConvergence
public import HigherAlgebra.Limits.SequentialDiagrams
public import HigherAlgebra.Stable.HeartHomological
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.TruncationColimits

/-!
# Homotopy objects of a filtered object and of its colimit

Let `C` be a stable quasicategory with a t-structure. Suppose that `C` has sequential colimits and
that the class of coconnective objects is closed under them. Let `X` be a filtered object of `C`,
which is a functor from the integers to `C`, and let `T` be a colimit of `X`. The homotopy objects
of `T` are the colimits of the homotopy objects of the `X m`.

Let the gapped object `Y` over the integers with a new least element `⊥` be an extension of `X`. We
state the result for the spectral object of `Y`. The object of degree `-n` at `(⊥, m)` is the
homotopy object `π n (X m)`. So these objects, for fixed `n`, have the colimit `π n T`. This is the
input for the convergence of the spectral sequence of `X`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.GappedObjects

/-- The inclusion of the integers into the integers with a new least element. -/
@[expose] def intToWithBot : ℤ →o WithBot (ULift.{u} ℤ) where
  toFun m := ((⟨m⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ))
  monotone' _ _ h := WithBot.coe_le_coe.2 h

end HigherAlgebra.GappedObjects

namespace HigherAlgebra.Stable

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ]

/-- **Homotopy objects of a colimit.** Let `T` be a colimit of the filtered object `X`, and let the
morphisms `l m` from `X m` to `T` be represented by the legs of the colimit diagram. The images of
the `l m` under the functor `π n` form a colimit cocone. -/
theorem IsDoubleTruncation.exists_isColimit_heartFunctor (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape sequenceShape C) (hQ : StableUnderColimitsOfShape Q sequenceShape)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) (n : ℤ) {X : nerve (ULift.{max w v} ℤ) ⟶ C}
    {κ : simplicialRightCone (nerve (ULift.{max w v} ℤ)) ⟶ C} (hX : simplicialJoinInl _ _ ≫ κ = X)
    (hκ : IsColimitDiagram κ)
    {l : ∀ m : ULift.{max w v} ℤ, mk (X.app (op ⦋0⦌) (nerveEquiv.symm m)) ⟶ mk (colimitConeApex κ)}
    (hl : ∀ m, Represents (SSet.yonedaEquiv.symm (joinConeLeg κ (nerveEquiv.symm m)).edge) (l m)) :
    ∃ w, Nonempty (IsColimit (Cocone.mk ((heartFunctor π₀ e).obj ((mk (colimitConeApex κ))⟦-n⟧))
      { app m := (heartFunctor π₀ e).map ((l m)⟦-n⟧'), naturality := w } :
        Cocone (homotopyCategoryFunctor X ⋙
          CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙ heartFunctor π₀ e))) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 fun f ↦ (hC.2.1 f).1
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  let f : C ⟶ nerve A := (shiftFunctor σ τ (-n) ≫ π₀) ≫ e
  have hf : PreservesColimitsOfShape (nerve (ULift.{max w v} ℤ)) f :=
    .of_isCofinal isCofinal_natToInt (.comp (IsHomotopyObjectFunctor.preservesColimitsOfShape hC h
      hK hQ (n := n) ⟨σ, τ, π₀, hσ, hτ, hπ, rfl⟩) (.of_categoricalEquivalences he))
  have hfe : mapHomotopyCategory f =
      mapHomotopyCategory (shiftFunctor σ τ (-n)) ⋙ mapHomotopyCategory (π₀ ≫ e) :=
    (congrArg mapHomotopyCategory (Category.assoc _ _ _)).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))
  exact exists_isColimit_of_iso (eqToIso (congrArg (· ⋙ nerveHomotopyCategoryFunctor A) hfe) ≪≫
    Functor.isoWhiskerRight i.symm (heartFunctor π₀ e)) (hf κ hκ) hX hl

variable [Abelian A] [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  {X : nerve (ULift.{max w v} ℤ) ⟶ C}
  {Y : nerve (OrderedPairs (WithBot (ULift.{max w v} ℤ))) ⟶ C} (hY : IsExtension X Y)
  (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι)
  {d : ∀ a b : OrderedPairs (WithBot (ULift.{max w v} ℤ)), a.1.2 = b.1.1 →
    (mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
  (hd : ∀ {i j k : WithBot (ULift.{max w v} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))

include hY in
/-- If the objects `X m` are zero for `m ≤ N`, then so are their homotopy objects, which are the
objects of the spectral object of an extension of `X` at the pairs `(⊥, m)`. -/
theorem _root_.HigherAlgebra.GappedObjects.IsExtension.isZero_column {N : ℤ}
    (hN : ∀ m ≤ N, LeanFormalizations.Quasicategories.IsZero C
      (X.app (op ⦋0⦌) (nerveEquiv.symm ⟨m⟩))) (n : ℤ) (m : ℤ) (hm : m ≤ N) :
    IsZero ((((hY.1.spectralObject hσ H d hd).homology (heartFunctor π₀ e)).column intToWithBot
      (fun _ ↦ bot_le) n).obj m) := by
  obtain ⟨hY, rfl⟩ := hY
  exact (CategoryTheory.shiftFunctor C.HomotopyCategory n ⋙ heartFunctor π₀ e).map_isZero
    (isZero_homotopyCategory (hN m hm))

/-- **Homotopy objects of the colimit of a filtered object.** Let `Y` be an extension of the
filtered object `X`. Let `T` be a colimit of `X`, and let the morphisms `l m` from `X m` to `T` be
represented by the legs of the colimit diagram. In the spectral object of `Y`, the objects of degree
`-n` at the pairs `(⊥, m)` have the colimit `π n T`, with the maps given by the `l m`. -/
theorem _root_.HigherAlgebra.GappedObjects.IsExtension.exists_isColimit_column (hC : IsStable C)
    (h : IsTStructure P Q)
    (hK : HasColimitsOfShape sequenceShape C) (hQ : StableUnderColimitsOfShape Q sequenceShape)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e) (n : ℤ)
    {κ : simplicialRightCone (nerve (ULift.{max w v} ℤ)) ⟶ C} (hX : simplicialJoinInl _ _ ≫ κ = X)
    (hκ : IsColimitDiagram κ) {l : ∀ m : ℤ, mk (Y.app (op ⦋0⦌)
      (nerveEquiv.symm ⟨(⊥, intToWithBot m), bot_le⟩)) ⟶ mk (colimitConeApex κ)}
    (hl : ∀ m, Represents (SSet.yonedaEquiv.symm (joinConeLeg κ (nerveEquiv.symm ⟨m⟩)).edge)
      (l m)) :
    ∃ w, Nonempty (IsColimit (Cocone.mk ((heartFunctor π₀ e).obj ((mk (colimitConeApex κ))⟦-n⟧))
      { app m := (heartFunctor π₀ e).map ((l m)⟦-n⟧'), naturality := w } :
        Cocone (((hY.1.spectralObject hσ H d hd).homology (heartFunctor π₀ e)).column intToWithBot
          (fun _ ↦ bot_le) (-n)))) := by
  obtain ⟨hY, rfl⟩ := hY
  obtain ⟨w, ⟨hc⟩⟩ := hπ.exists_isColimit_heartFunctor hC h hK hQ he hσ ι n hX hκ
    (l := fun m ↦ l m.down) fun m ↦ hl m.down
  let E : ℤ ≌ ULift.{max w v} ℤ := (ULift.orderIso.{max w v} (α := ℤ)).symm.equivalence
  let Z := ((hY.spectralObject hσ H d hd).homology (heartFunctor π₀ e)).column intToWithBot
    (fun _ ↦ bot_le) (-n)
  let j : Z ≅ E.functor ⋙ homotopyCategoryFunctor (pairsFromBot _ ≫ Y) ⋙
      CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙ heartFunctor π₀ e :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun φ ↦ (heartFunctor π₀ e).map (φ⟦-n⟧'))
        (congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext (congrArg (Y.app _)
          (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))))
  let c₀ : Cocone (homotopyCategoryFunctor (pairsFromBot _ ≫ Y) ⋙
      CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙ heartFunctor π₀ e) :=
    Cocone.mk _ { app m := (heartFunctor π₀ e).map ((l m.down)⟦-n⟧'), naturality := w }
  let c : Cocone Z := (Cocone.precompose j.hom).obj (c₀.whisker E.functor)
  have hc' : IsColimit c := (IsColimit.precomposeHomEquiv j _).symm
    ((Functor.Final.isColimitWhiskerEquiv E.functor _).symm hc)
  have hw (m : ℤ) : c.ι.app m = (heartFunctor π₀ e).map ((l m)⟦-n⟧') := Category.id_comp _
  exact ⟨fun a b g ↦ hw a ▸ hw b ▸ c.ι.naturality g, ⟨hc'.ofIsoColimit
    (Cocone.ext (Iso.refl _) fun m ↦ (Category.comp_id _).trans (hw m))⟩⟩

end HigherAlgebra.Stable
