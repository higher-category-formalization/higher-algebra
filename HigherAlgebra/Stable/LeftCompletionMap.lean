module

public import HigherAlgebra.Stable.LeftCompletionTStructure
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LeftCompletion
import HigherAlgebra.Stable.LocalizedCofiberFunctors
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Functors between left completions

Let `F : C ⟶ D` be a t-exact functor of stable quasicategories with t-structures. Composition with
`F` sends towers to towers, because `F` preserves the truncations. So it gives a functor `F'` from
the left completion of `C` to that of `D`, which is the only one with
`F' ≫ ι = ι ≫ (ihom ℤ).map F`.

We show that `F'` is t-exact and that the canonical functors to the left completions commute with
`F` and `F'`. If `F` is an equivalence, then `F'` is one, and `C` is left complete exactly when `D`
is. For the exactness of `F'` we use that the cofiber of a map of towers in the left completion is
the localization of its cofiber in the quasicategory of all diagrams.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι homEdge_yoneda
  homotopyPrecomp homotopyPostcomp homEdge_homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} {P Q : ObjectProperty C.HomotopyCategory}
  {P' Q' : ObjectProperty D.HomotopyCategory}

/-- Composition with `F` sends a diagram `x` to the composite of `x` and `F`. -/
theorem functionSpaceVertexEquiv_symm_ihom_map {K : SSet.{u}} (F : C ⟶ D)
    (x : ((ihom K).obj C) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv K D).symm (((ihom K).map F).app (op ⦋0⦌) x) =
      (SSet.functionSpaceVertexEquiv K C).symm x ≫ F := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj C) ≫
    (ihom K).map F) x
  rw [uncurry_natural_right, ← Category.assoc,
    ← LocalEquivalences.functionSpaceVertexEquiv_symm_app] at h
  exact h

variable [C.Quasicategory] [D.Quasicategory]

/-- Composition with a t-exact functor sends towers to towers. -/
theorem IsTExact.isTower {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') {G : intNerve.{u} ⟶ C}
    (hG : IsTower Q G) : IsTower Q' (G ≫ F) :=
  ⟨fun n ↦ hF.shift_right hC hD h'.2.1 (hG.1 n),
    fun m n hmn ↦ hF.isLocalizationMorphism hC hD h h' (hG.2 m n hmn)⟩

/-- A t-exact functor induces a functor between the left completions. -/
theorem IsTExact.exists_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') :
    ∃ F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q',
      F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F := by
  refine ⟨SSet.Subcomplex.lift ((leftCompletion Q).ι ≫ (ihom intNerve).map F)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_), SSet.Subcomplex.lift_ι _ _⟩
  exact (congrArg (IsTower Q') (functionSpaceVertexEquiv_symm_ihom_map F x.1)).mpr
    (hF.isTower hC hD h h' ((mem_fullSubcategory_obj_zero _ _).1 x.2))

section Values

variable {F : C ⟶ D} {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
  (hF' : F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F)
include hF'

omit [C.Quasicategory] [D.Quasicategory]

/-- The functor `F'` induced by `F` sends a tower `x` to the tower `n ↦ F (x n)`. -/
theorem towerValue_of_comp_ι_eq (x : (leftCompletion Q : SSet.{u}) _⦋0⦌) (n : ℤ) :
    towerValue (F'.app (op ⦋0⦌) x).1 n = F.app (op ⦋0⦌) (towerValue x.1 n) := by
  have h : (F'.app (op ⦋0⦌) x).1 = ((ihom intNerve).map F).app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app hF' (op ⦋0⦌)) x
    exact this
  rw [towerValue, h, functionSpaceVertexEquiv_symm_ihom_map]
  rfl

/-- The functor induced by `F` detects the class of the towers with values in `R`, for the preimage
of `R` under `F`. -/
theorem leftCompletionClass_inverseImage_iff (R : ObjectProperty D.HomotopyCategory)
    (X : (leftCompletion Q : SSet.{u}).HomotopyCategory) :
    leftCompletionClass Q (R.inverseImage (SSet.mapHomotopyCategory F)) X ↔
      leftCompletionClass Q' R ((SSet.mapHomotopyCategory F').obj X) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  refine leftCompletionClass_iff.trans (Iff.trans (forall_congr' fun n ↦ ?_)
    (leftCompletionClass_iff (x := F'.app (op ⦋0⦌) x)).symm)
  rw [towerValue_of_comp_ι_eq hF']
  exact Iff.rfl

end Values

/-- Let `θ` be a canonical functor from `D` to its left completion and let `V : K ⟶ D` be a functor.
If the maps from `V x` to the values `W x n` of a functor `W` to the left completion form a natural
transformation whose components are localizations with respect to `D≤-n`, then `W` is equivalent to
`V ≫ θ`. -/
theorem IsLeftCompletionFunctor.areHomotopic_comp {K : SSet.{u}} [K.Quasicategory]
    (hD : IsStable D) (h' : IsTStructure P' Q') {θ : D ⟶ leftCompletion Q'}
    (hθ : IsLeftCompletionFunctor Q' θ) {V : K ⟶ D} {W : K ⟶ leftCompletion Q'}
    (η : SSet.Homotopy (snd intNerve K ≫ V) (uncurry (W ≫ (leftCompletion Q').ι)))
    (hη : ∀ (n : ℤ) (x : K _⦋0⦌), IsLocalizationMorphism (shift Q' (-n))
      (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h)) : AreHomotopic W (V ≫ θ) := by
  obtain ⟨κ, hκ⟩ := hθ
  have := h'.areHomotopic_of_isLocalizationMorphism hD η (homotopyPrecomp (intNerve ◁ V) κ) hη
    fun n x ↦ by
      let y : (intNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌ := (intVertex n, x)
      have e := (homEdge_yoneda (homotopyPrecomp (intNerve ◁ V) κ) y).symm.trans
        ((congrArg (fun e ↦ SSet.yonedaEquiv.symm (SSet.Edge.edge e))
          (homEdge_homotopyPrecomp (intNerve ◁ V) κ y)).trans (homEdge_yoneda κ _))
      exact (congrArg (IsLocalizationMorphism _) e).mpr (hκ n (V.app (op ⦋0⦌) x))
  rw [← uncurry_natural_left, ← Category.assoc] at this
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at this

/-- The canonical functors to the left completions commute with a t-exact functor and with the
functor that it induces, up to equivalence. -/
theorem IsTExact.areHomotopic_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F)
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ)
    {θ' : D ⟶ leftCompletion Q'} (hθ' : IsLeftCompletionFunctor Q' θ')
    {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
    (hF' : F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F) :
    AreHomotopic (θ ≫ F') (F ≫ θ') := by
  obtain ⟨η, hη⟩ := hθ
  obtain ⟨η', hη'⟩ : ∃ η' : SSet.Homotopy (snd intNerve C ≫ F)
      (uncurry ((θ ≫ F') ≫ (leftCompletion Q').ι)), η'.h = η.h ≫ F := by
    rw [Category.assoc, hF', ← Category.assoc, uncurry_natural_right]
    exact ⟨homotopyPostcomp F η, rfl⟩
  refine hθ'.areHomotopic_comp hD h' η' fun n x ↦ ?_
  rw [hη']
  exact hF.isLocalizationMorphism hC hD h h' (hη n x)

/-- Composition with an exact functor is an exact functor of quasicategories of diagrams. -/
theorem IsExact.ihom_map {F : C ⟶ D} (hF : IsExact F) (hC : IsStable C) (hD : IsStable D)
    (K : SSet.{u}) : IsExact ((ihom K).map F) := by
  have hev (k : K _⦋0⦌) := ihom_map_comp_evalAtVertex k F
  refine ⟨fun x hx ↦ (isZero_functionSpace_iff hD _).2 fun k ↦ ?_, fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · have := hF.isZero_app ((isZero_functionSpace_iff hC x).1 hx k)
    have e := ConcreteCategory.congr_hom (congr_app (hev k) (op ⦋0⦌)) x
    exact (congrArg (IsZero D) e).mpr this
  · refine (isZero_functionSpace_iff hD _).2 fun k ↦ ?_
    have := hF.isZero_app ((isZero_functionSpace_iff hC _).1 hσ.1 k)
    have e := ConcreteCategory.congr_hom (congr_app (hev k) (op ⦋0⦌))
      (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    exact (congrArg (IsZero D) e).mpr this
  · refine (isPullbackSquare_functionSpace_iff hD _).2 fun k ↦ ?_
    rw [Category.assoc, hev, ← Category.assoc]
    exact hF.isPullbackSquare_comp hC hD ((isPullbackSquare_functionSpace_iff hC σ).1 hσ.2 k)

omit [C.Quasicategory] in
/-- Composition with `F` commutes with equivalences of functors in the argument `F`. -/
private theorem areHomotopic_ihom_map {F G : C ⟶ D} (h : AreHomotopic F G) (K : SSet.{u}) :
    AreHomotopic ((ihom K).map F) ((ihom K).map G) := by
  rw [← curry_uncurry ((ihom K).map F), ← curry_uncurry ((ihom K).map G), areHomotopic_curry_iff,
    uncurry_ihom_map, uncurry_ihom_map]
  exact h.comp_left _

omit [C.Quasicategory] in
/-- Equivalent functors induce equivalent functors between the left completions. -/
theorem areHomotopic_of_comp_ι_eq {F G : C ⟶ D} (h : AreHomotopic F G)
    {F' G' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
    (hF' : F' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map F)
    (hG' : G' ≫ (leftCompletion Q').ι = (leftCompletion Q).ι ≫ (ihom intNerve).map G) :
    AreHomotopic F' G' := by
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  have := (areHomotopic_ihom_map h intNerve).comp_left (leftCompletion Q).ι
  rwa [← hF', ← hG'] at this

/-- The functor between left completions that is induced by a t-exact functor is t-exact. -/
theorem IsTExact.isTExact_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
    (hF' : F' ≫ (leftCompletion Q').ι =
      (leftCompletion Q).ι ≫ (ihom intNerve).map F) :
    IsTExact (leftCompletionClass Q P) (leftCompletionClass Q Q) (leftCompletionClass Q' P')
      (leftCompletionClass Q' Q') F' := by
  have hE := hC.functorCategory intNerve.{u}
  have hE' := hD.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom intNerve.{u}).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hT (x) : x ∈ (leftCompletion Q).obj (op ⦋0⦌) ↔ _ := mem_fullSubcategory_obj_zero _ x
  have hT' (x) : x ∈ (leftCompletion Q').obj (op ⦋0⦌) ↔ _ :=
    mem_fullSubcategory_obj_zero _ x
  refine ⟨IsExact.of_localizedCofibers hE hE' (N := fun X ↦ diagonalShift P 1 X)
    (h.isStable_leftCompletion hC) (h'.isStable_leftCompletion hD)
    (fun z hz ↦ (hT z).1 (h.mem_leftCompletion_of_isZero hC hz)) (fun σ hσ h₀ h₁ ↦ ?_)
    (fun n z hn hz ↦ ?_) (hF.1.ihom_map hC hD intNerve) (fun n z hn hz ↦ ?_) hF',
    fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩⟩
  · obtain ⟨f, g, hfg⟩ :=
      ((hE.isFiberSequence_iff_isCofiberSequence σ).2 hσ).exists_hasFiberSequence
    obtain ⟨n, w, k, r, hkr, hn, hw⟩ :=
      exists_tower_of_cofiber hC h hfg ((hT _).2 h₀) ((hT _).2 h₁)
    exact ⟨n, w, k, r, hkr, hn.1, (hT w).1 hw⟩
  · exact (h.isTruncationPair_diagonalShift hC 0).isWeaklyContractible_leftMappingSpace hE hn
      ((mem_leftCompletion_iff hC h z).1 ((hT z).2 hz)).1
  · refine (h'.isTruncationPair_diagonalShift hD 0).isWeaklyContractible_leftMappingSpace hE' ?_
      ((mem_leftCompletion_iff hD h' z).1 ((hT' z).2 hz)).1
    rw [zero_add, diagonalShift_iff]
    intro k
    have := hF.shift_left hC hD h'.1 (diagonalShift_iff.1 hn k)
    rwa [towerValue, functionSpaceVertexEquiv_symm_ihom_map]
  · exact (leftCompletionClass_inverseImage_iff hF' P' X).1
      (leftCompletionClass_mono (fun Y hY ↦ (hF.2 Y).1 hY) X hX)
  · exact (leftCompletionClass_inverseImage_iff hF' Q' X).1
      (leftCompletionClass_mono (fun Y hY ↦ (hF.2 Y).2 hY) X hX)

/-- A t-exact equivalence induces an equivalence between the left completions. -/
theorem IsTExact.categoricalEquivalences_leftCompletion {F : C ⟶ D} (hF : IsTExact P Q P' Q' F)
    (hFe : SSet.categoricalEquivalences F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    {F' : (leftCompletion Q : SSet.{u}) ⟶ leftCompletion Q'}
    (hF' : F' ≫ (leftCompletion Q').ι =
      (leftCompletion Q).ι ≫ (ihom intNerve).map F) :
    SSet.categoricalEquivalences F' := by
  obtain ⟨G, hG, hFG, hGF⟩ := hF.exists_inverse hFe hC hD h h'
  obtain ⟨G', hG'⟩ := hG.exists_leftCompletion hD hC h' h
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (leftCompletion Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine (SSet.categoricalEquivalences_iff_exists_inverse F').2 ⟨G', ?_, ?_⟩
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_comp_ι_eq hFG ?_ ?_)
    · rw [Category.assoc, hG', ← Category.assoc, hF', Category.assoc, ← Functor.map_comp]
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_comp_ι_eq hGF ?_ ?_)
    · rw [Category.assoc, hF', ← Category.assoc, hG', Category.assoc, ← Functor.map_comp]
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Left completeness is invariant under t-exact equivalences. -/
theorem IsTExact.isLeftComplete_iff {F : C ⟶ D} (hF : IsTExact P Q P' Q' F)
    (hFe : SSet.categoricalEquivalences F) (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') : IsLeftComplete Q ↔ IsLeftComplete Q' := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (leftCompletion Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨θ, hθ⟩ := h.exists_isLeftCompletionFunctor hC
  obtain ⟨θ', hθ'⟩ := h'.exists_isLeftCompletionFunctor hD
  obtain ⟨F', hF'⟩ := hF.exists_leftCompletion hC hD h h'
  have hFe' := hF.categoricalEquivalences_leftCompletion hFe hC hD h h' hF'
  have key := hF.areHomotopic_leftCompletion hC hD h h' hθ hθ' hF'
  rw [hθ.isLeftComplete_iff hC h, hθ'.isLeftComplete_iff hD h']
  refine ⟨fun hθe ↦ SSet.categoricalEquivalences.of_precomp F θ' hFe
    (categoricalEquivalences_of_areHomotopic key ?_), fun hθe ↦
      SSet.categoricalEquivalences.of_postcomp θ F' hFe'
        (categoricalEquivalences_of_areHomotopic key.symm ?_)⟩
  · exact SSet.categoricalEquivalences.comp_mem _ _ hθe hFe'
  · exact SSet.categoricalEquivalences.comp_mem _ _ hFe hθe

end HigherAlgebra.Stable
