module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Cofiber
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.CofiberFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.Pretriangulated
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Triangulated.ShiftOfEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.ColimitClosure
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.GeneratedCocompletion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PresheafProductTopoi

/-!
# Exact lifts of left exact functors to spectrum objects

Using the free finite-colimit cocompletion of a point (`finiteSpaces`), every object `x`
of a stable quasicategory `E` extends to a finite-colimit-preserving functor
`finiteSpaces ⟶ E`, whose cofiber reduction gives a spectrum object `G : Sp(E)` with
`G(S⁰) ≅ x`.

Applying this to `E = Exc∗(C, D)` and exchanging variables via `reducedExcisiveSwapIso`
lifts any reduced excisive (equivalently left exact) functor `f : C ⟶ D` from a stable
quasicategory `C` to an exact functor `F : C ⟶ Sp(D)` with `F ≫ Ω∞ ≃ f`, as in
[Higher Algebra, Proposition 1.4.2.22](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=147).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.Spectra HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsZero exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private abbrev pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The generating point in `finiteSpaces`. -/
noncomputable abbrev finitePt : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (toColimitClosure (fun K ↦ K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

/-- Evaluating presheaves on `Δ[0]` at the unique vertex is an isomorphism onto `spaces`. -/
noncomputable def printedPresheavesPtIso :
    printedPresheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := by
  let v := printedYonedaEvaluationVertex (pt0.{u})
  have : IsIso (evalAtVertex v spaces.{u}) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext v fun f g ↦ by
      ext d x
      apply ULift.ext
      apply SSet.opObjEquiv.injective
      apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact asIso (evalAtVertex v spaces.{u})

private theorem isFinal_pt0 : IsFinal (Δ[0] : SSet.{u}) pt0.{u} := by
  intro n g _
  exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Every property stable under colimits of shape `Δ[0]` is closed under isomorphisms. -/
private theorem isClosedUnderIsomorphisms_of_stableUnder_stdSimplexZero
    {C : SSet.{u}} [C.Quasicategory] {T : ObjectProperty C.HomotopyCategory}
    (hT : StableUnderColimitsOfShape T (Δ[0] : SSet.{u})) :
    T.IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e hX ↦ ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let q : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge
  have hIso : IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) := by
    have : IsIso (homMk f) := hf ▸ e.isIso_hom
    exact isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm this
  have hq : IsColimitDiagram q :=
    isColimitDiagram_pointCone_of_isEquivalenceEdge hIso
  have hv : ∀ k : (Δ[0] : SSet.{u}) _⦋0⦌,
      T (mk ((simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌) k)) := by
    intro k
    have hk : k = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    subst hk
    have hsrc : (simplicialRightConeDiagram.app (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = x := by
      have hδ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (1 : Fin 2) := by
        rw [simplicialJoinStdIso_inl,
          show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
        rfl
      change ((simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom) ≫
        SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x
      rw [hδ]
      have h2 := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm f.edge) (1 : Fin 2)
      rw [show SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge) = f.edge from
        Equiv.apply_symm_apply _ _, f.src_eq] at h2
      have h0eq : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      rw [h0eq]
      exact h2.trans (HomotopyCategory.objEquiv.apply_symm_apply x)
    rwa [hsrc]
  have hapex : colimitConeApex q = y := by
    dsimp only [colimitConeApex, q]
    have hδ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr,
        show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
      rfl
    rw [← Category.assoc, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact f.tgt_eq
  have res := stableUnderColimitsOfShape_iff.1 hT q hq hv
  exact hapex ▸ res

/-- Every object of a quasicategory with finite colimits extends along the point to a
finite-colimit-preserving functor out of finite spaces. -/
theorem exists_finiteColimit_extension_finiteSpaces {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : AdmitsFiniteColimits E) (x : E _⦋0⦌) :
    ∃ g : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ E,
      PreservesColimitsIndexedBy (fun K : SSet.{u + 1} ↦ K.Finite) g ∧
      Nonempty (mk (g.app (op ⦋0⦌) finitePt) ≅ mk x) := by
  let A := (Δ[0] : SSet.{u})
  let 𝒦 : ObjectProperty SSet.{u + 1} := fun K ↦ K.Finite
  have h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K := fun K hK ↦
    @LocalMorphismClasses.small_of_finite _ hK
  let P := fullSubcategory (printedPresheaves A) (generatedPresheafObjects 𝒦 A)
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  let ev := printedPresheavesPtIso.{u}
  have hFinPres : IsFinal (printedPresheaves A) (printedYonedaVertex pt0.{u}) :=
    isFinal_printedYonedaVertex isFinal_pt0
  have hFinVal : IsFinal spaces.{u} (ev.hom.app (op ⦋0⦌) (printedYonedaVertex pt0.{u})) :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso ev.hom) _).1 hFinPres
  obtain ⟨hT1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinVal).isTerminal_homotopyCategory
  obtain ⟨hT2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    isFinal_onePointSpace.{u}).isTerminal_homotopyCategory
  let isoPt : mk (ev.hom.app (op ⦋0⦌) (printedYonedaVertex pt0.{u})) ≅
      mk (spaces.ofKan onePointSpace.{u}) := hT1.uniqueUpToIso hT2
  have hMem : ∀ y : (printedPresheaves A) _⦋0⦌,
      generatedPresheafObjects 𝒦 A (mk y) ↔ IsFiniteSpace (mk (ev.hom.app (op ⦋0⦌) y)) := by
    intro y
    constructor
    · intro hy T hTiso hT hcl
      let Q : ObjectProperty (printedPresheaves A).HomotopyCategory :=
        T.inverseImage (SSet.mapHomotopyCategory ev.hom)
      have hQ0 : ∀ a : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌,
          Q (mk ((printedYonedaEmbedding A).app (op ⦋0⦌) a)) := by
        intro a
        obtain ⟨a0⟩ := a
        have ha : a0 = pt0.{u} :=
          stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        subst ha
        have h1 : T (mk (onePointSpaceVertex.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
          hT (stdSimplex.obj₀Equiv.symm 0)
        exact T.prop_of_iso isoPt.symm h1
      have hQcl : ∀ K, 𝒦 K → StableUnderColimitsOfShape Q K := by
        intro K hK
        refine stableUnderColimitsOfShape_iff.2 fun q hq hv ↦ ?_
        exact stableUnderColimitsOfShape_iff.1 (hcl K hK) (q ≫ ev.hom)
          ((isColimitDiagram_comp_iff_of_categoricalEquivalences
            (SSet.categoricalEquivalences.of_isIso ev.hom) q).2 hq) hv
      exact hy Q hQ0 hQcl
    · intro hy T hT hcl
      have : T.IsClosedUnderIsomorphisms :=
        isClosedUnderIsomorphisms_of_stableUnder_stdSimplexZero
          (hcl (Δ[0] : SSet.{u + 1}) (by infer_instance))
      let Q : ObjectProperty spaces.{u}.HomotopyCategory :=
        T.inverseImage (SSet.mapHomotopyCategory ev.inv)
      have : Q.IsClosedUnderIsomorphisms :=
        ⟨fun e h ↦ T.prop_of_iso ((SSet.mapHomotopyCategory ev.inv).mapIso e) h⟩
      have hQ0 : ∀ a : (Δ[0] : SSet.{u + 1}) _⦋0⦌, Q (mk (onePointSpaceVertex.app (op ⦋0⦌) a)) := by
        intro a
        have ha : onePointSpaceVertex.app (op ⦋0⦌) a = spaces.ofKan onePointSpace.{u} := rfl
        rw [ha]
        have hrep : T (mk (printedYonedaVertex pt0.{u})) := hT (ULift.up pt0.{u})
        have hinv : ev.inv.app (op ⦋0⦌) (ev.hom.app (op ⦋0⦌) (printedYonedaVertex pt0.{u})) =
            printedYonedaVertex pt0.{u} :=
          ConcreteCategory.congr_hom (NatTrans.congr_app ev.hom_inv_id (op ⦋0⦌)) _
        exact T.prop_of_iso
          ((SSet.mapHomotopyCategory ev.inv).mapIso isoPt.symm ≪≫
            eqToIso (congrArg mk hinv)).symm hrep
      have hQcl : ∀ K, 𝒦 K → StableUnderColimitsOfShape Q K := by
        intro K hK
        refine stableUnderColimitsOfShape_iff.2 fun q hq hv ↦ ?_
        exact stableUnderColimitsOfShape_iff.1 (hcl K hK) (q ≫ ev.inv)
          ((isColimitDiagram_comp_iff_of_categoricalEquivalences
            (SSet.categoricalEquivalences.of_isIso ev.inv) q).2 hq) hv
      have hinv : ev.inv.app (op ⦋0⦌) (ev.hom.app (op ⦋0⦌) y) = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ev.hom_inv_id (op ⦋0⦌)) y
      exact hinv ▸ hy Q hQ0 hQcl
  let toFin : (P : SSet.{u + 1}) ⟶ (finiteSpaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (P.ι ≫ ev.hom) (range_le_fullSubcategory_of_vertices _ _ fun z ↦
      (hMem z.val).1 ((mem_fullSubcategory_obj_zero _ _).1 z.property))
  let fromFin : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (P : SSet.{u + 1}) :=
    Subcomplex.lift (finiteSpaces.{u}.ι ≫ ev.inv) (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      apply (hMem _).2
      have hinv : ev.hom.app (op ⦋0⦌) (ev.inv.app (op ⦋0⦌) z.val) = z.val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ev.inv_hom_id (op ⦋0⦌)) z.val
      exact hinv.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 z.property)
  have htf : toFin ≫ fromFin = 𝟙 _ := by
    apply (cancel_mono P.ι).1
    rw [Category.id_comp, Category.assoc]
    have h1 : fromFin ≫ P.ι = finiteSpaces.{u}.ι ≫ ev.inv := Subcomplex.lift_ι _ _
    have h2 : toFin ≫ finiteSpaces.{u}.ι = P.ι ≫ ev.hom := Subcomplex.lift_ι _ _
    rw [h1, ← Category.assoc, h2, Category.assoc, ev.hom_inv_id, Category.comp_id]
  have hft : fromFin ≫ toFin = 𝟙 _ := by
    apply (cancel_mono finiteSpaces.{u}.ι).1
    rw [Category.id_comp, Category.assoc]
    have h1 : toFin ≫ finiteSpaces.{u}.ι = P.ι ≫ ev.hom := Subcomplex.lift_ι _ _
    have h2 : fromFin ≫ P.ι = finiteSpaces.{u}.ι ≫ ev.inv := Subcomplex.lift_ι _ _
    rw [h1, ← Category.assoc, h2, Category.assoc, ev.inv_hom_id, Category.comp_id]
  let eFin : (P : SSet.{u + 1}) ≅ (finiteSpaces.{u} : SSet.{u + 1}) := ⟨toFin, fromFin, htf, hft⟩
  have hgen := isGeneratedCocompletion_generatedYoneda (A := A) h𝒦
  obtain ⟨g₀, hg₀Pres, hg₀Comp⟩ := hgen.exists_extension (fun _ hK ↦ @hE _ hK)
    (SSet.const x : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ E)
  let g : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ E := eFin.inv ≫ g₀
  have : IsIso eFin.inv := eFin.isIso_inv
  refine ⟨g, fun K hK q hq ↦ hg₀Pres hK (q ≫ eFin.inv)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eFin.inv) q).2 hq), ?_⟩
  obtain ⟨isoG⟩ := hg₀Comp.nonempty_vertex_iso (ULift.up pt0.{u})
  let y0 := (generatedYoneda 𝒦 A).app (op ⦋0⦌) (ULift.up pt0.{u})
  have isoG' : mk (g₀.app (op ⦋0⦌) y0) ≅ mk x :=
    isoG ≪≫ eqToIso (congrArg mk (const_app_zero_vertex x _))
  have hFinPt : IsFinal (finiteSpaces.{u} : SSet.{u + 1}) finitePt :=
    isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
      (by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (toColimitClosure_ι (fun K ↦ K.Finite) onePointSpaceVertex) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        exact h.symm ▸ isFinal_onePointSpace.{u})
  have hToY0 : IsFinal (finiteSpaces.{u} : SSet.{u + 1}) (eFin.hom.app (op ⦋0⦌) y0) := by
    apply isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
    have h1 : finiteSpaces.{u}.ι.app (op ⦋0⦌) (eFin.hom.app (op ⦋0⦌) y0) =
        ev.hom.app (op ⦋0⦌) (printedYonedaVertex pt0.{u}) := by
      have hLift : toFin ≫ finiteSpaces.{u}.ι = P.ι ≫ ev.hom := Subcomplex.lift_ι _ _
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hLift (op ⦋0⦌)) y0
      change (toFin ≫ finiteSpaces.{u}.ι).app (op ⦋0⦌) y0 = _
      rw [h]
      change ev.hom.app (op ⦋0⦌) (P.ι.app (op ⦋0⦌) y0) = ev.hom.app (op ⦋0⦌) (printedYonedaVertex pt0.{u})
      congr 1
      have hGen := generatedYoneda_ι 𝒦 A
      exact congrFun (congrArg (fun (φ : (SSet.uliftFunctor.{u + 1, u}.obj A ⟶ printedPresheaves A)) ↦
        (φ.app (op ⦋0⦌) : _ → _)) hGen) (ULift.up pt0.{u})
    exact h1.symm ▸ hFinVal
  obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinPt).isTerminal_homotopyCategory
  obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hToY0).isTerminal_homotopyCategory
  have hInv : eFin.inv.app (op ⦋0⦌) (eFin.hom.app (op ⦋0⦌) y0) = y0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eFin.hom_inv_id (op ⦋0⦌)) y0
  exact ⟨(SSet.mapHomotopyCategory g).mapIso (t1.uniqueUpToIso t2) ≪≫
    eqToIso (congrArg (fun z ↦ mk (g₀.app (op ⦋0⦌) z)) hInv) ≪≫ isoG'⟩

/-- In a stable quasicategory, the cofiber of the second injection `X ⟶ X ⊔ X` is isomorphic to
`X` in the homotopy category. -/
private theorem nonempty_iso_cofiber_inr {E : SSet.{u}} [E.Quasicategory] (hE : IsStable E)
    {x s c : E _⦋0⦌} {i₁ i₂ : Edge x s} {q : Edge s c}
    (hc : IsColimit (BinaryCofan.mk (homMk i₁) (homMk i₂) : BinaryCofan (mk x) (mk x)))
    (hfib : HasFiberSequence i₂ q) : Nonempty (mk c ≅ mk x) := by
  obtain ⟨_, ⟨_⟩⟩ := hE.hasFiniteProducts_and_nonempty_preadditive
  have : HasZeroObject E.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hE.1 hE.hasCofiber
  have := hE.isEquivalence_mapHomotopyCategory_suspension hσ
  obtain ⟨_, ⟨e⟩⟩ := HigherAlgebra.Triangulated.exists_hasShift_shiftFunctor_one_iso
    (SSet.mapHomotopyCategory (suspension σ))
  obtain ⟨_, _, _, H⟩ := hE.exists_isSuspensionTriangulation hσ e
  obtain ⟨p₁, hi₁p₁, hi₂p₁⟩ := BinaryCofan.IsColimit.desc' hc (𝟙 (mk x)) 0
  obtain ⟨p₂, _, hi₂p₂⟩ := BinaryCofan.IsColimit.desc' hc 0 (𝟙 (mk x))
  change homMk i₁ ≫ p₁ = 𝟙 (mk x) at hi₁p₁
  change homMk i₂ ≫ p₁ = 0 at hi₂p₁
  change homMk i₂ ≫ p₂ = 𝟙 (mk x) at hi₂p₂
  obtain ⟨v, hv⟩ := hfib.exists_eq_comp hE hi₂p₁
  let u : mk x ⟶ mk c := homMk i₁ ≫ homMk q
  have huv : u ≫ v = 𝟙 (mk x) := by
    dsimp only [u]
    rw [Category.assoc, hv, hi₁p₁]
  obtain ⟨A, z', p', q', hA, hs⟩ := id hfib
  have hrep : RepresentsCofiberSequence A (homMk i₂) (homMk q) :=
    ⟨(hE.isFiberSequence_iff_isCofiberSequence A).1 hA,
      ⟨i₂, hs.left, rfl⟩, ⟨q, hs.bottom, rfl⟩⟩
  obtain ⟨b, hb, -⟩ := hrep.existsUnique_isBoundaryMap (hσ.isSuspensionSquare x).toIsZeroSquare
  have hT : Triangle.mk (homMk i₂) (homMk q) (b ≫ e.inv.app (mk x)) ∈
      distTriang E.HomotopyCategory :=
    (H (mk x) (mk s) (mk c) (homMk i₂) (homMk q) b).1 ⟨A, hrep, hb⟩
  have : IsSplitMono (homMk i₂) := ⟨⟨p₂, hi₂p₂⟩⟩
  have hb0 : b ≫ e.inv.app (mk x) = 0 :=
    Triangle.mor₃_eq_zero_of_mono₁ _ hT (inferInstanceAs (Mono (homMk i₂)))
  have : Epi (homMk q) := Triangle.epi₂ _ hT hb0
  have hvu : v ≫ u = 𝟙 (mk c) := by
    apply (cancel_epi (homMk q)).1
    rw [Category.comp_id]
    apply BinaryCofan.IsColimit.hom_ext hc
    · change homMk i₁ ≫ (homMk q ≫ v ≫ u) = homMk i₁ ≫ homMk q
      rw [← Category.assoc, ← Category.assoc, Category.assoc (homMk i₁), hv, hi₁p₁, Category.id_comp]
    · change homMk i₂ ≫ (homMk q ≫ v ≫ u) = homMk i₂ ≫ homMk q
      rw [← Category.assoc, ← Category.assoc, Category.assoc (homMk i₂), hv, hi₂p₁,
        Limits.zero_comp, hfib.comp_eq_zero]
  exact ⟨⟨v, u, hvu, huv⟩⟩

private theorem finite_nerve_discrete_ulift_bool :
    (nerve (Discrete (ULift.{u + 1} Bool))).Finite := by
  have : Finite (ULift.{u + 1} Bool) := inferInstance
  refine ⟨(hasCardinalLT_aleph0_iff.{0, u + 1} _).1 ?_⟩
  exact hasCardinalLT_discreteNerve_nonDegenerate.{u + 1, 0}
    ((hasCardinalLT_aleph0_iff.{0, u + 1} _).2 inferInstance)

private theorem homMk_ofEq {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) = eqToHom (congrArg mk ha.symm) ≫ homMk e ≫ eqToHom (congrArg mk hb) := by
  subst ha hb
  cases e
  rfl

private theorem simplicialUndercategoryVertexEquiv_change_val {A K C : SSet.{u}}
    (q : K ⟶ C) {p : A ⟶ C} (i : A ⟶ K) (h : i ≫ q = p)
    (v : (simplicialUndercategory q) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv p
      ((simplicialUndercategoryChange q i (𝟙 C) (by rw [Category.comp_id, h])).app (op ⦋0⦌) v)).val =
      simplicialRightConeFunctor.map i ≫ (simplicialUndercategoryVertexEquiv q v).val := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

/-- Helper: build the binary cofan of `g(finitePt) ⊔ g(finitePt)` and identify the image of `z₀`
under `g` with its second leg `e2`. -/
private theorem exists_zeroSphere_binaryCofan {E : SSet.{u + 1}} [E.Quasicategory]
    (g : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ E)
    (hgPres : PreservesColimitsIndexedBy (fun K : SSet.{u + 1} ↦ K.Finite) g)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    ∃ (z₀ : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (apex : E _⦋0⦌) (e1 e2 : Edge (g.app (op ⦋0⦌) finitePt) apex),
      Nonempty (mk z.val ≅ mk z₀) ∧
      Nonempty (IsColimit (BinaryCofan.mk (homMk e1) (homMk e2) :
        BinaryCofan (mk (g.app (op ⦋0⦌) finitePt)) (mk (g.app (op ⦋0⦌) finitePt)))) ∧
      ((ihom (Δ[1] : SSet.{u + 1})).map g).app (op ⦋0⦌) z₀.val =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E (SSet.yonedaEquiv.symm e2.edge) := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨ht, c, hc, ⟨iz⟩⟩ := z.2
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let qB : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ ↦ SSet.const finitePt
  let leg := simplicialUndercategoryChange (r := qB ⟨true⟩) (Sigma.desc qB)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  let z₀ : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (leg ≫ finalUndercategoryToPointed ht).app (op ⦋0⦌) c
  have hz₀_iso : Nonempty (mk z.val ≅ mk z₀) := ⟨iz⟩
  let eB := discreteNerveIsoCoproduct (ULift.{u + 1} Bool)
  let cDiag := (simplicialUndercategoryVertexEquiv (Sigma.desc qB) c).val
  let qNerve : simplicialJoin (nerve (Discrete (ULift.{u + 1} Bool))) (Δ[0] : SSet.{u + 1}) ⟶ S :=
    simplicialRightConeFunctor.map eB.hom ≫ cDiag
  have hqNerveCol : IsColimitDiagram qNerve :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso eB.hom) cDiag).1
      ((isInfinityColimit_iff_isColimitDiagram _ _).1 hc)
  have hqGCol : IsColimitDiagram (qNerve ≫ g) :=
    hgPres finite_nerve_discrete_ulift_bool qNerve hqNerveCol
  obtain ⟨hcG⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hqGCol
  have hVertMap (b : ULift.{u + 1} Bool) :
      SSet.const (discreteVertex b) ≫ eB.hom =
        Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) b := by
    have hinv : Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) b ≫ eB.inv =
        SSet.const (discreteVertex b) := by
      change Sigma.ι _ b ≫ Sigma.desc (discreteNerveVertex (ULift.{u + 1} Bool)) = _
      rw [Sigma.ι_comp_desc]
      apply SSet.yonedaEquiv.injective
      have h1 : SSet.yonedaEquiv (discreteNerveVertex (ULift.{u + 1} Bool) b) = discreteVertex b := by
        dsimp only [discreteNerveVertex]
        exact Equiv.apply_symm_apply _ _
      exact h1.trans (SSet.yonedaEquiv_const _).symm
    rw [← hinv, Category.assoc, eB.inv_hom_id, Category.comp_id]
  have hBase (b : ULift.{u + 1} Bool) :
      (colimitConeDiagram (qNerve ≫ g)).app (op ⦋0⦌) (discreteVertex b) =
        g.app (op ⦋0⦌) finitePt := by
    have hInl : simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) (Δ[0] : SSet.{u + 1}) ≫
        simplicialRightConeFunctor.map eB.hom =
        eB.hom ≫ simplicialJoinInl (∐ fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) Δ[0] :=
      simplicialJoinInl_naturality eB.hom (𝟙 (Δ[0] : SSet.{u + 1}))
    have h1 : simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) Δ[0] ≫ qNerve =
        eB.hom ≫ Sigma.desc qB := by
      calc
        simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) Δ[0] ≫
            (simplicialRightConeFunctor.map eB.hom ≫ cDiag)
            = (simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) Δ[0] ≫
                simplicialRightConeFunctor.map eB.hom) ≫ cDiag := (Category.assoc _ _ _).symm
        _ = (eB.hom ≫ simplicialJoinInl (∐ fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) Δ[0]) ≫
              cDiag := congrArg (· ≫ cDiag) hInl
        _ = eB.hom ≫ simplicialJoinInl (∐ fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) Δ[0] ≫
              cDiag := Category.assoc _ _ _
        _ = eB.hom ≫ Sigma.desc qB := by
              have hProp : simplicialJoinInl (∐ fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) Δ[0] ≫
                  cDiag = Sigma.desc qB := (simplicialUndercategoryVertexEquiv (Sigma.desc qB) c).property
              exact congrArg (eB.hom ≫ ·) hProp
    have h3 : (SSet.const (discreteVertex b) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        colimitConeDiagram (qNerve ≫ g) =
        SSet.const (g.app (op ⦋0⦌) finitePt) := by
      change SSet.const (discreteVertex b) ≫
        (simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) Δ[0] ≫ qNerve) ≫ g = _
      rw [h1, ← Category.assoc, ← Category.assoc, hVertMap b, Sigma.ι_comp_desc]
      exact SSet.const_comp finitePt g
    rw [SSet.const_comp] at h3
    exact (const_app_zero_vertex _ _).symm.trans
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h3).trans
        (const_app_zero_vertex _ _))
  let e1 : Edge (g.app (op ⦋0⦌) finitePt) (colimitConeApex (qNerve ≫ g)) :=
    (colimitConeLeg (qNerve ≫ g) (discreteVertex ⟨false⟩)).ofEq (hBase ⟨false⟩) rfl
  let e2 : Edge (g.app (op ⦋0⦌) finitePt) (colimitConeApex (qNerve ≫ g)) :=
    (colimitConeLeg (qNerve ≫ g) (discreteVertex ⟨true⟩)).ofEq (hBase ⟨true⟩) rfl
  have hBin : IsColimit (BinaryCofan.mk (homMk e1) (homMk e2) :
      BinaryCofan (mk (g.app (op ⦋0⦌) finitePt)) (mk (g.app (op ⦋0⦌) finitePt))) := by
    refine BinaryCofan.IsColimit.mk _ (fun f₁ f₂ ↦ Cofan.IsColimit.desc hcG fun b ↦
      eqToHom (congrArg mk (hBase b)) ≫ if b.down then f₂ else f₁) ?_ ?_ ?_
    · intro W f₁ f₂
      change homMk e1 ≫ _ = f₁
      dsimp only [e1]
      rw [homMk_ofEq, eqToHom_refl, Category.comp_id, Category.assoc]
      have hfac := Cofan.IsColimit.fac hcG
        (fun b ↦ eqToHom (congrArg mk (hBase b)) ≫ if b.down then f₂ else f₁) ⟨false⟩
      change eqToHom _ ≫ (Cofan.mk (mk (colimitConeApex (qNerve ≫ g)))
        (fun a ↦ homMk (colimitConeLeg (qNerve ≫ g) (discreteVertex a)))).inj ⟨false⟩ ≫ _ = _
      rw [hfac, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rfl
    · intro W f₁ f₂
      change homMk e2 ≫ _ = f₂
      dsimp only [e2]
      rw [homMk_ofEq, eqToHom_refl, Category.comp_id, Category.assoc]
      have hfac := Cofan.IsColimit.fac hcG
        (fun b ↦ eqToHom (congrArg mk (hBase b)) ≫ if b.down then f₂ else f₁) ⟨true⟩
      change eqToHom _ ≫ (Cofan.mk (mk (colimitConeApex (qNerve ≫ g)))
        (fun a ↦ homMk (colimitConeLeg (qNerve ≫ g) (discreteVertex a)))).inj ⟨true⟩ ≫ _ = _
      rw [hfac, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rfl
    · intro W f₁ f₂ m hm₁ hm₂
      apply Cofan.IsColimit.hom_ext hcG
      intro b
      rw [Cofan.IsColimit.fac]
      rcases b with ⟨_ | _⟩
      · change homMk e1 ≫ m = f₁ at hm₁
        dsimp only [e1] at hm₁
        rw [homMk_ofEq, eqToHom_refl, Category.comp_id, Category.assoc] at hm₁
        have h := congrArg (eqToHom (congrArg mk (hBase ⟨false⟩)) ≫ ·) hm₁
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h
        exact h
      · change homMk e2 ≫ m = f₂ at hm₂
        dsimp only [e2] at hm₂
        rw [homMk_ofEq, eqToHom_refl, Category.comp_id, Category.assoc] at hm₂
        have h := congrArg (eqToHom (congrArg mk (hBase ⟨true⟩)) ≫ ·) hm₂
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h
        exact h
  have hz₀_arrow : ((ihom (Δ[1] : SSet.{u + 1})).map g).app (op ⦋0⦌) z₀.val =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E (SSet.yonedaEquiv.symm e2.edge) := by
    have hz₀_eq : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm z₀.val =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialRightConeFunctor.map (SSet.const (discreteVertex ⟨true⟩)) ≫ qNerve := by
      have hι := ConcreteCategory.congr_hom
        (NatTrans.congr_app (finalUndercategoryToPointed_ι ht) (op ⦋0⦌)) (leg.app (op ⦋0⦌) c)
      change z₀.val = _ at hι
      rw [hι]
      have hleg : (simplicialUndercategoryVertexEquiv (qB ⟨true⟩) (leg.app (op ⦋0⦌) c)).val =
          simplicialRightConeFunctor.map (SSet.const (discreteVertex ⟨true⟩)) ≫ qNerve := by
        have hch := simplicialUndercategoryVertexEquiv_change_val (Sigma.desc qB)
          (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
          (Sigma.ι_comp_desc qB ⟨true⟩) c
        change (simplicialUndercategoryVertexEquiv (qB ⟨true⟩) (leg.app (op ⦋0⦌) c)).val =
          simplicialRightConeFunctor.map
            (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩) ≫ cDiag at hch
        dsimp only [qNerve]
        rw [hch, ← hVertMap ⟨true⟩, Functor.map_comp]
        exact Category.assoc _ _ _
      let j₀ : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] :=
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      have hCyl : j₀ ≫ LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 =
          (simplicialJoinStdIso 0 0).inv := by
        apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
        rw [Iso.inv_hom_id]
        -- Check the morphism `Δ[1] ⟶ Δ[1]` on its two vertices `0` and `1`.
        let x0 : (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) _⦋0⦌ :=
          SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0])
        have hInl0 : SSet.const x0 = simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        let idJoin : (Δ[0] : SSet.{u + 1}) ⟶
            LeanFormalizations.Quasicategories.joinExtensions (SSet.const x0) :=
          ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
            (Δ[0] : SSet.{u + 1})).homEquiv (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const x0)))
            (Under.homMk (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0])) (by
              change simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ 𝟙 _ = SSet.const x0
              rw [Category.comp_id, hInl0]))
        have hCompId := LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows_computation
          x0 idJoin
        have hRightId : (((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
            (Δ[0] : SSet.{u + 1})).homEquiv (Δ[0] : SSet.{u + 1}) (Under.mk (SSet.const x0))).symm
              idJoin).right = 𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) := by
          dsimp only [idJoin]
          rw [Equiv.symm_apply_apply]
          rfl
        rw [hRightId] at hCompId
        change _ = LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 ≫ 𝟙 _ at hCompId
        rw [Category.comp_id] at hCompId
        have hEnd0 : stdSimplex.δ (1 : Fin 2) ≫ j₀ =
            LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[0] : SSet.{u + 1}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [j₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.objEquiv.injective; decide
          · simp [j₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have hEnd1 : stdSimplex.δ (0 : Fin 2) ≫ j₀ =
            LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u + 1}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [j₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.objEquiv.injective; decide
          · simp [j₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
        let cyl : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] :=
          LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0
        have hAt0 : stdSimplex.δ (1 : Fin 2) ≫
            (j₀ ≫ LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0) ≫
              (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
          change stdSimplex.δ (1 : Fin 2) ≫ (j₀ ≫ cyl) ≫ (simplicialJoinStdIso 0 0).hom = _
          rw [← Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hEnd0]
          change (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[0] ≫
            LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0) ≫
            (simplicialJoinStdIso 0 0).hom = _
          rw [← hCompId]
          have hProp : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[0] : SSet.{u + 1}) ≫
              (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv x0
                (idJoin ≫ LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0)).val =
              SSet.const x0 :=
            (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv x0
              (idJoin ≫ LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0)).property
          refine (congrArg (· ≫ (simplicialJoinStdIso 0 0).hom) hProp).trans ?_
          rw [hInl0, simplicialJoinStdIso_inl,
            show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
          rfl
        have hAt1 : stdSimplex.δ (0 : Fin 2) ≫
            (j₀ ≫ LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0) ≫
              (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
          have hTgt := LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows_target x0
          have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u + 1}) ≫
              LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 =
              simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
            rw [← hCompId, LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry]
            have hT := congrArg (idJoin ≫ ·) hTgt
            rw [← Category.assoc] at hT
            change (idJoin ≫ LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0 ≫
              LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion x0) ≫
              LeanFormalizations.Quasicategories.arrowEndpoint _ 1 =
              idJoin ≫ LeanFormalizations.Quasicategories.joinExtensionsProjection (SSet.const x0) at hT
            have hCur : (idJoin ≫
                LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0 ≫
                LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion x0) ≫
                LeanFormalizations.Quasicategories.arrowEndpoint _ 1 =
                LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u + 1}) ≫
                  uncurry (idJoin ≫
                    LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0 ≫
                    LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion x0) := by
              have hc := LeanFormalizations.Quasicategories.curry_arrowEndpoint 1
                (uncurry (idJoin ≫
                  LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x0 ≫
                  LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion x0))
              rwa [curry_uncurry] at hc
            rw [hCur] at hT
            refine hT.trans ?_
            let uId : (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft
                (Δ[0] : SSet.{u + 1})).obj (Δ[0] : SSet.{u + 1}) ⟶ Under.mk (SSet.const x0) :=
              Under.homMk (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0])) (by
                change simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ 𝟙 _ = SSet.const x0
                rw [Category.comp_id, hInl0])
            have hProj := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_homEquiv_projection uId
            exact hProj.trans (Category.comp_id _)
          change stdSimplex.δ (0 : Fin 2) ≫ (j₀ ≫ cyl) ≫ (simplicialJoinStdIso 0 0).hom = _
          rw [← Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), hEnd1]
          change (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[0] ≫
            LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0) ≫
            (simplicialJoinStdIso 0 0).hom = _
          rw [h1]
          change simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
          rw [simplicialJoinStdIso_inr,
            show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
          rfl
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        have hVal : ∀ (k : Fin 2) (φ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]),
            (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ k ≫ φ))).toOrderHom 0 =
              (stdSimplex.objEquiv (SSet.yonedaEquiv φ)).toOrderHom
                ((SimplexCategory.δ k).toOrderHom 0) := by
          intro k φ
          rw [stdSimplex.yonedaEquiv_δ_comp]
          rfl
        fin_cases i
        · have h0 := congrArg (fun f ↦ (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) hAt0
          rw [hVal 1] at h0
          exact h0
        · have h1 := congrArg (fun f ↦ (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) hAt1
          rw [hVal 0] at h1
          exact h1
      have hU : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm
          (((undercategoryToFixedSource (rfl : SSet.const finitePt = SSet.const finitePt) ≫
            LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion finitePt).app (op ⦋0⦌))
            (leg.app (op ⦋0⦌) c)) =
          (simplicialJoinStdIso 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv (qB ⟨true⟩) (leg.app (op ⦋0⦌) c)).val := by
        let v : (LeanFormalizations.Quasicategories.joinExtensions (SSet.const finitePt)) _⦋0⦌ :=
          leg.app (op ⦋0⦌) c
        let a : (Δ[0] : SSet.{u + 1}) ⟶
            LeanFormalizations.Quasicategories.joinExtensions (SSet.const finitePt) :=
          SSet.yonedaEquiv.symm v
        have hcomp := LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows_computation
          finitePt a
        have hval : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm
            (((undercategoryToFixedSource (rfl : SSet.const finitePt = SSet.const finitePt) ≫
              LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion finitePt).app (op ⦋0⦌)) v) =
            j₀ ≫ (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv finitePt
              (a ≫ LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows finitePt)).val := by
          rw [LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry]
          have hcur : (a ≫ LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows finitePt) ≫
              LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion finitePt =
              SSet.yonedaEquiv.symm (((undercategoryToFixedSource (rfl : SSet.const finitePt = SSet.const finitePt) ≫
                LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion finitePt).app (op ⦋0⦌)) v) := by
            rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
            dsimp only [undercategoryToFixedSource, a]
            have hSh : (simplicialUndercategoryIsoShared (SSet.const finitePt)).hom ≫
                LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows finitePt =
                LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows finitePt := by
              ext d x
              exact congrArg
                ((LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows finitePt).app d)
                (CommaMorphism.ext (Subsingleton.elim _ _)
                  (simplicialUndercategoryIsoShared_hom_app_right _ d x))
            rw [hSh]
            rfl
          rw [hcur]
          obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).surjective
            (((undercategoryToFixedSource (rfl : SSet.const finitePt = SSet.const finitePt) ≫
              LeanFormalizations.Quasicategories.fixedSourceArrowsInclusion finitePt).app (op ⦋0⦌)) v)
          rw [← hf, Equiv.symm_apply_apply]
          have hUnc : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S f)) =
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ f := by
            apply (ihom.adjunction (Δ[1] : SSet.{u + 1})).homEquiv _ _ |>.injective
            change curry (uncurry _) = curry (CartesianMonoidalCategory.fst _ _ ≫ f)
            rw [curry_uncurry]
            rfl
          rw [hUnc, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
        rw [hval, hcomp]
        have hRightEq : (((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
            (Δ[0] : SSet.{u + 1})).homEquiv Δ[0] (Under.mk (SSet.const finitePt))).symm a).right =
            (simplicialUndercategoryVertexEquiv (qB ⟨true⟩) (leg.app (op ⦋0⦌) c)).val := by
          let vUnder : (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft
              (Δ[0] : SSet.{u + 1})).obj (Δ[0] : SSet.{u + 1}) ⟶ Under.mk (SSet.const finitePt) := v
          have ha_eq : ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
              (Δ[0] : SSet.{u + 1})).homEquiv Δ[0] (Under.mk (SSet.const finitePt))) vUnder = a := by
            apply SSet.yonedaEquiv.injective
            dsimp only [a]
            refine .trans ?_ (SSet.yonedaEquiv.apply_symm_apply v).symm
            refine CommaMorphism.ext (Subsingleton.elim _ _) ?_
            change ((((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
              (Δ[0] : SSet.{u + 1})).homEquiv Δ[0] (Under.mk (SSet.const finitePt))) vUnder).app
              (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).right = vUnder.right
            rw [LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_homEquiv_app_right]
            have hid : SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = 𝟙 (Δ[0] : SSet.{u + 1}) := by
              apply SSet.yonedaEquiv.injective; rfl
            rw [hid]
            let vr : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), (Δ[0] : SSet.{u + 1})) ⟶ S :=
              vUnder.right
            change simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{u + 1}), (Δ[0] : SSet.{u + 1}))) ≫ vr = vr
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← ha_eq, Equiv.symm_apply_apply
            ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
              (Δ[0] : SSet.{u + 1})).homEquiv Δ[0] (Under.mk (SSet.const finitePt))) vUnder]
          rw [simplicialUndercategoryVertexEquiv_apply_val,
            simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv.apply_symm_apply]
        calc
          j₀ ≫ LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 ≫ _
              = (j₀ ≫ LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0) ≫ _ :=
                (Category.assoc _ _ _).symm
          _ = (simplicialJoinStdIso 0 0).inv ≫
                (simplicialUndercategoryVertexEquiv (qB ⟨true⟩) (leg.app (op ⦋0⦌) c)).val := by
                rw [hCyl, hRightEq]; rfl
      rw [hU, hleg]; rfl
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S) z₀.val,
      functionSpaceVertexEquiv_post, hz₀_eq]
    congr 1
    have hLegEq : e2.edge = (colimitConeLeg (qNerve ≫ g) (discreteVertex ⟨true⟩)).edge := rfl
    rw [hLegEq, colimitConeLeg_edge, Equiv.symm_apply_apply]
    simp only [Category.assoc]
    rfl
  exact ⟨z₀, colimitConeApex (qNerve ≫ g), e1, e2, hz₀_iso, ⟨hBin⟩, hz₀_arrow⟩

/-- Helper: transport a binary cofan colimit across endpoint equalities. -/
private noncomputable def isColimit_binaryCofan_of_eq {E : SSet.{u}} [E.Quasicategory]
    {x apex x' apex' : E _⦋0⦌} {e1 e2 : Edge x apex} {e1' f' : Edge x' apex'}
    (hBin : IsColimit (BinaryCofan.mk (homMk e1) (homMk e2) : BinaryCofan (mk x) (mk x)))
    (hSrc : x' = x) (hTgt : apex' = apex)
    (he1' : homMk e1' = eqToHom (congrArg mk hSrc) ≫ homMk e1 ≫ eqToHom (congrArg mk hTgt.symm))
    (hf' : homMk f' = eqToHom (congrArg mk hSrc) ≫ homMk e2 ≫ eqToHom (congrArg mk hTgt.symm)) :
    IsColimit (BinaryCofan.mk (homMk e1') (homMk f') : BinaryCofan (mk x') (mk x')) := by
  refine BinaryCofan.IsColimit.mk _ (fun f₁ f₂ ↦
    eqToHom (congrArg mk hTgt) ≫ BinaryCofan.IsColimit.desc hBin
      (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂)) ?_ ?_ ?_
  · intro W f₁ f₂
    change homMk e1' ≫ _ = f₁
    rw [he1', Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    have hfac : homMk e1 ≫ BinaryCofan.IsColimit.desc hBin
        (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂) =
        eqToHom (congrArg mk hSrc.symm) ≫ f₁ :=
      hBin.fac (BinaryCofan.mk (eqToHom (congrArg mk hSrc.symm) ≫ f₁)
        (eqToHom (congrArg mk hSrc.symm) ≫ f₂)) ⟨WalkingPair.left⟩
    rw [hfac, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro W f₁ f₂
    change homMk f' ≫ _ = f₂
    rw [hf', Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    have hfac : homMk e2 ≫ BinaryCofan.IsColimit.desc hBin
        (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂) =
        eqToHom (congrArg mk hSrc.symm) ≫ f₂ :=
      hBin.fac (BinaryCofan.mk (eqToHom (congrArg mk hSrc.symm) ≫ f₁)
        (eqToHom (congrArg mk hSrc.symm) ≫ f₂)) ⟨WalkingPair.right⟩
    rw [hfac, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro W f₁ f₂ m hm₁ hm₂
    change homMk e1' ≫ m = f₁ at hm₁
    change homMk f' ≫ m = f₂ at hm₂
    have hEq : eqToHom (congrArg mk hTgt.symm) ≫ m = BinaryCofan.IsColimit.desc hBin
        (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂) := by
      apply BinaryCofan.IsColimit.hom_ext hBin
      · have hfac : homMk e1 ≫ BinaryCofan.IsColimit.desc hBin
            (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂) =
            eqToHom (congrArg mk hSrc.symm) ≫ f₁ :=
          hBin.fac (BinaryCofan.mk (eqToHom (congrArg mk hSrc.symm) ≫ f₁)
            (eqToHom (congrArg mk hSrc.symm) ≫ f₂)) ⟨WalkingPair.left⟩
        change homMk e1 ≫ eqToHom _ ≫ m = homMk e1 ≫ _
        rw [hfac]
        have h1 := congrArg (eqToHom (congrArg mk hSrc.symm) ≫ ·) hm₁
        rw [he1', ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.assoc] at h1
        exact h1
      · have hfac : homMk e2 ≫ BinaryCofan.IsColimit.desc hBin
            (eqToHom (congrArg mk hSrc.symm) ≫ f₁) (eqToHom (congrArg mk hSrc.symm) ≫ f₂) =
            eqToHom (congrArg mk hSrc.symm) ≫ f₂ :=
          hBin.fac (BinaryCofan.mk (eqToHom (congrArg mk hSrc.symm) ≫ f₁)
            (eqToHom (congrArg mk hSrc.symm) ≫ f₂)) ⟨WalkingPair.right⟩
        change homMk e2 ≫ eqToHom _ ≫ m = homMk e2 ≫ _
        rw [hfac]
        have h2 := congrArg (eqToHom (congrArg mk hSrc.symm) ≫ ·) hm₂
        rw [hf', ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.assoc] at h2
        exact h2
    rw [← hEq, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Helper: apply `cofiberReduction` to a finite-colimit-preserving functor out of `finiteSpaces`. -/
private theorem exists_cofiberReduction_of_finiteColimit {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsStable E) (g : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ E)
    (hgPres : PreservesColimitsIndexedBy (fun K : SSet.{u + 1} ↦ K.Finite) g) :
    ∃ (s : (ihom (Δ[1] : SSet.{u + 1})).obj E ⟶ (cofiberSequences E : SSet.{u + 1})),
      s ≫ topEdge E = 𝟙 _ ∧
      IsReduced ((pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map g ≫ cofiberFunctor s) ∧
      IsExcisive ((pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map g ≫ cofiberFunctor s) := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have hgExc : IsExcisive g := by
    rw [isExcisive_iff_preservesPushouts hE]
    intro q hq
    exact hgPres (by infer_instance : (Λ[2, 0] : SSet.{u + 1}).Finite) q hq
  have hTriv := trivialKanFibrations_topEdge hE.1 hE.hasCofiber
  have hRlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (topEdge E) := by
    rwa [SSet.rlp_monomorphisms]
  have := hRlp (initial.to ((ihom (Δ[1] : SSet.{u + 1})).obj E)) (.infer_property _)
  have sq : CommSq (initial.to (cofiberSequences E : SSet.{u + 1}))
      (initial.to ((ihom (Δ[1] : SSet.{u + 1})).obj E)) (topEdge E) (𝟙 _) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ topEdge E = 𝟙 _ := sq.fac_right
  let gV : (excisiveFunctors (finiteSpaces.{u} : SSet.{u + 1}) E : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ E g, (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsExcisive ((functionSpaceVertexEquiv _ E).symm (functionSpaceVertexEquiv _ E g))
      rwa [Equiv.symm_apply_apply])⟩
  let GV := (cofiberReduction (finiteSpaces.{u} : SSet.{u + 1})
    (isStable_iff_isStableQuasicategory.1 hE) s hs).app (op ⦋0⦌) gV
  let G : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ E :=
    (pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map g ≫ cofiberFunctor s
  have hGV : GV.val = functionSpaceVertexEquiv (pointedFiniteSpaces.{u} : SSet.{u + 1}) E G := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (cofiberReduction_ι (finiteSpaces.{u} : SSet.{u + 1})
        (isStable_iff_isStableQuasicategory.1 hE) s hs) (op ⦋0⦌)) gV
    exact h1.trans (cofiberOnPointedObjects_app s g)
  have hGExc : IsExcisive G := by
    have h := (mem_fullSubcategory_obj_zero _ _).1 GV.property.1
    change IsExcisive ((functionSpaceVertexEquiv (pointedFiniteSpaces.{u} :
      SSet.{u + 1}) E).symm GV.val) at h
    rw [hGV, Equiv.symm_apply_apply] at h
    exact h
  have hGRed : IsReduced G := by
    have h := (mem_fullSubcategory_obj_zero _ _).1 GV.property.2
    change IsReduced ((functionSpaceVertexEquiv (pointedFiniteSpaces.{u} :
      SSet.{u + 1}) E).symm GV.val) at h
    rw [hGV, Equiv.symm_apply_apply] at h
    exact h
  exact ⟨s, hs, hGRed, hGExc⟩

/-- Helper: extract the isomorphism `mk (G(z)) ≅ mk x` from the binary cofan and cofiber section. -/
private theorem nonempty_iso_zeroSphere_of_cofiberSection {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsStable E) (g : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ E)
    (s : (ihom (Δ[1] : SSet.{u + 1})).obj E ⟶ (cofiberSequences E : SSet.{u + 1}))
    (hs : s ≫ topEdge E = 𝟙 _)
    (G : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ E)
    (hG : G = (pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map g ≫ cofiberFunctor s)
    {z z₀ : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {x apex : E _⦋0⦌} {e1 e2 : Edge (g.app (op ⦋0⦌) finitePt) apex}
    (hgPt : mk (g.app (op ⦋0⦌) finitePt) ≅ mk x)
    (iz : mk z ≅ mk z₀)
    (hBin : IsColimit (BinaryCofan.mk (homMk e1) (homMk e2) :
      BinaryCofan (mk (g.app (op ⦋0⦌) finitePt)) (mk (g.app (op ⦋0⦌) finitePt))))
    (hz₀_arrow : ((ihom (Δ[1] : SSet.{u + 1})).map g).app (op ⦋0⦌) z₀.val =
      functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E (SSet.yonedaEquiv.symm e2.edge)) :
    Nonempty (mk (G.app (op ⦋0⦌) z) ≅ mk x) := by
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  let vArr := ((ihom (Δ[1] : SSet.{u + 1})).map g).app (op ⦋0⦌) z₀.val
  let σCof := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) E).symm
    ((s ≫ (cofiberSequences E).ι).app (op ⦋0⦌) vArr)
  have hσCof : IsCofiberSequence σCof := (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) vArr).2
  have hTop : SSet.ι₀ ≫ σCof = SSet.yonedaEquiv.symm e2.edge := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) vArr
    exact h1.trans hz₀_arrow
  have hVal : σCof.app (op ⦋0⦌) (squareShapeVertex 1 1) = G.app (op ⦋0⦌) z₀ := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv σCof, Equiv.apply_symm_apply, hG]
    rfl
  obtain ⟨f', p', q', r', hSq⟩ := exists_isSquareWithSides σCof
  have he2 : e2.edge = f'.edge := SSet.yonedaEquiv.symm.injective (hTop.symm.trans hSq.left.symm)
  have hSrc : σCof.app (op ⦋0⦌) (squareShapeVertex 0 0) = g.app (op ⦋0⦌) finitePt :=
    (f'.src_eq.symm.trans (congrArg _ he2.symm)).trans e2.src_eq
  have hTgt : σCof.app (op ⦋0⦌) (squareShapeVertex 1 0) = apex :=
    (f'.tgt_eq.symm.trans (congrArg _ he2.symm)).trans e2.tgt_eq
  let e1' : Edge (σCof.app (op ⦋0⦌) (squareShapeVertex 0 0))
      (σCof.app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
    e1.ofEq hSrc.symm hTgt.symm
  have hf'Eq : homMk f' = eqToHom (congrArg mk hSrc) ≫ homMk e2 ≫ eqToHom (congrArg mk hTgt.symm) := by
    have : f' = e2.ofEq hSrc.symm hTgt.symm := Edge.ext he2.symm
    rw [this, homMk_ofEq]
  have hBin' := isColimit_binaryCofan_of_eq (e1' := e1') (f' := f') hBin hSrc hTgt
    (homMk_ofEq e1 hSrc.symm hTgt.symm) hf'Eq
  have hfib : HasFiberSequence f' q' :=
    ⟨σCof, _, p', r', (hE.isFiberSequence_iff_isCofiberSequence σCof).2 hσCof, hSq⟩
  obtain ⟨isoCof⟩ := nonempty_iso_cofiber_inr hE hBin' hfib
  have hqTgt : G.app (op ⦋0⦌) z₀ = σCof.app (op ⦋0⦌) (squareShapeVertex 1 1) := hVal.symm
  have hMapIz : mk (G.app (op ⦋0⦌) z) ≅ mk (G.app (op ⦋0⦌) z₀) :=
    eqToIso (congrArg (fun u ↦ mk (G.app (op ⦋0⦌) u)) (HomotopyCategory.objEquiv.apply_symm_apply z).symm) ≪≫
    (SSet.mapHomotopyCategory G).mapIso iz ≪≫
    eqToIso (congrArg (fun u ↦ mk (G.app (op ⦋0⦌) u)) (HomotopyCategory.objEquiv.apply_symm_apply z₀))
  exact ⟨hMapIz ≪≫ eqToIso (congrArg mk hqTgt) ≪≫ isoCof ≪≫ eqToIso (congrArg mk hSrc) ≪≫ hgPt⟩

/-- Every object of a stable quasicategory `E` is the value at the zero-sphere of a spectrum
object `G : pointedFiniteSpaces ⟶ E`. -/
theorem exists_spectrumObject_at_zeroSphere {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsStable E) (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (x : E _⦋0⦌) :
    ∃ G : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ E,
      IsReduced G ∧ IsExcisive G ∧ Nonempty (mk (G.app (op ⦋0⦌) z.val) ≅ mk x) := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨g, hgPres, ⟨hgPt⟩⟩ := exists_finiteColimit_extension_finiteSpaces hE.admitsFiniteColimits x
  obtain ⟨s, hs, hGRed, hGExc⟩ := exists_cofiberReduction_of_finiteColimit hE g hgPres
  let G : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ E :=
    (pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map g ≫ cofiberFunctor s
  obtain ⟨z₀, apex, e1, e2, ⟨iz⟩, ⟨hBin⟩, hz₀_arrow⟩ := exists_zeroSphere_binaryCofan g hgPres z
  exact ⟨G, hGRed, hGExc,
    nonempty_iso_zeroSphere_of_cofiberSection hE g s hs G rfl hgPt iz hBin hz₀_arrow⟩

/-- Every reduced excisive (equivalently left exact) functor from a stable quasicategory `C`
into a quasicategory `D` with a final object and pullbacks lifts along `Ω∞ : Sp(D) ⟶ D`
to an exact functor `F : C ⟶ Sp(D)`. -/
theorem exists_exact_lift_omegaInfinity
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (ht : ∃ t, IsFinal D t) (hp : AdmitsPullbacks D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (f : C ⟶ D) (hf : IsReduced f ∧ IsExcisive f) :
    ∃ F : C ⟶ (spectrumObjects D : SSet.{u + 1}),
      IsExact F ∧ AreHomotopic (F ≫ omegaInfinity D z) f := by
  let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  let : (spectrumObjects D : SSet.{u + 1}).Quasicategory := quasicategory_spectrumObjects D
  let E := reducedExcisiveFunctors C D
  let : (E : SSet.{u + 1}).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  have hPushC : AdmitsPushouts C :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hC.admitsFiniteColimits).2
  have hE : IsStable (E : SSet.{u + 1}) :=
    isStable_reducedExcisiveFunctors hC.1 hPushC ht hp
  let fx : (E : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv C D f,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsExcisive ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D f))
        rw [Equiv.symm_apply_apply]; exact hf.2),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D f))
        rw [Equiv.symm_apply_apply]; exact hf.1)⟩
  obtain ⟨G, hGRed, hGExc, ⟨hGz⟩⟩ := exists_spectrumObject_at_zeroSphere hE z fx
  let GV : (reducedExcisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) (E : SSet.{u + 1}) :
      SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ G,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsExcisive ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ G))
        rw [Equiv.symm_apply_apply]; exact hGExc),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ G))
        rw [Equiv.symm_apply_apply]; exact hGRed)⟩
  let swap := reducedExcisiveSwapIso C (pointedFiniteSpaces.{u} : SSet.{u + 1}) ht hp
  let FV := swap.inv.app (op ⦋0⦌) GV
  let F : C ⟶ (spectrumObjects D : SSet.{u + 1}) := (functionSpaceVertexEquiv C _).symm FV.val
  have hFExc : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).1 FV.property.1
  have hFRed : IsReduced F := (mem_fullSubcategory_obj_zero _ _).1 FV.property.2
  refine ⟨F, (reduced_excisive_iff_isExact hC (isStable_spectrumObjects ht hp)).1 ⟨hFRed, hFExc⟩, ?_⟩
  have hSwap := ConcreteCategory.congr_hom
    (NatTrans.congr_app (reducedExcisiveSwapIso_hom_evalAtVertex C
      (pointedFiniteSpaces.{u} : SSet.{u + 1}) ht hp z.val) (op ⦋0⦌)) FV
  have hSwapFV : swap.hom.app (op ⦋0⦌) FV = GV :=
    ConcreteCategory.congr_hom (NatTrans.congr_app swap.inv_hom_id (op ⦋0⦌)) GV
  have hLeft : E.ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) z.val) =
      functionSpaceVertexEquiv C D (F ≫ omegaInfinity D z) := by
    have h1 : E.ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) z.val) =
        (swap.hom ≫ (reducedExcisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1})
          (E : SSet.{u + 1})).ι ≫ evalAtVertex z.val (E : SSet.{u + 1}) ≫ E.ι).app (op ⦋0⦌) FV := by
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hSwapFV]
      change E.ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) z.val) =
        E.ι.app (op ⦋0⦌) ((evalAtVertex z.val (E : SSet.{u + 1})).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ G))
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
    rw [h1, hSwap]
    have hFVeq : FV.val = functionSpaceVertexEquiv C (spectrumObjects D : SSet.{u + 1}) F :=
      (Equiv.apply_symm_apply _ FV.val).symm
    change ((ihom C).map (omegaInfinity D z)).app (op ⦋0⦌) FV.val = _
    rw [hFVeq]
    exact functionSpaceVertexEquiv_post F (omegaInfinity D z)
  have hIso : mk (functionSpaceVertexEquiv C D (F ≫ omegaInfinity D z)) ≅
      mk (functionSpaceVertexEquiv C D f) :=
    eqToIso (congrArg mk hLeft.symm) ≪≫ (SSet.mapHomotopyCategory E.ι).mapIso hGz
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨hIso⟩

end HigherAlgebra.Spectra
