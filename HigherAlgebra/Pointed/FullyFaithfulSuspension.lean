module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Limits.SquareMaps
import all HigherAlgebra.Limits.SquareFamilies
import HigherAlgebra.Pointed.SuspensionLoopAdjunction
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Fully faithful suspension and loops

For HA 1.4.2.11, a suspension square in a pointed quasicategory with fibers
and cofibers is a loop square whenever suspension is fully faithful. The
converse follows by testing full faithfulness on the homotopy category of
the suspension–loop adjunction. Reversing squares gives the loop criterion.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsPointed)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} {q r : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} {X Y S T : C _⦋0⦌}

private noncomputable abbrev revSquare (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :=
  (squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm q)

private theorem reverseEdge_surjective :
    Function.Surjective (fun e : Edge q r => (opEdge e).map (squaresOpIso C).hom) := by
  intro f
  have h (x : (((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).op) _⦋0⦌) :
      (squaresOpIso C).inv.app _ ((squaresOpIso C).hom.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso C).hom_inv_id _) x
  have hex : ∃ e : Edge (X := ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).op)
      (opObjEquiv.symm r) (opObjEquiv.symm q),
      e.edge = (f.map (squaresOpIso C).inv).edge :=
    ⟨Edge.mk _ ((f.map (squaresOpIso C).inv).src_eq.trans (h _))
      ((f.map (squaresOpIso C).inv).tgt_eq.trans (h _)), rfl⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨a, rfl⟩ := opEdge_surjective e
  refine ⟨a, Edge.ext ?_⟩
  exact (congrArg ((squaresOpIso C).hom.app (op ⦋1⦌)) he).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso C).inv_hom_id _) f.edge)

private theorem reverseCorner (e : Edge q r) (i : Fin 2) :
    (((opEdge e).map (squaresOpIso C).hom).map (evalAtVertex (squareShapeVertex i i) C.op)).edge =
      opObjEquiv.symm (e.map (evalAtVertex (squareShapeVertex i.rev i.rev) C)).edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex i i)
    (op ⦋1⦌)) (opEdge e).edge

variable [C.Quasicategory]

private theorem reverseSquareMap_iff
    {φ : HomotopyCategory.mk X ⟶ HomotopyCategory.mk Y} {ψ : HomotopyCategory.mk S ⟶ HomotopyCategory.mk T} :
    HasSquareMap (revSquare r) (revSquare q) (opHomEquiv S T ψ) (opHomEquiv X Y φ) ↔
      HasSquareMap q r φ ψ := by
  constructor
  · rintro ⟨e, b, a, hb, ha, hb', ha'⟩
    obtain ⟨f, rfl⟩ := reverseEdge_surjective e
    obtain ⟨v, rfl⟩ := opEdge_surjective b
    obtain ⟨u, rfl⟩ := opEdge_surjective a
    refine ⟨f, u, v, opObjEquiv.symm.injective ((reverseCorner f 1).symm.trans ha),
      opObjEquiv.symm.injective ((reverseCorner f 0).symm.trans hb), ?_, ?_⟩
    · exact (opHomEquiv X Y).injective ((opHomEquiv_homMk u).trans ha')
    · exact (opHomEquiv S T).injective ((opHomEquiv_homMk v).trans hb')
  · rintro ⟨e, a, b, ha, hb, rfl, rfl⟩
    exact ⟨(opEdge e).map (squaresOpIso C).hom, opEdge b, opEdge a,
      (reverseCorner e 0).trans (congrArg opObjEquiv.symm hb),
      (reverseCorner e 1).trans (congrArg opObjEquiv.symm ha),
      (opHomEquiv_homMk b).symm, (opHomEquiv_homMk a).symm⟩

/-- A morphism at 11 from a square with zero off-diagonal corners to a loop
square lifts to a map of squares, with a unique value at 00. -/
theorem IsLoopSquare.existsUnique (hr : IsLoopSquare Y T r) (hq : IsZeroSquare X S q)
    (ψ : HomotopyCategory.mk S ⟶ HomotopyCategory.mk T) :
    ∃! φ : HomotopyCategory.mk X ⟶ HomotopyCategory.mk Y, HasSquareMap q r φ ψ := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := (isSuspensionSquare_squaresOpIso_iff.2 hr).existsUnique
    (isZeroSquare_squaresOpIso_iff.2 hq) (opHomEquiv S T ψ)
  obtain ⟨a, ha, _⟩ := id h
  obtain ⟨φ, rfl⟩ := (opHomEquiv X Y).surjective a
  exact ⟨φ, reverseSquareMap_iff.mp ha, fun _ h' => (opHomEquiv X Y).injective
    (h.unique (reverseSquareMap_iff.mpr h') ha)⟩

-- The other two components of the comparison are maps between zero objects.
private theorem comparisonHomotopy (hq : IsZeroSquare X S q) (hr : IsZeroSquare Y T r)
    {φ : mk X ⟶ mk Y} {ψ : mk S ⟶ mk T} [IsIso φ] [IsIso ψ] (h : HasSquareMap q r φ ψ) :
    AreHomotopic ((functionSpaceVertexEquiv _ C).symm q)
      ((functionSpaceVertexEquiv _ C).symm r) := by
  obtain ⟨e, a, b, ha, hb, rfl, rfl⟩ := h
  have hv (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      IsIso (homMk (e.map (evalAtVertex v C))) := by
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
    rw [show v = squareShapeVertex i j from Prod.ext hi.symm hj.symm]
    fin_cases i <;> fin_cases j
    · exact isIso_homMk_of_edge_eq a _ ha.symm inferInstance
    · exact isIso_of_isFinal hq.zero_one.2 hr.zero_one.2 _
    · exact isIso_of_isFinal hq.one_zero.2 hr.one_zero.2 _
    · exact isIso_homMk_of_edge_eq b _ hb.symm inferInstance
  have he : IsEquivalenceEdge (yonedaEquiv.symm e.edge) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    rw [← comp_evalAtVertex, IsEquivalenceEdge, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq (e.map (evalAtVertex v C)) _ rfl (hv v)
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  have : IsIso (homMk e) := isIso_homMk_of_edge_eq (Edge.mk' _) e
    (Equiv.apply_symm_apply _ _) he
  rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨asIso (homMk e)⟩

variable {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

-- Compare the chosen suspension square of X with the loop square of ΣX
-- over the identity of ΣX. Fullness lifts the comparison in the other
-- direction, and uniqueness at both corners gives the inverse identities.
private theorem chosenLoopSquare (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    (ff : SimplicialMap.IsFullyFaithful (suspension σ)) (X : C _⦋0⦌) :
    IsLoopSquare X ((suspension σ).app _ X) (σ.app _ X) := by
  let S := (suspension σ).app _ X
  let L := (loopFunctor τ).app _ S
  have hX : IsSuspensionSquare X S (σ.app _ X) := hσ.isSuspensionSquare X
  have hL := hσ.isSuspensionSquare L
  have hS : IsLoopSquare L S (τ.app _ S) := hτ.isLoopSquare S
  obtain ⟨η, hη, _⟩ := hS.existsUnique hX.toIsZeroSquare (𝟙 (mk S))
  obtain ⟨ε, hε, _⟩ := hL.existsUnique hS.toIsZeroSquare (𝟙 (mk L))
  obtain ⟨f⟩ := ff.ordinary
  obtain ⟨g, hg⟩ := f.map_surjective (X := mk L) (Y := mk X) ε
  have i : η ≫ g = 𝟙 (mk X) := by
    apply f.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hg]
    apply (hX.existsUnique hS.toIsZeroSquare η).unique _ hη
    have h := (hσ.hasSquareMap η).comp hε
    rw [Category.comp_id] at h
    exact h
  have j : g ≫ η = 𝟙 (mk L) := by
    apply (hS.existsUnique hL.toIsZeroSquare ε).unique _ hε
    have h := (hσ.hasSquareMap g).comp hη
    rw [hg] at h
    change HasSquareMap (σ.app _ L) (τ.app _ S) (g ≫ η) (ε ≫ 𝟙 (mk S)) at h
    rwa [Category.comp_id] at h
  have : IsIso η := ⟨⟨g, i, j⟩⟩
  exact ⟨hX.toIsZeroSquare, (isPullbackSquare_iff_of_areHomotopic
    (comparisonHomotopy hX.toIsZeroSquare hS.toIsZeroSquare hη)).mpr hS.isPullbackSquare⟩

-- If the chosen squares are also loop squares, a morphism of their
-- terminal vertices has exactly one preimage under suspension.
private theorem fullyFaithfulOfLoopSquares (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    (h : ∀ x, IsLoopSquare x ((suspension σ).app _ x) (σ.app _ x)) :
    SimplicialMap.IsFullyFaithful (suspension σ) := by
  have adj := isQuasicategoryLeftAdjoint_suspension_loopFunctor hσ hτ
  apply adj.isFullyFaithful_iff_nonempty_fullyFaithful.mpr
  let F := mapHomotopyCategory (suspension σ)
  have lift (A B : C.HomotopyCategory) (ψ : F.obj A ⟶ F.obj B) : ∃! φ, F.map φ = ψ := by
    let a := HomotopyCategory.objEquiv A
    let b := HomotopyCategory.objEquiv B
    have ha := hσ.isSuspensionSquare a
    have hb := h b
    have hu := hb.existsUnique ha.toIsZeroSquare ψ
    obtain ⟨φ, hφ, _⟩ := id hu
    refine ⟨φ, (ha.existsUnique hb.toIsZeroSquare φ).unique (hσ.hasSquareMap φ) hφ, ?_⟩
    intro φ' h'
    exact hu.unique (h' ▸ hσ.hasSquareMap φ') hφ
  exact ⟨⟨fun {A B} ψ => (lift A B ψ).exists.choose,
    fun {A B} ψ => (lift A B ψ).exists.choose_spec,
    fun {A B} φ => (lift A B (F.map φ)).unique (lift A B _).exists.choose_spec rfl⟩⟩

/-- Suspension is fully faithful exactly when every suspension square is a
loop square. The suspension section may be any functorial choice. -/
theorem isFullyFaithful_suspension_iff (hC : IsPointed C)
    (hc : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (hf : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    (hσ : IsSuspensionSection σ) :
    SimplicialMap.IsFullyFaithful (suspension σ) ↔
      ∀ X S q, IsSuspensionSquare (C := C) X S q → IsLoopSquare X S q := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC hf
  refine ⟨?_, fun h => fullyFaithfulOfLoopSquares hσ hτ fun x =>
    h _ _ _ (hσ.isSuspensionSquare x)⟩
  intro ff X S q hq
  have hs := hσ.isSuspensionSquare X
  have hl := chosenLoopSquare hσ hτ ff X
  -- The given square and the chosen one lie over the same 00 vertex.
  let a : (suspensionSquares C : SSet.{u}) _⦋0⦌ :=
    ⟨q, (mem_fullSubcategory_obj_zero _ _).mpr ⟨_, _, hq⟩⟩
  let b : (suspensionSquares C : SSet.{u}) _⦋0⦌ :=
    ⟨σ.app _ X, (mem_fullSubcategory_obj_zero _ _).mpr ⟨_, _, hs⟩⟩
  let p := (suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 0 0) C
  have eq : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫ p = SSet.const b ≫ p := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hq.zero_zero.trans hs.zero_zero.symm)
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  have he := ((areHomotopic_of_comp_trivialKanFibration
    (trivialKanFibrations_suspensionSquares hC hc) eq).comp_right
      (suspensionSquares C).ι).iso_app_zero (stdSimplex.obj₀Equiv.symm 0)
  rw [SSet.const_comp, SSet.const_comp, const_app_zero_vertex, const_app_zero_vertex] at he
  have hom : AreHomotopic ((functionSpaceVertexEquiv _ C).symm q)
      ((functionSpaceVertexEquiv _ C).symm (σ.app _ X)) := by
    rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact he
  exact ⟨hq.toIsZeroSquare, (isPullbackSquare_iff_of_areHomotopic hom).mpr hl.isPullbackSquare⟩

private theorem reverseLoop_iff :
    IsLoopSquare (C := C.op) (opObjEquiv.symm S) (opObjEquiv.symm X) (revSquare q) ↔
      IsSuspensionSquare X S q := by
  have h : IsPullbackSquare ((functionSpaceVertexEquiv _ C.op).symm (revSquare q)) ↔
      IsPushoutSquare ((functionSpaceVertexEquiv _ C).symm q) := by
    obtain ⟨a, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective q
    rw [revSquare, squaresOpIso_hom_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      isPullbackSquare_oppositeSquare_iff]
  exact ⟨fun k => ⟨isZeroSquare_squaresOpIso_iff.mp k.toIsZeroSquare, h.mp k.isPullbackSquare⟩,
    fun k => ⟨isZeroSquare_squaresOpIso_iff.mpr k.toIsZeroSquare, h.mpr k.isPushoutSquare⟩⟩

/-- Dually, loops are fully faithful exactly when every loop square is a
suspension square. -/
theorem isFullyFaithful_loopFunctor_iff (hC : IsPointed C)
    (hc : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (hf : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    (hτ : IsLoopSection τ) :
    SimplicialMap.IsFullyFaithful (loopFunctor τ) ↔
      ∀ X S q, IsLoopSquare (C := C) X S q → IsSuspensionSquare X S q := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hC
  have ho : IsPointed C.op := ⟨_, (isZero_op_iff z).mpr hz⟩
  have hco (g : (Δ[1] : SSet.{u}) ⟶ C.op) : HasCofiber g := by
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨a, ha, e⟩ := hf f
    exact ⟨oppositeSquare a, (isCofiberSequence_oppositeSquare_iff a).mpr ha,
      (squareTopEdge_oppositeSquare a).trans (congrArg oppositeEdge e)⟩
  have hfo (g : (Δ[1] : SSet.{u}) ⟶ C.op) : HasFiber g := by
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨a, ha, e⟩ := hc f
    exact ⟨oppositeSquare a, (isFiberSequence_oppositeSquare_iff a).mpr ha,
      (squareRightEdge_oppositeSquare a).trans (congrArg oppositeEdge e)⟩
  have key := isFullyFaithful_suspension_iff ho hco hfo hτ.isSuspensionSection_oppositeSection
  rw [suspension_oppositeSection] at key
  constructor
  · intro ff X S q hq
    exact reverseLoop_iff.mp ((key.mp (SimplicialMap.isFullyFaithful_op ff)) _ _ _
      (isSuspensionSquare_squaresOpIso_iff.mpr hq))
  · intro h
    apply isFullyFaithful_of_op
    apply key.mpr
    intro S X q
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective S
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective X
    obtain ⟨a, rfl⟩ :=
      (((evaluation _ _).obj (op ⦋0⦌)).mapIso (squaresOpIso C)).toEquiv.surjective q
    obtain ⟨r, rfl⟩ := opObjEquiv.symm.surjective a
    intro hr
    exact reverseLoop_iff.mpr (h x s r (isSuspensionSquare_squaresOpIso_iff.mp hr))

end HigherAlgebra.Pointed
