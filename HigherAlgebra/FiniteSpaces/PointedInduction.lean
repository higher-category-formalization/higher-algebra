module

public import HigherAlgebra.FiniteSpaces.Colimits
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.ColimitClosure
import HigherAlgebra.Limits.OppositeSquares
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Pointed.CofiberSequences
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.TriangleRectangles
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Induction on pointed finite spaces

A property of pointed finite spaces that is invariant under equivalence, holds
for zero objects and the pointed zero-sphere, and is closed under pushouts holds
for every pointed finite space. Moreover, in any pointed quasicategory with
pushouts, closure under pushouts follows from closure under zero objects,
suspension, and passing from the `10`, `01`, `11` vertices of a pushout square
to its `00` vertex (using double rotation of cofiber sequences).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.PointedObjects
open HigherAlgebra.Quasicategory HigherAlgebra.Spectra
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsPointed IsZero exists_edge_of_homotopyCategory_hom
    leftAnodyneExtensions leftAnodyneExtensions_initialCylinderEndpoint
    leftAnodyneExtensions_initialVertex)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FiniteSpaces

/-! ### Existence and uniqueness of the pointed zero-sphere -/

/-- The generating one-point space in `finiteSpaces` is final. -/
private theorem isFinal_finiteSpaces_pt :
    IsFinal (finiteSpaces.{u} : SSet.{u+1})
      ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  let pt : (finiteSpaces.{u} : SSet.{u+1}) _⦋0⦌ :=
    (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  have hval : finiteSpaces.{u}.ι.app (op ⦋0⦌) pt = spaces.ofKan onePointSpace.{u} := by
    have h := toColimitClosure_ι (fun K : SSet.{u+1} => K.Finite) onePointSpaceVertex
    exact ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  exact isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
    (x := pt) (hval.symm ▸ isFinal_onePointSpace)

/-- A pointed zero-sphere exists in `pointedFiniteSpaces`. -/
theorem nonempty_zeroSphere :
    Nonempty {z : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌ // IsZeroSphere z} := by
  let S : SSet.{u+1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have ht : IsFinal S pt := isFinal_finiteSpaces_pt
  let q : ULift.{u+1} Bool → ((Δ[0] : SSet.{u+1}) ⟶ S) := fun _ => SSet.const pt
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u+1} Bool => (Δ[0] : SSet.{u+1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  let mark : simplicialUndercategory (Sigma.desc q) ⟶
      (pointedFiniteSpaces.{u} : SSet.{u+1}) := leg ≫ finalUndercategoryToPointed ht
  obtain ⟨c, hc⟩ :=
    (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp admitsFiniteColimits_finiteSpaces _
      (Sigma.desc q)
  exact ⟨⟨mark.app (op ⦋0⦌) c, ht, c, hc, ⟨Iso.refl _⟩⟩⟩

/-- Any two representatives of the pointed zero-sphere are isomorphic in the
homotopy category of pointed finite spaces. -/
theorem nonempty_iso_of_isZeroSphere {z₁ z₂ : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌}
    (h₁ : IsZeroSphere z₁) (h₂ : IsZeroSphere z₂) :
    Nonempty (mk z₁ ≅ mk z₂) := by
  let S : SSet.{u+1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let q : ULift.{u+1} Bool → ((Δ[0] : SSet.{u+1}) ⟶ S) := fun _ => SSet.const pt
  obtain ⟨ht, c₁, hc₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨ht', c₂, hc₂, ⟨e₂⟩⟩ := h₂
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u+1} Bool => (Δ[0] : SSet.{u+1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  let mark : simplicialUndercategory (Sigma.desc q) ⟶
      (pointedFiniteSpaces.{u} : SSet.{u+1}) := leg ≫ finalUndercategoryToPointed ht
  let : (simplicialUndercategory (Sigma.desc q)).Quasicategory :=
    quasicategory_simplicialUndercategory (Sigma.desc q)
  obtain ⟨i₁⟩ := (SimplicialMap.IsHInitial.of_isInitial hc₁).isInitial_homotopyCategory
  obtain ⟨i₂⟩ := (SimplicialMap.IsHInitial.of_isInitial hc₂).isInitial_homotopyCategory
  exact ⟨e₁ ≪≫ (mapHomotopyCategory mark).mapIso (i₁.uniqueUpToIso i₂) ≪≫ e₂.symm⟩

/-! ### Pushout closure from zero objects, suspension, and pullback of pushout squares -/

section PushoutClosure

variable {P : SSet.{u}} [P.Quasicategory]

private theorem exists_horn20_vertex (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    (hv : v ≠ squareShapeVertex 1 1) :
    ∃ w, (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.{u}.hom).app (op ⦋0⦌) w = v := by
  have h := ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.{u}.inv_hom_id
    (op ⦋0⦌)) v
  rcases simplicialJoin_vertex_mem_range _ _
    (horn20RightConeIsoSquare.{u}.inv.app (op ⦋0⦌) v) with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact ⟨w, (congrArg (horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)) hw).trans h⟩
  · refine (hv ?_).elim
    refine h.symm.trans ?_
    refine (congrArg (horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)) hw).symm.trans ?_
    refine (congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ _ ↦ k.app (op ⦋0⦌) w)
      SaturatedPushoutSquares.inr_horn20RightConeIsoSquare).trans ?_
    exact (SSet.yonedaEquiv_const _).symm.trans (by rfl)

private theorem colimitConeApex_horn20 {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    colimitConeApex (C := C) (K := (Λ[2, 0] : SSet.{u}))
      (horn20RightConeIsoSquare.hom ≫ σ) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  change SSet.yonedaEquiv ((simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ) = _
  rw [SaturatedPushoutSquares.inr_horn20RightConeIsoSquare]
  change SSet.yonedaEquiv (SSet.const (squareShapeVertex 1 1) ≫ σ) = _
  rw [SSet.const_comp, SSet.yonedaEquiv_const]

private theorem cofiber_rotate (hP : IsPointed P) (hp : AdmitsPushouts P)
    {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P} (hA : IsCofiberSequence A) :
    ∃ B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P, IsCofiberSequence B ∧
      B.app (op ⦋0⦌) (squareShapeVertex 0 0) = A.app (op ⦋0⦌) (squareShapeVertex 1 0) ∧
      B.app (op ⦋0⦌) (squareShapeVertex 1 0) = A.app (op ⦋0⦌) (squareShapeVertex 1 1) ∧
      ∃ s, IsSuspensionSquare (A.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (B.app (op ⦋0⦌) (squareShapeVertex 1 1)) s := by
  obtain ⟨B, hB, hBA⟩ := hasCofiber_of_admitsPushouts hP hp (squareRightEdge A)
  obtain ⟨R, hRl, hRr⟩ := exists_rectangle A ((β_ _ _).hom ≫ B) hBA.symm
  have hz : IsZero P ((rightSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
    hRr ▸ hB.1
  have hr : IsPushoutSquare (rightSquareInclusion ≫ R) :=
    hRr ▸ (isPushoutSquare_braiding_iff B).2 hB.2
  have ho := isSuspensionSquare_outer hz (hRl.symm ▸ hA.1) (hRl.symm ▸ hA.2) hr
    (congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 0 0)) hRl)
    (congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 1 1)) hRr)
  have hv (i : Fin 2) : B.app (op ⦋0⦌) (squareShapeVertex i 0) =
      A.app (op ⦋0⦌) (squareShapeVertex 1 i) :=
    ConcreteCategory.congr_hom (congr_app hBA (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm i)
  exact ⟨B, hB, hv 0, hv 1, _, ho⟩

/-- In a pointed quasicategory with pushouts, a property closed under zero
objects, suspension, and passing from `(10, 01, 11)` to `00` in every pushout
square is closed under all pushouts. -/
theorem stableUnderPushouts_of_pullbackPushout_and_suspension
    (hP : IsPointed P) (hp : AdmitsPushouts P)
    (Q : ObjectProperty P.HomotopyCategory)
    (hzero : ∀ x, IsZero P x → Q (mk x))
    (hpull : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P, IsPushoutSquare σ →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (hsusp : ∀ x y s, IsSuspensionSquare x y s → Q (mk x) → Q (mk y)) :
    StableUnderColimitsOfShape Q (Λ[2, 0] : SSet.{u}) := by
  have h_cofiber {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P} (hA : IsCofiberSequence A)
      (h₀₀ : Q (mk (A.app (op ⦋0⦌) (squareShapeVertex 0 0))))
      (h₁₀ : Q (mk (A.app (op ⦋0⦌) (squareShapeVertex 1 0)))) :
      Q (mk (A.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
    obtain ⟨B, hB, hB₀₀, hB₁₀, s₁, hs₁⟩ := cofiber_rotate hP hp hA
    obtain ⟨C, hC, hC₀₀, hC₁₀, s₂, hs₂⟩ := cofiber_rotate hP hp hB
    have hq := hpull C hC.2
      (hC₁₀.symm ▸ hsusp _ _ s₁ hs₁ h₀₀)
      (hzero _ hC.1)
      (hsusp _ _ s₂ hs₂ (hB₀₀.symm ▸ h₁₀))
    rwa [hC₀₀, hB₁₀] at hq
  refine stableUnderColimitsOfShape_iff.2 fun q hq hbase => ?_
  obtain ⟨σ, rfl⟩ : ∃ σ, horn20RightConeIsoSquare.hom ≫ σ = q :=
    ⟨horn20RightConeIsoSquare.inv ≫ q, Iso.hom_inv_id_assoc _ _⟩
  have hkey := colimitConeApex_horn20 σ
  have hv (v) (h : v ≠ squareShapeVertex 1 1) : Q (mk (σ.app (op ⦋0⦌) v)) := by
    obtain ⟨w, rfl⟩ := exists_horn20_vertex v h
    exact hbase w
  have hne {i j : Fin 2} (h : i = 0 ∨ j = 0) :
      squareShapeVertex.{u} i j ≠ squareShapeVertex 1 1 := by
    intro e
    have h₁ : i = 1 := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst e)
    have h₂ : j = 1 := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd e)
    subst h₁ h₂
    exact absurd h (by decide)
  have h₀₀ := hv (squareShapeVertex 0 0) (hne (.inl rfl))
  have h₁₀ := hv (squareShapeVertex 1 0) (hne (.inr rfl))
  have h₀₁ := hv (squareShapeVertex 0 1) (hne (.inl rfl))
  suffices Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) from hkey.symm ▸ this
  -- Paste the transposed pushout with the cofiber of its right edge (01 ⟶ 11).
  let σ' := (β_ _ _).hom ≫ σ
  have hσ' : IsPushoutSquare σ' := (isPushoutSquare_braiding_iff σ).2 hq
  obtain ⟨B, hB, hBtop⟩ := hasCofiber_of_admitsPushouts hP hp (squareRightEdge σ')
  obtain ⟨R, hRl, hRr⟩ := exists_rectangle σ' ((β_ _ _).hom ≫ B) hBtop.symm
  have hOpo : IsPushoutSquare (outerSquareInclusion ≫ R) :=
    (isPushoutSquare_right_iff_outer_of_left R (hRl.symm ▸ hσ')).1
      (hRr.symm ▸ (isPushoutSquare_braiding_iff B).2 hB.2)
  let O := (β_ _ _).hom ≫ outerSquareInclusion ≫ R
  have hO_cof : IsCofiberSequence O := by
    refine ⟨?_, (isPushoutSquare_braiding_iff _).2 hOpo⟩
    have h := congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 1 0)) hRr
    exact h.symm ▸ hB.1
  have hO₀₀ : O.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    change (leftSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 0 0) =
      σ'.app (op ⦋0⦌) (squareShapeVertex 0 0)
    exact congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 0 0)) hRl
  have hO₁₀ : O.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
    change (leftSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 0 1) =
      σ'.app (op ⦋0⦌) (squareShapeVertex 0 1)
    exact congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 0 1)) hRl
  have hO₁₁ : O.app (op ⦋0⦌) (squareShapeVertex 1 1) = B.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    change (rightSquareInclusion ≫ R).app (op ⦋0⦌) (squareShapeVertex 1 1) =
      ((β_ _ _).hom ≫ B).app (op ⦋0⦌) (squareShapeVertex 1 1)
    exact congrArg (fun f : _ ⟶ P => f.app (op ⦋0⦌) (squareShapeVertex 1 1)) hRr
  have hW : Q (mk (B.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
    hO₁₁ ▸ h_cofiber hO_cof (hO₀₀.symm ▸ h₀₀) (hO₁₀.symm ▸ h₁₀)
  -- Rotate B once: (σ 11) ⟶ W ⟶ Σ(σ 01).
  obtain ⟨C, hC, hC₀₀, hC₁₀, s, hs⟩ := cofiber_rotate hP hp hB
  have hB₀₀ : B.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) :=
    ConcreteCategory.congr_hom (congr_app hBtop (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hB₁₀ : B.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    ConcreteCategory.congr_hom (congr_app hBtop (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  have hres := hpull C hC.2 (hC₁₀.symm ▸ hW) (hzero _ hC.1) (hsusp _ _ s hs (hB₀₀.symm ▸ h₀₁))
  rwa [hC₀₀, hB₁₀] at hres

end PushoutClosure

/-! ### Generating pointed objects from free pointed objects and zero -/

section PointedGeneration

variable {S : SSet.{u}}

private theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm x = SSet.const x :=
  SSet.yonedaEquiv.symm_apply_eq.mpr (SSet.yonedaEquiv_const x).symm

private theorem exists_edge_mk {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : mk x ⟶ mk y) : ∃ e : Edge x y, homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

private theorem map_homMk_comp_eqToHom {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) {a₁ a₂ : A _⦋0⦌} {b₂ : B _⦋0⦌} (e : Edge a₁ a₂)
    (hb : F.app (op ⦋0⦌) a₂ = b₂) (e' : Edge (F.app (op ⦋0⦌) a₁) b₂)
    (he : e'.edge = F.app (op ⦋1⦌) e.edge) :
    (mapHomotopyCategory F).map (homMk e) ≫ eqToHom (congrArg mk hb) = homMk e' := by
  subst hb
  change homMk (e.map F) ≫ 𝟙 _ = homMk e'
  rw [Category.comp_id]
  exact congrArg homMk (Edge.ext he.symm)

private theorem undercategoryArrow_src {t : S _⦋0⦌}
    (w : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
    (undercategoryArrow w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t := by
  dsimp only [undercategoryArrow]
  let g := (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm w)).val
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by decide)
  have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ g = SSet.const t :=
    (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm w)).property
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_const, ← h0, Category.assoc, stdSimplex.δ_one_eq_const,
    SSet.const_comp, SSet.yonedaEquiv_const] at h2
  exact h2

private theorem undercategoryArrow_tgt {t : S _⦋0⦌}
    (w : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
    (undercategoryArrow w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialUndercategoryProjection (SSet.const t)).app (op ⦋0⦌) w := by
  dsimp only [undercategoryArrow]
  let g := (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm w)).val
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by decide)
  have h1 : SSet.yonedaEquiv.symm w ≫ simplicialUndercategoryProjection (SSet.const t) =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ g :=
    simplicialUndercategoryProjection_homEquiv (SSet.const t) (SSet.yonedaEquiv.symm w)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← h0, Category.assoc,
    stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h2
  exact h2.symm

/-- Construct an object of `S_{t/}` from an edge `t ⟶ x` in `S`. -/
private noncomputable def undercategoryVertexOfEdge {t x : S _⦋0⦌} (e : Edge t x) :
    (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌ :=
  SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv (SSet.const t) Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge, by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
      rw [h]
      exact e.δ_one_yonedaEquiv_symm.trans (yonedaEquiv_symm_eq_const t)⟩)

private theorem undercategoryArrow_vertexOfEdge {t x : S _⦋0⦌} (e : Edge t x) :
    undercategoryArrow (undercategoryVertexOfEdge e) = SSet.yonedaEquiv.symm e.edge := by
  dsimp only [undercategoryArrow, undercategoryVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem projection_vertexOfEdge {t x : S _⦋0⦌} (e : Edge t x) :
    (simplicialUndercategoryProjection (SSet.const t)).app (op ⦋0⦌)
      (undercategoryVertexOfEdge e) = x := by
  rw [← undercategoryArrow_tgt, undercategoryArrow_vertexOfEdge]
  have h : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      S.δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  exact h.trans (by rw [Equiv.apply_symm_apply]; exact e.tgt_eq)

private theorem exists_pushoutSquare_of_span (hp : AdmitsPushouts S)
    {f g : (Δ[1] : SSet.{u}) ⟶ S}
    (hw : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S, IsPushoutSquare σ ∧
      squareTopEdge σ = f ∧ squareLeftEdge σ = g := by
  let p : (Λ[2, 0] : SSet.{u}) ⟶ S := SSet.horn₂₀.isPushout.desc f g hw
  obtain ⟨q, hq_base, hq_col⟩ := hp p
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S := horn20RightConeIsoSquare.inv ≫ q
  have hσ_po : IsPushoutSquare σ := by
    unfold IsPushoutSquare
    rwa [show horn20RightConeIsoSquare.hom ≫ σ = q from Iso.hom_inv_id_assoc _ _]
  have htop : squareTopEdge σ = f := by
    have h1 : SSet.horn₂₀.ι₀₁ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.{u}.hom = SSet.ι₀ := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    have hsq : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [squareTopEdge, ← hsq, ← h1, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq_base]
    exact SSet.horn₂₀.isPushout.inl_desc f g hw
  have hleft : squareLeftEdge σ = g := by
    have h1 : SSet.horn₂₀.ι₀₂ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.{u}.hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    rw [squareLeftEdge, ← h1, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq_base]
    exact SSet.horn₂₀.isPushout.inr_desc f g hw
  exact ⟨σ, hσ_po, htop, hleft⟩

variable [S.Quasicategory]

/-- Given two objects `u, v` of `S_{t/}` (with `t` final) and an isomorphism
`φ : mk x₁ ≅ mk x₂` between their underlying vertices intertwining their
structure arrows from `t`, their images in `pointedObjects S` are isomorphic. -/
private theorem nonempty_iso_pointed_of_homMk_comp {t x₁ x₂ : S _⦋0⦌} (ht : IsFinal S t)
    {u v : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌}
    {e₁ : Edge t x₁} {e₂ : Edge t x₂}
    (hu : SSet.yonedaEquiv.symm e₁.edge = undercategoryArrow u)
    (hv : SSet.yonedaEquiv.symm e₂.edge = undercategoryArrow v)
    (φ : mk x₁ ≅ mk x₂) (heq : homMk e₁ ≫ φ.hom = homMk e₂) :
    Nonempty (mk ((finalUndercategoryToPointed ht).app (op ⦋0⦌) u) ≅
      mk ((finalUndercategoryToPointed ht).app (op ⦋0⦌) v)) := by
  let : (pointedObjects S : SSet.{u}).Quasicategory := pointedObjects_quasicategory S
  let : ((ihom (Δ[1] : SSet.{u})).obj S).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨eφ, heφ⟩ := exists_edge_mk φ.hom
  have hcomp : homMk e₁ ≫ homMk eφ = homMk e₂ := by rw [heφ, heq]
  obtain ⟨T⟩ := compStruct_of_homMk_comp_eq hcomp
  let m : simplicialJoin (Δ[0] : SSet.{u}) Δ[1] ⟶ S :=
    (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm T.simplex
  have hm : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ m = SSet.const t := by
    dsimp only [m]
    rw [← Category.assoc]
    have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [simplicialJoinStdIso_inl]
      exact (congrArg stdSimplex.map (by decide : _ = _)).trans (stdSimplex.map_comp _ _)
    rw [h0, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, T.d₂,
      e₁.δ_one_yonedaEquiv_symm, yonedaEquiv_symm_eq_const]
  let α : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const t) :=
    (simplicialUndercategoryHomEquiv _ Δ[1]).symm ⟨m, hm⟩
  have hface (i : Fin 2) (j : Fin 3)
      (hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ j)
      (w : (simplicialUndercategory (SSet.const t)) _⦋0⦌)
      (hw : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm T.simplex = undercategoryArrow w) :
      stdSimplex.δ i ≫ α = SSet.yonedaEquiv.symm w := by
    apply (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [m]
    rw [← Category.assoc]
    have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [hj, CategoryTheory.Functor.map_id] at h
    change (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ i)) ≫
      (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
    rw [h, Category.assoc]
    change _ ≫ stdSimplex.δ j ≫ _ = _
    rw [hw, undercategoryArrow, Iso.hom_inv_id_assoc]
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.yonedaEquiv.symm u :=
    hface 1 2 (by decide) u (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, T.d₂, hu])
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.yonedaEquiv.symm v :=
    hface 0 1 (by decide) v (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, T.d₁, hv])
  have hproj : α ≫ simplicialUndercategoryProjection (SSet.const t) =
      SSet.yonedaEquiv.symm eφ.edge := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    dsimp only [m]
    have h0 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
        stdSimplex.δ (0 : Fin 3) := by
      rw [simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [← Category.assoc, h0, stdSimplex.δ_comp_yonedaEquiv_symm, T.d₀]
  let β : (Δ[1] : SSet.{u}) ⟶ (pointedObjects S : SSet.{u}) :=
    α ≫ finalUndercategoryToPointed ht
  have hβι : IsEquivalenceEdge (β ≫ (pointedObjects S).ι) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro k
    rw [← comp_evalAtVertex]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    match i with
    | 0 =>
      have h0 : IsFinal S ((β ≫ (pointedObjects S).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
        PointedGroupEMDefinition.pointedObjects_source_isFinal (β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have h1 : IsFinal S ((β ≫ (pointedObjects S).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
        PointedGroupEMDefinition.pointedObjects_source_isFinal (β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      have hsrc' : S.δ 1 (SSet.yonedaEquiv (β ≫ (pointedObjects S).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S)) =
          (β ≫ (pointedObjects S).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]
      have htgt' : S.δ 0 (SSet.yonedaEquiv (β ≫ (pointedObjects S).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S)) =
          (β ≫ (pointedObjects S).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) S).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]
      obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc' ▸ h0)).isTerminal_homotopyCategory
      obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt' ▸ h1)).isTerminal_homotopyCategory
      exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩
    | 1 =>
      have htgt_eq : β ≫ (pointedObjects S).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S =
          SSet.yonedaEquiv.symm eφ.edge := by
        dsimp only [β]
        rw [Category.assoc, show (pointedObjects S).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) S =
          pointedObjectsTarget S from rfl, finalUndercategoryToPointed_target ht, hproj]
      rw [Category.assoc, htgt_eq]
      exact (EdgeClass.isEquivalenceEdge_edge_iff eφ).2 (heφ.symm ▸ inferInstance)
  let edge_uv : Edge ((finalUndercategoryToPointed ht).app (op ⦋0⦌) u)
      ((finalUndercategoryToPointed ht).app (op ⦋0⦌) v) :=
    Edge.mk (SSet.yonedaEquiv β)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; dsimp only [β]
          rw [← Category.assoc, hsrc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; dsimp only [β]
          rw [← Category.assoc, htgt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  have hmap_iso : IsIso ((mapHomotopyCategory (pointedObjects S).ι).map (homMk edge_uv)) := by
    change IsIso (homMk (edge_uv.map (pointedObjects S).ι))
    refine (EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
    have heq' : SSet.yonedaEquiv.symm (edge_uv.map (pointedObjects S).ι).edge =
        β ≫ (pointedObjects S).ι := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.map_edge, SSet.yonedaEquiv_comp]; rfl
    exact heq'.symm ▸ hβι
  have hff : SimplicialMap.IsFullyFaithful (pointedObjects S).ι := by
    rw [pointedObjects_eq_fullSubcategory S]
    exact isFullyFaithful_fullSubcategory_ι _
  obtain ⟨hι⟩ := hff.ordinary
  have := hι.full
  have := hι.faithful
  have : IsIso (homMk edge_uv) :=
    isIso_of_reflects_iso (homMk edge_uv) (mapHomotopyCategory (pointedObjects S).ι)
  exact ⟨asIso (homMk edge_uv)⟩

/-- A binary ∞-coproduct in `S` gives a binary coproduct in `ho(S)` whose
injections are its two undercategory legs. -/
private theorem nonempty_isColimit_binaryCofan_of_isInfinityColimit {a b : S _⦋0⦌}
    (c : simplicialUndercategory (Sigma.desc
      (fun i : ULift.{u} Bool => (SSet.const (if i.down then b else a) : (Δ[0] : SSet.{u}) ⟶ S))) _⦋0⦌)
    (hc : IsInfinityColimit _ c) :
    let q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ S) :=
      fun i => SSet.const (if i.down then b else a)
    let leg (i : ULift.{u} Bool) := simplicialUndercategoryChange (r := q i) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) i) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    let x := (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) c
    ∃ (e₁ : Edge a x) (e₂ : Edge b x),
      SSet.yonedaEquiv.symm e₁.edge = undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c) ∧
      SSet.yonedaEquiv.symm e₂.edge = undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c) ∧
      Nonempty (IsColimit (BinaryCofan.mk (homMk e₁) (homMk e₂))) := by
  intro q leg x
  let : (simplicialUndercategory (Sigma.desc q)).Quasicategory :=
    quasicategory_simplicialUndercategory (Sigma.desc q)
  have hleg_proj (i : ULift.{u} Bool) :
      (simplicialUndercategoryProjection (q i)).app (op ⦋0⦌) ((leg i).app (op ⦋0⦌) c) = x := by
    change (leg i ≫ simplicialUndercategoryProjection (q i)).app (op ⦋0⦌) c = x
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  let e₁ : Edge a x := Edge.mk (SSet.yonedaEquiv (undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c)))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]; exact undercategoryArrow_src _)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt _).trans (hleg_proj ⟨false⟩))
  let e₂ : Edge b x := Edge.mk (SSet.yonedaEquiv (undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c)))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]; exact undercategoryArrow_src _)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt _).trans (hleg_proj ⟨true⟩))
  refine ⟨e₁, e₂, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, ?_⟩
  obtain ⟨ini⟩ := (SimplicialMap.IsHInitial.of_isInitial hc).isInitial_homotopyCategory
  let E := simplicialUndercategoryCoproductHomEquiv (B := fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) q
  have hfac {Y : SSet.{u}} (z : { w : (Y ⟶ S) × (∀ i, Y ⟶ simplicialUndercategory (q i)) //
      ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 }) (i : ULift.{u} Bool) :
      (E Y).symm z ≫ leg i = z.val.2 i := by
    refine (simplicialUndercategoryCoproductHomEquiv_apply_snd q ((E Y).symm z) i).symm.trans ?_
    exact congrArg (fun w => w.val.2 i) ((E Y).apply_symm_apply z)
  have hfac_fst {Y : SSet.{u}} (z : { w : (Y ⟶ S) × (∀ i, Y ⟶ simplicialUndercategory (q i)) //
      ∀ i, w.2 i ≫ simplicialUndercategoryProjection (q i) = w.1 }) :
      (E Y).symm z ≫ simplicialUndercategoryProjection (Sigma.desc q) = z.val.1 := by
    refine (simplicialUndercategoryCoproductHomEquiv_apply_fst q ((E Y).symm z)).symm.trans ?_
    exact congrArg (fun w => w.val.1) ((E Y).apply_symm_apply z)
  have hex {w : S _⦋0⦌} (f : Edge a w) (g : Edge b w) :
      ∃ k : mk x ⟶ mk w, homMk e₁ ≫ k = homMk f ∧ homMk e₂ ≫ k = homMk g := by
    let legs : ∀ i : ULift.{u} Bool, (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (q i) := by
      rintro ⟨_ | _⟩
      · exact SSet.yonedaEquiv.symm (undercategoryVertexOfEdge f)
      · exact SSet.yonedaEquiv.symm (undercategoryVertexOfEdge g)
    let v : simplicialUndercategory (Sigma.desc q) _⦋0⦌ :=
      SSet.yonedaEquiv ((E Δ[0]).symm ⟨(SSet.const w, legs), by
        rintro ⟨_ | _⟩ <;>
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact projection_vertexOfEdge _⟩)
    obtain ⟨ev, hev⟩ := exists_edge_mk (ini.to (mk v))
    have hleg_v (i : ULift.{u} Bool) :
        (leg i).app (op ⦋0⦌) v = SSet.yonedaEquiv (legs i) := by
      dsimp only [v]
      rw [← SSet.yonedaEquiv_comp, hfac]
    have hcomp_leg (i : ULift.{u} Bool) :
        ∃ T : (Δ[2] : SSet.{u}) ⟶ S,
          stdSimplex.δ 2 ≫ T = undercategoryArrow ((leg i).app (op ⦋0⦌) c) ∧
          stdSimplex.δ 1 ≫ T = undercategoryArrow (SSet.yonedaEquiv (legs i)) ∧
          stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm ev.edge ≫
            simplicialUndercategoryProjection (Sigma.desc q) := by
      obtain ⟨T, h2, h1, h0⟩ := exists_triangle_of_undercategoryEdge (ev.map (leg i))
      refine ⟨T, h2, hleg_v i ▸ h1, ?_⟩
      have hmap : SSet.yonedaEquiv.symm (ev.map (leg i)).edge =
          SSet.yonedaEquiv.symm ev.edge ≫ leg i := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [h0, hmap, Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
    have hproj_v : (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) v = w := by
      dsimp only [v]
      rw [← SSet.yonedaEquiv_comp, hfac_fst, SSet.yonedaEquiv_const]
    let e_ev : Edge x w := Edge.mk (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge ≫
        simplicialUndercategoryProjection (Sigma.desc q)))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ev.δ_one_yonedaEquiv_symm,
        yonedaEquiv_symm_eq_const, SSet.const_comp, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ev.δ_zero_yonedaEquiv_symm,
        yonedaEquiv_symm_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]; exact hproj_v)
    refine ⟨homMk e_ev, ?_, ?_⟩
    · obtain ⟨T, h2, h1, h0⟩ := hcomp_leg ⟨false⟩
      dsimp only [legs] at h1
      rw [Equiv.apply_symm_apply, undercategoryArrow_vertexOfEdge] at h1
      exact SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv T)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h2]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]))
    · obtain ⟨T, h2, h1, h0⟩ := hcomp_leg ⟨true⟩
      dsimp only [legs] at h1
      rw [Equiv.apply_symm_apply, undercategoryArrow_vertexOfEdge] at h1
      exact SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv T)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h2]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]))
  have hu {w : S _⦋0⦌} {m₁ m₂ : mk x ⟶ mk w}
      (h1 : homMk e₁ ≫ m₁ = homMk e₁ ≫ m₂) (h2 : homMk e₂ ≫ m₁ = homMk e₂ ≫ m₂) : m₁ = m₂ := by
    obtain ⟨f, hf⟩ := exists_edge_mk (homMk e₁ ≫ m₁)
    obtain ⟨g, hg⟩ := exists_edge_mk (homMk e₂ ≫ m₁)
    -- Build a lift of any `m : mk x ⟶ mk w` with `e₁ ≫ m = f`, `e₂ ≫ m = g` to a morphism `c ⟶ v`.
    let legs : ∀ i : ULift.{u} Bool, (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (q i) := by
      rintro ⟨_ | _⟩
      · exact SSet.yonedaEquiv.symm (undercategoryVertexOfEdge f)
      · exact SSet.yonedaEquiv.symm (undercategoryVertexOfEdge g)
    let v : simplicialUndercategory (Sigma.desc q) _⦋0⦌ :=
      SSet.yonedaEquiv ((E Δ[0]).symm ⟨(SSet.const w, legs), by
        rintro ⟨_ | _⟩ <;>
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          exact projection_vertexOfEdge _⟩)
    have hproj_v : (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) v = w := by
      dsimp only [v]
      rw [← SSet.yonedaEquiv_comp, hfac_fst, SSet.yonedaEquiv_const]
    have hlift (m : mk x ⟶ mk w) (hm1 : homMk e₁ ≫ m = homMk f) (hm2 : homMk e₂ ≫ m = homMk g) :
        m = (mapHomotopyCategory (simplicialUndercategoryProjection (Sigma.desc q))).map (ini.to (mk v)) ≫
          eqToHom (congrArg mk hproj_v) := by
      obtain ⟨em, rfl⟩ := exists_edge_mk m
      obtain ⟨T₁⟩ := compStruct_of_homMk_comp_eq hm1
      obtain ⟨T₂⟩ := compStruct_of_homMk_comp_eq hm2
      let mk_edge {z : S _⦋0⦌} (ea : Edge z x) (eb : Edge z w)
          (T : Edge.CompStruct ea em eb) :
          (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const z) :=
        (simplicialUndercategoryHomEquiv (SSet.const z) Δ[1]).symm
          ⟨(simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm T.simplex, by
            rw [← Category.assoc]
            have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
              rw [simplicialJoinStdIso_inl]
              exact (congrArg stdSimplex.map (by decide : _ = _)).trans (stdSimplex.map_comp _ _)
            rw [h0, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, T.d₂,
              ea.δ_one_yonedaEquiv_symm, yonedaEquiv_symm_eq_const]⟩
      let α_legs : ∀ i : ULift.{u} Bool, (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (q i) := by
        rintro ⟨_ | _⟩
        · exact mk_edge e₁ f T₁
        · exact mk_edge e₂ g T₂
      let α : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (Sigma.desc q) :=
        (E Δ[1]).symm ⟨(SSet.yonedaEquiv.symm em.edge, α_legs), by
          rintro ⟨_ | _⟩ <;>
          · dsimp only [α_legs, mk_edge]
            rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
              ← Category.assoc]
            have h0 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
                stdSimplex.δ (0 : Fin 3) := by
              rw [simplicialJoinStdIso_inr]
              exact congrArg stdSimplex.map (by decide)
            rw [h0, stdSimplex.δ_comp_yonedaEquiv_symm]
            first | exact congrArg SSet.yonedaEquiv.symm T₁.d₀
                  | exact congrArg SSet.yonedaEquiv.symm T₂.d₀
        ⟩
      have he₁_eq : SSet.yonedaEquiv.symm e₁.edge =
          undercategoryArrow ((leg ⟨false⟩).app (op ⦋0⦌) c) := Equiv.symm_apply_apply _ _
      have he₂_eq : SSet.yonedaEquiv.symm e₂.edge =
          undercategoryArrow ((leg ⟨true⟩).app (op ⦋0⦌) c) := Equiv.symm_apply_apply _ _
      have hcl (i : ULift.{u} Bool) :
          SSet.yonedaEquiv.symm ((leg i).app (op ⦋0⦌) c) = SSet.yonedaEquiv.symm c ≫ leg i := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.yonedaEquiv.symm c := by
        apply (E Δ[0]).injective
        apply Subtype.ext; apply Prod.ext
        · rw [simplicialUndercategoryCoproductHomEquiv_apply_fst,
            simplicialUndercategoryCoproductHomEquiv_apply_fst, Category.assoc, hfac_fst,
            em.δ_one_yonedaEquiv_symm]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        · funext i
          rw [simplicialUndercategoryCoproductHomEquiv_apply_snd,
            simplicialUndercategoryCoproductHomEquiv_apply_snd, Category.assoc, hfac]
          apply (simplicialUndercategoryHomEquiv (q i) Δ[0]).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_naturality]
          rcases i with ⟨_ | _⟩
          · dsimp only [α_legs, mk_edge]
            rw [Equiv.apply_symm_apply, ← Category.assoc]
            have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
            have hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
                SimplexCategory.δ (2 : Fin 3) := by decide
            rw [hj, CategoryTheory.Functor.map_id] at h
            change (simplicialJoinBifunctor.map
              (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
              (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
            rw [h, Category.assoc]
            change _ ≫ stdSimplex.δ (2 : Fin 3) ≫ _ = _
            rw [stdSimplex.δ_comp_yonedaEquiv_symm, T₁.d₂, he₁_eq, undercategoryArrow,
              Iso.hom_inv_id_assoc, hcl ⟨false⟩]
          · dsimp only [α_legs, mk_edge]
            rw [Equiv.apply_symm_apply, ← Category.assoc]
            have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
            have hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
                SimplexCategory.δ (2 : Fin 3) := by decide
            rw [hj, CategoryTheory.Functor.map_id] at h
            change (simplicialJoinBifunctor.map
              (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
              (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
            rw [h, Category.assoc]
            change _ ≫ stdSimplex.δ (2 : Fin 3) ≫ _ = _
            rw [stdSimplex.δ_comp_yonedaEquiv_symm, T₂.d₂, he₂_eq, undercategoryArrow,
              Iso.hom_inv_id_assoc, hcl ⟨true⟩]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.yonedaEquiv.symm v := by
        apply (E Δ[0]).injective
        apply Subtype.ext; apply Prod.ext
        · rw [simplicialUndercategoryCoproductHomEquiv_apply_fst,
            simplicialUndercategoryCoproductHomEquiv_apply_fst, Category.assoc, hfac_fst,
            em.δ_zero_yonedaEquiv_symm, yonedaEquiv_symm_eq_const]
          dsimp only [v]
          rw [Equiv.symm_apply_apply, hfac_fst]
        · funext i
          rw [simplicialUndercategoryCoproductHomEquiv_apply_snd,
            simplicialUndercategoryCoproductHomEquiv_apply_snd, Category.assoc, hfac]
          dsimp only [v]; rw [Equiv.symm_apply_apply, hfac]
          apply (simplicialUndercategoryHomEquiv (q i) Δ[0]).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_naturality]
          rcases i with ⟨_ | _⟩ <;>
          · dsimp only [α_legs, mk_edge, legs, undercategoryVertexOfEdge]
            rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
              ← Category.assoc]
            have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
            have hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
                SimplexCategory.δ (1 : Fin 3) := by decide
            rw [hj, CategoryTheory.Functor.map_id] at h
            change (simplicialJoinBifunctor.map
              (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
              (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
            rw [h, Category.assoc]
            change _ ≫ stdSimplex.δ (1 : Fin 3) ≫ _ = _
            rw [stdSimplex.δ_comp_yonedaEquiv_symm]
            first | rw [T₁.d₁] | rw [T₂.d₁]
      let eα : Edge c v := Edge.mk (SSet.yonedaEquiv α)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply])
      have hini : homMk eα = ini.to (mk v) := ini.hom_ext _ _
      rw [← hini]
      have hproj_α : em.edge =
          (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋1⦌) eα.edge := by
        change em.edge = (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋1⦌)
          (SSet.yonedaEquiv α)
        rw [← SSet.yonedaEquiv_comp, hfac_fst, Equiv.apply_symm_apply]
      exact (map_homMk_comp_eqToHom (simplicialUndercategoryProjection (Sigma.desc q))
        eα hproj_v em hproj_α).symm
    exact (hlift m₁ hf.symm hg.symm).trans
      (hlift m₂ (h1.symm.trans hf.symm) (h2.symm.trans hg.symm)).symm
  have key (T : S.HomotopyCategory) (f : mk a ⟶ T) (g : mk b ⟶ T) :
      ∃ k : mk x ⟶ T, (homMk e₁ ≫ k = f ∧ homMk e₂ ≫ k = g) ∧
        ∀ k', homMk e₁ ≫ k' = f → homMk e₂ ≫ k' = g → k' = k := by
    induction T using SSet.HomotopyCategory.rec with | mk w =>
    obtain ⟨f, rfl⟩ := exists_edge_mk f
    obtain ⟨g, rfl⟩ := exists_edge_mk g
    obtain ⟨k, hk1, hk2⟩ := hex f g
    exact ⟨k, ⟨hk1, hk2⟩, fun k' h1 h2 => hu (h1.trans hk1.symm) (h2.trans hk2.symm)⟩
  choose d hd1 hd2 using fun s : BinaryCofan (mk a) (mk b) => key s.pt s.inl s.inr
  exact ⟨BinaryCofan.isColimitMk d (fun s => (hd1 s).1) (fun s => (hd1 s).2) hd2⟩

/-- Given a pushout square `σ` under an initial object with `σ 10 = a`, `σ 01 = b`,
`σ 11 = c`, and `b = t` final, the object `(c, bottomEdge σ)` in `S_{t/}` maps to
`F(a)` in `pointedObjects S` up to isomorphism. -/
private theorem nonempty_iso_free_of_isPushoutSquare_initial {t a : S _⦋0⦌} (ht : IsFinal S t)
    (hfin : AdmitsFiniteColimits S)
    {F : S ⟶ (pointedObjects S : SSet.{u})}
    (hF : IsQuasicategoryLeftAdjoint F (pointedObjectsTarget S))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S} (hσ : IsPushoutSquare σ)
    (hinit : IsInitial S (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = a)
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = t) :
    let c := σ.app (op ⦋0⦌) (squareShapeVertex 1 1)
    ∃ (e_tc : Edge t c),
      SSet.yonedaEquiv.symm e_tc.edge = squareBottomEdge σ ∧
      Nonempty (mk ((finalUndercategoryToPointed ht).app (op ⦋0⦌) (undercategoryVertexOfEdge e_tc)) ≅
        mk (F.app (op ⦋0⦌) a)) := by
  intro c
  obtain ⟨xa, xb, ac, bc, hsq⟩ := exists_isSquareWithSides σ
  obtain ⟨hcol₁⟩ := nonempty_isColimit_binaryCofan hσ hsq hinit
  let e_ac : Edge a c := Edge.mk ac.edge (ac.src_eq.trans h10) ac.tgt_eq
  let e_tc : Edge t c := Edge.mk bc.edge (bc.src_eq.trans h01) bc.tgt_eq
  have hcol₁' : IsColimit (BinaryCofan.mk (homMk e_ac) (homMk e_tc)) := by
    cases h10; cases h01; exact hcol₁
  -- Choose a binary ∞-coproduct of `a` and `t`.
  let q : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ S) :=
    fun i => SSet.const (if i.down then t else a)
  obtain ⟨u, hu⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp hfin _ (Sigma.desc q)
  obtain ⟨e₁, e₂, _, he₂, ⟨hcol₂⟩⟩ := nonempty_isColimit_binaryCofan_of_isInfinityColimit u hu
  let φ : mk c ≅ mk ((simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) u) :=
    IsColimit.coconePointUniqueUpToIso hcol₁' hcol₂
  have hφ_inr : homMk e_tc ≫ φ.hom = homMk e₂ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcol₁' hcol₂ ⟨WalkingPair.right⟩
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) ⟨true⟩) (𝟙 S)
    (by rw [Category.comp_id, Sigma.ι_comp_desc])
  have hleg_proj : (simplicialUndercategoryProjection (SSet.const t)).app (op ⦋0⦌)
      (leg.app (op ⦋0⦌) u) =
      (simplicialUndercategoryProjection (Sigma.desc q)).app (op ⦋0⦌) u := by
    change (leg ≫ simplicialUndercategoryProjection (q ⟨true⟩)).app (op ⦋0⦌) u = _
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  obtain ⟨iso₁⟩ := nonempty_iso_pointed_of_homMk_comp ht
    (undercategoryArrow_vertexOfEdge e_tc).symm he₂ φ hφ_inr
  obtain ⟨iso₂⟩ := nonempty_iso_leftAdjoint_coproductPointing ht hF a u hu
  exact ⟨e_tc, hsq.right, ⟨iso₁ ≪≫ iso₂.symm⟩⟩

/-- Every pointed object of a quasicategory `S` with a final object and finite
colimits is the pushout of `F(t) ⟶ F(X)` and `F(t) ⟶ 0`, where `F` is the
left adjoint to forgetting the basepoint. -/
private theorem exists_pushout_from_free_pointed {t : S _⦋0⦌} (ht : IsFinal S t)
    (hfin : AdmitsFiniteColimits S)
    {F : S ⟶ (pointedObjects S : SSet.{u})}
    (hF : IsQuasicategoryLeftAdjoint F (pointedObjectsTarget S))
    (y : (pointedObjects S : SSet.{u}) _⦋0⦌) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjects S : SSet.{u}), IsPushoutSquare τ ∧
      Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅ mk (F.app (op ⦋0⦌) t)) ∧
      IsZero (pointedObjects S : SSet.{u}) (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      (∃ X : S _⦋0⦌,
        Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ≅ mk (F.app (op ⦋0⦌) X))) ∧
      Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅ mk y) := by
  let : (pointedObjects S : SSet.{u}).Quasicategory := pointedObjects_quasicategory S
  let U := simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)
  let : U.Quasicategory := quasicategory_simplicialUndercategory _
  let π := simplicialUndercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)
  let j := finalUndercategoryToPointed ht
  have hj_eq : SimplicialMap.IsCategoricalEquivalence j :=
    isCategoricalEquivalence_finalUndercategoryToPointed ht
  have hj_ess := ((SimplicialMap.isGeometricEquivalence_iff j).mp hj_eq).2
  obtain ⟨y'obj, ⟨hy'_iso⟩⟩ := hj_ess.mem_essImage (mk y)
  obtain ⟨y', rfl⟩ : ∃ y' : U _⦋0⦌, mk y' = y'obj :=
    ⟨HomotopyCategory.objEquiv y'obj, rfl⟩
  let X : S _⦋0⦌ := π.app (op ⦋0⦌) y'
  let f : (Δ[1] : SSet.{u}) ⟶ S := undercategoryArrow y'
  have hf_src : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t := undercategoryArrow_src y'
  have hf_tgt : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = X := undercategoryArrow_tgt y'
  obtain ⟨⟨z_init, hinit⟩, hpush⟩ :=
    (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts S).mp hfin
  -- Step 1: form `A = t ⊔ t` as a pushout of `t ← z_init → t`.
  obtain ⟨e₀_edge, he₀_src, he₀_tgt⟩ := ht.exists_hom z_init
  let e₀ : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm e₀_edge
  have he₀_0 : e₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z_init := by
    have h := stdSimplex.yonedaEquiv_δ_comp e₀ (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h.trans (by simpa only [e₀, Equiv.apply_symm_apply] using he₀_src)
  have he₀_1 : e₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
    have h := stdSimplex.yonedaEquiv_δ_comp e₀ (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h.trans (by simpa only [e₀, Equiv.apply_symm_apply] using he₀_tgt)
  obtain ⟨sq₁, hsq₁_po, hsq₁_top, hsq₁_left⟩ :=
    exists_pushoutSquare_of_span hpush (f := e₀) (g := e₀) rfl
  have hsq₁_00 : sq₁.app (op ⦋0⦌) (squareShapeVertex 0 0) = z_init :=
    (ConcreteCategory.congr_hom (congr_app hsq₁_top (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)).trans he₀_0
  have hsq₁_10 : sq₁.app (op ⦋0⦌) (squareShapeVertex 1 0) = t :=
    (ConcreteCategory.congr_hom (congr_app hsq₁_top (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)).trans he₀_1
  have hsq₁_01 : sq₁.app (op ⦋0⦌) (squareShapeVertex 0 1) = t :=
    (ConcreteCategory.congr_hom (congr_app hsq₁_left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)).trans he₀_1
  let A : S _⦋0⦌ := sq₁.app (op ⦋0⦌) (squareShapeVertex 1 1)
  obtain ⟨e_a0, he_a0_arr, ⟨ha₀_iso⟩⟩ :=
    nonempty_iso_free_of_isPushoutSquare_initial ht hfin hF hsq₁_po (hsq₁_00.symm ▸ hinit)
      hsq₁_10 hsq₁_01
  let a₀ : U _⦋0⦌ := undercategoryVertexOfEdge e_a0
  have ha₀_proj : π.app (op ⦋0⦌) a₀ = A := projection_vertexOfEdge e_a0
  have ha₀_arr : undercategoryArrow a₀ = squareBottomEdge sq₁ :=
    (undercategoryArrow_vertexOfEdge e_a0).trans he_a0_arr
  -- Step 2: form `B = A ⊔_t X` via pushout of `A ← t → X`.
  have hw₂ : stdSimplex.δ (1 : Fin 2) ≫ squareRightEdge sq₁ = stdSimplex.δ (1 : Fin 2) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hf_src]
    exact hsq₁_10
  obtain ⟨sq₂, hsq₂_po, hsq₂_top, hsq₂_left⟩ := exists_pushoutSquare_of_span hpush hw₂
  let B : S _⦋0⦌ := sq₂.app (op ⦋0⦌) (squareShapeVertex 1 1)
  obtain ⟨R₁, hR₁l, hR₁r⟩ := exists_rectangle sq₁ ((β_ _ _).hom ≫ sq₂) hsq₂_top.symm
  let O₁ := outerSquareInclusion ≫ R₁
  have hO₁_po : IsPushoutSquare O₁ :=
    (isPushoutSquare_right_iff_outer_of_left R₁ (hR₁l.symm ▸ hsq₁_po)).1
      (hR₁r.symm ▸ (isPushoutSquare_braiding_iff sq₂).2 hsq₂_po)
  have hO₁_00 : O₁.app (op ⦋0⦌) (squareShapeVertex 0 0) = z_init :=
    (congrArg (R₁.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans
      ((congrArg (fun k : _ ⟶ S => k.app (op ⦋0⦌) (squareShapeVertex 0 0)) hR₁l).trans hsq₁_00)
  have hO₁_10 : O₁.app (op ⦋0⦌) (squareShapeVertex 1 0) = X := by
    have h1 : O₁.app (op ⦋0⦌) (squareShapeVertex 1 0) =
        ((β_ _ _).hom ≫ sq₂).app (op ⦋0⦌) (squareShapeVertex 1 0) :=
      (congrArg (R₁.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans
        (congrArg (fun k : _ ⟶ S => k.app (op ⦋0⦌) (squareShapeVertex 1 0)) hR₁r)
    rw [h1]
    exact (ConcreteCategory.congr_hom (congr_app hsq₂_left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)).trans hf_tgt
  have hO₁_01 : O₁.app (op ⦋0⦌) (squareShapeVertex 0 1) = t :=
    (congrArg (R₁.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans
      ((congrArg (fun k : _ ⟶ S => k.app (op ⦋0⦌) (squareShapeVertex 0 1)) hR₁l).trans hsq₁_01)
  have hO₁_11 : O₁.app (op ⦋0⦌) (squareShapeVertex 1 1) = B :=
    (congrArg (R₁.app (op ⦋0⦌)) (Prod.ext rfl rfl)).trans
      (congrArg (fun k : _ ⟶ S => k.app (op ⦋0⦌) (squareShapeVertex 1 1)) hR₁r)
  obtain ⟨e_b0_raw, he_b0_arr, ⟨hb₀_iso⟩⟩ :=
    nonempty_iso_free_of_isPushoutSquare_initial ht hfin hF hO₁_po (hO₁_00.symm ▸ hinit)
      hO₁_10 hO₁_01
  let b₀ : U _⦋0⦌ := undercategoryVertexOfEdge e_b0_raw
  have hb₀_proj : π.app (op ⦋0⦌) b₀ = B := (projection_vertexOfEdge e_b0_raw).trans hO₁_11
  have hb₀_arr : undercategoryArrow b₀ = squareBottomEdge O₁ :=
    (undercategoryArrow_vertexOfEdge e_b0_raw).trans he_b0_arr
  -- Step 3: construct the pushout square `sq₃ : A → t / B → X` by cancellation in `S.op`.
  let id_f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S := fst (Δ[1] : SSet.{u}) Δ[1] ≫ f
  have hid_f_po : IsPushoutSquare id_f := by
    rw [← isPushoutSquare_braiding_iff]
    have hβ : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ id_f = snd (Δ[1] : SSet.{u}) Δ[1] ≫ f := by
      dsimp only [id_f]
      rw [← Category.assoc, CartesianMonoidalCategory.braiding_hom_fst]
    rw [hβ]
    have htop : IsEquivalenceEdge (SSet.ι₀ ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) := by
      have h0 : SSet.ι₀ ≫ snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
      rw [← Category.assoc, h0, SSet.const_comp]
      exact isEquivalenceEdge_const _
    have hbot : IsEquivalenceEdge (SSet.ι₁ ≫ snd (Δ[1] : SSet.{u}) Δ[1] ≫ f) := by
      have h1 : SSet.ι₁ ≫ snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
      rw [← Category.assoc, h1, SSet.const_comp]
      exact isEquivalenceEdge_const _
    exact (isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ htop).2 hbot
  let : S.op.Quasicategory := quasicategory_op
  obtain ⟨fold_e, hfold_src, hfold_tgt⟩ := ht.exists_hom A
  let fold : Edge A t := Edge.mk fold_e hfold_src hfold_tgt
  have hsq₂_10 : sq₂.app (op ⦋0⦌) (squareShapeVertex 1 0) = A :=
    ConcreteCategory.congr_hom (congr_app hsq₂_top (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  have hsq₂_01 : sq₂.app (op ⦋0⦌) (squareShapeVertex 0 1) = X :=
    (ConcreteCategory.congr_hom (congr_app hsq₂_left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)).trans hf_tgt
  have hsq₃_ex : ∃ sq₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S, IsPushoutSquare sq₃ ∧
      sq₃.app (op ⦋0⦌) (squareShapeVertex 0 0) = A ∧
      sq₃.app (op ⦋0⦌) (squareShapeVertex 1 0) = t ∧
      sq₃.app (op ⦋0⦌) (squareShapeVertex 0 1) = B ∧
      sq₃.app (op ⦋0⦌) (squareShapeVertex 1 1) = X ∧
      squareLeftEdge sq₃ = squareRightEdge sq₂ ∧
      squareRightEdge sq₃ = f := by
    let f_edge : Edge t X := Edge.mk (SSet.yonedaEquiv f)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, hf_src])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, hf_tgt])
    let ι₁_edge : Edge t A := Edge.mk (SSet.yonedaEquiv (squareRightEdge sq₁))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; exact hsq₁_10)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)
    let g_edge : Edge A B := Edge.mk (SSet.yonedaEquiv (squareRightEdge sq₂))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; exact hsq₂_10)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)
    let j₁_edge : Edge X B := Edge.mk (SSet.yonedaEquiv (squareBottomEdge sq₂))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; exact hsq₂_01)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl)
    have hop_ed {y z : S _⦋0⦌} (ed : Edge y z) :
        SSet.yonedaEquiv.symm (opEdge ed).edge = oppositeEdge (SSet.yonedaEquiv.symm ed.edge) :=
      SSet.yonedaEquiv.injective rfl
    have hop_inj {g₁ g₂ : (Δ[1] : SSet.{u}) ⟶ S} (h : oppositeEdge g₁ = oppositeEdge g₂) :
        g₁ = g₂ :=
      SSet.opEquivalence.fullyFaithfulFunctor.map_injective
        ((Iso.cancel_iso_inv_left (SSet.stdSimplex.opIso ⦋1⦌) _ _).1 h)
    have hop_left (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S) :
        squareLeftEdge (oppositeSquare σ) = oppositeEdge (squareBottomEdge σ) :=
      SSet.yonedaEquiv.injective rfl
    have hop_bot (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S) :
        squareBottomEdge (oppositeSquare σ) = oppositeEdge (squareLeftEdge σ) :=
      SSet.yonedaEquiv.injective rfl
    have hid_top : squareTopEdge id_f = f := by
      rw [squareTopEdge]; dsimp only [id_f]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hid_bot : squareBottomEdge id_f = f := by
      rw [squareBottomEdge]; dsimp only [id_f]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hconst_id (z : S _⦋0⦌) :
        (SSet.const z : (Δ[1] : SSet.{u}) ⟶ S) = SSet.yonedaEquiv.symm (Edge.id z).edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hφ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op z) hφ
    have hf_eq : SSet.yonedaEquiv.symm f_edge.edge = f := Equiv.symm_apply_apply _ _
    have hι₁_eq : SSet.yonedaEquiv.symm ι₁_edge.edge = squareRightEdge sq₁ :=
      Equiv.symm_apply_apply _ _
    have hg_eq : SSet.yonedaEquiv.symm g_edge.edge = squareRightEdge sq₂ :=
      Equiv.symm_apply_apply _ _
    have hj₁_eq : SSet.yonedaEquiv.symm j₁_edge.edge = squareBottomEdge sq₂ :=
      Equiv.symm_apply_apply _ _
    have hid_left : squareLeftEdge id_f = SSet.yonedaEquiv.symm (Edge.id t).edge := by
      rw [squareLeftEdge]; dsimp only [id_f]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, hf_src]
      exact hconst_id t
    have hid_right : squareRightEdge id_f = SSet.yonedaEquiv.symm (Edge.id X).edge := by
      rw [squareRightEdge]; dsimp only [id_f]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, hf_tgt]
      exact hconst_id X
    have hO_sides : IsSquareWithSides (oppositeSquare id_f)
        (opEdge (Edge.id X)) (opEdge f_edge) (opEdge f_edge) (opEdge (Edge.id t)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hop_ed _).trans (by rw [← hid_right, ← squareTopEdge_oppositeSquare]; rfl)
      · exact (hop_ed _).trans (by rw [hf_eq, ← hid_bot, ← hop_left]; rfl)
      · exact (hop_ed _).trans (by rw [hf_eq, ← hid_top, ← squareRightEdge_oppositeSquare]; rfl)
      · exact (hop_ed _).trans (by rw [← hid_left, ← hop_bot]; rfl)
    let sq₂' := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ sq₂
    have hR_sides : IsSquareWithSides (oppositeSquare sq₂')
        (opEdge j₁_edge) (opEdge g_edge) (opEdge f_edge) (opEdge ι₁_edge) := by
      have ht' : squareTopEdge sq₂' = f := by
        rw [squareTopEdge]; dsimp only [sq₂']
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
        exact hsq₂_left
      have hl' : squareLeftEdge sq₂' = squareRightEdge sq₁ := by
        rw [squareLeftEdge]; dsimp only [sq₂']
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
        exact hsq₂_top
      have hr' : squareRightEdge sq₂' = squareBottomEdge sq₂ := by
        rw [squareRightEdge]; dsimp only [sq₂']
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]; rfl
      have hb' : squareBottomEdge sq₂' = squareRightEdge sq₂ := by
        rw [squareBottomEdge]; dsimp only [sq₂']
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hop_ed _).trans (by rw [hj₁_eq, ← hr', ← squareTopEdge_oppositeSquare]; rfl)
      · exact (hop_ed _).trans (by rw [hg_eq, ← hb', ← hop_left]; rfl)
      · exact (hop_ed _).trans (by rw [hf_eq, ← ht', ← squareRightEdge_oppositeSquare]; rfl)
      · exact (hop_ed _).trans (by rw [hι₁_eq, ← hl', ← hop_bot]; rfl)
    have hcomp_op : homMk (opEdge fold) ≫ homMk (opEdge ι₁_edge) = homMk (opEdge (Edge.id t)) := by
      have ht_init : IsInitial S.op (opObjEquiv.symm t) := (isFinal_iff_isInitial_op t).1 ht
      obtain ⟨ini⟩ := (SimplicialMap.IsHInitial.of_isInitial ht_init).isInitial_homotopyCategory
      exact ini.hom_ext _ _
    obtain ⟨P_op, hP_r, hP_o, hP_pb, hP_top, hP_right⟩ :=
      exists_prism_of_isPullbackSquare hO_sides hR_sides
        ((isPullbackSquare_oppositeSquare_iff sq₂').2 ((isPushoutSquare_braiding_iff sq₂).2 hsq₂_po))
        hcomp_op
    have hL_pb : IsPullbackSquare (leftSquareInclusion ≫ P_op) :=
      hP_pb.2 ((isPullbackSquare_oppositeSquare_iff id_f).2 hid_f_po)
    obtain ⟨sq₃_raw, hsq₃_op⟩ := oppositeSquare_surjective (leftSquareInclusion ≫ P_op)
    have hsq₃_raw_po : IsPushoutSquare sq₃_raw :=
      (isPullbackSquare_oppositeSquare_iff sq₃_raw).1 (hsq₃_op.symm ▸ hL_pb)
    let sq₃ := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ sq₃_raw
    have hsq₃_po : IsPushoutSquare sq₃ := (isPushoutSquare_braiding_iff sq₃_raw).2 hsq₃_raw_po
    have hsq₃_left : squareLeftEdge sq₃ = squareRightEdge sq₂ := by
      have hswap : squareLeftEdge sq₃ = squareTopEdge sq₃_raw := by
        rw [squareLeftEdge]; dsimp only [sq₃]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]; rfl
      rw [hswap]
      apply hop_inj
      rw [← squareRightEdge_oppositeSquare, hsq₃_op]
      exact hP_top.trans ((hop_ed g_edge).trans (congrArg oppositeEdge hg_eq))
    have hsq₃_right : squareRightEdge sq₃ = f := by
      have hswap : squareRightEdge sq₃ = squareBottomEdge sq₃_raw := by
        rw [squareRightEdge]; dsimp only [sq₃]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]; rfl
      rw [hswap]
      apply hop_inj
      rw [← hop_left, hsq₃_op]
      have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ leftSquareInclusion ≫ P_op =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ outerSquareInclusion ≫ P_op := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      exact h1.trans (by rw [hP_o]; exact (hop_left id_f).trans (congrArg oppositeEdge hid_bot))
    refine ⟨sq₃, hsq₃_po, ?_, ?_, ?_, ?_, hsq₃_left, hsq₃_right⟩
    · exact (ConcreteCategory.congr_hom (congr_app hsq₃_left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)).trans hsq₂_10
    · exact (ConcreteCategory.congr_hom (congr_app hsq₃_right (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)).trans hf_src
    · exact ConcreteCategory.congr_hom (congr_app hsq₃_left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    · exact (ConcreteCategory.congr_hom (congr_app hsq₃_right (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)).trans hf_tgt
  obtain ⟨sq₃, hsq₃_po, hsq₃_00, hsq₃_10, hsq₃_01, hsq₃_11, hsq₃_left, hsq₃_right⟩ := hsq₃_ex
  -- Step 4: lift `sq₃` along the left fibration `π : U ⟶ S` in two steps:
  -- first the top edge from `a₀`, then the whole square from the top edge.
  have hπ_lf : LeanFormalizations.Quasicategories.leftFibrations π :=
    (isLeftFibration_iff_leftFibrations π).mp (isLeftFibration_simplicialUndercategoryProjection _)
  have htop_comm : CommSq (SSet.const (X := (Δ[0] : SSet.{u})) a₀)
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))
      π (squareTopEdge sq₃) := ⟨by
    rw [SSet.const_comp, SSet.const_comp, ha₀_proj]
    change SSet.const (X := (Δ[0] : SSet.{u})) A =
      SSet.const (sq₃.app (op ⦋0⦌) (squareShapeVertex 0 0))
    rw [hsq₃_00]
  ⟩
  obtain ⟨e_top, he_top_0, he_top_π⟩ :=
    ((leftAnodyneExtensions_initialVertex 1 π hπ_lf).sq_hasLift htop_comm).exists_lift
  have hsq_comm : CommSq e_top (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) π sq₃ := ⟨by
    rw [he_top_π]
    have hι : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [squareTopEdge, hι]⟩
  obtain ⟨sq₃', hsq₃'_top, hsq₃'_π⟩ :=
    ((leftAnodyneExtensions_initialCylinderEndpoint (Δ[1] : SSet.{u}) π hπ_lf).sq_hasLift hsq_comm).exists_lift
  have hv00 : sq₃'.app (op ⦋0⦌) (squareShapeVertex 0 0) = a₀ := by
    have h1 := ConcreteCategory.congr_hom (congr_app hsq₃'_top (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    have h2 : e_top.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a₀ := by
      have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact stdSimplex.obj₀Equiv.injective rfl
      have h := congrArg SSet.yonedaEquiv he_top_0
      rw [h0, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      exact h
    exact h1.trans h2
  have hv_proj (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      π.app (op ⦋0⦌) (sq₃'.app (op ⦋0⦌) v) = sq₃.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (congr_app hsq₃'_π (op ⦋0⦌)) v
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjects S : SSet.{u}) := sq₃' ≫ j
  have hτ_po : IsPushoutSquare τ := by
    apply (isPushoutSquare_iff_pointedObjectsTarget ⟨t, ht⟩ τ).2
    dsimp only [τ, j]
    rw [Category.assoc, finalUndercategoryToPointed_target ht]
    exact hsq₃'_π.symm ▸ hsq₃_po
  have hτ_00 : Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅ mk (F.app (op ⦋0⦌) t)) := by
    change Nonempty (mk (j.app (op ⦋0⦌) (sq₃'.app (op ⦋0⦌) (squareShapeVertex 0 0))) ≅ _)
    rw [hv00]
    exact ⟨ha₀_iso⟩
  have hτ_10 : IsZero (pointedObjects S : SSet.{u}) (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
    obtain ⟨z₀, hz₀⟩ := exists_isZeroObject_pointedObjects ⟨t, ht⟩
    apply isZero_of_isFinal hz₀
    apply (isFinal_pointedObjects_iff _).2
    change IsFinal S ((τ ≫ pointedObjectsTarget S).app (op ⦋0⦌) (squareShapeVertex 1 0))
    have hproj10 : (τ ≫ pointedObjectsTarget S).app (op ⦋0⦌) (squareShapeVertex 1 0) = t := by
      dsimp only [τ, j]
      rw [Category.assoc, finalUndercategoryToPointed_target ht, hsq₃'_π]
      exact hsq₃_10
    exact hproj10.symm ▸ ht
  -- `j (sq₃' 01)` is isomorphic to `j b₀`.
  have h01_iso : Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ≅ mk (j.app (op ⦋0⦌) b₀)) := by
    let eL : Edge a₀ (sq₃'.app (op ⦋0⦌) (squareShapeVertex 0 1)) :=
      Edge.mk (SSet.yonedaEquiv (squareLeftEdge sq₃'))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact hv00)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl)
    obtain ⟨T₁, hT₁_2, hT₁_1, hT₁_0⟩ := exists_triangle_of_undercategoryEdge eL
    have hT₁_0' : stdSimplex.δ (0 : Fin 3) ≫ T₁ = squareRightEdge sq₂ := by
      rw [hT₁_0]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (squareLeftEdge sq₃')) ≫ π = _
      rw [Equiv.symm_apply_apply, squareLeftEdge, Category.assoc, hsq₃'_π]
      exact hsq₃_left
    let T₂ : (Δ[2] : SSet.{u}) ⟶ S := SSet.ι₁ ≫ R₁
    have hT₂_2 : stdSimplex.δ (2 : Fin 3) ≫ T₂ = squareBottomEdge sq₁ := by
      dsimp only [T₂]
      have h : stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ leftSquareInclusion.{u} := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftSquareInclusion, SSet.ι₁]
      rw [← Category.assoc, h, Category.assoc, hR₁l]; rfl
    have hT₂_1 : stdSimplex.δ (1 : Fin 3) ≫ T₂ = squareBottomEdge O₁ := by
      dsimp only [T₂, O₁]
      have h : stdSimplex.δ (1 : Fin 3) ≫ SSet.ι₁ =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ outerSquareInclusion.{u} := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [outerSquareInclusion, SSet.ι₁]
      rw [← Category.assoc, h, Category.assoc]; rfl
    have hT₂_0 : stdSimplex.δ (0 : Fin 3) ≫ T₂ = squareRightEdge sq₂ := by
      dsimp only [T₂]
      have h : stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₁ =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ rightSquareInclusion.{u} := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [rightSquareInclusion, SSet.ι₁]
      rw [← Category.assoc, h, Category.assoc, hR₁r]; rfl
    have hproj01 : π.app (op ⦋0⦌) (sq₃'.app (op ⦋0⦌) (squareShapeVertex 0 1)) = B :=
      (hv_proj (squareShapeVertex 0 1)).trans hsq₃_01
    let e_v01 : Edge t B :=
      Edge.mk (SSet.yonedaEquiv (undercategoryArrow (sq₃'.app (op ⦋0⦌) (squareShapeVertex 0 1))))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact undercategoryArrow_src _)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt _).trans hproj01)
    let e_b0 : Edge t B :=
      Edge.mk (SSet.yonedaEquiv (undercategoryArrow b₀))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact undercategoryArrow_src b₀)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt b₀).trans hb₀_proj)
    let e_g : Edge A B :=
      Edge.mk (SSet.yonedaEquiv (squareRightEdge sq₂))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact hsq₂_10)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl)
    have h1_comp : homMk e_a0 ≫ homMk e_g = homMk e_v01 :=
      SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv T₁)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₁_2, ha₀_arr, ← he_a0_arr,
            Equiv.apply_symm_apply])
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₁_0']; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₁_1]; rfl))
    have h2_comp : homMk e_a0 ≫ homMk e_g = homMk e_b0 :=
      SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv T₂)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₂_2, ← he_a0_arr, Equiv.apply_symm_apply])
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₂_0]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₂_1, ← hb₀_arr]; rfl))
    exact nonempty_iso_pointed_of_homMk_comp ht (e₁ := e_v01) (e₂ := e_b0)
      (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact h1_comp.symm.trans h2_comp)
  -- `j (sq₃' 11)` is isomorphic to `j y'`.
  have h11_iso : Nonempty (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅ mk (j.app (op ⦋0⦌) y')) := by
    let eR : Edge (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 0))
        (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
      Edge.mk (SSet.yonedaEquiv (squareRightEdge sq₃'))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl)
    obtain ⟨T₃, hT₃_2, hT₃_1, hT₃_0⟩ := exists_triangle_of_undercategoryEdge eR
    have hT₃_0' : stdSimplex.δ (0 : Fin 3) ≫ T₃ = f := by
      rw [hT₃_0]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (squareRightEdge sq₃')) ≫ π = _
      rw [Equiv.symm_apply_apply, squareRightEdge, Category.assoc, hsq₃'_π]
      exact hsq₃_right
    have hproj10 : π.app (op ⦋0⦌) (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 0)) = t :=
      (hv_proj (squareShapeVertex 1 0)).trans hsq₃_10
    have hproj11 : π.app (op ⦋0⦌) (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 1)) = X :=
      (hv_proj (squareShapeVertex 1 1)).trans hsq₃_11
    let e_10 : Edge t t :=
      Edge.mk (SSet.yonedaEquiv (undercategoryArrow (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 0))))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact undercategoryArrow_src _)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt _).trans hproj10)
    let e_11 : Edge t X :=
      Edge.mk (SSet.yonedaEquiv (undercategoryArrow (sq₃'.app (op ⦋0⦌) (squareShapeVertex 1 1))))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact undercategoryArrow_src _)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]; exact (undercategoryArrow_tgt _).trans hproj11)
    let e_y' : Edge t X :=
      Edge.mk (SSet.yonedaEquiv f)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const, hf_src])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const, hf_tgt])
    have he10_id : homMk e_10 = 𝟙 (mk t) := by
      obtain ⟨term⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
      exact term.hom_ext _ _
    have hcomp : homMk e_11 = homMk e_y' := by
      have h3 : homMk e_10 ≫ homMk e_y' = homMk e_11 :=
        SSet.HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (SSet.yonedaEquiv T₃)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₃_2]; rfl)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₃_0']; rfl)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT₃_1]; rfl))
      rw [he10_id, Category.id_comp] at h3
      exact h3.symm
    exact nonempty_iso_pointed_of_homMk_comp ht (e₁ := e_11) (e₂ := e_y')
      (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact hcomp)
  obtain ⟨iso01⟩ := h01_iso
  obtain ⟨iso11⟩ := h11_iso
  refine ⟨τ, hτ_po, hτ_00, hτ_10, ⟨X, ⟨iso01 ≪≫ hb₀_iso⟩⟩, ⟨iso11 ≪≫ hy'_iso⟩⟩

private theorem horn20_vertex_cases (w : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) w = squareShapeVertex 0 0 ∨
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) w = squareShapeVertex 1 0 ∨
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) w = squareShapeVertex 0 1 := by
  let v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
    (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w
  have hv_ne : v ≠ squareShapeVertex 1 1 := by
    intro hv
    have h1 := ConcreteCategory.congr_hom
      (congr_app horn20RightConeIsoSquare_hom_inl.{u} (op ⦋0⦌)) w
    have h2 : (squareIsoNerve.{u}.hom.app (op ⦋0⦌) v).obj 0 =
        (squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex 1 1)).obj 0 :=
      congrArg (fun x => (squareIsoNerve.{u}.hom.app (op ⦋0⦌) x).obj 0) hv
    have h3 : (((horn20IsoNerveSpan.{u}.hom.app (op ⦋0⦌) w).obj 0).down).val = (1, 1) :=
      congrArg ULift.down ((congrArg (fun x => x.obj 0) h1).symm.trans h2)
    exact (((horn20IsoNerveSpan.{u}.hom.app (op ⦋0⦌) w).obj 0).down).property h3
  obtain ⟨i, j, hv⟩ : ∃ i j : Fin 2, v = squareShapeVertex i j :=
    ⟨stdSimplex.obj₀Equiv v.1, stdSimplex.obj₀Equiv v.2,
      Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
  change v = _ ∨ v = _ ∨ v = _
  rw [hv] at hv_ne ⊢
  fin_cases i <;> fin_cases j
  · exact .inl rfl
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  · exact (hv_ne rfl).elim

/-- **Induction on pointed finite spaces.** Every equivalence-invariant property
of pointed finite spaces that holds for zero objects and pointed zero-spheres
and is closed under pushouts holds for all pointed finite spaces. -/
theorem forall_pointedFiniteSpaces_of_pushouts
    (Q : ObjectProperty (pointedFiniteSpaces.{u} : SSet.{u+1}).HomotopyCategory)
    [Q.IsClosedUnderIsomorphisms]
    (hzero : ∀ x, IsZero (pointedFiniteSpaces.{u} : SSet.{u+1}) x → Q (mk x))
    (hsphere : ∀ z, IsZeroSphere z → Q (mk z))
    (hpush : StableUnderColimitsOfShape Q (Λ[2, 0] : SSet.{u+1})) :
    ∀ x, Q x := by
  let S : SSet.{u+1} := finiteSpaces.{u}
  let P : SSet.{u+1} := pointedFiniteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  have hQ_fin : ∀ K : SSet.{u+1}, K.Finite → StableUnderColimitsOfShape Q K := fun K hK =>
    stableUnderColimitsOfShape_of_finite admitsFiniteColimits_pointedFiniteSpaces Q
      (fun e hx => Q.prop_of_iso e hx)
      (fun x hx => hzero x (isZero_of_isInitial isPointed_pointedFiniteSpaces hx))
      hpush K
  obtain ⟨F, hF⟩ := exists_leftAdjoint_pointedObjectsTarget
    exists_isFinal_finiteSpaces admitsFiniteColimits_finiteSpaces
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hpt : IsFinal S pt := isFinal_finiteSpaces_pt
  let QS : ObjectProperty
      (fullSubcategory _ (colimitClosure (fun K : SSet.{u+1} => K.Finite) onePointSpaceVertex) :
        SSet.{u+1}).HomotopyCategory :=
    fun X => Q ((mapHomotopyCategory F).obj X)
  have : QS.IsClosedUnderIsomorphisms :=
    ⟨fun e hx => Q.prop_of_iso ((mapHomotopyCategory F).mapIso e) hx⟩
  have hQS_pt : ∀ a : (Δ[0] : SSet.{u+1}) _⦋0⦌,
      QS (mk ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌) a)) := by
    intro a
    obtain rfl : a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    apply hsphere
    have key (f : ULift.{u+1} Bool → S _⦋0⦌) (hf : f = fun _ => pt)
        (c' : simplicialUndercategory
          (Sigma.desc fun i => (SSet.const (f i) : (Δ[0] : SSet.{u+1}) ⟶ S)) _⦋0⦌)
        (hc' : IsInfinityColimit _ c')
        (hiso : Nonempty (mk (F.app (op ⦋0⦌) pt) ≅
          mk ((simplicialUndercategoryChange (r := (SSet.const (f ⟨true⟩) : (Δ[0] : SSet.{u+1}) ⟶ S))
            (Sigma.desc fun i => (SSet.const (f i) : (Δ[0] : SSet.{u+1}) ⟶ S))
            (Sigma.ι (fun _ : ULift.{u+1} Bool => (Δ[0] : SSet.{u+1})) ⟨true⟩)
            (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc]) ≫
            finalUndercategoryToPointed (show IsFinal S (f ⟨true⟩) from hf.symm ▸ hpt)).app
              (op ⦋0⦌) c'))) :
        IsZeroSphere (F.app (op ⦋0⦌) pt) := by
      subst hf
      exact ⟨hpt, c', hc', hiso⟩
    let f : ULift.{u+1} Bool → S _⦋0⦌ := fun i => if i.down then pt else pt
    have hf : f = fun _ => pt := by funext i; simp [f]
    obtain ⟨c, hc⟩ :=
      (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp admitsFiniteColimits_finiteSpaces _
        (Sigma.desc fun i => (SSet.const (f i) : (Δ[0] : SSet.{u+1}) ⟶ S))
    exact key f hf c hc (nonempty_iso_leftAdjoint_coproductPointing hpt hF pt c hc)
  have hQS_col : ∀ K : SSet.{u+1}, K.Finite → StableUnderColimitsOfShape QS K := by
    intro K hK
    refine stableUnderColimitsOfShape_iff.2 fun q hq hbase => ?_
    have hqF : IsColimitDiagram (q ≫ F) := hF.isColimitDiagram_comp q hq
    have hres := stableUnderColimitsOfShape_iff.1 (hQ_fin K hK) (q ≫ F) hqF fun k => hbase k
    have hpt_eq : colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) := by
      let q' : simplicialJoin K (Δ[0] : SSet.{u+1}) ⟶ S := q
      exact SSet.yonedaEquiv_comp (simplicialJoinInr K (Δ[0] : SSet.{u+1}) ≫ q') F
    change Q (mk (F.app (op ⦋0⦌) (colimitConeApex q)))
    exact hpt_eq ▸ hres
  have hQF : ∀ X : S _⦋0⦌, Q (mk (F.app (op ⦋0⦌) X)) := fun X =>
    isColimitGenerated_toColimitClosure (𝒦 := fun K => K.Finite) onePointSpaceVertex
      QS hQS_pt hQS_col (mk X)
  intro yobj
  induction yobj using SSet.HomotopyCategory.rec with | mk y =>
  obtain ⟨τ, hτ_po, ⟨h00⟩, h10, ⟨X, ⟨h01⟩⟩, ⟨h11⟩⟩ :=
    exists_pushout_from_free_pointed hpt admitsFiniteColimits_finiteSpaces hF y
  have hcol := stableUnderColimitsOfShape_iff.1 hpush (horn20RightConeIsoSquare.hom ≫ τ) hτ_po
    fun w => by
      change Q (mk (τ.app (op ⦋0⦌)
        ((simplicialJoinInl (Λ[2, 0] : SSet.{u+1}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
          (op ⦋0⦌) w)))
      rcases horn20_vertex_cases w with hv | hv | hv
      · exact hv.symm ▸ Q.prop_of_iso h00.symm (hQF pt)
      · exact hv.symm ▸ hzero _ h10
      · exact hv.symm ▸ Q.prop_of_iso h01.symm (hQF X)
  have hkey := colimitConeApex_horn20 τ
  exact Q.prop_of_iso h11 (hkey ▸ hcol)

end PointedGeneration

end HigherAlgebra.FiniteSpaces
