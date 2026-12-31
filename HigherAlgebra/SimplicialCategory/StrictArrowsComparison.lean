module

public import HigherAlgebra.SimplicialCategory.FibrantArrows
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherAlgebra.Quasicategories.ArrowMappingSpaces
import HigherAlgebra.Quasicategories.ConstantArrows
import HigherToposTheory.Chapter1.FibrantSimplicialCategories
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.StrictPushoutSquares
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
-- `spanInclusion_cases` is private.
import all HigherAlgebra.Limits.SquareMaps
-- The definition of `constantNerveEdge` is not exposed.
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
-- `geometric_rightMappingSpaceMap_of_colimit` is private.
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors

/-!
# Arrows of a simplicial category and arrows of its nerve

Let `B` be a simplicial category whose mapping spaces are Kan complexes. We compare the coherent
nerve of the simplicial category of fibrant arrows of `B` with the arrows of the coherent nerve
of `B`. The functor `FibrantArrow.toArrows` is a categorical equivalence under the following
conditions (`FibrantArrow.categoricalEquivalences_toArrows`).

* There is an object `e` with trivial mapping spaces to all objects, and composition with a map out
  of `e` is a Kan fibration of mapping spaces.
* The coherent nerve of `B` has pushouts.
* Every arrow of the coherent nerve is equivalent to a fibrant arrow.

The theorem is conditional: nothing here says which simplicial categories satisfy these conditions.
The intended example is the simplicial category of small ∞-categories.

The proof uses that a fibrant arrow `G : X ⟶ Y` is the pushout of `e ⟶ Y` and `𝟙 X` along `e ⟶ X`.
So it is enough to compare the mapping spaces out of identities and out of arrows with source `e`.
-/

public section

open CategoryTheory HomotopicalAlgebra EnrichedCategory Limits MonoidalCategory
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace rightMappingSpace_kanComplex
open SSet MonoidalClosed Opposite
open LeanFormalizations.Quasicategories (rightMappingSpaceMap rightMappingSpace_kanComplex
  HasSimplicialHomotopyInverse IsInitial isIso_toKanHomotopyCategory_map_iff_of_kan
  toKanHomotopyCategory kanFibration_pullback_snd rightMappingSpaceMap_comp
  hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap)
open HigherAlgebra.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.SimplicialCategory.FibrantArrow

variable {B : SmallSimplicialCategory.{u}}

/-- An equivalence on mapping spaces cancels on the right. -/
private theorem equivalence_of_comp {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    [Z.Quasicategory] {f : X ⟶ Y} {g : Y ⟶ Z} {x y : X _⦋0⦌}
    (h : HasSimplicialHomotopyInverse (rightMappingSpaceMap (f ≫ g) x y))
    (hg : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  have (a b : X _⦋0⦌) := rightMappingSpace_kanComplex a b
  have (a b : Y _⦋0⦌) := rightMappingSpace_kanComplex a b
  have (a b : Z _⦋0⦌) := rightMappingSpace_kanComplex a b
  rw [rightMappingSpaceMap_comp] at h
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h hg ⊢
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (rightMappingSpaceMap g _ _))

/-- The mapping spaces between fibrant arrows are Kan complexes. -/
theorem kanComplex_hom (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (G G' : FibrantArrow B) :
    (Hom G G').KanComplex := by
  have : Fibration (eHomWhiskerLeft SSet.{u} G.src G'.hom) := G'.mem_fibrations G.src
  have : Fibration (homTgt G G') := kanFibration_pullback_snd _ _
  have : IsFibrant (G.tgt ⟶[SSet.{u}] G'.tgt) := hB G.tgt G'.tgt
  exact isFibrant_of_fibration (homTgt G G')

/-- The identity of an object as an arrow. -/
def idArrow (X : ForgetEnrichment SSet.{u} B) : FibrantArrow B where
  src := X
  tgt := X
  hom := 𝟙 X
  mem_fibrations Y := by rw [eHomWhiskerLeft_id]; infer_instance

private theorem isIso_homSrc (X : ForgetEnrichment SSet.{u} B) (G : FibrantArrow B) :
    IsIso (homSrc (idArrow X) G) := by
  have : IsIso (eHomWhiskerRight SSet.{u} (idArrow X).hom G.tgt) := by
    change IsIso (eHomWhiskerRight SSet.{u} (𝟙 X) G.tgt)
    rw [eHomWhiskerRight_id]; infer_instance
  infer_instance

/-- The arrow from an initial object. -/
def initArrow {e : ForgetEnrichment SSet.{u} B}
    (he : ∀ {X Y : ForgetEnrichment SSet.{u} B} (i : e ⟶ Y),
      Fibration (eHomWhiskerLeft SSet.{u} X i))
    {X : ForgetEnrichment SSet.{u} B} (i : e ⟶ X) : FibrantArrow B where
  src := e
  tgt := X
  hom := i
  mem_fibrations _ := he i

private theorem isIso_homTgt {e : ForgetEnrichment SSet.{u} B}
    (he : ∀ {X Y : ForgetEnrichment SSet.{u} B} (i : e ⟶ Y),
      Fibration (eHomWhiskerLeft SSet.{u} X i))
    (he' : ∀ X : ForgetEnrichment SSet.{u} B, Nonempty (IsTerminal (e ⟶[SSet.{u}] X)))
    {X : ForgetEnrichment SSet.{u} B} (i : e ⟶ X) (G : FibrantArrow B) :
    IsIso (homTgt (initArrow he i) G) := by
  have : IsIso (eHomWhiskerLeft SSet.{u} (initArrow he i).src G.hom) :=
    isIso_of_isTerminal (he' _).some (he' _).some _
  infer_instance

variable (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)

include hB in
private theorem equivalence_nerve_map {C : SmallSimplicialCategory.{u}}
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (Φ : C ⟶ B) (x y : C) [h : IsIso (Φ.map x y)] :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (simplicialNerveFunctor.map Φ)
      ((coherentNerveVertexEquiv C).symm x) ((coherentNerveVertexEquiv C).symm y)) := by
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant C hC
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    ((geometric_enrichedMap_iff_rightMappingSpaceMap hC hB Φ x y).1
      (MorphismProperty.of_isIso _ _))

/-- The coherent nerve of the simplicial category of arrows is a quasicategory. -/
theorem quasicategory_nerve (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) :
    (simplicialNerveFunctor.obj (category B)).Quasicategory :=
  simplicialNerve_quasicategory_of_isFibrant _ fun G G' ↦ kanComplex_hom hB G G'

/-- An object `e` with trivial mapping spaces to all objects is an initial object of the nerve. -/
theorem isInitial_coherentNerve (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) {e : B}
    (he : ∀ X : B, Nonempty (IsTerminal (e ⟶[SSet.{u}] X))) :
    IsInitial (simplicialNerveFunctor.obj B) ((coherentNerveVertexEquiv B).symm e) := by
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  rw [LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace]
  intro y
  let x := (coherentNerveVertexEquiv B).symm e
  let M := coherentNerveVertexEquiv B x ⟶[SSet.{u}] coherentNerveVertexEquiv B y
  have : M.KanComplex := hB _ _
  have := rightMappingSpace_kanComplex x y
  have hM : IsTerminal M :=
    (congrArg (fun z : B ↦ Nonempty (IsTerminal (z ⟶[SSet.{u}] coherentNerveVertexEquiv B y)))
      (Equiv.apply_symm_apply (coherentNerveVertexEquiv B) e)).mpr (he _) |>.some
  have h₀ : IsWeaklyContractible M := by
    have : IsIso (stdSimplex.isTerminalObj₀.from M) :=
      isIso_of_isTerminal hM stdSimplex.isTerminalObj₀ _
    rw [IsWeaklyContractible]
    exact MorphismProperty.of_isIso _ _
  have h₁ := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (CoherentNerve.hasSimplicialHomotopyInverse_homToMappingSpace x y))).1 h₀
  rwa [IsWeaklyContractible, simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations,
    trivialKanFibrations, ← SSet.rlp_monomorphisms] at h₁

private theorem equivalence_idArrow (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (X : ForgetEnrichment SSet.{u} B) (G : FibrantArrow B) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (toArrows B) (vertex B (idArrow X)) (vertex B G)) := by
  have := quasicategory_nerve hB
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  have := quasicategory_ihom (Δ[1] : SSet.{u}) (simplicialNerveFunctor.obj B)
  refine equivalence_of_comp (g := evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _) ?_ ?_
  · rw [toArrows_evalAtVertex_zero]
    have : IsIso ((srcFunctor B).map (idArrow X) G) := isIso_homSrc X G
    exact equivalence_nerve_map hB (fun G G' ↦ kanComplex_hom hB G G') (srcFunctor B) _ _
  · have h : (toArrows B).app (op ⦋0⦌) (vertex B (idArrow X)) =
        functionSpaceVertexEquiv _ _ (SSet.const ((coherentNerveVertexEquiv B).symm X)) := by
      rw [← Equiv.symm_apply_eq, toArrows_vertex]
      have h : coherentNerveEdgeOfPoint (eHomEquiv SSet.{u} (𝟙 X)) =
          constantNerveEdge (C := B) X := by
        refine (coherentNerveEdgeOfPoint_eq (C := B) (b := X) (c := X) _).trans
          ((Equiv.symm_apply_eq _).2 ?_)
        exact (congrArg _ (eHomEquiv_id ..)).trans
          (coherentNerveEdgeEquiv_constantNerveEdge (C := B) X).symm
      exact congrArg Subtype.val h
    rw [h]
    exact (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap _ _ _).2
      (hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_zero _ _)

private theorem equivalence_initArrow (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    {e : ForgetEnrichment SSet.{u} B}
    (he : ∀ {X Y : ForgetEnrichment SSet.{u} B} (i : e ⟶ Y),
      Fibration (eHomWhiskerLeft SSet.{u} X i))
    (he' : ∀ X : ForgetEnrichment SSet.{u} B, Nonempty (IsTerminal (e ⟶[SSet.{u}] X)))
    {X : ForgetEnrichment SSet.{u} B} (i : e ⟶ X) (G : FibrantArrow B) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (toArrows B) (vertex B (initArrow he i)) (vertex B G)) := by
  have := quasicategory_nerve hB
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  have := quasicategory_ihom (Δ[1] : SSet.{u}) (simplicialNerveFunctor.obj B)
  refine equivalence_of_comp (g := evalAtVertex (stdSimplex.obj₀Equiv.symm 1) _) ?_ ?_
  · rw [toArrows_evalAtVertex_one]
    have : IsIso ((tgtFunctor B).map (initArrow he i) G) := isIso_homTgt he he' i G
    exact equivalence_nerve_map hB (fun G G' ↦ kanComplex_hom hB G G') (tgtFunctor B) _ _
  · obtain ⟨Φ, hΦ⟩ := (functionSpaceVertexEquiv _ _).surjective
      ((toArrows B).app (op ⦋0⦌) (vertex B (initArrow he i)))
    rw [← hΦ]
    refine hasSimplicialHomotopyInverse_evalAtVertex_one ?_ _
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toArrows_evalAtVertex_zero B) (op ⦋0⦌))
      (vertex B (initArrow he i))
    have h' : Φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (coherentNerveVertexEquiv B).symm e := by
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, hΦ]
      refine h.trans ((Equiv.eq_symm_apply _).2
        ((coherentNerveVertexEquiv_naturality _ _).trans ?_))
      exact congrArg (srcFunctor B).obj (Equiv.apply_symm_apply _ _)
    rw [h']
    exact isInitial_coherentNerve hB he'

section

variable {C : Type u} [EnrichedCategory SSet.{u} C] {X Y : ForgetEnrichment SSet.{u} C} (f : X ⟶ Y)
  (Z : ForgetEnrichment SSet.{u} C)

private theorem isPullback_id_left : IsPullback (eHomWhiskerRight SSet.{u} (𝟙 Y) Z)
    (eHomWhiskerRight SSet.{u} f Z) (eHomWhiskerRight SSet.{u} f Z)
    (eHomWhiskerRight SSet.{u} (𝟙 X) Z) := by
  rw [eHomWhiskerRight_id, eHomWhiskerRight_id]
  exact IsPullback.of_id_fst

private theorem isPullback_id_right : IsPullback (eHomWhiskerRight SSet.{u} f Z)
    (eHomWhiskerRight SSet.{u} (𝟙 Y) Z) (eHomWhiskerRight SSet.{u} (𝟙 X) Z)
    (eHomWhiskerRight SSet.{u} f Z) := by
  rw [eHomWhiskerRight_id, eHomWhiskerRight_id]
  exact IsPullback.of_id_snd

private theorem isIso_whiskerRight_id : IsIso (eHomWhiskerRight SSet.{u} (𝟙 X) Z) := by
  rw [eHomWhiskerRight_id]
  infer_instance

private theorem comp_whiskerRight_id {T : SSet.{u}} (p : T ⟶ (X ⟶[SSet.{u}] Z)) :
    p ≫ eHomWhiskerRight SSet.{u} (𝟙 X) Z = p := by
  rw [eHomWhiskerRight_id, Category.comp_id]

private theorem fibration_of_isIso {K L : SSet.{u}} (p : K ⟶ L) (h : IsIso p) : Fibration p :=
  (modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.rlp_of_isIso _ p)

private theorem fibration_of_comp_isIso {K L L' : SSet.{u}} {p : K ⟶ L} {s : L ⟶ L'} (hs : IsIso s)
    {q : K ⟶ L'} (h : p ≫ s = q) (hq : Fibration q) : Fibration p := by
  obtain rfl := (IsIso.eq_comp_inv s).2 h
  exact (modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.comp_mem _ _ _
    ((modelCategoryQuillen.fibration_iff _).1 hq) (MorphismProperty.rlp_of_isIso _ (inv s)))

private theorem fibration_of_isTerminal {K L : SSet.{u}} (p : K ⟶ L) (hK : K.KanComplex)
    (hL : IsTerminal L) : Fibration p := by
  have : IsIso (terminal.from L) := isIso_of_isTerminal hL terminalIsTerminal _
  exact fibration_of_comp_isIso this (terminal.comp_from p) ((isFibrant_iff K).1 hK)

private theorem isPullback_of_isIso {P A₁ A₂ A₃ A₁' A₂' A₃' : SSet.{u}}
    {p₁ : P ⟶ A₁'} {p₂ : P ⟶ A₂'}
    {q₁ : A₁' ⟶ A₃'} {q₂ : A₂' ⟶ A₃'} {f₁ : P ⟶ A₁} {f₂ : P ⟶ A₂} {g₁ : A₁ ⟶ A₃} {g₂ : A₂ ⟶ A₃}
    (h : IsPullback f₁ f₂ g₁ g₂) (a₁ : A₁' ⟶ A₁) (a₂ : A₂' ⟶ A₂) (a₃ : A₃' ⟶ A₃) (_ : IsIso a₁)
    (_ : IsIso a₂) (_ : IsIso a₃) (h₁ : p₁ ≫ a₁ = f₁) (h₂ : p₂ ≫ a₂ = f₂) (h₃ : q₁ ≫ a₃ = a₁ ≫ g₁)
    (h₄ : q₂ ≫ a₃ = a₂ ≫ g₂) : IsPullback p₁ p₂ q₁ q₂ := by
  refine h.of_iso (Iso.refl _) (asIso a₁).symm (asIso a₂).symm (asIso a₃).symm ?_ ?_ ?_ ?_ <;>
    simp [← h₁, ← h₂, IsIso.eq_inv_comp, ← reassoc_of% h₃, ← reassoc_of% h₄]

end

private noncomputable def under {C D : SmallSimplicialCategory.{u}} (Φ : C ⟶ D) :
    ForgetEnrichment SSet.{u} C ⥤ ForgetEnrichment SSet.{u} D :=
  underlyingFunctor (C₁ := ForgetEnrichment SSet.{u} C) (C₂ := ForgetEnrichment SSet.{u} D) Φ

private theorem ordinaryToSimplicialNerve_map {C D : SmallSimplicialCategory.{u}} (Φ : C ⟶ D) :
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C) ≫ simplicialNerveFunctor.map Φ =
      nerveMap (under Φ) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} D) :=
  ordinaryToSimplicialNerve_comp_map (C₁ := ForgetEnrichment SSet.{u} C)
    (D := ForgetEnrichment SSet.{u} D) Φ

private theorem nerve_comp_map {C D : SmallSimplicialCategory.{u}}
    (Γ : SquarePoset.{u} ⥤ ForgetEnrichment SSet.{u} C) (Φ : C ⟶ D) :
    squareIsoNerve.hom ≫ nerveMap (Γ ⋙ under Φ) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} D) =
      (squareIsoNerve.hom ≫ nerveMap Γ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)) ≫
        simplicialNerveFunctor.map Φ :=
  congrArg (fun k ↦ squareIsoNerve.hom ≫ nerveMap Γ ≫ k) (ordinaryToSimplicialNerve_map Φ).symm

private theorem apex_square {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    colimitConeApex (horn20RightConeIsoSquare.hom ≫ σ) =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app horn20RightConeIsoSquare_hom_inr.{u} (op ⦋0⦌))
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  have h' : (simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = squareShapeVertex 1 1 := by
    apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
    exact h
  rw [← h']
  exact SSet.yonedaEquiv_comp (𝟙 _) ((simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ)

private theorem nerve_vertex {C : SmallSimplicialCategory.{u}}
    (Γ : SquarePoset.{u} ⥤ ForgetEnrichment SSet.{u} C) (a b : Fin 2) :
    (squareIsoNerve.hom ≫ nerveMap Γ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)).app
      (op ⦋0⦌) (squareShapeVertex a b) = (coherentNerveVertexEquiv C).symm (Γ.obj ⟨(a, b)⟩) :=
  (Equiv.eq_symm_apply _).2 (coherentNerveVertexEquiv_eval _)

private theorem under_src_homMk {G G' : FibrantArrow B} (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt)
    (w : a ≫ G'.hom = G.hom ≫ b) : (under (srcFunctor B)).map (homMk a b w) = a := by
  apply (eHomEquiv SSet.{u}).injective
  exact (eHomEquiv_underlyingFunctor_map (C₁ := ForgetEnrichment SSet.{u} (category B))
    (C₂ := ForgetEnrichment SSet.{u} B) (srcFunctor B) (homMk a b w)).trans
      (srcFunctor_forget_map_homMk a b w)

private theorem under_tgt_homMk {G G' : FibrantArrow B} (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt)
    (w : a ≫ G'.hom = G.hom ≫ b) : (under (tgtFunctor B)).map (homMk a b w) = b := by
  apply (eHomEquiv SSet.{u}).injective
  exact (eHomEquiv_underlyingFunctor_map (C₁ := ForgetEnrichment SSet.{u} (category B))
    (C₂ := ForgetEnrichment SSet.{u} B) (tgtFunctor B) (homMk a b w)).trans
      (tgtFunctor_forget_map_homMk a b w)

section Pushout

variable {e : ForgetEnrichment SSet.{u} B}
  (he : ∀ {X Y : ForgetEnrichment SSet.{u} B} (i : e ⟶ Y), Fibration (eHomWhiskerLeft SSet.{u} X i))
  (he' : ∀ X : ForgetEnrichment SSet.{u} B, Nonempty (IsTerminal (e ⟶[SSet.{u}] X)))

private theorem isPushoutSquare_of_isPullback {C : SmallSimplicialCategory.{u}}
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (Γ : SquarePoset.{u} ⥤ ForgetEnrichment SSet.{u} C)
    {a₁ : Γ.obj ⟨(0, 0)⟩ ⟶ Γ.obj ⟨(0, 1)⟩} {a₂ : Γ.obj ⟨(0, 0)⟩ ⟶ Γ.obj ⟨(1, 0)⟩}
    {b₁ : Γ.obj ⟨(0, 1)⟩ ⟶ Γ.obj ⟨(1, 1)⟩} {b₂ : Γ.obj ⟨(1, 0)⟩ ⟶ Γ.obj ⟨(1, 1)⟩}
    (h₁ : ∀ h, Γ.map h = a₁) (h₂ : ∀ h, Γ.map h = a₂) (h₃ : ∀ h, Γ.map h = b₁)
    (h₄ : ∀ h, Γ.map h = b₂) (hfib : ∀ z, Fibration (eHomWhiskerRight SSet.{u} a₁ z))
    (hpb : ∀ z, IsPullback (eHomWhiskerRight SSet.{u} b₁ z) (eHomWhiskerRight SSet.{u} b₂ z)
      (eHomWhiskerRight SSet.{u} a₁ z) (eHomWhiskerRight SSet.{u} a₂ z)) :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap Γ ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} C)) := by
  let α₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let α₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let β₁ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let β₂ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  obtain rfl := h₁ α₁
  obtain rfl := h₂ α₂
  obtain rfl := h₃ β₁
  obtain rfl := h₄ β₂
  refine isPushoutSquare_of_homotopyPullback hC Γ α₁ α₂ β₁ β₂ hfib fun z ↦
    ⟨(hpb z).isoPullback.hom, ?_, (hpb z).isoPullback_hom_fst, (hpb z).isoPullback_hom_snd⟩
  exact ⟨(hpb z).isoPullback.inv, by rw [Iso.hom_inv_id]; exact ⟨.refl _⟩,
    by rw [Iso.inv_hom_id]; exact ⟨.refl _⟩⟩

variable (G : FibrantArrow B) {i : e ⟶ G.src} {j : e ⟶ G.tgt} (hij : i ≫ G.hom = j)

private abbrev obj₀ : ForgetEnrichment SSet.{u} (category B) := initArrow he i

private abbrev obj₁ : ForgetEnrichment SSet.{u} (category B) := initArrow he j

private abbrev obj₂ : ForgetEnrichment SSet.{u} (category B) := idArrow G.src

private abbrev obj₃ : ForgetEnrichment SSet.{u} (category B) := G

private noncomputable def fst' : obj₀ he G (i := i) ⟶ obj₁ he G (j := j) :=
  homMk (G := initArrow he i) (G' := initArrow he j) (𝟙 e) G.hom
    ((Category.id_comp _).trans hij.symm)

private noncomputable def snd' : obj₀ he G (i := i) ⟶ obj₂ G :=
  homMk (G := initArrow he i) (G' := idArrow G.src) i (𝟙 G.src) rfl

include hij in
private noncomputable def left' : obj₁ he G (j := j) ⟶ obj₃ G :=
  homMk (G := initArrow he j) (G' := G) i (𝟙 G.tgt) (hij.trans (Category.comp_id _).symm)

private noncomputable def right' : obj₂ G ⟶ obj₃ G :=
  homMk (G := idArrow G.src) (G' := G) (𝟙 G.src) G.hom rfl

private theorem square_w : fst' he G hij ≫ left' he G hij = snd' he G (i := i) ≫ right' G :=
  (homMk_comp_homMk (G := initArrow he i) (G' := initArrow he j) (G'' := G) _ _ rfl
    (Category.id_comp _) (Category.comp_id _)).trans
    (homMk_comp_homMk (G := initArrow he i) (G' := idArrow G.src) (G'' := G) _ _ rfl
    (Category.comp_id _) (Category.id_comp _)).symm

private noncomputable def square : SquarePoset.{u} ⥤ ForgetEnrichment SSet.{u} (category B) :=
  commSquareDiagram (fst' he G hij) (snd' he G) (left' he G hij) (right' G) (square_w he G hij)

include he' in
private theorem square_isPullback (K : FibrantArrow B) :
    IsPullback (eHomWhiskerRight SSet.{u} (right' G) K)
      (eHomWhiskerRight SSet.{u} (left' he G hij) K)
      (eHomWhiskerRight SSet.{u} (snd' he G (i := i)) K)
      (eHomWhiskerRight SSet.{u} (fst' he G hij) K) := by
  exact isPullback_of_isIso (IsPullback.of_hasPullback (eHomWhiskerLeft SSet.{u} G.src K.hom)
      (eHomWhiskerRight SSet.{u} G.hom K.tgt))
    (homSrc (idArrow G.src) K) (homTgt (initArrow he j) K) (homTgt (initArrow he i) K)
    (isIso_homSrc G.src K) (isIso_homTgt he he' j K) (isIso_homTgt he he' i K)
    ((eHomWhiskerRight_homSrc (G := idArrow G.src) (G' := G) (𝟙 G.src) G.hom rfl K).trans
      (comp_whiskerRight_id _ _))
    ((eHomWhiskerRight_homTgt (G := initArrow he j) (G' := G) i (𝟙 G.tgt)
      (hij.trans (Category.comp_id _).symm) K).trans (comp_whiskerRight_id _ _))
    ((eHomWhiskerRight_homTgt (G := initArrow he i) (G' := idArrow G.src) i (𝟙 G.src) rfl K).trans
      (hom_w (idArrow G.src) K).symm)
    (eHomWhiskerRight_homTgt (G := initArrow he i) (G' := initArrow he j) (𝟙 e) G.hom
      ((Category.id_comp _).trans hij.symm) K)

include he' in
private theorem square_fibration (K : FibrantArrow B) :
    Fibration (eHomWhiskerRight SSet.{u} (snd' he G (i := i)) K) := by
  have : Fibration (eHomWhiskerLeft SSet.{u} (idArrow G.src).src K.hom) := K.mem_fibrations G.src
  have : Fibration (homTgt (idArrow G.src) K) := kanFibration_pullback_snd _ _
  exact fibration_of_comp_isIso (isIso_homTgt he he' i K)
    ((eHomWhiskerRight_homTgt (G := initArrow he i)
    (G' := idArrow G.src) i (𝟙 G.src) rfl K).trans (comp_whiskerRight_id _ _)) this

include he' hB in
private theorem isPushoutSquare_square :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap (square he G hij) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (category B))) :=
  isPushoutSquare_of_isPullback (fun _ _ ↦ kanComplex_hom hB _ _) (square he G hij)
    (commSquareDiagram_map₂ _ _ _ _ _) (commSquareDiagram_map₁ _ _ _ _ _)
    (commSquareDiagram_map₄ _ _ _ _ _) (commSquareDiagram_map₃ _ _ _ _ _)
    (square_fibration he he' G) (square_isPullback he he' G hij)

include he' hB in
private theorem square_src : IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap (square he G hij ⋙
    under (srcFunctor B)) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) := by
  refine isPushoutSquare_of_isPullback (a₁ := i) (a₂ := 𝟙 e) (b₁ := 𝟙 G.src) (b₂ := i) hB
    _ (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
  · exact (congrArg _ (commSquareDiagram_map₂ _ _ _ _ _ h)).trans (under_src_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₁ _ _ _ _ _ h)).trans (under_src_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₄ _ _ _ _ _ h)).trans (under_src_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₃ _ _ _ _ _ h)).trans (under_src_homMk _ _ _)
  · exact fibration_of_isTerminal _ (hB _ _) (he' _).some
  · exact isPullback_id_left i z

include hB in
private theorem square_tgt : IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap (square he G hij ⋙
    under (tgtFunctor B)) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) := by
  refine isPushoutSquare_of_isPullback
    (a₁ := 𝟙 G.src) (a₂ := G.hom) (b₁ := G.hom) (b₂ := 𝟙 G.tgt) hB
    _ (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
  · exact (congrArg _ (commSquareDiagram_map₂ _ _ _ _ _ h)).trans (under_tgt_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₁ _ _ _ _ _ h)).trans (under_tgt_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₄ _ _ _ _ _ h)).trans (under_tgt_homMk _ _ _)
  · exact (congrArg _ (commSquareDiagram_map₃ _ _ _ _ _ h)).trans (under_tgt_homMk _ _ _)
  · exact fibration_of_isIso _ (isIso_whiskerRight_id (X := G.src) z)
  · exact isPullback_id_right G.hom z

private theorem isPushoutSquare_arrows [(simplicialNerveFunctor.obj B).Quasicategory]
    (hP : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B,
      ∃ c : simplicialRightCone Λ[2, 0] ⟶ simplicialNerveFunctor.obj B,
        simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj (category B))
    (h₀ : IsPushoutSquare (σ ≫ simplicialNerveFunctor.map (srcFunctor B)))
    (h₁ : IsPushoutSquare (σ ≫ simplicialNerveFunctor.map (tgtFunctor B))) :
    IsPushoutSquare (σ ≫ toArrows B) := by
  refine (isPushoutSquare_arrow_iff hP _).2 ⟨?_, ?_⟩
  · rw [Category.assoc]
    rwa [← toArrows_evalAtVertex_zero] at h₀
  · rw [Category.assoc]
    rwa [← toArrows_evalAtVertex_one] at h₁

include he he' hB in
private theorem equivalence_toArrows
    (hP : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B,
      ∃ c : simplicialRightCone Λ[2, 0] ⟶ simplicialNerveFunctor.obj B,
        simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c) (K : FibrantArrow B) :
    simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (toArrows B) (vertex B G) (vertex B K)) := by
  have := quasicategory_nerve hB
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  have := quasicategory_ihom (Δ[1] : SSet.{u}) (simplicialNerveFunctor.obj B)
  let i : e ⟶ G.src := (eHomEquiv SSet.{u}).symm ((he' _).some.from _)
  let Γ := square he G (i := i) rfl
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj (category B) :=
    squareIsoNerve.hom ≫ nerveMap Γ ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (category B))
  have hσ : IsPushoutSquare σ := isPushoutSquare_square hB he he' G rfl
  have hσ' : IsPushoutSquare (σ ≫ toArrows B) := by
    refine isPushoutSquare_arrows hP σ ?_ ?_
    · exact nerve_comp_map Γ (srcFunctor B) ▸ square_src hB he he' G (i := i) rfl
    · exact nerve_comp_map Γ (tgtFunctor B) ▸ square_tgt hB he G (i := i) rfl
  have h₃ : colimitConeApex (horn20RightConeIsoSquare.hom ≫ σ) = vertex B G :=
    (apex_square σ).trans (nerve_vertex Γ 1 1)
  have hK := geometric_rightMappingSpaceMap_of_colimit (F := toArrows B)
    (horn20RightConeIsoSquare.hom ≫ σ) (vertex B K) hσ hσ' fun k ↦ ?_
  · exact h₃ ▸ hK
  · have hk : (simplicialRightConeDiagram.app Λ[2, 0] ≫ horn20RightConeIsoSquare.hom ≫ σ).app
        (op ⦋0⦌) k = σ.app (op ⦋0⦌) (Limits.spanInclusion.app (op ⦋0⦌) k) := rfl
    refine simplicialGeometricWeakEquivalences_of_homotopyInverse ?_
    refine hk ▸ ?_
    obtain ⟨-, h⟩ | h | h := Limits.spanInclusion_cases k
    · exact (h.symm ▸ nerve_vertex Γ 0 0 : σ.app _ (Limits.spanInclusion.app _ k) = _) ▸
        equivalence_initArrow hB he he' i K
    · exact (h.symm ▸ nerve_vertex Γ 1 0 : σ.app _ (Limits.spanInclusion.app _ k) = _) ▸
        equivalence_initArrow hB he he' (i ≫ G.hom) K
    · exact (h.symm ▸ nerve_vertex Γ 0 1 : σ.app _ (Limits.spanInclusion.app _ k) = _) ▸
        equivalence_idArrow hB G.src K

include he he' hB in
/-- Suppose that `B` has an object `e` with trivial mapping spaces to all objects such that the maps
out of `e` are fibrant arrows. Suppose also that the nerve of `B` has pushouts and that every arrow
of the nerve is equivalent to a fibrant arrow. Then the functor from the fibrant arrows of `B` to
the arrows of the nerve is a categorical equivalence. -/
theorem categoricalEquivalences_toArrows
    (hP : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B,
      ∃ c : simplicialRightCone Λ[2, 0] ⟶ simplicialNerveFunctor.obj B,
        simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (hs : ∀ F : ((ihom (Δ[1] : SSet.{u})).obj (simplicialNerveFunctor.obj B)) _⦋0⦌,
      ∃ G : FibrantArrow B, Nonempty (SSet.HomotopyCategory.mk ((toArrows B).app _ (vertex B G)) ≅
        SSet.HomotopyCategory.mk F)) :
    SSet.categoricalEquivalences (toArrows B) := by
  have := quasicategory_nerve hB
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant B hB
  have := quasicategory_ihom (Δ[1] : SSet.{u}) (simplicialNerveFunctor.obj B)
  open LeanFormalizations.Quasicategories in
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    _).2 ⟨⟨fun F ↦ ?_⟩, fun x y ↦ ?_⟩
  · obtain ⟨G, ⟨g⟩⟩ := hs (SSet.HomotopyCategory.objEquiv F)
    exact ⟨SSet.HomotopyCategory.mk (vertex B G), ⟨g⟩⟩
  · obtain ⟨G, rfl⟩ := (coherentNerveVertexEquiv (category B)).symm.surjective x
    obtain ⟨K, rfl⟩ := (coherentNerveVertexEquiv (category B)).symm.surjective y
    have h (a b : (simplicialNerveFunctor.obj (category B)) _⦋0⦌) :=
      rightMappingSpace_kanComplex a b
    have h' (a b : ((ihom (Δ[1] : SSet.{u})).obj (simplicialNerveFunctor.obj B)) _⦋0⦌) :=
      rightMappingSpace_kanComplex a b
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (equivalence_toArrows hB he he' G hP K))

end Pushout

end HigherAlgebra.SimplicialCategory.FibrantArrow
