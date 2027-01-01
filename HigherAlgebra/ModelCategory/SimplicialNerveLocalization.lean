module

public import HigherAlgebra.ModelCategory.SimplicialResolutionMaps
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations
import HigherAlgebra.ModelCategory.CofibrantSimplicialCovers
import HigherAlgebra.Localization.Composition
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.SimplicialCategory.NerveEquivalences
import HigherAlgebra.SimplicialCategory.NerveLocalizationCovers
import HigherToposTheory.Chapter1.InjectiveDiagramModel
import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathObject
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter6.ToposSectionProperties
-- The image of an edge in the simplicial nerve is computed in a private theorem there.
import all HigherAlgebra.ModelCategory.SimplicialResolutionLocalization
-- The identities `T.pointHomEquiv_apply` and `T.pointHomEquiv_naturality_right` are private there.
import all HigherToposTheory.Chapter1.SimplicialModelCriterion
-- The computation of the comparison of nerves after a universe lift is private there.
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
-- The fact that cotensors preserve fibrations is private there.
import all HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization

/-!
# The underlying `∞`-category of a simplicial model category as a localization

Let `A` be a combinatorial simplicial model category. We show that the canonical functor from the
ordinary nerve of the category of bifibrant objects to its simplicial nerve is the localization at
the weak equivalences (`isLocalizationAt_bifibrantNerve`).

Let `y` be a bifibrant object. The cotensors of `y` with the standard simplices form a simplicial
object, and the maps from `x` to it form the mapping space from `x` to `y`. The cotensors are
fibrant, but they need not be cofibrant. We replace this simplicial object by a simplicial object of
bifibrant objects, without changing the mapping spaces from cofibrant objects up to weak equivalence
(`exists_bifibrantCover`). Hence the presheaf of mapping spaces to `y` has a cover that is
represented in every degree by a bifibrant object weakly equivalent to `y`. The criterion for
localizations to simplicial nerves applies to these covers.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MorphismProperty
open HomotopicalAlgebra Opposite HigherToposTheory
open HigherToposTheory.SimplicialHomotopyColimitRealization
open LeanFormalizations.Quasicategories (kanComplex_ulift_iff enrichedFunctorTransportEquiv
  fullyFaithfulSSetULift)
open HigherAlgebra.SimplicialResolution (edge_comp_toSimplicialNerve)
open scoped Simplicial

universe w v u

namespace HigherAlgebra

section Cover

variable {A : Type u} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{w} A]

/-- The maps `x ⟶ y ^ Δ[n]` are the `n`-simplices of the mapping space from `x` to `y`. -/
private noncomputable def mapsToCotensorIso (T : SimplicialTensorCotensor.{w} (C := A)) (y : A) :
    mapsTo ((cotensorSimplexFunctor T).obj y) ≅ (eHomFunctor SSet.{w} A).flip.obj y :=
  NatIso.ofComponents (fun x ↦ NatIso.ofComponents (fun n ↦
    ((tensorCotensorEquiv T (X := x.unop) (K := SSet.stdSimplex.obj n.unop)).symm.trans
      (T.tensorHom.homEquiv.trans SSet.yonedaEquiv)).toIso) fun {n m} α ↦ by
        ext a
        change SSet.yonedaEquiv (T.tensorHom.homEquiv ((tensorCotensorEquiv T).symm
          (a ≫ (T.cotensor.map (SSet.stdSimplex.map α.unop).op).app y))) = _
        rw [tensorCotensorEquiv_symm_naturality_weight, T.tensorHom.homEquiv_naturality_two]
        exact (SSet.yonedaEquiv_naturality _ _).symm) fun {x x'} f ↦ by
    ext n a
    change SSet.yonedaEquiv (T.tensorHom.homEquiv ((tensorCotensorEquiv T).symm (f.unop ≫ a))) = _
    rw [tensorCotensorEquiv_symm_naturality_left, T.tensorHom.homEquiv_naturality_one]
    exact SSet.yonedaEquiv_comp _ _

private theorem mapsToCotensorIso_unit [ModelCategory A]
    (T : SimplicialTensorCotensor.{w} (C := A)) (y : A) :
    ((mapsToCotensorIso T y).hom.app (op y)).app (op ⦋0⦌)
      ((constToCotensorSimplex T y).app (op ⦋0⦌)) = eHomVertexEquiv y y (𝟙 y) := by
  have h₀ : T.pointHomEquiv y y (T.tensorPointIso y).hom = 𝟙 y := by
    have h := T.pointHomEquiv_naturality_right (𝟙 _) (T.tensorPointIso y).hom
    rw [Category.id_comp] at h
    exact h.trans (T.tensorPointIso y).inv_hom_id
  have h₁ := T.pointHomEquiv_apply y y (T.tensorPointIso y).hom
  rw [h₀] at h₁
  have h₂ : (SSet.stdSimplex.isTerminalObj₀.from Δ[0] : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  change SSet.yonedaEquiv (T.tensorHom.homEquiv ((tensorCotensorEquiv T).symm
    (tensorCotensorEquiv T _))) = SSet.unitHomEquiv _ (eHomEquiv SSet.{w} (𝟙 y))
  rw [Equiv.symm_apply_apply, h₁]
  refine (congrArg (fun f ↦ SSet.yonedaEquiv (T.tensorHom.homEquiv
    ((T.tensor.obj y).map f ≫ (T.tensorPointIso y).hom))) h₂).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg ((T.tensorHom.homEquiv (T.tensorPointIso y).hom).app (op ⦋0⦌))
    (SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

variable [ModelCategory A]

/-- Let `A` be a simplicial model category that is locally presentable and whose cofibrations are
generated by a small family of maps, and let `y` be a fibrant and cofibrant object. There is a
simplicial object `Z` of fibrant and cofibrant objects such that the simplicial sets of maps to `Z`
are weakly equivalent to the mapping spaces to `y`. Each object of `Z` receives a weak equivalence
from `y`, and these maps come from one map that lies over the identity of `y`. -/
theorem exists_bifibrantCover (hA : IsSimplicialModelCategory.{w} A) [IsLocallyPresentable.{v} A]
    (G : MorphismProperty A) [IsSmall.{v} G] (hG : G.rlp = trivialFibrations A)
    (y : A) [IsCofibrant y] [IsFibrant y] :
    ∃ (Z : SimplicialObject A) (η : mapsTo Z ⟶ (eHomFunctor SSet.{w} A).flip.obj y)
      (u : y ⟶ Z _⦋0⦌), (∀ n, IsCofibrant (Z.obj n) ∧ IsFibrant (Z.obj n)) ∧
      (∀ (x : A) [IsCofibrant x], simplicialGeometricWeakEquivalences (η.app (op x))) ∧
      (η.app (op y)).app (op ⦋0⦌) u = eHomVertexEquiv y y (𝟙 y) ∧
      ∀ n : ℕ, WeakEquivalence (u ≫ Z.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
  obtain ⟨T, hT⟩ := hA
  let Y : SimplicialObject A := (cotensorSimplexFunctor T).obj y
  obtain ⟨Z, p, hZ, hp⟩ := exists_cofibrantCover.{v} G hG Y
  have hp' (n) : Fibration (p.app n) ∧ WeakEquivalence (p.app n) :=
    have := hasColimitsOfSizeShrink.{0, 0} A
    (mem_trivialFibrations_iff _).1
      (injectiveCofibrations_rlp_le_objectwiseTrivialFibrations SimplexCategoryᵒᵖ A p hp n)
  have hp₁ (n) : Fibration (p.app n) := (hp' n).1
  have hp₂ (n) : WeakEquivalence (p.app n) := (hp' n).2
  have hY (n) : IsFibrant (Y.obj n) := by
    let R := T.cotensor.obj (op (SSet.stdSimplex.obj n.unop))
    have : R.IsRightAdjoint := (T.tensorCotensor.adj _).isRightAdjoint
    have hR : IsTerminal (R.obj (⊤_ A)) := terminalIsTerminal.isTerminalObj R
    have h := (cotensor_preserves_fibrations T hT (SSet.stdSimplex.obj n.unop)
      (terminal.from y)).1 (mem_fibrations _)
    rw [isFibrant_iff, fibration_iff]
    exact ((fibrations A).arrow_mk_iso_iff (Arrow.isoMk
      (f := Arrow.mk (R.map (terminal.from y))) (g := Arrow.mk (terminal.from (R.obj y)))
      (Iso.refl _) (hR.uniqueUpToIso terminalIsTerminal) (terminal.hom_ext _ _))).1 h
  let c := constToCotensorSimplex T y
  have hc (n) : WeakEquivalence (c.app n) :=
    (weakEquivalence_iff _).2 (diagramWeakEquivalences_constToCotensorSimplex T hT y n)
  have sq : CommSq (initial.to (Z _⦋0⦌)) (initial.to y) (p.app (op ⦋0⦌)) (c.app (op ⦋0⦌)) :=
    ⟨initial.hom_ext _ _⟩
  have hu : sq.lift ≫ p.app (op ⦋0⦌) = c.app (op ⦋0⦌) := sq.fac_right
  refine ⟨Z, mapsToMap p ≫ (mapsToCotensorIso T y).hom, sq.lift,
    fun n ↦ ⟨hZ n, isFibrant_of_fibration (p.app n)⟩, fun x _ ↦ ?_, ?_, fun n ↦ ?_⟩
  · refine simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_mapsToMap_app hp x)) ?_
    exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _
  · refine Eq.trans ?_ (mapsToCotensorIso_unit T y)
    exact congrArg (((mapsToCotensorIso T y).hom.app (op y)).app (op ⦋0⦌)) hu
  · let α := (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
    have h : (sq.lift ≫ Z.map α) ≫ p.app (op ⦋n⦌) = c.app (op ⦋n⦌) := by
      have h₁ := p.naturality α
      have h₂ := c.naturality α
      rw [Category.assoc, h₁, ← Category.assoc, hu]
      exact h₂.symm.trans (Category.id_comp _)
    have : WeakEquivalence ((sq.lift ≫ Z.map α) ≫ p.app (op ⦋n⦌)) := h ▸ hc _
    exact weakEquivalence_of_postcomp _ (p.app (op ⦋n⦌))

end Cover

section Localization

open HigherToposTheory.SplitUniverseQuillen (ordinaryEquiv ordinaryEquiv_homTo whiskerRight_map)

variable {A : Type (w + 1)} [Category.{w} A] [SimplicialCategory A] [ModelCategory A]

/-- The simplicial nerve does not change when the mapping spaces are lifted to the larger universe.
This comparison is compatible with the functors from the ordinary nerve. -/
private theorem simplicialNerveEnrichmentULiftIso_ordinaryChainSimplex {C : Type (w + 1)}
    [Category.{w} C] [SimplicialCategory C] {n : SimplexCategoryᵒᵖ}
    (c : ComposableArrows C n.unop.len) :
    (simplicialNerveEnrichmentULiftIso.{w, w + 1} C).hom.app n
      (ordinaryChainSimplex
        (C := ForgetEnrichment SSet.{w + 1} (simplicialEnrichmentULift.{w, w + 1} C))
        (c ⋙ ForgetEnrichment.equivInverse SSet.{w} C ⋙ (ordinaryEquiv.{w, w + 1} C).functor)) =
      ordinaryChainSimplex c := by
  let L := SSet.uliftFunctor.{w + 1, w}
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift
    (C := SimplicialThickening (ULift.{w} (Fin (n.unop.len + 1)))) (D := C)).injective
  refine (nerveSimplexEquiv_transport C n _).trans ?_
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  change SimplicialThickening (ULift.{w} (Fin (n.unop.len + 1))) at x y
  by_cases h : x.as.down ≤ y.as.down
  · refine (Category.comp_id _).trans ((congrArg (_ ≫ ·) (ordinaryChainSimplex_map
      (C := ForgetEnrichment SSet.{w + 1} (simplicialEnrichmentULift.{w, w + 1} C))
      _ ⟨⟨x.as.down⟩⟩ ⟨⟨y.as.down⟩⟩ h)).trans ?_)
    refine Eq.trans ?_ ((congrArg L.map (ordinaryChainSimplex_map c x y h)).trans
      (L.map_comp _ _)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) (ordinaryEquiv_homTo C _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    ext
    rfl
  · ext d z
    have hz : x.as ≤ y.as :=
      SimplicialThickening.Path.le (show SimplicialThickening.Path x.as y.as from z.down.obj 0)
    exact (h hz).elim

variable (A) in
/-- The simplicial category of bifibrant objects with mapping spaces in the larger universe. -/
private abbrev LiftedBifibrant : Type (w + 1) :=
  ForgetEnrichment SSet.{w + 1} (simplicialEnrichmentULift.{w, w + 1} (BifibrantObject A))

variable (A) in
/-- The functor from the small copy of the category of bifibrant objects. -/
private noncomputable def toLifted : AsSmall.{w + 1} (BifibrantObject A) ⥤ LiftedBifibrant A :=
  AsSmall.down ⋙ ForgetEnrichment.equivInverse SSet.{w} (BifibrantObject A) ⋙
    (ordinaryEquiv.{w, w + 1} (BifibrantObject A)).functor

private theorem eHomWhiskerRight_toLifted {x y : AsSmall.{w + 1} (BifibrantObject A)} (f : x ⟶ y)
    (z : AsSmall.{w + 1} (BifibrantObject A)) :
    eHomWhiskerRight SSet.{w + 1} ((toLifted A).map f) ((toLifted A).obj z) =
      SSet.uliftFunctor.{w + 1, w}.map
        (eHomWhiskerRight SSet.{w} (AsSmall.down.map f).hom (AsSmall.down.obj z).obj) :=
  (whiskerRight_map.{w, w + 1} (BifibrantObject A) _ _).trans (congrArg _ rfl)

private theorem eHomVertexEquiv_toLifted (y : AsSmall.{w + 1} (BifibrantObject A)) :
    eHomVertexEquiv _ _ (𝟙 ((toLifted A).obj y)) =
      ULift.up (eHomVertexEquiv _ _ (𝟙 (AsSmall.down.obj y).obj)) := by
  refine (congrArg (SSet.unitHomEquiv _)
    (eHomEquiv_id SSet.{w + 1} ((toLifted A).obj y))).trans ?_
  refine Eq.trans ?_ (congrArg (fun f ↦ ULift.up (SSet.unitHomEquiv _ f))
    (eHomEquiv_id SSet.{w} (AsSmall.down.obj y).obj)).symm
  rfl

/-- The weak equivalences of bifibrant objects, as edges of the nerve of the small copy. -/
private abbrev smallWeakEquivalences (A : Type (w + 1)) [Category.{w} A] [ModelCategory A] :
    Set ((Δ[1] : SSet.{w + 1}) ⟶ nerve (AsSmall.{w + 1} (BifibrantObject A))) :=
  {e | WeakEquivalence ((AsSmall.down (C := BifibrantObject A)).map (ComposableArrows.hom
    (C := AsSmall.{w + 1} (BifibrantObject A)) (n := 1) (SSet.yonedaEquiv e)))}

omit [SimplicialCategory A] in
private theorem mem_smallWeakEquivalences_iff
    (e : (nerve (AsSmall.{w + 1} (BifibrantObject A))) _⦋1⦌) :
    SSet.yonedaEquiv.symm e ∈ smallWeakEquivalences A ↔ WeakEquivalence (AsSmall.down.map
      (ComposableArrows.hom (C := AsSmall.{w + 1} (BifibrantObject A)) (n := 1) e)) := by
  change WeakEquivalence (AsSmall.down.map (ComposableArrows.hom
    (C := AsSmall.{w + 1} (BifibrantObject A)) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)))) ↔ _
  rw [Equiv.apply_symm_apply]

omit [SimplicialCategory A] in
private theorem mk₁_mem_smallWeakEquivalences_iff {x y : AsSmall.{w + 1} (BifibrantObject A)}
    (f : x ⟶ y) : SSet.yonedaEquiv.symm (show (nerve (AsSmall.{w + 1} (BifibrantObject A))) _⦋1⦌
      from ComposableArrows.mk₁ f) ∈ smallWeakEquivalences A ↔
        WeakEquivalence (AsSmall.down.map f).hom :=
  (mem_smallWeakEquivalences_iff _).trans ((weakEquivalence_iff _).trans
    (weakEquivalence_iff (AsSmall.down.map f).hom).symm)

/-- Maps to a bifibrant object are represented by its small copy. -/
private def corepresentableBy (F : SimplicialObject A) (n : SimplexCategoryᵒᵖ)
    (hF : bifibrantObjects A (F.obj n)) :
    (((AsSmall.down.{w, w + 1, w + 1} (C := BifibrantObject A) ⋙ BifibrantObject.ι).op ⋙
      mapsTo F ⋙ SSet.uliftFunctor.{w + 1, w}) ⋙ (evaluation _ _).obj n).CorepresentableBy
        (op (AsSmall.up.obj (⟨F.obj n, hF⟩ : BifibrantObject A))) where
  homEquiv :=
    { toFun f := ULift.up (AsSmall.down.map f.unop).hom
      invFun f := (AsSmall.up.map (ObjectProperty.homMk f.down)).op
      left_inv _ := rfl
      right_inv _ := rfl }
  homEquiv_comp _ _ := rfl

/-- The functor from the small copy of the category of bifibrant objects to the simplicial nerve of
the lifted simplicial category is the localization at the weak equivalences. -/
private theorem isLocalizationAt_toLifted (hA : IsCombinatorialModelCategory.{w} A)
    (hS : IsSimplicialModelCategory.{w} A) [(SimplicialNerve (LiftedBifibrant A)).Quasicategory] :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ smallWeakEquivalences A)
      (SimplicialCategory.toSimplicialNerve (toLifted A)) := by
  have := hA.isLocallyPresentable
  obtain ⟨G, _, _, _, -, -, hG, -⟩ := hA.exists_generators
  refine SimplicialCategory.isLocalizationAt_toSimplicialNerve_of_cover (toLifted A)
    (fun x y ↦ ?_) (fun y ↦ ⟨AsSmall.up.obj y, rfl⟩) (fun e he ↦ ?_) fun y ↦ ?_
  · have := IsSimplicialModelCategory.kanComplex_eHom hS (AsSmall.down.obj x).obj
      (AsSmall.down.obj y).obj
    exact (kanComplex_ulift_iff ((AsSmall.down.obj x).obj ⟶[SSet.{w}] (AsSmall.down.obj y).obj)).2
      this
  · obtain ⟨c, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective c
    have hf : WeakEquivalence (AsSmall.down.map f).hom :=
      (mk₁_mem_smallWeakEquivalences_iff f).1 he
    have key (z : AsSmall.{w + 1} (BifibrantObject A)) : simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{w + 1} ((toLifted A).map f) ((toLifted A).obj z)) := by
      rw [eHomWhiskerRight_toLifted]
      refine (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 ?_
      let := kanQuillenModelCategory.{w}
      obtain ⟨T, hT⟩ := hS
      exact (weakEquivalence_iff _).1
        ((T.enrichedModelTensors hT).weakEquivalence_eHomWhiskerRight (AsSmall.down.map f).hom _)
    exact (edge_comp_toSimplicialNerve (toLifted A) f).symm ▸
      SimplicialCategory.isEquivalenceEdge_simplicialNerveEdge ((toLifted A).map f) (key x) (key y)
  · obtain ⟨Z, η, u, hZ, hη, hu, hu'⟩ := exists_bifibrantCover hS G hG (AsSmall.down.obj y).obj
    let θ : (AsSmall.down.{w, w + 1, w + 1} (C := BifibrantObject A) ⋙ BifibrantObject.ι).op ⋙
        mapsTo Z ⋙ SSet.uliftFunctor.{w + 1, w} ⟶
          SimplicialCategory.mapPresheaf (toLifted A) ((toLifted A).obj y) :=
      { app x := SSet.uliftFunctor.{w + 1, w}.map (η.app (op (AsSmall.down.obj x.unop).obj))
        naturality x x' f := by
          have h := η.naturality (AsSmall.down.map f.unop).hom.op
          refine (SSet.uliftFunctor.{w + 1, w}.map_comp _ _).symm.trans
            ((congrArg _ h).trans ((SSet.uliftFunctor.{w + 1, w}.map_comp _ _).trans ?_))
          exact congrArg (_ ≫ ·) (eHomWhiskerRight_toLifted f.unop y).symm }
    refine ⟨_, θ, ULift.up u, fun x ↦ ?_, ?_, fun n ↦ ?_⟩
    · exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 (hη _)
    · exact (congrArg ULift.up hu).trans (eHomVertexEquiv_toLifted y).symm
    · refine ⟨_, terminalOpOfInitial (Functor.Elements.isInitialOfCorepresentableBy
        (corepresentableBy Z (op ⦋n⦌) (hZ _))), AsSmall.up.map (ObjectProperty.homMk
          (u ≫ Z.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)), ?_, ?_⟩
      · exact congrArg ULift.up (Category.comp_id _)
      · exact (mk₁_mem_smallWeakEquivalences_iff _).2 (hu' n)

/-- The nerve of the small copy of the category of bifibrant objects. -/
private def nerveDownIso :
    nerve (AsSmall.{w + 1} (BifibrantObject A)) ≅ nerve (BifibrantObject A) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun c := (AsSmall.down.mapComposableArrows n.unop.len).obj c
      invFun c := (AsSmall.up.mapComposableArrows n.unop.len).obj c
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- Let `A` be a combinatorial simplicial model category. The underlying `∞`-category of `A` is the
simplicial nerve of the category of bifibrant objects. The canonical functor to it from the ordinary
nerve of this category is the localization at the weak equivalences. -/
theorem isLocalizationAt_bifibrantNerve (hA : IsCombinatorialModelCategory.{w} A)
    (hS : IsSimplicialModelCategory.{w} A) :
    have := BifibrantNerve.quasicategory hS
    IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := BifibrantObject A) (n := 1) e.edge))
        (ordinaryToSimplicialNerve (BifibrantObject A)) := by
  have := BifibrantNerve.quasicategory hS
  let i : SimplicialNerve (LiftedBifibrant A) ≅ bifibrantNerve A :=
    simplicialNerveEnrichmentULiftIso.{w, w + 1} (BifibrantObject A)
  have : (SimplicialNerve (LiftedBifibrant A)).Quasicategory := quasicategory_of_iso i
  have h := Localization.isLocalizationAt_comp_of_categoricalEquivalences
    (isLocalizationAt_toLifted hA hS) (SSet.categoricalEquivalences.of_isIso i.hom)
  have hL : SimplicialCategory.toSimplicialNerve (toLifted A) ≫ i.hom =
      (nerveDownIso (A := A)).hom ≫ ordinaryToSimplicialNerve (BifibrantObject A) := by
    ext n c
    exact simplicialNerveEnrichmentULiftIso_ordinaryChainSimplex
      ((AsSmall.down.mapComposableArrows n.unop.len).obj c)
  let W : Set ((Δ[1] : SSet.{w + 1}) ⟶ nerve (BifibrantObject A)) :=
    {e | WeakEquivalence (ComposableArrows.hom (C := BifibrantObject A) (n := 1)
      (SSet.yonedaEquiv e))}
  have h' := Localization.isLocalizationAt_of_isIso_comp (W := W) (i := (nerveDownIso (A := A)).hom)
    (g := ordinaryToSimplicialNerve (BifibrantObject A)) (hL ▸ h)
  refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_)) h'
  change WeakEquivalence (ComposableArrows.hom (C := BifibrantObject A) (n := 1)
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = _
  rw [Equiv.apply_symm_apply]

end Localization

end HigherAlgebra
