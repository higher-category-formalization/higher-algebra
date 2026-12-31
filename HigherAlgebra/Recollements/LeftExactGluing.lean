module

public import HigherAlgebra.Recollements.Basic
public import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherAlgebra.Excision.ConstantFinal
import HigherAlgebra.Localization.InvertedEdges
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.ArrowTargetPullback
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter5.AccessibleSectionCategories
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PresheafLocalizationLimits
import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
-- The value of `LocalizationUnit.app` is needed to compare a unit with a given cylinder.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# The recollement of a left exact functor

Let `g : D ⟶ A` be a left exact functor of quasicategories with finite limits. The objects of the
pullback `arrowTargetPullback g` are the pairs of an object `d` of `D` and an arrow `a ⟶ g(d)` of
`A`. We show that the pullback is a recollement of two full subcategories:
`isRecollement_arrowTargetPullback`.

* The first subcategory consists of the pairs in which `d` is final. The reflection replaces `d` by
  a final object and keeps `a`.
* The second subcategory consists of the pairs in which the arrow is an equivalence. The reflection
  replaces the arrow by the identity of `g(d)` and keeps `d`.

Both reflections are given by explicit cylinders on the identity of the pullback. The criterion
`isLocalizationEndofunctor_of_cylinder` shows that the end of such a cylinder is a localization.
Finite limits in the pullback are computed in `A` and in `D`, so both reflections are left exact.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement (rcurry_runcurry runcurry runcurry_comp_left
  runcurry_rcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.SubcategoryLimitClosureComplete
open HigherToposTheory.SplitUniverseQuillen (intervalEdge_map)
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  simplicialHomotopyOfCylinder stdSimplex_hom_ext_on_vertices)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {A D : SSet.{u}} [A.Quasicategory] [D.Quasicategory] {g : D ⟶ A}

/-! ### Finite limits -/

private abbrev leftExact : LimitClosedCatSubcategory.{u, u} :=
  limitLimitClosedCatSubcategory fun K => K.Finite

omit [A.Quasicategory] in
private theorem obj_iff [hA : A.Quasicategory] : leftExact.Obj A ↔ AdmitsFiniteLimits A := by
  rw [admitsFiniteLimits_iff_exists_isLimitDiagram]
  exact ⟨fun h K hK p => h.2 hK p, fun h => ⟨hA, fun K hK p => have := hK; h K p⟩⟩

private theorem mor_iff {F : A ⟶ D} : leftExact.Mor F ↔ PreservesFiniteLimitDiagrams F :=
  ⟨fun h K hK p => h.2.2 hK p, fun h => ⟨‹_›, ‹_›, fun K hK p => have := hK; h K p⟩⟩

omit [A.Quasicategory] in
private theorem arrowEvaluation_const (i : Fin 2) :
    arrowEvaluation (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) A = arrowEndpoint A i := by
  rw [arrowEvaluation_eq_evalAtVertex, SSet.yonedaEquiv_const]
  rfl

omit [A.Quasicategory] [D.Quasicategory] in
private theorem mor_arrow_iff (hA : leftExact.Obj A) (hD : leftExact.Obj D)
    (F : D ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    leftExact.Mor F ↔
      leftExact.Mor (F ≫ arrowEndpoint A 0) ∧ leftExact.Mor (F ≫ arrowEndpoint A 1) := by
  rw [leftExact.mor_arrow_iff hD hA, ← arrowEvaluation_const, ← arrowEvaluation_const]
  refine ⟨fun h => ⟨h _, h _⟩, fun h v => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  rw [SSet.yonedaEquiv_symm_zero]
  fin_cases i
  exacts [h.1, h.2]

private theorem finiteLimits (hA : AdmitsFiniteLimits A) (hD : AdmitsFiniteLimits D)
    (hg : PreservesFiniteLimitDiagrams g) :
    leftExact.Obj (arrowTargetPullback g) ∧ ∀ {Z : SSet.{u}}, leftExact.Obj Z →
      ∀ H : Z ⟶ arrowTargetPullback g, leftExact.Mor H ↔
        leftExact.Mor (H ≫ arrowTargetPullbackSource g) ∧ leftExact.Mor (H ≫ pullback.snd _ _) := by
  have hA' := obj_iff.2 hA
  have hD' := obj_iff.2 hD
  have hF := leftExact.obj_arrow hA'
  have := hF.1
  have h₁ := ((mor_arrow_iff hA' hF (𝟙 _)).1 (leftExact.mor_id hF)).2
  rw [Category.id_comp] at h₁
  obtain ⟨h, -, -, h'⟩ := leftExact.pullback (IsPullback.of_hasPullback (arrowEndpoint A 1) g).flip
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hA).categoricalFibrations hD' hF
    hA' (mor_iff.2 hg) h₁
  refine ⟨h, fun {Z} hZ H => ?_⟩
  have := hZ.1
  rw [h' hZ, mor_arrow_iff hA' hZ, Category.assoc, Category.assoc, pullback.condition, and_comm]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [← Category.assoc]
  exact leftExact.mor_comp h.2 (mor_iff.2 hg)

/-! ### Two localizations -/

omit [A.Quasicategory] in
private theorem curry_fst_comp {K L : SSet.{u}} (f : K ⟶ A) :
    curry (fst K L ≫ f) = SSet.const (SSet.functionSpaceVertexEquiv K A f) := by
  let c : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h : curry (fst K L ≫ f) = (SSet.const c : L ⟶ Δ[0]) ≫ curry (fst K Δ[0] ≫ f) := by
    rw [← curry_natural_left, whiskerLeft_fst_assoc]
  rw [h, SSet.const_comp]
  refine congrArg SSet.const ((Equiv.symm_apply_eq _).1 ?_)
  rw [curry_vertex, lift_fst_assoc, Category.id_comp]

omit [A.Quasicategory] in
/-- Two cylinders whose ends match can be composed. -/
private theorem exists_composition [A.Quasicategory] {K : SSet.{u}}
    (α β : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (h : SSet.ι₁ ≫ α = SSet.ι₀ ≫ β) :
    ∃ S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A, SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ S = α ∧
      SSet.ι₁ ≫ S = β ∧ SSet.ι₀ ≫ S = fst _ _ ≫ SSet.ι₀ ≫ α := by
  have := functorSimplicialSet_quasicategory K A
  have e : (curry α).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (curry β).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    apply (SSet.functionSpaceVertexEquiv K A).symm.injective
    rw [curry_vertex, curry_vertex]
    exact h
  obtain ⟨a, ha⟩ := Quasicategories.exists_edge_eq (curry α)
  obtain ⟨b, hb⟩ : ∃ b : SSet.Edge ((curry α).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) _,
      SSet.yonedaEquiv.symm b.edge = curry β := e ▸ Quasicategories.exists_edge_eq (curry β)
  obtain ⟨c, hc⟩ : ∃ c : SSet.Edge _ _, homMk c = homMk a ≫ homMk b :=
    exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk b)
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq (SSet.Edge.id _) a c b (by
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]
    exact hc)
  refine ⟨(α_ _ _ _).hom ≫ uncurry s, ?_, ?_, ?_⟩
  · rw [← uncurry_curry α, ← ha, hs.top, uncurry_natural_left, ← Category.assoc]
    rfl
  · refine Eq.trans ?_ ((congrArg uncurry (hb.symm.trans hs.right)).symm.trans (uncurry_curry β))
    rw [uncurry_natural_left, ← Category.assoc]
    rfl
  · have hx : (SSet.const ((curry α).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[1] : SSet.{u}) ⟶ _) = curry (fst _ _ ≫ SSet.ι₀ ≫ α) := by
      have hf : SSet.functionSpaceVertexEquiv K A (SSet.ι₀ ≫ α) =
          (curry α).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
        ((Equiv.symm_apply_eq _).1 (curry_vertex α _)).symm
      rw [← hf]
      exact (curry_fst_comp _).symm
    rw [← uncurry_curry (fst _ _ ≫ SSet.ι₀ ≫ α), ← hx, ← yonedaEquiv_symm_id_edge, hs.left,
      uncurry_natural_left, ← Category.assoc]
    rfl

private theorem lift_intervalMax {K : SSet.{u}} (p q r : K ⟶ (Δ[1] : SSet.{u}))
    (φ ψ χ : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (f : K ⟶ (Δ[1] : SSet.{u})) (hp : p = f ≫ φ)
    (hq : q = f ≫ ψ) (hr : r = f ≫ χ) (h : lift φ ψ ≫ intervalMax = χ) :
    lift p q ≫ intervalMax = r := by
  rw [hp, hq, hr, ← comp_lift, Category.assoc, h]

private abbrev point (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

private theorem lift_point_zero_id : lift (point 0) (𝟙 _) ≫ intervalMax.{u} = 𝟙 _ := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem lift_id_point_zero : lift (𝟙 _) (point 0) ≫ intervalMax.{u} = 𝟙 _ := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem lift_point_one_id : lift (point 1) (𝟙 _) ≫ intervalMax.{u} = point 1 := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

private theorem lift_id_point_one : lift (𝟙 _) (point 1) ≫ intervalMax.{u} = point 1 := by
  refine stdSimplex_hom_ext_on_vertices fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i <;> rfl

/-- The map `((k, i), j) ↦ (k, max i j)`. -/
private def maxMap (K : SSet.{u}) : (K ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)

private theorem ι₀_whiskerRight_maxMap (K : SSet.{u}) :
    SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ maxMap K = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [maxMap, Category.assoc, lift_snd, ← Category.assoc, comp_lift]
  exact lift_intervalMax _ _ _ _ _ _ (snd _ _) rfl rfl rfl lift_point_zero_id

private theorem ι₁_whiskerRight_maxMap (K : SSet.{u}) :
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ maxMap K = fst _ _ ≫ SSet.ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [maxMap, Category.assoc, lift_snd, ← Category.assoc, comp_lift]
  exact lift_intervalMax _ _ _ _ _ _ (snd _ _) rfl rfl rfl lift_point_one_id

private theorem ι₀_maxMap (K : SSet.{u}) :
    SSet.ι₀ ≫ maxMap K = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [maxMap, Category.assoc, lift_snd, ← Category.assoc, comp_lift]
  exact lift_intervalMax _ _ _ _ _ _ (snd _ _) rfl rfl rfl lift_id_point_zero

private theorem ι₁_maxMap (K : SSet.{u}) :
    SSet.ι₁ ≫ maxMap K = fst _ _ ≫ SSet.ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [maxMap, Category.assoc, lift_snd, ← Category.assoc, comp_lift]
  exact lift_intervalMax _ _ _ _ _ _ (snd _ _) rfl rfl rfl lift_id_point_one

private theorem const_app_vertex {X K : SSet.{u}} (y : X _⦋0⦌) (x : K _⦋0⦌) :
    (SSet.const y : K ⟶ X).app (op ⦋0⦌) x = y := by
  rw [SSet.const_app]
  simp

/-- A cylinder on the identity whose components are inverted by its end, on both sides, defines a
localization. The local objects are those at which the component is an equivalence. -/
private theorem isLocalizationEndofunctor_of_cylinder {L : A ⟶ A} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ A)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 A) (h₁ : SSet.ι₁ ≫ H = L)
    (hl : ∀ x, IsEquivalenceEdge ((intervalEdge x ≫ H) ≫ L))
    (hr : ∀ x, IsEquivalenceEdge (intervalEdge (L.app (op ⦋0⦌) x) ≫ H)) :
    IsLocalizationEndofunctor L ∧ ∀ x : A _⦋0⦌,
      essentialImageProperty L (mk x) ↔ IsEquivalenceEdge (intervalEdge x ≫ H) := by
  obtain ⟨η, hη⟩ : ∃ η : LocalizationUnit L, η.h = H :=
    ⟨simplicialHomotopyOfCylinder H h₀ h₁, rfl⟩
  have key (x) : IsEquivalenceEdge (intervalEdge x ≫ H) ↔ IsIso (homMk (η.app x)) := by
    rw [← hη]
    exact Localization.isEquivalenceEdge_iff_homEdge η x
  have hη' : η.HasInvertibleWhiskerings := fun x => by
    refine ⟨?_, (key _).1 (hr x)⟩
    refine (Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, ?_, rfl⟩).1 (hl x)
    rw [Quasicategories.yonedaEquiv_symm_edge_map]
    rw [← hη]
    exact congrArg (· ≫ L) (SliceClassification.homEdge_yoneda η x)
  have h := (localizationUnitCriterion L).out 1 3
  exact ⟨h.2 ⟨η, hη'⟩, fun x =>
    ((Localization.tfae_essentialImageProperty hη' x).out 2 3).trans (key x).symm⟩

omit [D.Quasicategory] in
private theorem exists_isFinal (hD : AdmitsFiniteLimits D) : ∃ d : D _⦋0⦌, IsFinal D d := by
  have : (⊥_ SSet.{u}).Finite := SSet.finite_of_mono (initial.to (Δ[0] : SSet.{u}))
  obtain ⟨c, -, hc⟩ := (admitsFiniteLimits_iff_exists_isLimitDiagram D).1 hD _ (initial.to D)
  exact ⟨_, isFinal_apex_of_empty_limit c hc⟩

omit [A.Quasicategory] in
private theorem preservesFiniteLimitDiagrams_const {d : D _⦋0⦌} (hd : IsFinal D d) :
    PreservesFiniteLimitDiagrams (SSet.const d : A ⟶ D) := fun K _ c _ => by
  rw [SSet.comp_const]
  exact isLimitDiagram_of_forall_isFinal _ fun z => (const_app_vertex d z).symm ▸ hd

/-- A final object receives a transformation from the identity. -/
private theorem exists_cylinder_const {d : D _⦋0⦌} (hd : IsFinal D d) :
    ∃ t : D ⊗ (Δ[1] : SSet.{u}) ⟶ D, SSet.ι₀ ≫ t = 𝟙 D ∧ SSet.ι₁ ≫ t = SSet.const d := by
  have := functorSimplicialSet_quasicategory D D
  obtain ⟨T⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (Excision.isFinal_const D hd)).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom
    (T.from (mk (SSet.functionSpaceVertexEquiv D D (𝟙 D))))
  refine ⟨uncurry (SSet.yonedaEquiv.symm e.edge), ?_, ?_⟩
  · refine (curry_vertex _ (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans
      ((Equiv.symm_apply_eq _).2 ?_)
    rw [curry_uncurry, Quasicategories.edge_app_zero]
    rfl
  · refine (curry_vertex _ (SSet.stdSimplex.obj₀Equiv.symm 1)).symm.trans
      ((Equiv.symm_apply_eq _).2 ?_)
    rw [curry_uncurry, Quasicategories.edge_app_one]
    rfl

private theorem isEquivalenceEdge_iff_isFinal {d : D _⦋0⦌} (hd : IsFinal D d)
    {t : D ⊗ (Δ[1] : SSet.{u}) ⟶ D} (h₀ : SSet.ι₀ ≫ t = 𝟙 D) (h₁ : SSet.ι₁ ≫ t = SSet.const d)
    (x : D _⦋0⦌) : IsEquivalenceEdge (intervalEdge x ≫ t) ↔ IsFinal D x := by
  obtain ⟨f, hf⟩ := Quasicategories.exists_represents (X := x) (Y := d) (intervalEdge x ≫ t)
    ((app_intervalEdge t x 0).trans (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x))
    ((app_intervalEdge t x 1).trans ((ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x).trans
      (const_app_vertex _ _)))
  rw [hf.isEquivalenceEdge_iff]
  exact ⟨fun h => isFinal_of_nonempty_iso hd ⟨(asIso f).symm⟩, fun h => isIso_of_isTerminal
    ((SimplicialMap.isHFinal_iff_isFinal _).2 h).isTerminal_homotopyCategory.some
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hd).isTerminal_homotopyCategory.some _⟩

/-! ### The recollement -/

/-- Let `g : D ⟶ A` be a left exact functor of quasicategories with finite limits. Consider the
quasicategory of the pairs of an object `d` of `D` and an arrow of `A` with target `g d`. It is a
recollement of the pairs in which `d` is final and the pairs in which the arrow is an
equivalence. -/
theorem isRecollement_arrowTargetPullback (hA : AdmitsFiniteLimits A) (hD : AdmitsFiniteLimits D)
    (hg : PreservesFiniteLimitDiagrams g)
    {P₀ P₁ : ObjectProperty (arrowTargetPullback g).HomotopyCategory}
    (h₀ : ∀ x : (arrowTargetPullback g) _⦋0⦌, P₀ (mk x) ↔
      IsFinal D ((pullback.snd (arrowEndpoint A 1) g).app (op ⦋0⦌) x))
    (h₁ : ∀ x : (arrowTargetPullback g) _⦋0⦌, P₁ (mk x) ↔
      IsEquivalenceEdge ((SSet.functionSpaceVertexEquiv _ A).symm
        ((pullback.fst (arrowEndpoint A 1) g).app (op ⦋0⦌) x))) :
    IsRecollement (arrowTargetPullback g) P₀ P₁ := by
  have := quasicategory_arrowTargetPullback g
  obtain ⟨hY, hmor⟩ := finiteLimits hA hD hg
  replace hmor {H : arrowTargetPullback g ⟶ arrowTargetPullback g} := hmor hY H
  let pr : arrowTargetPullback g ⟶ D := pullback.snd _ _
  let α : arrowTargetPullback g ⊗ (Δ[1] : SSet.{u}) ⟶ A := runcurry (pullback.fst _ _)
  have hα₁ : SSet.ι₁ ≫ α = pr ≫ g := (ι₁_runcurry _).trans pullback.condition
  have hα₀ : SSet.ι₀ ≫ α = arrowTargetPullbackSource g := ι₀_runcurry _
  have hα (x) : intervalEdge x ≫ α = (SSet.functionSpaceVertexEquiv _ A).symm
      ((pullback.fst (arrowEndpoint A 1) g).app (op ⦋0⦌) x) := by
    rw [← rcurry_app, rcurry_runcurry]
  obtain ⟨d, hd⟩ : ∃ d : D _⦋0⦌, IsFinal D d := exists_isFinal hD
  obtain ⟨t, ht₀, ht₁⟩ : ∃ t : D ⊗ (Δ[1] : SSet.{u}) ⟶ D, SSet.ι₀ ≫ t = 𝟙 D ∧
      SSet.ι₁ ≫ t = SSet.const d := exists_cylinder_const hd
  obtain ⟨S₀, hS₀, hS₀', hS₀''⟩ := exists_composition α (pr ▷ (Δ[1] : SSet.{u}) ≫ t ≫ g) (by
    rw [hα₁]
    change pr ≫ g = pr ≫ (SSet.ι₀ ≫ t) ≫ g
    rw [ht₀, Category.id_comp])
  let S₁ : (arrowTargetPullback g ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ A := maxMap _ ≫ α
  have hS₁ : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ S₁ = α := by
    rw [← Category.assoc, ι₀_whiskerRight_maxMap, Category.id_comp]
  have hS₁' : SSet.ι₁ ≫ S₁ = (fst _ _ ≫ pr) ≫ g := by
    rw [← Category.assoc, ι₁_maxMap, Category.assoc, hα₁, Category.assoc]
  have hS₁'' : SSet.ι₀ ≫ S₁ = α := by rw [← Category.assoc, ι₀_maxMap, Category.id_comp]
  have hS₁α : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S₁ = fst _ _ ≫ pr ≫ g := by
    rw [← Category.assoc, ι₁_whiskerRight_maxMap, Category.assoc, hα₁]
  let H₀ := liftCylinder S₀ (pr ▷ (Δ[1] : SSet.{u}) ≫ t) hS₀'
  let H₁ := liftCylinder S₁ (fst _ _ ≫ pr) hS₁'
  have key₀ (f : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback g ⊗ Δ[1]) : IsEquivalenceEdge (f ≫ H₀) ↔
      IsEquivalenceEdge (f ≫ fst _ _ ≫ arrowTargetPullbackSource g) ∧
      IsEquivalenceEdge (f ≫ pr ▷ (Δ[1] : SSet.{u}) ≫ t) := by
    rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc, Category.assoc,
      liftCylinder_source, liftCylinder_snd, hS₀'', hα₀]
  have key₁ (f : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback g ⊗ Δ[1]) : IsEquivalenceEdge (f ≫ H₁) ↔
      IsEquivalenceEdge (f ≫ α) ∧ IsEquivalenceEdge (f ≫ fst _ _ ≫ pr) := by
    rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc, Category.assoc,
      liftCylinder_source, liftCylinder_snd, hS₁'']
  have start {S : (arrowTargetPullback g ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ A}
      {T : arrowTargetPullback g ⊗ (Δ[1] : SSet.{u}) ⟶ D} (w : SSet.ι₁ ≫ S = T ≫ g)
      (hS : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ S = α) (hT : SSet.ι₀ ≫ T = pr) :
      SSet.ι₀ ≫ liftCylinder S T w = 𝟙 _ := by
    rw [comp_liftCylinder]
    refine hom_ext_arrowTargetPullback ?_ ?_
    · rw [liftCylinder_fst, runcurry_rcurry, hS, Category.id_comp]
    · rw [liftCylinder_snd, hT, Category.id_comp]
  have hsrc₀ : (SSet.ι₁ ≫ H₀) ≫ arrowTargetPullbackSource g = arrowTargetPullbackSource g := by
    rw [Category.assoc, liftCylinder_source, hS₀'', hα₀]
    rfl
  have hpr₀ : (SSet.ι₁ ≫ H₀) ≫ pullback.snd _ _ = SSet.const d := by
    rw [Category.assoc, liftCylinder_snd]
    change pr ≫ SSet.ι₁ ≫ t = _
    rw [ht₁, SSet.comp_const]
  have hd₀ (x) : pr.app (op ⦋0⦌) ((SSet.ι₁ ≫ H₀).app (op ⦋0⦌) x) = d :=
    (ConcreteCategory.congr_hom (congr_app hpr₀ (op ⦋0⦌)) x).trans (const_app_vertex d x)
  have hsrc₁ : (SSet.ι₁ ≫ H₁) ≫ arrowTargetPullbackSource g = pr ≫ g := by
    rw [Category.assoc, liftCylinder_source, hS₁'', hα₁]
  have hpr₁ : (SSet.ι₁ ≫ H₁) ≫ pullback.snd _ _ = pr := by
    rw [Category.assoc, liftCylinder_snd]
    rfl
  have hc {X : SSet.{u}} [X.Quasicategory] (x : (arrowTargetPullback g) _⦋0⦌)
      (f : arrowTargetPullback g ⟶ X) : IsEquivalenceEdge (intervalEdge x ≫ fst _ _ ≫ f) := by
    rw [intervalEdge, lift_fst_assoc, SSet.const_comp]
    exact isEquivalenceEdge_const _
  obtain ⟨hL₀, hP₀⟩ := isLocalizationEndofunctor_of_cylinder H₀ (start _ hS₀ (by
    change pr ≫ SSet.ι₀ ≫ t = pr
    rw [ht₀, Category.comp_id])) rfl (fun x => by
      rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc _ _ (pullback.snd _ _), hpr₀,
        Category.assoc _ _ (arrowTargetPullbackSource g), hsrc₀, Category.assoc,
        liftCylinder_source, hS₀'']
      exact ⟨hc x _, isEquivalenceEdge_const _⟩) (fun x => by
      rw [key₀]
      refine ⟨hc _ _, ?_⟩
      rw [← Category.assoc (intervalEdge _), intervalEdge_map,
        isEquivalenceEdge_iff_isFinal hd ht₀ ht₁]
      rwa [hd₀ x])
  obtain ⟨hL₁, hP₁⟩ := isLocalizationEndofunctor_of_cylinder H₁ (start _ hS₁ rfl) rfl (fun x => by
      rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc _ _ (pullback.snd _ _), hpr₁,
        Category.assoc _ _ (arrowTargetPullbackSource g), hsrc₁, Category.assoc, Category.assoc,
        liftCylinder_snd, liftCylinder_snd_assoc, Category.assoc]
      exact ⟨hc x _, hc x _⟩) (fun x => by
      rw [key₁]
      refine ⟨?_, hc _ _⟩
      rw [← intervalEdge_map, Category.assoc, ← runcurry_comp_left, Category.assoc,
        liftCylinder_fst, rcurry_eq_horizontalArrowDiagram, ← horizontalArrowDiagram_comp,
        ← rcurry_eq_horizontalArrowDiagram, runcurry_rcurry, hS₁α]
      exact hc x _)
  have e₀ : essentialImageProperty (SSet.ι₁ ≫ H₀) = P₀ := by
    ext x
    induction x using SSet.HomotopyCategory.rec with | mk x => ?_
    rw [hP₀, key₀, h₀, ← Category.assoc _ (pr ▷ _), intervalEdge_map,
      isEquivalenceEdge_iff_isFinal hd ht₀ ht₁]
    exact and_iff_right (hc x _)
  have e₁ : essentialImageProperty (SSet.ι₁ ≫ H₁) = P₁ := by
    ext x
    induction x using SSet.HomotopyCategory.rec with | mk x => ?_
    rw [hP₁, key₁, h₁, hα]
    exact and_iff_left (hc x _)
  rw [← e₀, ← e₁, isRecollement_essentialImage_iff (obj_iff.1 hY) hL₀ hL₁]
  have hid := (hmor (H := 𝟙 _)).1 (leftExact.mor_id hY)
  rw [Category.id_comp, Category.id_comp] at hid
  refine ⟨⟨mor_iff.1 (hmor.2 ⟨?_, ?_⟩), mor_iff.1 (hmor.2 ⟨?_, ?_⟩)⟩, fun x => ?_,
    fun f hf₀ hf₁ => ?_⟩
  · rw [hsrc₀]
    exact hid.1
  · rw [hpr₀]
    exact mor_iff.2 (preservesFiniteLimitDiagrams_const hd)
  · rw [hsrc₁]
    exact leftExact.mor_comp hid.2 (mor_iff.2 hg)
  · rw [hpr₁]
    exact hid.2
  · obtain ⟨y, hy⟩ := exists_isFinal (obj_iff.1 hY)
    let z := ((SSet.ι₁ ≫ H₀) ≫ SSet.ι₁ ≫ H₁).app (op ⦋0⦌) x
    have h₀ : (arrowTargetPullbackSource g).app (op ⦋0⦌) z = g.app (op ⦋0⦌) d :=
      (ConcreteCategory.congr_hom (congr_app hsrc₁ (op ⦋0⦌)) _).trans
        (congrArg (g.app (op ⦋0⦌)) (hd₀ x))
    have h₁ : (pullback.snd (arrowEndpoint A 1) g).app (op ⦋0⦌) z = d :=
      (ConcreteCategory.congr_hom (congr_app hpr₁ (op ⦋0⦌)) _).trans (hd₀ x)
    suffices h : leftExact.Mor (SSet.const z : arrowTargetPullback g ⟶ arrowTargetPullback g) from
      (congrArg (IsFinal _) (const_app_vertex z y)).mp
        (isFinal_map_of_preservesFiniteLimitDiagrams (mor_iff.1 h) hy)
    refine hmor.2 ⟨?_, ?_⟩
    · rw [SSet.const_comp, h₀]
      exact mor_iff.2 (preservesFiniteLimitDiagrams_const
        (isFinal_map_of_preservesFiniteLimitDiagrams hg hd))
    · rw [SSet.const_comp, h₁]
      exact mor_iff.2 (preservesFiniteLimitDiagrams_const hd)
  · rw [isEquivalenceEdge_arrowTargetPullback_iff] at hf₀ hf₁ ⊢
    rw [Category.assoc, hsrc₀] at hf₀
    rw [Category.assoc _ _ (pullback.snd _ _), hpr₁] at hf₁
    exact ⟨hf₀.1, hf₁.2⟩

end HigherAlgebra.Recollements
