module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.OppositeSquares
import HigherAlgebra.Limits.PosetKanExtensions
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Limits.SquareMaps
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Quasicategories.SectionAdjunction
import HigherAlgebra.Stable.SuspensionUnit
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherToposTheory.Chapter7.PosetColimitTransitivity
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Pushouts are pullbacks when suspension is fully faithful

Higher Algebra, Proposition 1.4.2.11(1) (pp. 142–143). In a pointed quasicategory with pushouts
and pullbacks, if the suspension functor is fully faithful, then every pushout square is a
pullback square.

We first show that every suspension square is a pullback square by comparing maps into the
suspension square and its pullback replacement via `HasSquareMap`. Then, following the proof of
Lemma 1.4.2.15 and Proposition 1.4.2.13 for the identity functor, we extend an arbitrary pushout
square `τ` to the 14-vertex poset diagram of iterated cofibers and suspensions, replace the
initial vertex by the pullback of the rest of the diagram, and apply the unit of the adjunction
between evaluation at `11` on zero squares and a loop section to exhibit a map `θ_τ` that has
both a left and a right inverse in the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite OrderDual
  HigherToposTheory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherToposTheory.AccessibleLocalization (isFullyFaithful_of_categoricalEquivalences)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_swapFamily swapFamily_evaluation)
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal IsInitial IsColimitCocone
  nerveJoinIso_inl nerveJoinIso_inr)
open SSet (Edge opFunctor opObjEquiv functionSpaceVertexEquiv stdSimplex mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

private abbrev SquareShape : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]

/-! ### Category-theoretic and simplicial helpers -/

/-- A morphism in a category that has both a left inverse and a right inverse is an isomorphism. -/
private theorem isIso_of_has_left_and_right_inverse {𝒜 : Type*} [Category* 𝒜] {X Y : 𝒜}
    (f : X ⟶ Y) (hl : ∃ l : Y ⟶ X, l ≫ f = 𝟙 Y) (hr : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X) : IsIso f := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  have hlr : l = r := by
    calc l = l ≫ 𝟙 X := (Category.comp_id l).symm
      _ = l ≫ (f ≫ r) := by rw [hr]
      _ = (l ≫ f) ≫ r := (Category.assoc l f r).symm
      _ = r := by rw [hl, Category.id_comp]
  exact ⟨⟨r, hr, hlr ▸ hl⟩⟩

/-- A morphism `f : X ⟶ Y` is an isomorphism if postcomposition with `f` is bijective on
`Hom(A, -)` for all `A`. -/
private theorem isIso_of_bijective_postcomp {𝒜 : Type*} [Category* 𝒜] {X Y : 𝒜}
    (f : X ⟶ Y) (h : ∀ A : 𝒜, Function.Bijective (fun g : A ⟶ X ↦ g ≫ f)) : IsIso f := by
  obtain ⟨g, hg⟩ := (h Y).2 (𝟙 Y)
  dsimp only at hg
  refine ⟨⟨g, ?_, hg⟩⟩
  apply (h X).1
  dsimp only
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- A morphism `f : X ⟶ Y` is an isomorphism if precomposition with `f` is bijective on
`Hom(-, A)` for all `A`. -/
private theorem isIso_of_bijective_precomp {𝒜 : Type*} [Category* 𝒜] {X Y : 𝒜}
    (f : X ⟶ Y) (h : ∀ A : 𝒜, Function.Bijective (fun g : Y ⟶ A ↦ f ≫ g)) : IsIso f := by
  obtain ⟨g, hg⟩ := (h X).2 (𝟙 X)
  dsimp only at hg
  refine ⟨⟨g, hg, ?_⟩⟩
  apply (h Y).1
  dsimp only
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- Maps into the nerve of a thin small category agree if they agree on vertices. -/
private theorem nerve_thin_hom_ext {D : Type u} [SmallCategory D] [Quiver.IsThin D] {K : SSet.{u}}
    {f g : K ⟶ nerve D} (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := ConcreteCategory.congr_hom (f.naturality ι.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality ι.op) x
  exact congrArg (fun F : (nerve D) _⦋0⦌ ↦ F.obj 0) (hf.symm.trans ((h (K.map ι.op x)).trans hg))

/-- A map from `nerve A ⊗ nerve B` to `nerve D` induced by a functor `A × B ⥤ D`. -/
private def nerveProdMap {A B D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    (F : A × B ⥤ D) : nerve A ⊗ nerve B ⟶ nerve D where
  app n := ↾fun p ↦
    { obj := fun k ↦ F.obj (p.1.obj k, p.2.obj k)
      map := fun {a b} h ↦ F.map (X := (p.1.obj a, p.2.obj a)) (Y := (p.1.obj b, p.2.obj b))
        (p.1.map h, p.2.map h)
      map_id := fun k ↦ by
        have h1 : p.1.map (𝟙 k) = 𝟙 (p.1.obj k) := p.1.map_id k
        have h2 : p.2.map (𝟙 k) = 𝟙 (p.2.obj k) := p.2.map_id k
        change F.map (X := (p.1.obj k, p.2.obj k)) (Y := (p.1.obj k, p.2.obj k))
          (p.1.map (𝟙 k), p.2.map (𝟙 k)) = 𝟙 _
        rw [h1, h2]
        exact F.map_id (p.1.obj k, p.2.obj k)
      map_comp := fun {a b c} f g ↦ by
        have h1 : p.1.map (f ≫ g) = p.1.map f ≫ p.1.map g := p.1.map_comp f g
        have h2 : p.2.map (f ≫ g) = p.2.map f ≫ p.2.map g := p.2.map_comp f g
        change F.map (X := (p.1.obj a, p.2.obj a)) (Y := (p.1.obj c, p.2.obj c))
          (p.1.map (f ≫ g), p.2.map (f ≫ g)) = _
        rw [h1, h2]
        exact F.map_comp (X := (p.1.obj a, p.2.obj a)) (Y := (p.1.obj b, p.2.obj b))
          (Z := (p.1.obj c, p.2.obj c)) (p.1.map f, p.2.map f) (p.1.map g, p.2.map g) }
  naturality _ _ _ := rfl

private theorem nerveProdMap_app_zero {A B D : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory D] (F : A × B ⥤ D) (a : A) (b : B) :
    (nerveProdMap F).app (op ⦋0⦌) (nerveVertex a, nerveVertex b) = nerveVertex (F.obj (a, b)) :=
  ComposableArrows.ext₀ rfl

private theorem nerveMap_app_vertex {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (a : A) :
    (nerveMap F).app (op ⦋0⦌) (nerveVertex a) = nerveVertex (F.obj a) :=
  ComposableArrows.ext₀ rfl

private theorem squareIsoNerve_app_vertex (i j : Fin 2) :
    squareIsoNerve.{u}.hom.app (op ⦋0⦌) (squareShapeVertex i j) =
      nerveVertex (⟨(i, j)⟩ : SquarePoset.{u}) :=
  ComposableArrows.ext₀ rfl

/-- The cone point of `horn22LeftConeIsoSquare.hom` is `squareShapeVertex 0 0`. -/
private theorem inl_horn22LeftConeIsoSquare_eq :
    simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      SSet.const (squareShapeVertex 0 0) := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare, SSet.const_comp]
  exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

omit [C.Quasicategory] in
/-- Turn an edge in `simplicialOvercategory p` (for `p : nerve A ⟶ C`, `A` thin) into a cylinder
`simplicialJoin Δ[0] (nerve A) ⊗ Δ[1] ⟶ C` connecting the two cones and constant on `nerve A`. -/
private theorem exists_cylinder_of_overcategoryEdge {A : Type u} [SmallCategory A] [Quiver.IsThin A]
    {p : nerve A ⟶ C} {c l : (simplicialOvercategory p) _⦋0⦌} (e : Edge c l) :
    ∃ H : simplicialJoin (Δ[0] : SSet.{u}) (nerve A) ⊗ Δ[1] ⟶ C,
      SSet.ι₀ ≫ H = (simplicialOvercategoryVertexEquiv p c).val ∧
      SSet.ι₁ ≫ H = (simplicialOvercategoryVertexEquiv p l).val ∧
      (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫ H = fst _ _ ≫ p ∧
      (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫ H =
        snd _ _ ≫ SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge := by
  let Pt : Type u := ULift.{u} (Fin (0 + 1))
  let I : Type u := ULift.{u} (Fin (1 + 1))
  have : Quiver.IsThin (Join I A) := fun x y ↦ by
    cases x <;> cases y
    · exact ⟨fun f g ↦ by
        obtain ⟨f, rfl⟩ := (Join.inclLeft I A).map_surjective f
        obtain ⟨g, rfl⟩ := (Join.inclLeft I A).map_surjective g
        exact congrArg _ (Subsingleton.elim f g)⟩
    · exact ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
    · exact ⟨fun f _ ↦ (Join.false_of_right_to_left f).elim⟩
    · exact ⟨fun f g ↦ by
        obtain ⟨f, rfl⟩ := (Join.inclRight I A).map_surjective f
        obtain ⟨g, rfl⟩ := (Join.inclRight I A).map_surjective g
        exact congrArg _ (Subsingleton.elim f g)⟩
  let F : Join Pt A × I ⥤ Join I A :=
    { obj := fun x ↦ match x with
        | (Join.left _, t) => Join.left t
        | (Join.right a, _) => Join.right a
      map := fun {x y} f ↦ by
        rcases x with ⟨x₁ | x₁, t₁⟩ <;> rcases y with ⟨y₁ | y₁, t₂⟩
        · exact (Join.inclLeft I A).map f.2
        · exact Join.edge t₁ y₁
        · exact (Join.false_of_right_to_left f.1).elim
        · exact (Join.inclRight I A).map ((Join.inclRight Pt A).preimage f.1)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let e₀ : simplicialJoin (Δ[0] : SSet.{u}) (nerve A) ≅ nerve (Join Pt A) :=
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).prod (Iso.refl _)) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso Pt A).symm
  let e₁ : simplicialJoin (Δ[1] : SSet.{u}) (nerve A) ≅ nerve (Join I A) :=
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 1).prod (Iso.refl _)) ≪≫
      (LeanFormalizations.Quasicategories.nerveJoinIso I A).symm
  let ψ : simplicialJoin (Δ[0] : SSet.{u}) (nerve A) ⊗ Δ[1] ⟶
      simplicialJoin (Δ[1] : SSet.{u}) (nerve A) :=
    (e₀.hom ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫ nerveProdMap F ≫ e₁.inv
  let q := (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e.edge)).val
  have hq_inr : simplicialJoinInr (Δ[1] : SSet.{u}) (nerve A) ≫ q = p :=
    (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e.edge)).property
  have hq_inl : simplicialJoinInl (Δ[1] : SSet.{u}) (nerve A) ≫ q =
      SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge := by
    have h := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm e.edge)
    rw [SSet.yonedaEquiv_symm_comp] at h
    exact h.symm
  have hL : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A) ≫ e₀.hom =
      (stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft Pt A) :=
    (Category.assoc (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A)) _ _).symm.trans
      ((congrArg (· ≫ _) (simplicialJoinInl_naturality _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _))))
  have hL₁ : simplicialJoinInl (Δ[1] : SSet.{u}) (nerve A) ≫ e₁.hom =
      (stdSimplex.isoNerve 1).hom ≫ nerveMap (Join.inclLeft I A) :=
    (Category.assoc (simplicialJoinInl (Δ[1] : SSet.{u}) (nerve A)) _ _).symm.trans
      ((congrArg (· ≫ _) (simplicialJoinInl_naturality _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _))))
  have hR : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A) ≫ e₀.hom =
      nerveMap (Join.inclRight Pt A) :=
    (Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A)) _ _).symm.trans
      ((congrArg (· ≫ _) (simplicialJoinInr_naturality _ _)).trans
        ((Category.assoc _ _ _).trans
          ((Category.id_comp _).trans
            (LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _))))
  have hR₁ : simplicialJoinInr (Δ[1] : SSet.{u}) (nerve A) ≫ e₁.hom =
      nerveMap (Join.inclRight I A) :=
    (Category.assoc (simplicialJoinInr (Δ[1] : SSet.{u}) (nerve A)) _ _).symm.trans
      ((congrArg (· ≫ _) (simplicialJoinInr_naturality _ _)).trans
        ((Category.assoc _ _ _).trans
          ((Category.id_comp _).trans
            (LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _))))
  have hι (j : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ψ =
      simplicialJoinBifunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm j) ×ₘ 𝟙 (nerve A)) := by
    rw [← cancel_mono e₁.hom]
    simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine nerve_thin_hom_ext fun z ↦ ?_
    have hj : ((stdSimplex.isoNerve 1).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        nerveVertex (⟨j⟩ : I) := ComposableArrows.ext₀ rfl
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨a, rfl⟩
    · have hx : ((stdSimplex.isoNerve 0).hom).app (op ⦋0⦌) x = nerveVertex (⟨0⟩ : Pt) :=
        ComposableArrows.ext₀ (ULift.ext (Fin.eq_zero _))
      have h1 : (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          (e₀.hom ⊗ₘ (stdSimplex.isoNerve 1).hom)).app (op ⦋0⦌)
            ((simplicialJoinInl _ _).app _ x) = (nerveVertex (Join.left ⟨0⟩), nerveVertex ⟨j⟩) := by
        refine Prod.ext ?_ hj
        change (e₀.hom).app _ ((simplicialJoinInl _ _).app _ x) = _
        rw [← NatTrans.comp_app_apply, hL, NatTrans.comp_app_apply, hx]
        exact ComposableArrows.ext₀ rfl
      have h2 : (simplicialJoinBifunctor.map
          (SSet.const (stdSimplex.obj₀Equiv.symm j) ×ₘ 𝟙 (nerve A)) ≫ e₁.hom).app (op ⦋0⦌)
            ((simplicialJoinInl _ _).app _ x) = nerveVertex (Join.left ⟨j⟩) := by
        rw [← NatTrans.comp_app_apply, ← Category.assoc, simplicialJoinInl_naturality,
          Category.assoc, hL₁, ← Category.assoc, SSet.const_comp, SSet.const_comp, hj]
        exact ComposableArrows.ext₀ rfl
      rw [← Category.assoc, NatTrans.comp_app_apply, h1, nerveProdMap_app_zero]
      exact h2.symm
    · obtain ⟨a, rfl⟩ := nerveVertex_surjective a
      have h1 : (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          (e₀.hom ⊗ₘ (stdSimplex.isoNerve 1).hom)).app (op ⦋0⦌)
            ((simplicialJoinInr _ _).app _ (nerveVertex a)) =
          (nerveVertex (Join.right a), nerveVertex ⟨j⟩) := by
        refine Prod.ext ?_ hj
        change (e₀.hom).app _ ((simplicialJoinInr _ _).app _ (nerveVertex a)) = _
        rw [← NatTrans.comp_app_apply, hR]
        exact ComposableArrows.ext₀ rfl
      have h2 : (simplicialJoinBifunctor.map
          ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ×ₘ
            𝟙 (nerve A)) ≫ e₁.hom).app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A)).app (op ⦋0⦌) (nerveVertex a)) =
            nerveVertex (Join.right a) := by
        rw [← NatTrans.comp_app_apply, ← Category.assoc, simplicialJoinInr_naturality,
          Category.id_comp, hR₁]
        exact ComposableArrows.ext₀ rfl
      rw [← Category.assoc, NatTrans.comp_app_apply, h1, nerveProdMap_app_zero]
      exact h2.symm
  have h_inr : (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫ ψ =
      fst _ _ ≫ simplicialJoinInr (Δ[1] : SSet.{u}) (nerve A) := by
    rw [← cancel_mono e₁.hom]
    simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine nerve_thin_hom_ext fun z ↦ ?_
    obtain ⟨a, ha⟩ := nerveVertex_surjective z.1
    obtain ⟨j, hj'⟩ := stdSimplex.obj₀Equiv.symm.surjective z.2
    have hz : z = ((nerveVertex a, stdSimplex.obj₀Equiv.symm j) : (nerve A ⊗ Δ[1]) _⦋0⦌) :=
      Prod.ext ha.symm hj'.symm
    have h1 : ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫
        (e₀.hom ⊗ₘ (stdSimplex.isoNerve 1).hom)).app (op ⦋0⦌) z =
        (nerveVertex (Join.right a), nerveVertex ⟨j⟩) := by
      rw [hz]
      refine Prod.ext ?_ (ComposableArrows.ext₀ rfl)
      change (e₀.hom).app _ ((simplicialJoinInr _ _).app _ (nerveVertex a)) = _
      rw [← NatTrans.comp_app_apply, hR]
      exact ComposableArrows.ext₀ rfl
    rw [← Category.assoc, NatTrans.comp_app_apply, h1, nerveProdMap_app_zero, hR₁]
    change nerveVertex (Join.right a) =
      (nerveMap (Join.inclRight I A)).app (op ⦋0⦌) z.1
    rw [← ha]
    exact (ComposableArrows.ext₀ rfl).symm
  have h_inl : (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫ ψ =
      snd _ _ ≫ simplicialJoinInl (Δ[1] : SSet.{u}) (nerve A) := by
    rw [← cancel_mono e₁.hom]
    simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine nerve_thin_hom_ext fun z ↦ ?_
    obtain ⟨j, hj'⟩ := stdSimplex.obj₀Equiv.symm.surjective z.2
    have hx : ((stdSimplex.isoNerve 0).hom).app (op ⦋0⦌) z.1 = nerveVertex (⟨0⟩ : Pt) :=
      ComposableArrows.ext₀ (ULift.ext (Fin.eq_zero _))
    have hj : ((stdSimplex.isoNerve 1).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        nerveVertex (⟨j⟩ : I) := ComposableArrows.ext₀ rfl
    have h1 : ((simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A) ▷ Δ[1]) ≫
        (e₀.hom ⊗ₘ (stdSimplex.isoNerve 1).hom)).app (op ⦋0⦌) z =
        (nerveVertex (Join.left ⟨0⟩), nerveVertex ⟨j⟩) := by
      refine Prod.ext ?_ ?_
      · change (e₀.hom).app _ ((simplicialJoinInl _ _).app _ z.1) = _
        rw [← NatTrans.comp_app_apply, hL, NatTrans.comp_app_apply, hx]
        exact ComposableArrows.ext₀ rfl
      · change ((stdSimplex.isoNerve 1).hom).app (op ⦋0⦌) z.2 = nerveVertex ⟨j⟩
        rw [← hj', hj]
    rw [← Category.assoc, NatTrans.comp_app_apply, h1, nerveProdMap_app_zero, hL₁]
    change nerveVertex (Join.left ⟨j⟩) =
      (nerveMap (Join.inclLeft I A)).app _ (((stdSimplex.isoNerve 1).hom).app _ z.2)
    rw [← hj', hj]
    exact (ComposableArrows.ext₀ rfl).symm
  have hend (j : Fin 2) (v : (simplicialOvercategory p) _⦋0⦌)
      (hv : SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v) :
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ψ ≫ q =
        (simplicialOvercategoryVertexEquiv p v).val := by
    rw [← Category.assoc, hι j]
    have hnat := simplicialOvercategoryHomEquiv_naturality p
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.yonedaEquiv.symm e.edge)
    have hv' := congrArg (fun g ↦ (simplicialOvercategoryHomEquiv p Δ[0] g).val) hv
    rw [← simplicialOvercategoryVertexEquiv_apply_val p v] at hv'
    exact hnat.symm.trans hv'
  refine ⟨ψ ≫ q, ?_, ?_, ?_, ?_⟩
  · refine hend 0 c ?_
    apply SSet.yonedaEquiv.injective
    rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact e.src_eq
  · refine hend 1 l ?_
    apply SSet.yonedaEquiv.injective
    rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact e.tgt_eq
  · rw [← Category.assoc, h_inr, Category.assoc, hq_inr]
  · rw [← Category.assoc, h_inl, Category.assoc, hq_inl]

/-! ### Step 1: Fully faithful suspension makes every suspension square a pullback square -/

/-- Dual of `IsSuspensionSquare.existsUnique`: for a zero square `q` and a loop square `l`,
every morphism between the `11` vertices is the `11`-component of a map of squares `q ⟶ l`
with a unique `00`-component. -/
private theorem isLoopSquare_existsUnique {X S L Y : C _⦋0⦌}
    {q l : ((ihom SquareShape.{u}).obj C) _⦋0⦌}
    (hq : IsZeroSquare X S q) (hl : IsLoopSquare L Y l)
    (ψ : mk S ⟶ mk Y) : ∃! φ : mk X ⟶ mk L, HasSquareMap q l φ ψ := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  have : ((ihom SquareShape.{u}).obj C).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have : ((ihom SquareShape.{u}).obj C.op).Quasicategory := quasicategory_ihom _ C.op
  have hsq : IsSuspensionSquare (C := C.op) (opObjEquiv.symm Y) (opObjEquiv.symm L)
      ((squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm l)) :=
    isSuspensionSquare_squaresOpIso_iff.2 hl
  have hzq : IsZeroSquare (C := C.op) (opObjEquiv.symm S) (opObjEquiv.symm X)
      ((squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm q)) :=
    isZeroSquare_squaresOpIso_iff.2 hq
  have hop_iff (φ : mk X ⟶ mk L) :
      HasSquareMap ((squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm l))
        ((squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm q))
        (opHomEquiv S Y ψ) (opHomEquiv X L φ) ↔ HasSquareMap q l φ ψ := by
    constructor
    · rintro ⟨e, a, b, ha, hb, hψ, hφ⟩
      let e₁ := e.map (squaresOpIso C).inv
      have hsrc : ((ihom SquareShape.{u}).obj C).op.δ 1 e₁.edge = opObjEquiv.symm l :=
        e₁.src_eq.trans (Iso.hom_inv_id_app_apply (squaresOpIso C) (op ⦋0⦌) (opObjEquiv.symm l))
      have htgt : ((ihom SquareShape.{u}).obj C).op.δ 0 e₁.edge = opObjEquiv.symm q :=
        e₁.tgt_eq.trans (Iso.hom_inv_id_app_apply (squaresOpIso C) (op ⦋0⦌) (opObjEquiv.symm q))
      obtain ⟨e', he'⟩ := opEdge_surjective (x := q) (y := l) (Edge.mk e₁.edge hsrc htgt)
      let a' : Edge X L := Edge.mk (e'.map (evalAtVertex (squareShapeVertex 0 0) C)).edge
        ((e'.map (evalAtVertex (squareShapeVertex 0 0) C)).src_eq.trans hq.zero_zero)
        ((e'.map (evalAtVertex (squareShapeVertex 0 0) C)).tgt_eq.trans hl.zero_zero)
      let b' : Edge S Y := Edge.mk (e'.map (evalAtVertex (squareShapeVertex 1 1) C)).edge
        ((e'.map (evalAtVertex (squareShapeVertex 1 1) C)).src_eq.trans hq.one_one)
        ((e'.map (evalAtVertex (squareShapeVertex 1 1) C)).tgt_eq.trans hl.one_one)
      refine ⟨e', a', b', rfl, rfl, ?_, ?_⟩
      · apply (opHomEquiv X L).injective
        rw [opHomEquiv_homMk, ← hφ]
        have h11 : (opEdge a').edge = b.edge := by
          have hsq11 : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 1 1) C.op =
              opFunctor.map (evalAtVertex (squareShapeVertex 0 0) C) :=
            squaresOpIso_hom_comp_evalAtVertex 1 1
          have hcomp := congrArg (fun g ↦ g.app (op ⦋1⦌) e.edge)
            (show (squaresOpIso C).inv ≫ opFunctor.map (evalAtVertex (squareShapeVertex 0 0) C) =
              evalAtVertex (squareShapeVertex 1 1) C.op by
                rw [← hsq11, Iso.inv_hom_id_assoc])
          change (opFunctor.map (evalAtVertex (squareShapeVertex 0 0) C)).app (op ⦋1⦌)
            (opEdge e').edge = b.edge
          rw [he']
          exact hcomp.trans hb
        exact congrArg homMk (Edge.ext h11)
      · apply (opHomEquiv S Y).injective
        rw [opHomEquiv_homMk, ← hψ]
        have h00 : (opEdge b').edge = a.edge := by
          have hsq00 : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 0 0) C.op =
              opFunctor.map (evalAtVertex (squareShapeVertex 1 1) C) :=
            squaresOpIso_hom_comp_evalAtVertex 0 0
          have hcomp := congrArg (fun g ↦ g.app (op ⦋1⦌) e.edge)
            (show (squaresOpIso C).inv ≫ opFunctor.map (evalAtVertex (squareShapeVertex 1 1) C) =
              evalAtVertex (squareShapeVertex 0 0) C.op by
                rw [← hsq00, Iso.inv_hom_id_assoc])
          change (opFunctor.map (evalAtVertex (squareShapeVertex 1 1) C)).app (op ⦋1⦌)
            (opEdge e').edge = a.edge
          rw [he']
          exact hcomp.trans ha
        exact congrArg homMk (Edge.ext h00)
    · rintro ⟨e, a, b, ha, hb, hφ, hψ⟩
      let e' := (opEdge e).map (squaresOpIso C).hom
      refine ⟨e', opEdge b, opEdge a, ?_, ?_, by rw [← opHomEquiv_homMk, hψ],
        by rw [← opHomEquiv_homMk, hφ]⟩
      · have hcomp := congrArg (fun g ↦ g.app (op ⦋1⦌) (opEdge e).edge)
          (squaresOpIso_hom_comp_evalAtVertex (C := C) 0 0)
        refine hcomp.trans ?_
        change opObjEquiv.symm ((evalAtVertex (squareShapeVertex 1 1) C).app (op ⦋1⦌) e.edge) = _
        exact congrArg opObjEquiv.symm hb
      · have hcomp := congrArg (fun g ↦ g.app (op ⦋1⦌) (opEdge e).edge)
          (squaresOpIso_hom_comp_evalAtVertex (C := C) 1 1)
        refine hcomp.trans ?_
        change opObjEquiv.symm ((evalAtVertex (squareShapeVertex 0 0) C).app (op ⦋1⦌) e.edge) = _
        exact congrArg opObjEquiv.symm ha
  obtain ⟨θ, hθ, huniq⟩ := hsq.existsUnique hzq (opHomEquiv S Y ψ)
  refine ⟨(opHomEquiv X L).symm θ, (hop_iff _).1 (by rwa [Equiv.apply_symm_apply]),
    fun φ hφ ↦ (opHomEquiv X L).injective (by
      rw [Equiv.apply_symm_apply]
      exact huniq _ ((hop_iff φ).2 hφ))⟩

/-- Given a square `σ` and a pullback replacement `ρ` over the same cospan, build a homotopy
`Hsq : Square ⊗ Δ[1] ⟶ C` from `σ` to `ρ` that is constant at `11` and whose `00`-edge detects
whether `σ` is a pullback square. -/
private theorem exists_pullbackComparison_cylinder (σ ρ : SquareShape.{u} ⟶ C)
    (hρ : IsPullbackSquare ρ)
    (hcospan : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ ρ =
      simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ) :
    ∃ (Hsq : SquareShape.{u} ⊗ Δ[1] ⟶ C)
      (ηEdge : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (ρ.app (op ⦋0⦌) (squareShapeVertex 0 0))),
      SSet.ι₀ ≫ Hsq = σ ∧ SSet.ι₁ ≫ Hsq = ρ ∧
      lift (SSet.const (squareShapeVertex 1 1)) (𝟙 Δ[1]) ≫ Hsq =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ∧
      lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq =
        SSet.yonedaEquiv.symm ηEdge.edge ∧
      (IsIso (homMk ηEdge) → IsPullbackSquare σ) := by
  let p : (Λ[2, 2] : SSet.{u}) ⟶ C :=
    simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ
  let p' : nerve CospanPoset.{u} ⟶ C := horn22IsoNerveCospan.inv ≫ p
  let e_iso : simplicialJoin (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≅ SquareShape.{u} :=
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod horn22IsoNerveCospan.symm) ≪≫
      horn22LeftConeIsoSquare
  have he_iso_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≫ e_iso.hom =
      horn22IsoNerveCospan.inv ≫ simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom := by
    dsimp only [e_iso]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      show ((Iso.refl _).prod horn22IsoNerveCospan.symm).hom =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ horn22IsoNerveCospan.inv from rfl,
      simplicialJoinInr_naturality, Category.assoc]
  have he_iso_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≫ e_iso.hom =
      SSet.const (squareShapeVertex 0 0) := by
    dsimp only [e_iso]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      show ((Iso.refl _).prod horn22IsoNerveCospan.symm).hom =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ horn22IsoNerveCospan.inv from rfl,
      simplicialJoinInl_naturality, Category.id_comp, inl_horn22LeftConeIsoSquare_eq]
  have hσ_fac : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≫ e_iso.hom ≫ σ = p' := by
    rw [← Category.assoc, he_iso_inr, Category.assoc, Category.assoc]
  have hρ_fac : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≫ e_iso.hom ≫ ρ = p' := by
    rw [← Category.assoc, he_iso_inr, Category.assoc, Category.assoc, hcospan]
  let c' := (simplicialOvercategoryVertexEquiv p').symm ⟨e_iso.hom ≫ σ, hσ_fac⟩
  let l' := (simplicialOvercategoryVertexEquiv p').symm ⟨e_iso.hom ≫ ρ, hρ_fac⟩
  have hl' : IsInfinityLimit p' l' := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    have hval : (simplicialOvercategoryVertexEquiv p' l').val = e_iso.hom ≫ ρ :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p').apply_symm_apply _)
    rw [hval]
    have hcof : IsCofinal (opFunctor.map horn22IsoNerveCospan.{u}.inv) := isCofinal_of_isIso _
    have heq : e_iso.hom ≫ ρ =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn22IsoNerveCospan.inv) ≫
          horn22LeftConeIsoSquare.hom ≫ ρ := by
      dsimp only [e_iso]
      rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rfl
    rw [heq]
    exact (isLimitDiagram_restrict_iff_of_op_cofinal hcof (horn22LeftConeIsoSquare.hom ≫ ρ)).1 hρ
  obtain ⟨e'⟩ := exists_limitComparison_edge c' hl'
  obtain ⟨H, hH₀, hH₁, hH_inr, hH_inl⟩ := exists_cylinder_of_overcategoryEdge e'
  let Hsq : SquareShape.{u} ⊗ Δ[1] ⟶ C := (e_iso.inv ▷ Δ[1]) ≫ H
  have hHsq₀ : SSet.ι₀ ≫ Hsq = σ := by
    dsimp only [Hsq]
    rw [← Category.assoc]
    have hi : SSet.ι₀ ≫ (e_iso.inv ▷ Δ[1]) = e_iso.inv ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [hi, Category.assoc, hH₀]
    have hval : (simplicialOvercategoryVertexEquiv p' c').val = e_iso.hom ≫ σ :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p').apply_symm_apply _)
    rw [hval, Iso.inv_hom_id_assoc]
  have hHsq₁ : SSet.ι₁ ≫ Hsq = ρ := by
    dsimp only [Hsq]
    rw [← Category.assoc]
    have hi : SSet.ι₁ ≫ (e_iso.inv ▷ Δ[1]) = e_iso.inv ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [hi, Category.assoc, hH₁]
    have hval : (simplicialOvercategoryVertexEquiv p' l').val = e_iso.hom ≫ ρ :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p').apply_symm_apply _)
    rw [hval, Iso.inv_hom_id_assoc]
  have hHsq_00 : lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq =
      SSet.yonedaEquiv.symm (e'.map (simplicialOvercategoryProjection p')).edge := by
    have hv : SSet.const (squareShapeVertex 0 0) ≫ e_iso.inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) := by
      rw [← he_iso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hl_eq : lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ (e_iso.inv ▷ Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc]
        have h1 : (SSet.const (squareShapeVertex 0 0) : (Δ[1] : SSet.{u}) ⟶ SquareShape) =
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
              SSet.const (squareShapeVertex 0 0) :=
          (SSet.comp_const _ _).symm
        rw [h1, Category.assoc, hv]
      · simp
    dsimp only [Hsq]
    rw [← Category.assoc, hl_eq, Category.assoc, hH_inl, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp]
  have hHsq_11 : lift (SSet.const (squareShapeVertex 1 1)) (𝟙 Δ[1]) ≫ Hsq =
      SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    let v11 : CospanPoset.{u} := ⟨⟨(1, 1), by decide⟩⟩
    have hv11 : (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ≫ e_iso.hom).app
        (op ⦋0⦌) (nerveVertex v11) = squareShapeVertex 1 1 := by
      apply (squareIsoNerve.{u}.app (op ⦋0⦌)).toEquiv.injective
      rw [he_iso_inr]
      change (horn22IsoNerveCospan.inv ≫ simplicialJoinInr Δ[0] _ ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌) (nerveVertex v11) =
        squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 1 1)
      rw [simplicialJoinInr_horn22LeftConeIsoSquare, Iso.inv_hom_id_assoc]
      exact ComposableArrows.ext₀ rfl
    have hconst : (SSet.const (squareShapeVertex 1 1) : (Δ[1] : SSet.{u}) ⟶ SquareShape) ≫
        e_iso.inv =
        SSet.const (nerveVertex v11) ≫ simplicialJoinInr Δ[0] (nerve CospanPoset.{u}) := by
      apply (cancel_mono e_iso.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, SSet.const_comp, hv11]
    have hl_eq : lift (SSet.const (squareShapeVertex 1 1)) (𝟙 Δ[1]) ≫ (e_iso.inv ▷ Δ[1]) =
        lift (SSet.const (nerveVertex v11)) (𝟙 Δ[1]) ≫
          (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve CospanPoset.{u}) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, hconst]
      · simp
    dsimp only [Hsq]
    rw [← Category.assoc, hl_eq, Category.assoc, hH_inr, CartesianMonoidalCategory.lift_fst_assoc,
      SSet.const_comp]
    congr 1
    rw [← hv11, ← NatTrans.comp_app_apply]
    exact congrArg (fun g : nerve CospanPoset.{u} ⟶ C ↦ g.app (op ⦋0⦌) (nerveVertex v11))
      ((Category.assoc _ _ _).trans hσ_fac).symm
  let ηEdge : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
      (ρ.app (op ⦋0⦌) (squareShapeVertex 0 0)) :=
    Edge.mk (e'.map (simplicialOvercategoryProjection p')).edge
      (by
        have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hHsq_00
        have h0 : (lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
          have hl : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) =
              (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ SquareShape) ≫
                SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          have h' := congrArg SSet.yonedaEquiv
            (show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq =
                (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ SquareShape) ≫ σ by
              rw [← Category.assoc, hl, Category.assoc, hHsq₀])
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_const] at h'
          exact h'
        have h1 : (SSet.yonedaEquiv.symm
            (e'.map (simplicialOvercategoryProjection p')).edge).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) =
            C.δ 1 (e'.map (simplicialOvercategoryProjection p')).edge := by
          rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
            (e'.map (simplicialOvercategoryProjection p')).edge,
            ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
            SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
        exact h1.symm.trans (h.symm.trans h0))
      (by
        have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hHsq_00
        have h0 : (lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1) = ρ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
          have hl : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) =
              (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ SquareShape) ≫
                SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          have h' := congrArg SSet.yonedaEquiv
            (show (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ Hsq =
                (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ SquareShape) ≫ ρ by
              rw [← Category.assoc, hl, Category.assoc, hHsq₁])
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_const] at h'
          exact h'
        have h1 : (SSet.yonedaEquiv.symm
            (e'.map (simplicialOvercategoryProjection p')).edge).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1) =
            C.δ 0 (e'.map (simplicialOvercategoryProjection p')).edge := by
          rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
            (e'.map (simplicialOvercategoryProjection p')).edge,
            ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
            SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
        exact h1.symm.trans (h.symm.trans h0))
  refine ⟨Hsq, ηEdge, hHsq₀, hHsq₁, hHsq_11, hHsq_00, fun hiso_η ↦ ?_⟩
  have hc'_lim : IsInfinityLimit p' c' :=
    (isIso_limitComparison_iff hl' e').1 (isIso_homMk_of_edge_eq ηEdge _ rfl hiso_η)
  rw [isInfinityLimit_iff_isLimitDiagram] at hc'_lim
  have hval : (simplicialOvercategoryVertexEquiv p' c').val = e_iso.hom ≫ σ :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p').apply_symm_apply _)
  rw [hval] at hc'_lim
  have hcof : IsCofinal (opFunctor.map horn22IsoNerveCospan.{u}.inv) := isCofinal_of_isIso _
  have heq : e_iso.hom ≫ σ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn22IsoNerveCospan.inv) ≫
        horn22LeftConeIsoSquare.hom ≫ σ := by
    dsimp only [e_iso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  rw [heq] at hc'_lim
  exact (isLimitDiagram_restrict_iff_of_op_cofinal hcof (horn22LeftConeIsoSquare.hom ≫ σ)).2 hc'_lim

/-- If a functorial choice of suspension squares yields a fully faithful suspension functor, then
every chosen suspension square is a pullback square. -/
private theorem isPullbackSquare_of_isSuspensionSection_of_isFullyFaithful
    (hpull : AdmitsPullbacks C)
    {s : C ⟶ (ihom SquareShape.{u}).obj C} (hs : IsSuspensionSection s)
    (hff : SimplicialMap.IsFullyFaithful (suspension s)) (X : C _⦋0⦌) :
    IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) X)) := by
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  obtain ⟨ff⟩ := hff.ordinary
  have := ff.full
  have := ff.faithful
  let σ : SquareShape.{u} ⟶ C := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) X)
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ
  obtain ⟨d, hd, hlim⟩ := hpull p
  let l := (simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hl : IsInfinityLimit p l := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hlim
  let ρ : SquareShape.{u} ⟶ C := horn22LeftConeIsoSquare.inv ≫ d
  have hρ_spec := squareOfCone_spec σ l
  have hρ_eq : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv p l).val = ρ := by
    dsimp only [ρ, l]; rw [Equiv.apply_symm_apply]
  rw [hρ_eq] at hρ_spec
  have hρ_pb : IsPullbackSquare ρ := hρ_spec.1.1 hl
  have hσ_susp := hs.isSuspensionSquare X
  have hσ_zero := (isSuspensionSection_iff.1 hs).2 X
  have hX_eq : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact hσ_susp.zero_zero
  have hS_eq : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = (suspension s).app (op ⦋0⦌) X := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
  let S := (suspension s).app (op ⦋0⦌) X
  let L := ρ.app (op ⦋0⦌) (squareShapeVertex 0 0)
  have hρ_loop : IsLoopSquare L S (functionSpaceVertexEquiv _ C ρ) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by rwa [Equiv.symm_apply_apply]⟩
    · rw [evalAtVertex_app_functionSpaceVertexEquiv]
    · rw [evalAtVertex_app_functionSpaceVertexEquiv, hρ_spec.2.2.2.2.2, hS_eq]
    · rw [evalAtVertex_app_functionSpaceVertexEquiv, hρ_spec.2.2.2.1]
      exact hσ_zero.1
    · rw [evalAtVertex_app_functionSpaceVertexEquiv, hρ_spec.2.2.2.2.1]
      exact hσ_zero.2.1
  obtain ⟨Hsq, ηEdge, hHsq₀, hHsq₁, hHsq_11, hHsq_00, hdetect⟩ :=
    exists_pullbackComparison_cylinder σ ρ hρ_pb hρ_spec.2.1
  let ηEdge' : Edge X L := Edge.mk ηEdge.edge (ηEdge.src_eq.trans hX_eq) ηEdge.tgt_eq
  have hmap : HasSquareMap (s.app (op ⦋0⦌) X) (functionSpaceVertexEquiv _ C ρ)
      (homMk ηEdge') (𝟙 (mk S)) := by
    rw [show s.app (op ⦋0⦌) X = functionSpaceVertexEquiv _ C σ from (Equiv.apply_symm_apply _ _).symm,
      hasSquareMap_id_iff_exists_homotopy]
    refine ⟨Hsq, hHsq₀, hHsq₁, ?_, ηEdge', hHsq_00.symm, rfl⟩
    rw [hHsq_11, hS_eq]
  have hiso_η' : IsIso (homMk ηEdge') := by
    refine isIso_of_bijective_postcomp (homMk ηEdge') fun A ↦ ?_
    induction A using HomotopyCategory.rec with | mk A => ?_
    constructor
    · intro φ₁ φ₂ hφ
      dsimp only at hφ
      have hm₁ := (hs.hasSquareMap φ₁).comp hmap
      have hm₂ := (hs.hasSquareMap φ₂).comp hmap
      have hm₁' : HasSquareMap (s.app (op ⦋0⦌) A) (functionSpaceVertexEquiv _ C ρ)
          (φ₁ ≫ homMk ηEdge') ((mapHomotopyCategory (suspension s)).map φ₁) := by
        have h1 : (mapHomotopyCategory (suspension s)).map φ₁ ≫ 𝟙 (mk S) =
            (mapHomotopyCategory (suspension s)).map φ₁ := Category.comp_id _
        exact h1 ▸ hm₁
      have hm₂' : HasSquareMap (s.app (op ⦋0⦌) A) (functionSpaceVertexEquiv _ C ρ)
          (φ₂ ≫ homMk ηEdge') ((mapHomotopyCategory (suspension s)).map φ₂) := by
        have h2 : (mapHomotopyCategory (suspension s)).map φ₂ ≫ 𝟙 (mk S) =
            (mapHomotopyCategory (suspension s)).map φ₂ := Category.comp_id _
        exact h2 ▸ hm₂
      have hψ : (mapHomotopyCategory (suspension s)).map φ₁ =
          (mapHomotopyCategory (suspension s)).map φ₂ :=
        ((hs.isSuspensionSquare A).existsUnique hρ_loop.toIsZeroSquare
          (φ₁ ≫ homMk ηEdge')).unique hm₁' (hφ ▸ hm₂')
      exact (mapHomotopyCategory (suspension s)).map_injective hψ
    · intro γ
      obtain ⟨ψ, hψ, -⟩ := (hs.isSuspensionSquare A).existsUnique hρ_loop.toIsZeroSquare γ
      obtain ⟨φ, hφ, -⟩ := hs.existsUnique_hasSquareMap (hs.isSuspensionSquare A) hσ_susp ψ
      refine ⟨φ, ?_⟩
      dsimp only
      have hm := hφ.comp hmap
      have hm' : HasSquareMap (s.app (op ⦋0⦌) A) (functionSpaceVertexEquiv _ C ρ)
          (φ ≫ homMk ηEdge') ψ := by
        have h1 : ψ ≫ 𝟙 (mk S) = ψ := Category.comp_id _
        exact h1 ▸ hm
      exact (isLoopSquare_existsUnique (hs.isSuspensionSquare A).toIsZeroSquare hρ_loop ψ).unique
        hm' hψ
  exact hdetect (isIso_homMk_of_edge_eq ηEdge' ηEdge rfl hiso_η')

/-- Any suspension square is a pullback square when `suspension s` is fully faithful. -/
private theorem isPullbackSquare_of_isSuspensionSquare_of_isFullyFaithful
    (hC : IsPointed C) (hpush : AdmitsPushouts C) (hpull : AdmitsPullbacks C)
    {s : C ⟶ (ihom SquareShape.{u}).obj C} (hs : IsSuspensionSection s)
    (hff : SimplicialMap.IsFullyFaithful (suspension s))
    {X S : C _⦋0⦌} {σ : SquareShape.{u} ⟶ C}
    (hσ : IsSuspensionSquare X S (functionSpaceVertexEquiv _ C σ)) :
    IsPullbackSquare σ := by
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  have : (suspensionSquares C : SSet.{u}).Quasicategory := by
    unfold suspensionSquares; infer_instance
  let p := (suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 0 0) C
  have hp : SSet.categoricalEquivalences p :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms (by
      rw [SSet.rlp_monomorphisms]
      exact trivialKanFibrations_suspensionSquares hC (hasCofiber_of_admitsPushouts hC hpush))
  let q₁ : (suspensionSquares C : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C σ, (mem_fullSubcategory_obj_zero _ _).2 ⟨X, S, hσ⟩⟩
  let q₂ : (suspensionSquares C : SSet.{u}) _⦋0⦌ :=
    ⟨s.app (op ⦋0⦌) X, (mem_fullSubcategory_obj_zero _ _).2 ⟨X, _, hs.isSuspensionSquare X⟩⟩
  have heq : p.app (op ⦋0⦌) q₁ = p.app (op ⦋0⦌) q₂ :=
    hσ.zero_zero.trans (hs.isSuspensionSquare X).zero_zero.symm
  obtain ⟨ff⟩ := (isFullyFaithful_of_categoricalEquivalences hp).ordinary
  have := ff.full
  have := ff.faithful
  obtain ⟨i, hi⟩ := (mapHomotopyCategory p).map_surjective
    (X := mk q₁) (Y := mk q₂) (eqToIso (congrArg mk heq)).hom
  have : IsIso ((mapHomotopyCategory p).map i) := by
    rw [hi]; exact Iso.isIso_hom (eqToIso _)
  have : IsIso i := isIso_of_fully_faithful (mapHomotopyCategory p) i
  have hhom : AreHomotopic σ ((functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) X)) := by
    rw [areHomotopic_iff_nonempty_iso]
    refine ⟨(mapHomotopyCategory (suspensionSquares C).ι).mapIso (asIso i) ≪≫
      eqToIso (congrArg mk (Equiv.apply_symm_apply
        (functionSpaceVertexEquiv SquareShape.{u} C) (s.app (op ⦋0⦌) X)).symm)⟩
  exact (isPullbackSquare_iff_of_areHomotopic hhom).2
    (isPullbackSquare_of_isSuspensionSection_of_isFullyFaithful hpull hs hff X)

/-! ### Step 2: The 14-vertex poset diagram of iterated cofibers and suspensions -/

/-- The 14-element subposet of `(Fin 4 × Fin 4)ᵒᵈ` omitting `(3, 0)` and `(0, 3)`.
Reversed order is used so that `nerve Grid14ᵒᵖ` has morphisms going from `(i, j)` to `(i', j')`
whenever `i ≤ i'` and `j ≤ j'`, matching `HigherAlgebra.Limits.PosetKanExtensions`. -/
private abbrev Grid14 : Type u :=
  { p : (ULift.{u} (Fin 4 × Fin 4))ᵒᵈ //
    ¬((ofDual p).down.1 = 3 ∧ (ofDual p).down.2 = 0) ∧
    ¬((ofDual p).down.1 = 0 ∧ (ofDual p).down.2 = 3) }

private abbrev gFst (p : Grid14.{u}) : Fin 4 := (ofDual p.1).down.1
private abbrev gSnd (p : Grid14.{u}) : Fin 4 := (ofDual p.1).down.2

private abbrev gMk (i j : Fin 4) (h₁ : ¬(i = 3 ∧ j = 0) := by decide)
    (h₂ : ¬(i = 0 ∧ j = 3) := by decide) : Grid14.{u} :=
  ⟨toDual ⟨(i, j)⟩, h₁, h₂⟩

private theorem gFst_gMk (i j : Fin 4) {h₁ h₂} : gFst (gMk.{u} i j h₁ h₂) = i := rfl
private theorem gSnd_gMk (i j : Fin 4) {h₁ h₂} : gSnd (gMk.{u} i j h₁ h₂) = j := rfl

private abbrev g00 : Grid14.{u} := gMk 0 0
private abbrev g10 : Grid14.{u} := gMk 1 0
private abbrev g01 : Grid14.{u} := gMk 0 1
private abbrev g11 : Grid14.{u} := gMk 1 1
private abbrev g20 : Grid14.{u} := gMk 2 0
private abbrev g31 : Grid14.{u} := gMk 3 1
private abbrev g02 : Grid14.{u} := gMk 0 2
private abbrev g13 : Grid14.{u} := gMk 1 3
private abbrev g21 : Grid14.{u} := gMk 2 1
private abbrev g12 : Grid14.{u} := gMk 1 2
private abbrev g22 : Grid14.{u} := gMk 2 2
private abbrev g32 : Grid14.{u} := gMk 3 2
private abbrev g23 : Grid14.{u} := gMk 2 3
private abbrev g33 : Grid14.{u} := gMk 3 3

private theorem gMk_le {i₁ j₁ i₂ j₂ : Fin 4} {h₁ h₂ h₃ h₄}
    (hi : i₂ ≤ i₁ := by decide) (hj : j₂ ≤ j₁ := by decide) :
    gMk.{u} i₁ j₁ h₁ h₂ ≤ gMk.{u} i₂ j₂ h₃ h₄ :=
  ⟨hi, hj⟩

/-- General poset left Kan extension helper: if every diagram on `Q` has colimits above every
vertex of `P`, then any diagram on `Q` extends to a pointwise left Kan extension on `P`. -/
private theorem exists_posetLeftKan {P : Type u} [PartialOrder P] {Q : P → Prop}
    (F : nerve (posetSub Q)ᵒᵖ ⟶ C)
    (h : ∀ G : nerve (posetSub Q)ᵒᵖ ⟶ C, ∀ w : P, HasColimitAbove G w) :
    ∃ G : nerve Pᵒᵖ ⟶ C, nerveMap (posetSubIncl Q) ≫ G = F ∧
      IsPointwiseLeftKan (posetObjProp Q) G := by
  let L : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj C).HomotopyCategory := fun X ↦
    IsPointwiseLeftKan (posetObjProp Q) ((functionSpaceVertexEquiv _ C).symm
      (HomotopyCategory.objEquiv X))
  let Top : ObjectProperty ((ihom (nerve (posetSub Q)ᵒᵖ)).obj C).HomotopyCategory := ⊤
  let hPQ : ∀ G : nerve Pᵒᵖ ⟶ C,
      functionSpaceVertexEquiv _ C G ∈ (fullSubcategory _ L).obj (op ⦋0⦌) →
      functionSpaceVertexEquiv _ C (nerveMap (posetSubIncl Q) ≫ G) ∈
        (fullSubcategory _ Top).obj (op ⦋0⦌) :=
    fun _ _ ↦ (mem_fullSubcategory_obj_zero _ _).2 trivial
  let s := fullSubcategoryPre (C := C) (P := L) (Q := Top) (nerveMap (posetSubIncl Q)) hPQ
  have hsι : s ≫ (fullSubcategory _ Top).ι =
      (fullSubcategory _ L).ι ≫ (pre (nerveMap (posetSubIncl Q))).app C :=
    fullSubcategoryPre_ι (P := L) (Q := Top) (nerveMap (posetSubIncl Q)) hPQ
  have ht : trivialKanFibrations s :=
    trivialKanFibrations_restriction_of_isPointwiseLeftKan (posetFullIso Q) (posetFullIso_hom_ι Q)
      (fun G ↦ by
        change IsPointwiseLeftKan _ ((functionSpaceVertexEquiv _ C).symm
          (functionSpaceVertexEquiv _ C G)) ↔ _ ∧ True
        rw [Equiv.symm_apply_apply, and_true])
      (fun G _ x ↦ by
        obtain ⟨w, rfl⟩ := nerveVertex_surjective x
        exact h G w.unop)
      hsι
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations ht
  let v : (fullSubcategory _ Top : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C F, (mem_fullSubcategory_obj_zero _ _).2 trivial⟩
  let G : nerve Pᵒᵖ ⟶ C := (functionSpaceVertexEquiv _ C).symm (sec.app (op ⦋0⦌) v).1
  refine ⟨G, ?_, (mem_fullSubcategory_obj_zero _ _).1 (sec.app (op ⦋0⦌) v).2⟩
  apply (functionSpaceVertexEquiv _ C).injective
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  have h1 := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hsec (op ⦋0⦌)) v)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hsι (op ⦋0⦌)) (sec.app (op ⦋0⦌) v)
  exact h2.symm.trans h1

/-- General poset right Kan extension helper. -/
private theorem exists_posetRightKan {P : Type u} [PartialOrder P] {Q : P → Prop}
    (F : nerve (posetSub Q)ᵒᵖ ⟶ C)
    (h : ∀ G : nerve (posetSub Q)ᵒᵖ ⟶ C, ∀ w : P, HasLimitBelow G w) :
    ∃ G : nerve Pᵒᵖ ⟶ C, nerveMap (posetSubIncl Q) ≫ G = F ∧
      IsPointwiseRightKan (posetObjProp Q) G := by
  let L : ObjectProperty ((ihom (nerve Pᵒᵖ)).obj C).HomotopyCategory := fun X ↦
    IsPointwiseRightKan (posetObjProp Q) ((functionSpaceVertexEquiv _ C).symm
      (HomotopyCategory.objEquiv X))
  let Top : ObjectProperty ((ihom (nerve (posetSub Q)ᵒᵖ)).obj C).HomotopyCategory := ⊤
  let hPQ : ∀ G : nerve Pᵒᵖ ⟶ C,
      functionSpaceVertexEquiv _ C G ∈ (fullSubcategory _ L).obj (op ⦋0⦌) →
      functionSpaceVertexEquiv _ C (nerveMap (posetSubIncl Q) ≫ G) ∈
        (fullSubcategory _ Top).obj (op ⦋0⦌) :=
    fun _ _ ↦ (mem_fullSubcategory_obj_zero _ _).2 trivial
  let s := fullSubcategoryPre (C := C) (P := L) (Q := Top) (nerveMap (posetSubIncl Q)) hPQ
  have hsι : s ≫ (fullSubcategory _ Top).ι =
      (fullSubcategory _ L).ι ≫ (pre (nerveMap (posetSubIncl Q))).app C :=
    fullSubcategoryPre_ι (P := L) (Q := Top) (nerveMap (posetSubIncl Q)) hPQ
  have ht : trivialKanFibrations s :=
    trivialKanFibrations_restriction_of_isPointwiseRightKan (posetFullIso Q) (posetFullIso_hom_ι Q)
      (fun G ↦ by
        change IsPointwiseRightKan _ ((functionSpaceVertexEquiv _ C).symm
          (functionSpaceVertexEquiv _ C G)) ↔ _ ∧ True
        rw [Equiv.symm_apply_apply, and_true])
      (fun G _ x ↦ by
        obtain ⟨w, rfl⟩ := nerveVertex_surjective x
        exact h G w.unop)
      hsι
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations ht
  let v : (fullSubcategory _ Top : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C F, (mem_fullSubcategory_obj_zero _ _).2 trivial⟩
  let G : nerve Pᵒᵖ ⟶ C := (functionSpaceVertexEquiv _ C).symm (sec.app (op ⦋0⦌) v).1
  refine ⟨G, ?_, (mem_fullSubcategory_obj_zero _ _).1 (sec.app (op ⦋0⦌) v).2⟩
  apply (functionSpaceVertexEquiv _ C).injective
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  have h1 := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hsec (op ⦋0⦌)) v)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hsι (op ⦋0⦌)) (sec.app (op ⦋0⦌) v)
  exact h2.symm.trans h1

/-- A subsquare in `nerve Pᵒᵖ` given by four elements `t ≥ x, y ≥ w` in `P`. -/
private noncomputable def posetSquare {P : Type u} [PartialOrder P] {t x y w : P}
    (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y) :
    SquareShape.{u} ⟶ nerve Pᵒᵖ :=
  squareIsoNerve.hom ≫ nerveMap
    { obj := fun p ↦ match p.down with
        | (0, 0) => op t
        | (1, 0) => op x
        | (0, 1) => op y
        | (1, 1) => op w
      map := fun {p q} f ↦ (homOfLE (by
        obtain ⟨⟨a, b⟩⟩ := p
        obtain ⟨⟨c, d⟩⟩ := q
        have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom f)
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          first
          | exact le_rfl
          | exact hxt
          | exact hyt
          | exact hwx
          | exact hwy
          | exact hwx.trans hxt
          | (exfalso; exact absurd hle (by decide)))).op
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

private theorem posetSquare_app {P : Type u} [PartialOrder P] {t x y w : P}
    (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y) :
    (posetSquare hxt hyt hwx hwy).app (op ⦋0⦌) (squareShapeVertex 0 0) = posetOpVertex t ∧
    (posetSquare hxt hyt hwx hwy).app (op ⦋0⦌) (squareShapeVertex 1 0) = posetOpVertex x ∧
    (posetSquare hxt hyt hwx hwy).app (op ⦋0⦌) (squareShapeVertex 0 1) = posetOpVertex y ∧
    (posetSquare hxt hyt hwx hwy).app (op ⦋0⦌) (squareShapeVertex 1 1) = posetOpVertex w :=
  ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₀ rfl⟩

private theorem isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
    {P : Type u} [PartialOrder P] {Q : P → Prop} (F : nerve Pᵒᵖ ⟶ C)
    {t x y w : P} (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y)
    (hx : Q x) (hy : Q y) (ht : Q t)
    (hcov : ∀ a, w ≤ a → Q a → x ≤ a ∨ y ≤ a)
    (hsup : ∀ a, Q a → x ≤ a → y ≤ a → t ≤ a) :
    IsColimitDiagram (posetCocone Q w ≫ F) ↔
      IsPushoutSquare (posetSquare hxt hyt hwx hwy ≫ F) :=
  have h := posetSquare_app hxt hyt hwx hwy
  isColimitDiagram_posetCocone_iff_isPushoutSquare F h.1 h.2.1 h.2.2.1 h.2.2.2
    hxt hyt hwx hwy hx hy ht hcov hsup

/-- Fast equality of two maps `SquareShape ⟶ nerve Pᵒᵖ` by checking the 4 corners. -/
private theorem posetSquare_hom_ext {P : Type u} [PartialOrder P]
    {f g : SquareShape.{u} ⟶ nerve Pᵒᵖ}
    (h : ∀ i j : Fin 2, f.app (op ⦋0⦌) (squareShapeVertex i j) =
      g.app (op ⦋0⦌) (squareShapeVertex i j)) : f = g := by
  refine nerve_thin_hom_ext fun z ↦ ?_
  obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 2, z = squareShapeVertex i j :=
    ⟨stdSimplex.obj₀Equiv z.1, stdSimplex.obj₀Equiv z.2,
      Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
  exact h i j

/-- A `3 × 2` grid functor `PrismPoset ⥤ Pᵒᵖ` for horizontal pasting. -/
private def prismPosetFunctor {P : Type u} [PartialOrder P] {a₀ a₁ a₂ b₀ b₁ b₂ : P}
    (h₁ : a₁ ≤ a₀) (h₂ : a₂ ≤ a₁) (h₃ : b₁ ≤ b₀) (h₄ : b₂ ≤ b₁)
    (v₀ : b₀ ≤ a₀) (v₁ : b₁ ≤ a₁) (v₂ : b₂ ≤ a₂) : PrismPoset.{u} ⥤ Pᵒᵖ where
  obj p := match p.down with
    | (0, 0) => op a₀
    | (1, 0) => op a₁
    | (2, 0) => op a₂
    | (0, 1) => op b₀
    | (1, 1) => op b₁
    | (2, 1) => op b₂
  map {p q} f := (homOfLE (by
    obtain ⟨⟨i, j⟩⟩ := p
    obtain ⟨⟨i', j'⟩⟩ := q
    have hle : i ≤ i' ∧ j ≤ j' := leOfHom f
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
      | exact le_rfl
      | exact h₁
      | exact h₂
      | exact h₂.trans h₁
      | exact h₃
      | exact h₄
      | exact h₄.trans h₃
      | exact v₀
      | exact v₁
      | exact v₂
      | exact v₁.trans h₁
      | exact v₂.trans h₂
      | exact v₂.trans (h₂.trans h₁)
      | (exfalso; exact absurd hle (by decide)))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Horizontal pasting of two pushout squares in `nerve Pᵒᵖ`. -/
private theorem isPushoutSquare_posetSquare_paste_horiz {P : Type u} [PartialOrder P]
    (F : nerve Pᵒᵖ ⟶ C) {a₀ a₁ a₂ b₀ b₁ b₂ : P}
    (h₁ : a₁ ≤ a₀) (h₂ : a₂ ≤ a₁) (h₃ : b₁ ≤ b₀) (h₄ : b₂ ≤ b₁)
    (v₀ : b₀ ≤ a₀) (v₁ : b₁ ≤ a₁) (v₂ : b₂ ≤ a₂)
    (hl : IsPushoutSquare (posetSquare h₁ v₀ v₁ h₃ ≫ F))
    (hr : IsPushoutSquare (posetSquare h₂ v₁ v₂ h₄ ≫ F)) :
    IsPushoutSquare (posetSquare (h₂.trans h₁) v₀ v₂ (h₄.trans h₃) ≫ F) := by
  let m : PrismPoset.{u} ⥤ Pᵒᵖ := prismPosetFunctor h₁ h₂ h₃ h₄ v₀ v₁ v₂
  let pr : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Pᵒᵖ := prismIsoNerve.hom ≫ nerveMap m
  let toPrism (f : Fin 2 →o Fin 3) : SquarePoset.{u} ⥤ PrismPoset.{u} :=
    { obj := fun ⟨a, b⟩ ↦ ⟨(f a, b)⟩
      map := fun {p q} h ↦ homOfLE
        ⟨f.monotone (leOfHom h).1, (leOfHom h).2⟩
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hsq_prism (f : Fin 2 →o Fin 3) (inc : SquareShape.{u} ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1])
      (hinc : ∀ i j : Fin 2, (inc ≫ prismIsoNerve.hom).app (op ⦋0⦌) (squareShapeVertex i j) =
        nerveVertex (⟨(f i, j)⟩ : PrismPoset.{u})) :
      inc ≫ prismIsoNerve.hom = squareIsoNerve.hom ≫ nerveMap (toPrism f) := by
    refine nerve_thin_hom_ext fun z ↦ ?_
    obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 2, z = squareShapeVertex i j :=
      ⟨stdSimplex.obj₀Equiv z.1, stdSimplex.obj₀Equiv z.2,
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
    rw [hinc i j, NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
  have hleft_inc : leftSquareInclusion.{u} ≫ prismIsoNerve.hom =
      squareIsoNerve.hom ≫ nerveMap (toPrism ⟨fun i ↦ i.castSucc, fun _ _ h ↦ h⟩) :=
    hsq_prism _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> exact ComposableArrows.ext₀ rfl
  have hright_inc : rightSquareInclusion.{u} ≫ prismIsoNerve.hom =
      squareIsoNerve.hom ≫ nerveMap (toPrism ⟨fun i ↦ i.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.2 h⟩) :=
    hsq_prism _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> exact ComposableArrows.ext₀ rfl
  have houter_inc : outerSquareInclusion.{u} ≫ prismIsoNerve.hom =
      squareIsoNerve.hom ≫ nerveMap (toPrism ⟨fun i ↦ if i = 0 then 0 else 2,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | decide | exact absurd h (by decide)⟩) :=
    hsq_prism _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> exact ComposableArrows.ext₀ rfl
  have e₁ : leftSquareInclusion ≫ pr = posetSquare h₁ v₀ v₁ h₃ := by
    refine posetSquare_hom_ext fun i j ↦ ?_
    dsimp only [pr, posetSquare]
    rw [← Category.assoc, hleft_inc, Category.assoc]
    simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
    fin_cases i <;> fin_cases j <;> rfl
  have e₂ : rightSquareInclusion ≫ pr = posetSquare h₂ v₁ v₂ h₄ := by
    refine posetSquare_hom_ext fun i j ↦ ?_
    dsimp only [pr, posetSquare]
    rw [← Category.assoc, hright_inc, Category.assoc]
    simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
    fin_cases i <;> fin_cases j <;> rfl
  have e₃ : outerSquareInclusion ≫ pr = posetSquare (h₂.trans h₁) v₀ v₂ (h₄.trans h₃) := by
    refine posetSquare_hom_ext fun i j ↦ ?_
    dsimp only [pr, posetSquare]
    rw [← Category.assoc, houter_inc, Category.assoc]
    simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
    fin_cases i <;> fin_cases j <;> rfl
  have h := (isPushoutSquare_right_iff_outer_of_left (pr ≫ F)
    (by rwa [← Category.assoc, e₁])).1 (by rwa [← Category.assoc, e₂])
  rwa [← Category.assoc, e₃] at h

/-- Vertical pasting of two pushout squares in `nerve Pᵒᵖ`. -/
private theorem isPushoutSquare_posetSquare_paste_vert {P : Type u} [PartialOrder P]
    (F : nerve Pᵒᵖ ⟶ C) {a₀ b₀ c₀ a₁ b₁ c₁ : P}
    (h₀ : a₁ ≤ a₀) (h₁ : b₁ ≤ b₀) (h₂ : c₁ ≤ c₀)
    (v₁ : b₀ ≤ a₀) (v₂ : c₀ ≤ b₀) (w₁ : b₁ ≤ a₁) (w₂ : c₁ ≤ b₁)
    (ht : IsPushoutSquare (posetSquare h₀ v₁ w₁ h₁ ≫ F))
    (hb : IsPushoutSquare (posetSquare h₁ v₂ w₂ h₂ ≫ F)) :
    IsPushoutSquare (posetSquare h₀ (v₂.trans v₁) (w₂.trans w₁) h₂ ≫ F) := by
  have swap_eq {t x y w : P} (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y) :
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ posetSquare hxt hyt hwx hwy =
        posetSquare hyt hxt hwy hwx := by
    refine posetSquare_hom_ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> exact ComposableArrows.ext₀ rfl
  have ht' : IsPushoutSquare (posetSquare v₁ h₀ h₁ w₁ ≫ F) := by
    rw [← swap_eq h₀ v₁ w₁ h₁, Category.assoc]
    exact (SaturatedPushoutSquares.isPushoutSquare_swap_iff _).2 ht
  have hb' : IsPushoutSquare (posetSquare v₂ h₁ h₂ w₂ ≫ F) := by
    rw [← swap_eq h₁ v₂ w₂ h₂, Category.assoc]
    exact (SaturatedPushoutSquares.isPushoutSquare_swap_iff _).2 hb
  have ho := isPushoutSquare_posetSquare_paste_horiz F v₁ v₂ w₁ w₂ h₀ h₁ h₂ ht' hb'
  rw [← swap_eq h₀ (v₂.trans v₁) (w₂.trans w₁) h₂, Category.assoc] at ho
  exact (SaturatedPushoutSquares.isPushoutSquare_swap_iff _).1 ho

/-- The monotone embedding `Φ : SquarePoset × SquarePoset ⥤ Grid14ᵒᵖ` extracting the four
suspension squares `(W,0,0,ΣW)`, `(X,0,0,ΣX)`, `(Y,0,0,ΣY)`, `(Z,0,0,ΣZ)`. -/
private def gridPhi : SquarePoset.{u} × SquarePoset.{u} ⥤ Grid14.{u}ᵒᵖ where
  obj := fun ⟨⟨a, b⟩, ⟨u, v⟩⟩ ↦ op <|
    gMk (if u = 0 then ⟨a.val, by omega⟩ else ⟨2 + b.val, by omega⟩)
      (if v = 0 then ⟨b.val, by omega⟩ else ⟨2 + a.val, by omega⟩)
      (by
        split_ifs <;> simp only [Fin.ext_iff] <;> omega)
      (by
        split_ifs <;> simp only [Fin.ext_iff] <;> omega)
  map := fun {p q} f ↦ (homOfLE (by
    rcases p with ⟨⟨a, b⟩, ⟨u, v⟩⟩
    rcases q with ⟨⟨a', b'⟩, ⟨u', v'⟩⟩
    have h1 : a ≤ a' ∧ b ≤ b' := leOfHom f.1
    have h2 : u ≤ u' ∧ v ≤ v' := leOfHom f.2
    have ha : a.val ≤ a'.val := h1.1
    have hb : b.val ≤ b'.val := h1.2
    have hu : u.val ≤ u'.val := h2.1
    have hv : v.val ≤ v'.val := h2.2
    change (if u = 0 then (⟨a.val, _⟩ : Fin 4) else ⟨2 + b.val, _⟩) ≤
        (if u' = 0 then ⟨a'.val, _⟩ else ⟨2 + b'.val, _⟩) ∧
      (if v = 0 then (⟨b.val, _⟩ : Fin 4) else ⟨2 + a.val, _⟩) ≤
        (if v' = 0 then ⟨b'.val, _⟩ else ⟨2 + a'.val, _⟩)
    constructor <;> split_ifs with h₁ h₂
    · exact ha
    · show a.val ≤ 2 + b'.val; omega
    · exfalso; apply h₁; ext; omega
    · show 2 + b.val ≤ 2 + b'.val; omega
    · exact hb
    · show b.val ≤ 2 + a'.val; omega
    · exfalso; apply h₁; ext; omega
    · show 2 + a.val ≤ 2 + a'.val; omega)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev Grid14P1 (p : Grid14.{u}) : Prop :=
  (gFst p ≤ 1 ∧ gSnd p ≤ 1) ∨ p = g20 ∨ p = g31 ∨ p = g02 ∨ p = g13

private def posetSubInclLift {A B : Grid14.{u} → Prop} (hAB : ∀ p, A p → B p) :
    (posetSub A)ᵒᵖ ⥤ (posetSub (fun x : posetSub B ↦ A x.1))ᵒᵖ where
  obj x := op ⟨⟨x.unop.1, hAB _ x.unop.2⟩, x.unop.2⟩
  map f := (homOfLE (leOfHom f.unop)).op

private theorem isIso_nerveMap_posetSubInclLift {A B : Grid14.{u} → Prop} (hAB : ∀ p, A p → B p) :
    IsIso (nerveMap (posetSubInclLift hAB)) := by
  have : (posetSubInclLift hAB).Full :=
    ⟨fun f ↦ ⟨(homOfLE (leOfHom f.unop)).op, Subsingleton.elim _ _⟩⟩
  have : (posetSubInclLift hAB).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  exact isIso_nerveMap _ ⟨fun x y h ↦ by
    apply Opposite.unop_injective; apply Subtype.ext
    exact congrArg (fun z : (posetSub (fun x : posetSub B ↦ A x.1))ᵒᵖ ↦ z.unop.1.1) h,
    fun y ↦ ⟨op ⟨y.unop.1.1, y.unop.2⟩, rfl⟩⟩

/-- Stages 0–1 of `exists_grid14_diagram`: extend `τ` on `{0, 1} × {0, 1}` by right Kan extension
to `Grid14P1`, placing zero objects at `(2,0), (3,1), (0,2), (1,3)`. -/
private theorem exists_grid14_stage1 (hC : IsPointed C) (τ : SquareShape.{u} ⟶ C) :
    ∃ F₁ : nerve (posetSub Grid14P1.{u})ᵒᵖ ⟶ C,
      posetSquare (P := posetSub Grid14P1.{u})
        (t := ⟨g00, Or.inl ⟨by decide, by decide⟩⟩)
        (x := ⟨g10, Or.inl ⟨by decide, by decide⟩⟩)
        (y := ⟨g01, Or.inl ⟨by decide, by decide⟩⟩)
        (w := ⟨g11, Or.inl ⟨by decide, by decide⟩⟩)
        (gMk_le : g10 ≤ g00) (gMk_le : g01 ≤ g00)
        (gMk_le : g11 ≤ g10) (gMk_le : g11 ≤ g01) ≫ F₁ = τ ∧
      ∀ (p : Grid14.{u}) (hp : Grid14P1 p), ¬(gFst p ≤ 1 ∧ gSnd p ≤ 1) →
        IsZero C (F₁.app (op ⦋0⦌) (posetOpVertex (⟨p, hp⟩ : posetSub Grid14P1))) := by
  obtain ⟨z₀, hz₀⟩ := hC
  let Q₀ (p : posetSub Grid14P1.{u}) : Prop := gFst p.1 ≤ 1 ∧ gSnd p.1 ≤ 1
  let sqToQ₀ : SquarePoset.{u} ⥤ (posetSub Q₀)ᵒᵖ :=
    { obj := fun ⟨a, b⟩ ↦ op ⟨⟨gMk ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        (by simp only [Fin.ext_iff]; omega)
        (by simp only [Fin.ext_iff]; omega),
        Or.inl ⟨show a.val ≤ 1 by omega, show b.val ≤ 1 by omega⟩⟩,
        ⟨show a.val ≤ 1 by omega, show b.val ≤ 1 by omega⟩⟩
      map := fun {p q} f ↦ (homOfLE (by
        rcases p with ⟨⟨a, b⟩⟩; rcases q with ⟨⟨c, d⟩⟩
        have hle : a ≤ c ∧ b ≤ d := leOfHom f
        exact ⟨hle.1, hle.2⟩)).op
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have : sqToQ₀.Full := ⟨fun {p q} f ↦ ⟨homOfLE (by
    rcases p with ⟨⟨a, b⟩⟩; rcases q with ⟨⟨c, d⟩⟩
    have hle := leOfHom f.unop
    exact ⟨hle.1, hle.2⟩), Subsingleton.elim _ _⟩⟩
  have : sqToQ₀.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (nerveMap sqToQ₀) := isIso_nerveMap sqToQ₀ ⟨fun p q h ↦ by
    rcases p with ⟨⟨a, b⟩⟩; rcases q with ⟨⟨c, d⟩⟩
    have h' := congrArg (fun x : (posetSub Q₀)ᵒᵖ ↦
      ((gFst x.unop.1.1).val, (gSnd x.unop.1.1).val)) h
    dsimp only [sqToQ₀] at h'
    exact ULift.ext (Prod.ext (Fin.ext (congrArg Prod.fst h')) (Fin.ext (congrArg Prod.snd h'))),
    fun x ↦
      have hi : (gFst x.unop.1.1).val ≤ 1 := x.unop.2.1
      have hj : (gSnd x.unop.1.1).val ≤ 1 := x.unop.2.2
      ⟨⟨(⟨(gFst x.unop.1.1).val, by omega⟩, ⟨(gSnd x.unop.1.1).val, by omega⟩)⟩,
        Opposite.unop_injective (Subtype.ext (Subtype.ext (Subtype.ext
          (toDual.injective (ULift.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))))))⟩⟩
  let e₀ : SquareShape.{u} ≅ nerve (posetSub Q₀)ᵒᵖ :=
    squareIsoNerve ≪≫ asIso (nerveMap sqToQ₀)
  let F₀ : nerve (posetSub Q₀)ᵒᵖ ⟶ C := e₀.inv ≫ τ
  have emptyBelow (w : posetSub Grid14P1.{u}) (hw : ¬ Q₀ w) :
      IsEmpty (posetSubBelow Q₀ w) := ⟨fun x ↦ by
    have h1 : (gFst w.1).val ≤ (gFst x.1.1).val := x.2.1.1
    have h2 : (gSnd w.1).val ≤ (gSnd x.1.1).val := x.2.1.2
    have ha1 : (gFst x.1.1).val ≤ 1 := x.2.2.1
    have ha2 : (gSnd x.1.1).val ≤ 1 := x.2.2.2
    exact hw ⟨show (gFst w.1).val ≤ 1 by omega, show (gSnd w.1).val ≤ 1 by omega⟩⟩
  obtain ⟨F₁, hF₁_res, hF₁_rk⟩ := exists_posetRightKan F₀ fun G w ↦ by
    by_cases hw : Q₀ w
    · exact .of_mem G hw
    · have := emptyBelow w hw
      exact .of_isEmpty G hz₀.2
  refine ⟨F₁, ?_, fun p hp hnq ↦ ?_⟩
  · have hfac : posetSquare (P := posetSub Grid14P1.{u})
        (t := ⟨g00, Or.inl ⟨by decide, by decide⟩⟩)
        (x := ⟨g10, Or.inl ⟨by decide, by decide⟩⟩)
        (y := ⟨g01, Or.inl ⟨by decide, by decide⟩⟩)
        (w := ⟨g11, Or.inl ⟨by decide, by decide⟩⟩)
        (gMk_le : g10 ≤ g00) (gMk_le : g01 ≤ g00)
        (gMk_le : g11 ≤ g10) (gMk_le : g11 ≤ g01) =
        e₀.hom ≫ nerveMap (posetSubIncl Q₀) := by
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare, e₀, Iso.trans_hom, asIso_hom]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac, Category.assoc, hF₁_res]
    exact Iso.hom_inv_id_assoc e₀ τ
  · have := emptyBelow ⟨p, hp⟩ hnq
    have hlim := (isPointwiseRightKan_posetObjProp_iff Q₀ F₁).1 hF₁_rk ⟨p, hp⟩ hnq
    exact isZero_of_isFinal hz₀ ((isFinal_iff_isLimitDiagram_posetCone_empty _ F₁ _).2 hlim)

/-- Stages 2–5 of `exists_grid14_diagram`: extend `F₁` by iterated left Kan extensions to `Grid14`,
producing the 6 unit pushout cells. -/
private theorem exists_grid14_cells (hC : IsPointed C) (hpush : AdmitsPushouts C)
    (τ : SquareShape.{u} ⟶ C) :
    ∃ G : nerve Grid14.{u}ᵒᵖ ⟶ C,
      posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
        gMk_le gMk_le gMk_le gMk_le ≫ G = τ ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex g20)) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex g31)) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex g02)) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex g13)) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g10) (x := g20)
        (y := g11) (w := g21) gMk_le gMk_le gMk_le gMk_le ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g01) (x := g11)
        (y := g02) (w := g12) gMk_le gMk_le gMk_le gMk_le ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g11) (x := g21)
        (y := g12) (w := g22) gMk_le gMk_le gMk_le gMk_le ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g21) (x := g31)
        (y := g22) (w := g32) gMk_le gMk_le gMk_le gMk_le ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g12) (x := g22)
        (y := g13) (w := g23) gMk_le gMk_le gMk_le gMk_le ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g22) (x := g32)
        (y := g23) (w := g33) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
  have hP : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c := fun p ↦ by
    obtain ⟨c, hc⟩ := (admitsPushouts_iff_exists_isInfinityColimit C).1 hpush p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩
  let P₁ := Grid14P1.{u}
  let P₂ (p : Grid14.{u}) : Prop := P₁ p ∨ p = g21 ∨ p = g12
  let P₃ (p : Grid14.{u}) : Prop := P₂ p ∨ p = g22
  let P₄ (p : Grid14.{u}) : Prop := P₃ p ∨ p = g32 ∨ p = g23
  have hP₁_00 : P₁ g00 := Or.inl ⟨by decide, by decide⟩
  have hP₁_10 : P₁ g10 := Or.inl ⟨by decide, by decide⟩
  have hP₁_01 : P₁ g01 := Or.inl ⟨by decide, by decide⟩
  have hP₁_11 : P₁ g11 := Or.inl ⟨by decide, by decide⟩
  have hP₁_20 : P₁ g20 := Or.inr (Or.inl rfl)
  have hP₁_31 : P₁ g31 := Or.inr (Or.inr (Or.inl rfl))
  have hP₁_02 : P₁ g02 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hP₁_13 : P₁ g13 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hP₂_21 : P₂ g21 := Or.inr (Or.inl rfl)
  have hP₂_12 : P₂ g12 := Or.inr (Or.inr rfl)
  have hP₃_22 : P₃ g22 := Or.inr rfl
  have hP₄_32 : P₄ g32 := Or.inr (Or.inl rfl)
  have hP₄_23 : P₄ g23 := Or.inr (Or.inr rfl)
  have hnot_P₁_21 : ¬ P₁ g21 := by
    rintro (⟨h1, _⟩ | h | h | h | h)
    · exact absurd h1 (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
  have hnot_P₁_12 : ¬ P₁ g12 := by
    rintro (⟨_, h2⟩ | h | h | h | h)
    · exact absurd h2 (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
  have hnot_P₂_22 : ¬ P₂ g22 := by
    rintro ((⟨h1, _⟩ | h | h | h | h) | h | h)
    · exact absurd h1 (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
  have hnot_P₃_32 : ¬ P₃ g32 := by
    rintro (((⟨h1, _⟩ | h | h | h | h) | h | h) | h)
    · exact absurd h1 (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
  have hnot_P₃_23 : ¬ P₃ g23 := by
    rintro (((⟨h1, _⟩ | h | h | h | h) | h | h) | h)
    · exact absurd h1 (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
  have hnot_P₄_33 : ¬ P₄ g33 := by
    rintro ((((⟨h1, _⟩ | h | h | h | h) | h | h) | h) | h | h)
    · exact absurd h1 (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
    · exact absurd (congrArg gSnd h) (by decide)
    · exact absurd (congrArg gFst h) (by decide)
  obtain ⟨F₁, hF₁_sq, hF₁_zero⟩ := exists_grid14_stage1 hC τ
  -- Covering conditions for the 6 pushout cells.
  have hcov_21 : ∀ a : posetSub P₂, (⟨g21, hP₂_21⟩ : posetSub P₂) ≤ a → P₁ a.1 →
      (⟨g20, Or.inl hP₁_20⟩ : posetSub P₂) ≤ a ∨
      (⟨g11, Or.inl hP₁_11⟩ : posetSub P₂) ≤ a := fun a hle ha ↦ by
    have h1' : (gFst a.1).val ≤ 2 := hle.1; have h2' : (gSnd a.1).val ≤ 1 := hle.2
    change ((gFst a.1).val ≤ 2 ∧ (gSnd a.1).val ≤ 0) ∨ ((gFst a.1).val ≤ 1 ∧ (gSnd a.1).val ≤ 1)
    rcases ha with ⟨h3, h4⟩ | h | h | h | h
    · exact Or.inr ⟨h3, h4⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk] at h1'; omega
    · rw [h, gSnd_gMk] at h2'; omega
    · rw [h, gSnd_gMk] at h2'; omega
  have hcov_12 : ∀ a : posetSub P₂, (⟨g12, hP₂_12⟩ : posetSub P₂) ≤ a → P₁ a.1 →
      (⟨g11, Or.inl hP₁_11⟩ : posetSub P₂) ≤ a ∨
      (⟨g02, Or.inl hP₁_02⟩ : posetSub P₂) ≤ a := fun a hle ha ↦ by
    have h1' : (gFst a.1).val ≤ 1 := hle.1; have h2' : (gSnd a.1).val ≤ 2 := hle.2
    change ((gFst a.1).val ≤ 1 ∧ (gSnd a.1).val ≤ 1) ∨ ((gFst a.1).val ≤ 0 ∧ (gSnd a.1).val ≤ 2)
    rcases ha with ⟨h3, h4⟩ | h | h | h | h
    · exact Or.inl ⟨h3, h4⟩
    · rw [h, gFst_gMk] at h1'; omega
    · rw [h, gFst_gMk] at h1'; omega
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gSnd_gMk] at h2'; omega
  have hcov_22 : ∀ a : posetSub P₃, (⟨g22, hP₃_22⟩ : posetSub P₃) ≤ a → P₂ a.1 →
      (⟨g21, Or.inl hP₂_21⟩ : posetSub P₃) ≤ a ∨
      (⟨g12, Or.inl hP₂_12⟩ : posetSub P₃) ≤ a := fun a hle ha ↦ by
    have h1' : (gFst a.1).val ≤ 2 := hle.1; have h2' : (gSnd a.1).val ≤ 2 := hle.2
    change ((gFst a.1).val ≤ 2 ∧ (gSnd a.1).val ≤ 1) ∨ ((gFst a.1).val ≤ 1 ∧ (gSnd a.1).val ≤ 2)
    rcases ha with (⟨h3, h4⟩ | h | h | h | h) | h | h
    · exact Or.inl ⟨by have : (gFst a.1).val ≤ 1 := h3; omega, h4⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk] at h1'; omega
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gSnd_gMk] at h2'; omega
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
  have hcov_32 : ∀ a : posetSub P₄, (⟨g32, hP₄_32⟩ : posetSub P₄) ≤ a → P₃ a.1 →
      (⟨g31, Or.inl (Or.inl (Or.inl hP₁_31))⟩ : posetSub P₄) ≤ a ∨
      (⟨g22, Or.inl hP₃_22⟩ : posetSub P₄) ≤ a := fun a hle ha ↦ by
    have h1' : (gFst a.1).val ≤ 3 := hle.1; have h2' : (gSnd a.1).val ≤ 2 := hle.2
    change ((gFst a.1).val ≤ 3 ∧ (gSnd a.1).val ≤ 1) ∨ ((gFst a.1).val ≤ 2 ∧ (gSnd a.1).val ≤ 2)
    rcases ha with ((⟨h3, h4⟩ | h | h | h | h) | h | h) | h
    · exact Or.inl ⟨by omega, h4⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gSnd_gMk] at h2'; omega
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
  have hcov_23 : ∀ a : posetSub P₄, (⟨g23, hP₄_23⟩ : posetSub P₄) ≤ a → P₃ a.1 →
      (⟨g22, Or.inl hP₃_22⟩ : posetSub P₄) ≤ a ∨
      (⟨g13, Or.inl (Or.inl (Or.inl hP₁_13))⟩ : posetSub P₄) ≤ a := fun a hle ha ↦ by
    have h1' : (gFst a.1).val ≤ 2 := hle.1; have h2' : (gSnd a.1).val ≤ 3 := hle.2
    change ((gFst a.1).val ≤ 2 ∧ (gSnd a.1).val ≤ 2) ∨ ((gFst a.1).val ≤ 1 ∧ (gSnd a.1).val ≤ 3)
    rcases ha with ((⟨h3, h4⟩ | h | h | h | h) | h | h) | h
    · exact Or.inr ⟨h3, by omega⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk] at h1'; omega
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
  have hcov_33 : ∀ a : Grid14.{u}, g33 ≤ a → P₄ a → g32 ≤ a ∨ g23 ≤ a :=
    fun a _ ha ↦ by
    change ((gFst a).val ≤ 3 ∧ (gSnd a).val ≤ 2) ∨ ((gFst a).val ≤ 2 ∧ (gSnd a).val ≤ 3)
    rcases ha with (((⟨h3, h4⟩ | h | h | h | h) | h | h) | h) | h | h
    · exact Or.inl ⟨by omega, by have : (gSnd a).val ≤ 1 := h4; omega⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inl ⟨by decide, by decide⟩
    · rw [h, gFst_gMk, gSnd_gMk]; exact Or.inr ⟨by decide, by decide⟩
  -- Stage 2: Left Kan extension from `P₁` to `P₂` (adds `(2,1)` and `(1,2)`).
  have h12 : ∀ p : Grid14.{u}, P₁ p → P₂ p := fun _ h ↦ Or.inl h
  have := isIso_nerveMap_posetSubInclLift h12
  obtain ⟨F₂, hF₂_res, hF₂_lk⟩ := exists_posetLeftKan (Q := fun x : posetSub P₂ ↦ P₁ x.1)
    (inv (nerveMap (posetSubInclLift h12)) ≫ F₁) fun G w ↦ by
    by_cases hw : P₁ w.1
    · exact .of_mem G hw
    · rcases w.2 with h | h | h
      · exact absurd h hw
      · have hweq : w = ⟨g21, hP₂_21⟩ := Subtype.ext h
        rw [hweq]
        exact .of_span G
          (t := ⟨g10, Or.inl hP₁_10⟩) (x := ⟨g20, Or.inl hP₁_20⟩)
          (y := ⟨g11, Or.inl hP₁_11⟩)
          (gMk_le : g20.{u} ≤ g10.{u}) (gMk_le : g11.{u} ≤ g10.{u})
          (gMk_le : g21.{u} ≤ g20.{u}) (gMk_le : g21.{u} ≤ g11.{u}) hP₁_20 hP₁_11 hP₁_10
          hcov_21 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
      · have hweq : w = ⟨g12, hP₂_12⟩ := Subtype.ext h
        rw [hweq]
        exact .of_span G
          (t := ⟨g01, Or.inl hP₁_01⟩) (x := ⟨g11, Or.inl hP₁_11⟩)
          (y := ⟨g02, Or.inl hP₁_02⟩)
          (gMk_le : g11.{u} ≤ g01.{u}) (gMk_le : g02.{u} ≤ g01.{u})
          (gMk_le : g12.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g02.{u}) hP₁_11 hP₁_02 hP₁_01
          hcov_12 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
  -- Stage 3: Left Kan extension from `P₂` to `P₃` (adds `(2,2)`).
  have h23 : ∀ p : Grid14.{u}, P₂ p → P₃ p := fun _ h ↦ Or.inl h
  have := isIso_nerveMap_posetSubInclLift h23
  obtain ⟨F₃, hF₃_res, hF₃_lk⟩ := exists_posetLeftKan (Q := fun x : posetSub P₃ ↦ P₂ x.1)
    (inv (nerveMap (posetSubInclLift h23)) ≫ F₂) fun G w ↦ by
    by_cases hw : P₂ w.1
    · exact .of_mem G hw
    · rcases w.2 with h | h
      · exact absurd h hw
      · have hweq : w = ⟨g22, hP₃_22⟩ := Subtype.ext h
        rw [hweq]
        exact .of_span G
          (t := ⟨g11, Or.inl (Or.inl hP₁_11)⟩) (x := ⟨g21, Or.inl hP₂_21⟩)
          (y := ⟨g12, Or.inl hP₂_12⟩)
          (gMk_le : g21.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g11.{u})
          (gMk_le : g22.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g12.{u}) hP₂_21 hP₂_12 (Or.inl hP₁_11)
          hcov_22 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
  -- Stage 4: Left Kan extension from `P₃` to `P₄` (adds `(3,2)` and `(2,3)`).
  have h34 : ∀ p : Grid14.{u}, P₃ p → P₄ p := fun _ h ↦ Or.inl h
  have := isIso_nerveMap_posetSubInclLift h34
  obtain ⟨F₄, hF₄_res, hF₄_lk⟩ := exists_posetLeftKan (Q := fun x : posetSub P₄ ↦ P₃ x.1)
    (inv (nerveMap (posetSubInclLift h34)) ≫ F₃) fun G w ↦ by
    by_cases hw : P₃ w.1
    · exact .of_mem G hw
    · rcases w.2 with h | h | h
      · exact absurd h hw
      · have hweq : w = ⟨g32, hP₄_32⟩ := Subtype.ext h
        rw [hweq]
        exact .of_span G
          (t := ⟨g21, Or.inl (Or.inl hP₂_21)⟩)
          (x := ⟨g31, Or.inl (Or.inl (Or.inl hP₁_31))⟩)
          (y := ⟨g22, Or.inl hP₃_22⟩)
          (gMk_le : g31.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g21.{u})
          (gMk_le : g32.{u} ≤ g31.{u}) (gMk_le : g32.{u} ≤ g22.{u}) (Or.inl (Or.inl hP₁_31)) hP₃_22 (Or.inl hP₂_21)
          hcov_32 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
      · have hweq : w = ⟨g23, hP₄_23⟩ := Subtype.ext h
        rw [hweq]
        exact .of_span G
          (t := ⟨g12, Or.inl (Or.inl hP₂_12)⟩) (x := ⟨g22, Or.inl hP₃_22⟩)
          (y := ⟨g13, Or.inl (Or.inl (Or.inl hP₁_13))⟩)
          (gMk_le : g22.{u} ≤ g12.{u}) (gMk_le : g13.{u} ≤ g12.{u})
          (gMk_le : g23.{u} ≤ g22.{u}) (gMk_le : g23.{u} ≤ g13.{u}) hP₃_22 (Or.inl (Or.inl hP₁_13)) (Or.inl hP₂_12)
          hcov_23 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
  -- Stage 5: Left Kan extension from `P₄` to `Grid14` (adds `(3,3)`).
  obtain ⟨G, hG_res, hG_lk⟩ := exists_posetLeftKan (Q := P₄) F₄ fun H w ↦ by
    by_cases hw : P₄ w
    · exact .of_mem H hw
    · have hweq : w = g33 := by
        obtain ⟨⟨⟨i, j⟩⟩, h1, h2⟩ := w
        fin_cases i <;> fin_cases j
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_00)))).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_01)))).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_02)))).elim
        · exact (h2 ⟨rfl, rfl⟩).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_10)))).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_11)))).elim
        · exact (hw (Or.inl (Or.inl hP₂_12))).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_13)))).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_20)))).elim
        · exact (hw (Or.inl (Or.inl hP₂_21))).elim
        · exact (hw (Or.inl hP₃_22)).elim
        · exact (hw hP₄_23).elim
        · exact (h1 ⟨rfl, rfl⟩).elim
        · exact (hw (Or.inl (Or.inl (Or.inl hP₁_31)))).elim
        · exact (hw hP₄_32).elim
        · rfl
      rw [hweq]
      exact .of_span H (t := g22) (x := g32) (y := g23)
        (gMk_le : g32.{u} ≤ g22.{u}) (gMk_le : g23.{u} ≤ g22.{u})
        (gMk_le : g33.{u} ≤ g32.{u}) (gMk_le : g33.{u} ≤ g23.{u}) hP₄_32 hP₄_23 (Or.inl hP₃_22)
        hcov_33 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩) hP
  -- Compute restrictions of `G` to each stage.
  let incl₁₂ : (posetSub P₁)ᵒᵖ ⥤ (posetSub P₂)ᵒᵖ := posetSubInclLift h12 ⋙ posetSubIncl _
  let incl₂₃ : (posetSub P₂)ᵒᵖ ⥤ (posetSub P₃)ᵒᵖ := posetSubInclLift h23 ⋙ posetSubIncl _
  let incl₃₄ : (posetSub P₃)ᵒᵖ ⥤ (posetSub P₄)ᵒᵖ := posetSubInclLift h34 ⋙ posetSubIncl _
  have hG₄ : nerveMap (posetSubIncl P₄) ≫ G = F₄ := hG_res
  have hG₃ : nerveMap incl₃₄ ≫ F₄ = F₃ := by
    change nerveMap (posetSubInclLift h34) ≫ nerveMap (posetSubIncl _) ≫ F₄ = F₃
    rw [hF₄_res, IsIso.hom_inv_id_assoc]
  have hG₂ : nerveMap incl₂₃ ≫ F₃ = F₂ := by
    change nerveMap (posetSubInclLift h23) ≫ nerveMap (posetSubIncl _) ≫ F₃ = F₂
    rw [hF₃_res, IsIso.hom_inv_id_assoc]
  have hG₁ : nerveMap incl₁₂ ≫ F₂ = F₁ := by
    change nerveMap (posetSubInclLift h12) ≫ nerveMap (posetSubIncl _) ≫ F₂ = F₁
    rw [hF₂_res, IsIso.hom_inv_id_assoc]
  have hG_sq : posetSquare (P := Grid14.{u}) (t := g00) (x := g10)
      (y := g01) (w := g11) gMk_le gMk_le gMk_le gMk_le ≫ G = τ := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g00) (x := g10)
        (y := g01) (w := g11) gMk_le gMk_le gMk_le gMk_le =
        posetSquare (P := posetSub Grid14P1.{u})
          (t := ⟨g00, hP₁_00⟩) (x := ⟨g10, hP₁_10⟩) (y := ⟨g01, hP₁_01⟩) (w := ⟨g11, hP₁_11⟩)
          (gMk_le : g10.{u} ≤ g00.{u}) (gMk_le : g01.{u} ≤ g00.{u})
          (gMk_le : g11.{u} ≤ g10.{u}) (gMk_le : g11.{u} ≤ g01.{u}) ≫
          nerveMap incl₁₂ ≫ nerveMap incl₂₃ ≫ nerveMap incl₃₄ ≫ nerveMap (posetSubIncl P₄) := by
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      hG₄, hG₃, hG₂, hG₁, hF₁_sq]
  have hG_zero (p : Grid14.{u}) (hp : P₁ p) (hnq : ¬(gFst p ≤ 1 ∧ gSnd p ≤ 1)) :
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex p)) := by
    have hv : (nerveMap incl₁₂ ≫ nerveMap incl₂₃ ≫ nerveMap incl₃₄ ≫
        nerveMap (posetSubIncl P₄)).app (op ⦋0⦌) (posetOpVertex (⟨p, hp⟩ : posetSub P₁)) =
        posetOpVertex p := by
      simp only [NatTrans.comp_app_apply, nerveMap_app_vertex]; rfl
    rw [← hv, ← NatTrans.comp_app_apply, Category.assoc, Category.assoc, Category.assoc,
      hG₄, hG₃, hG₂, hG₁]
    exact hF₁_zero p hp hnq
  have h10 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g10) (x := g20)
      (y := g11) (w := g21) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g10) (x := g20)
        (y := g11) (w := g21) gMk_le gMk_le gMk_le gMk_le ≫ G =
        posetSquare (P := posetSub P₂) (t := ⟨g10, Or.inl hP₁_10⟩)
          (x := ⟨g20, Or.inl hP₁_20⟩) (y := ⟨g11, Or.inl hP₁_11⟩)
          (w := ⟨g21, hP₂_21⟩) (gMk_le : g20.{u} ≤ g10.{u}) (gMk_le : g11.{u} ≤ g10.{u})
          (gMk_le : g21.{u} ≤ g20.{u}) (gMk_le : g21.{u} ≤ g11.{u}) ≫ F₂ := by
      rw [← hG₂, ← hG₃, ← hG₄, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac]
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ F₂).1 hF₂_lk ⟨g21, hP₂_21⟩ hnot_P₁_21
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
      (Q := fun x : posetSub P₂ ↦ P₁ x.1) F₂
      (t := ⟨g10, Or.inl hP₁_10⟩) (x := ⟨g20, Or.inl hP₁_20⟩)
      (y := ⟨g11, Or.inl hP₁_11⟩) (w := ⟨g21, hP₂_21⟩)
      (gMk_le : g20.{u} ≤ g10.{u}) (gMk_le : g11.{u} ≤ g10.{u})
      (gMk_le : g21.{u} ≤ g20.{u}) (gMk_le : g21.{u} ≤ g11.{u}) hP₁_20 hP₁_11 hP₁_10
      hcov_21 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  have h01 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g01) (x := g11)
      (y := g02) (w := g12) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g01) (x := g11)
        (y := g02) (w := g12) gMk_le gMk_le gMk_le gMk_le ≫ G =
        posetSquare (P := posetSub P₂) (t := ⟨g01, Or.inl hP₁_01⟩)
          (x := ⟨g11, Or.inl hP₁_11⟩) (y := ⟨g02, Or.inl hP₁_02⟩)
          (w := ⟨g12, hP₂_12⟩) (gMk_le : g11.{u} ≤ g01.{u}) (gMk_le : g02.{u} ≤ g01.{u})
          (gMk_le : g12.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g02.{u}) ≫ F₂ := by
      rw [← hG₂, ← hG₃, ← hG₄, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac]
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ F₂).1 hF₂_lk ⟨g12, hP₂_12⟩ hnot_P₁_12
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
      (Q := fun x : posetSub P₂ ↦ P₁ x.1) F₂
      (t := ⟨g01, Or.inl hP₁_01⟩) (x := ⟨g11, Or.inl hP₁_11⟩)
      (y := ⟨g02, Or.inl hP₁_02⟩) (w := ⟨g12, hP₂_12⟩)
      (gMk_le : g11.{u} ≤ g01.{u}) (gMk_le : g02.{u} ≤ g01.{u})
      (gMk_le : g12.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g02.{u}) hP₁_11 hP₁_02 hP₁_01
      hcov_12 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  have h11 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g11) (x := g21)
      (y := g12) (w := g22) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g11) (x := g21)
        (y := g12) (w := g22) gMk_le gMk_le gMk_le gMk_le ≫ G =
        posetSquare (P := posetSub P₃) (t := ⟨g11, Or.inl (Or.inl hP₁_11)⟩)
          (x := ⟨g21, Or.inl hP₂_21⟩) (y := ⟨g12, Or.inl hP₂_12⟩)
          (w := ⟨g22, hP₃_22⟩) (gMk_le : g21.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g11.{u})
          (gMk_le : g22.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g12.{u}) ≫ F₃ := by
      rw [← hG₃, ← hG₄, ← Category.assoc, ← Category.assoc]
      congr 1
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac]
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ F₃).1 hF₃_lk ⟨g22, hP₃_22⟩ hnot_P₂_22
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
      (Q := fun x : posetSub P₃ ↦ P₂ x.1) F₃
      (t := ⟨g11, Or.inl (Or.inl hP₁_11)⟩) (x := ⟨g21, Or.inl hP₂_21⟩)
      (y := ⟨g12, Or.inl hP₂_12⟩) (w := ⟨g22, hP₃_22⟩)
      (gMk_le : g21.{u} ≤ g11.{u}) (gMk_le : g12.{u} ≤ g11.{u})
      (gMk_le : g22.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g12.{u}) hP₂_21 hP₂_12 (Or.inl hP₁_11)
      hcov_22 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  have h21 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g21) (x := g31)
      (y := g22) (w := g32) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g21) (x := g31)
        (y := g22) (w := g32) gMk_le gMk_le gMk_le gMk_le ≫ G =
        posetSquare (P := posetSub P₄) (t := ⟨g21, Or.inl (Or.inl hP₂_21)⟩)
          (x := ⟨g31, Or.inl (Or.inl (Or.inl hP₁_31))⟩)
          (y := ⟨g22, Or.inl hP₃_22⟩) (w := ⟨g32, hP₄_32⟩)
          (gMk_le : g31.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g21.{u})
          (gMk_le : g32.{u} ≤ g31.{u}) (gMk_le : g32.{u} ≤ g22.{u}) ≫ F₄ := by
      rw [← hG₄, ← Category.assoc]
      congr 1
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac]
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ F₄).1 hF₄_lk ⟨g32, hP₄_32⟩ hnot_P₃_32
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
      (Q := fun x : posetSub P₄ ↦ P₃ x.1) F₄
      (t := ⟨g21, Or.inl (Or.inl hP₂_21)⟩) (x := ⟨g31, Or.inl (Or.inl (Or.inl hP₁_31))⟩)
      (y := ⟨g22, Or.inl hP₃_22⟩) (w := ⟨g32, hP₄_32⟩)
      (gMk_le : g31.{u} ≤ g21.{u}) (gMk_le : g22.{u} ≤ g21.{u})
      (gMk_le : g32.{u} ≤ g31.{u}) (gMk_le : g32.{u} ≤ g22.{u})
      (Or.inl (Or.inl hP₁_31)) hP₃_22 (Or.inl hP₂_21)
      hcov_32 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  have h12' : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g12) (x := g22)
      (y := g13) (w := g23) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hfac : posetSquare (P := Grid14.{u}) (t := g12) (x := g22)
        (y := g13) (w := g23) gMk_le gMk_le gMk_le gMk_le ≫ G =
        posetSquare (P := posetSub P₄) (t := ⟨g12, Or.inl (Or.inl hP₂_12)⟩)
          (x := ⟨g22, Or.inl hP₃_22⟩)
          (y := ⟨g13, Or.inl (Or.inl (Or.inl hP₁_13))⟩) (w := ⟨g23, hP₄_23⟩)
          (gMk_le : g22.{u} ≤ g12.{u}) (gMk_le : g13.{u} ≤ g12.{u})
          (gMk_le : g23.{u} ≤ g22.{u}) (gMk_le : g23.{u} ≤ g13.{u}) ≫ F₄ := by
      rw [← hG₄, ← Category.assoc]
      congr 1
      refine posetSquare_hom_ext fun i j ↦ ?_
      dsimp only [posetSquare]
      simp only [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hfac]
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ F₄).1 hF₄_lk ⟨g23, hP₄_23⟩ hnot_P₃_23
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare
      (Q := fun x : posetSub P₄ ↦ P₃ x.1) F₄
      (t := ⟨g12, Or.inl (Or.inl hP₂_12)⟩) (x := ⟨g22, Or.inl hP₃_22⟩)
      (y := ⟨g13, Or.inl (Or.inl (Or.inl hP₁_13))⟩) (w := ⟨g23, hP₄_23⟩)
      (gMk_le : g22.{u} ≤ g12.{u}) (gMk_le : g13.{u} ≤ g12.{u})
      (gMk_le : g23.{u} ≤ g22.{u}) (gMk_le : g23.{u} ≤ g13.{u})
      hP₃_22 (Or.inl (Or.inl hP₁_13)) (Or.inl hP₂_12)
      hcov_23 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  have h22 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g22) (x := g32)
      (y := g23) (w := g33) gMk_le gMk_le gMk_le gMk_le ≫ G) := by
    have hcol := (isPointwiseLeftKan_posetObjProp_iff _ G).1 hG_lk g33 hnot_P₄_33
    exact (isColimitDiagram_posetCocone_iff_isPushoutSquare_posetSquare (Q := P₄) G
      (t := g22) (x := g32) (y := g23) (w := g33)
      (gMk_le : g32.{u} ≤ g22.{u}) (gMk_le : g23.{u} ≤ g22.{u})
      (gMk_le : g33.{u} ≤ g32.{u}) (gMk_le : g33.{u} ≤ g23.{u}) hP₄_32 hP₄_23 (Or.inl hP₃_22)
      hcov_33 (fun _ _ hx hy ↦ ⟨hy.1, hx.2⟩)).1 hcol
  exact ⟨G, hG_sq,
    hG_zero g20 hP₁_20 (by intro h; exact absurd h.1 (by decide)),
    hG_zero g31 hP₁_31 (by intro h; exact absurd h.1 (by decide)),
    hG_zero g02 hP₁_02 (by intro h; exact absurd h.2 (by decide)),
    hG_zero g13 hP₁_13 (by intro h; exact absurd h.2 (by decide)),
    h10, h01, h11, h21, h12', h22⟩

/-- Extend any pushout square `τ` in a pointed quasicategory with pushouts to a 14-vertex diagram
`G : nerve Grid14ᵒᵖ ⟶ C` restricting to `τ` on `{0, 1} × {0, 1}`, zero on `(2,0), (3,1), (0,2),
(1,3)`, and whose four big squares extracted by `gridPhi` are suspension squares. -/
private theorem exists_grid14_diagram (hC : IsPointed C) (hpush : AdmitsPushouts C)
    (τ : SquareShape.{u} ⟶ C) (hτ : IsPushoutSquare τ) :
    ∃ G : nerve Grid14.{u}ᵒᵖ ⟶ C,
      posetSquare (P := Grid14.{u}) (t := gMk 0 0) (x := gMk 1 0) (y := gMk 0 1) (w := gMk 1 1)
        (gMk_le) (gMk_le) (gMk_le) (gMk_le) ≫ G = τ ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex (gMk 2 0))) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex (gMk 3 1))) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex (gMk 0 2))) ∧
      IsZero C (G.app (op ⦋0⦌) (posetOpVertex (gMk 1 3))) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 0 0) (x := gMk 2 0)
        (y := gMk 0 2) (w := gMk 2 2) (gMk_le) (gMk_le) (gMk_le) (gMk_le) ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 1 0) (x := gMk 2 0)
        (y := gMk 1 3) (w := gMk 2 3) (gMk_le) (gMk_le) (gMk_le) (gMk_le) ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 0 1) (x := gMk 3 1)
        (y := gMk 0 2) (w := gMk 3 2) (gMk_le) (gMk_le) (gMk_le) (gMk_le) ≫ G) ∧
      IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 1 1) (x := gMk 3 1)
        (y := gMk 1 3) (w := gMk 3 3) (gMk_le) (gMk_le) (gMk_le) (gMk_le) ≫ G) := by
  obtain ⟨G, hG_sq, hz20, hz31, hz02, hz13, h10, h01, h11, h21, h12', h22⟩ :=
    exists_grid14_cells hC hpush τ
  have h00 : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := g00) (x := g10)
      (y := g01) (w := g11) gMk_le gMk_le gMk_le gMk_le ≫ G) :=
    hG_sq.symm ▸ hτ
  have hW : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 0 0) (x := gMk 2 0)
      (y := gMk 0 2) (w := gMk 2 2) gMk_le gMk_le gMk_le gMk_le ≫ G) :=
    isPushoutSquare_posetSquare_paste_vert G _ _ _ _ _ _ _
      (isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _ h00 h10)
      (isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _ h01 h11)
  have hX : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 1 0) (x := gMk 2 0)
      (y := gMk 1 3) (w := gMk 2 3) gMk_le gMk_le gMk_le gMk_le ≫ G) :=
    isPushoutSquare_posetSquare_paste_vert G _ _ _ _ _ _ _
      (isPushoutSquare_posetSquare_paste_vert G _ _ _ _ _ _ _ h10 h11) h12'
  have hY : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 0 1) (x := gMk 3 1)
      (y := gMk 0 2) (w := gMk 3 2) gMk_le gMk_le gMk_le gMk_le ≫ G) :=
    isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _
      (isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _ h01 h11) h21
  have hZ : IsPushoutSquare (posetSquare (P := Grid14.{u}) (t := gMk 1 1) (x := gMk 3 1)
      (y := gMk 1 3) (w := gMk 3 3) gMk_le gMk_le gMk_le gMk_le ≫ G) :=
    isPushoutSquare_posetSquare_paste_vert G _ _ _ _ _ _ _
      (isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _ h11 h21)
      (isPushoutSquare_posetSquare_paste_horiz G _ _ _ _ _ _ _ h12' h22)
  exact ⟨G, hG_sq, hz20, hz31, hz02, hz13, hW, hX, hY, hZ⟩

/-! ### Step 3: Adjunction unit on zero squares and pullback-edge equivalence detection -/

omit [C.Quasicategory] in
/-- Abstract helper for `exists_zeroSquares_loopUnit`: if an adjunction unit `η : 𝟙 Z ⟶ F ≫ G`
restricts along a fully faithful inclusion `incl : Lp ⟶ Z` such that `incl ≫ F` is fully faithful
and `tLp : C ⟶ Lp` is a section (`tLp ≫ incl = G`, `tLp ≫ incl ≫ F = 𝟙 C`), then `η` is an
equivalence at every object in the image of `incl`. -/
private theorem isIso_adjunctionUnit_of_retract_subcat
    {Z Lp : SSet.{u}} [Z.Quasicategory] [Lp.Quasicategory]
    {F : Z ⟶ C} {G : C ⟶ Z} (η : AdjunctionUnitTransformation F G)
    (hη : ∀ (x : Z _⦋0⦌) (y : C _⦋0⦌),
      Function.Bijective fun (f : mk (F.app (op ⦋0⦌) x) ⟶ mk y) ↦
        homMk (η.component x) ≫ (mapHomotopyCategory G).map f)
    {incl : Lp ⟶ Z} {tLp : C ⟶ Lp}
    (ff_incl : (mapHomotopyCategory incl).FullyFaithful)
    (ff_proj : (mapHomotopyCategory (incl ≫ F)).FullyFaithful)
    (htLp : tLp ≫ incl = G) (htLp_proj : tLp ≫ (incl ≫ F) = 𝟙 C)
    (q_lp : Lp _⦋0⦌) :
    IsIso (homMk (η.component (incl.app (op ⦋0⦌) q_lp))) := by
  let I := mapHomotopyCategory incl
  let P := mapHomotopyCategory (incl ≫ F)
  let T := mapHomotopyCategory tLp
  let eG : T ⋙ I ≅ mapHomotopyCategory G :=
    eqToIso (congrArg Cat.Hom.toFunctor
      ((SSet.hoFunctor.map_comp tLp incl).symm.trans (congrArg SSet.hoFunctor.map htLp)))
  let eId : T ⋙ P ≅ 𝟭 C.HomotopyCategory :=
    eqToIso (congrArg Cat.Hom.toFunctor
      (((SSet.hoFunctor.map_comp tLp (incl ≫ F)).symm.trans
        (congrArg SSet.hoFunctor.map htLp_proj)).trans (SSet.hoFunctor.map_id C)))
  let q : Z _⦋0⦌ := incl.app (op ⦋0⦌) q_lp
  let y₀ : C _⦋0⦌ := F.app (op ⦋0⦌) q
  let ηq : I.obj (mk q_lp) ⟶ (mapHomotopyCategory G).obj (mk y₀) := homMk (η.component q)
  let η_hom : I.obj (mk q_lp) ⟶ I.obj (T.obj (mk y₀)) :=
    ηq ≫ eG.inv.app (mk y₀)
  obtain ⟨u, hu⟩ := ff_incl.map_surjective η_hom
  have hiso_P_u : IsIso (P.map u) := by
    refine isIso_of_bijective_precomp (P.map u) fun A ↦ ?_
    induction A using HomotopyCategory.rec with | mk y => ?_
    have hbij : Function.Bijective fun (f : mk y₀ ⟶ mk y) ↦ ηq ≫ (mapHomotopyCategory G).map f :=
      hη q y
    let e₁ : (P.obj (T.obj (mk y₀)) ⟶ mk y) ≃ (mk y₀ ⟶ mk y) :=
      Iso.homCongr (eId.app (mk y₀)) (Iso.refl (mk y))
    let e₂ : (I.obj (mk q_lp) ⟶ (mapHomotopyCategory G).obj (mk y)) ≃
        (P.obj (mk q_lp) ⟶ P.obj (T.obj (mk y))) :=
      (Iso.homCongr (Iso.refl _) (eG.app (mk y)).symm).trans
        (ff_incl.homEquiv.symm.trans ff_proj.homEquiv)
    let e₃ : (P.obj (mk q_lp) ⟶ P.obj (T.obj (mk y))) ≃ (P.obj (mk q_lp) ⟶ mk y) :=
      Iso.homCongr (Iso.refl _) (eId.app (mk y))
    have he₁ (g : P.obj (T.obj (mk y₀)) ⟶ mk y) : e₁ g = eId.inv.app (mk y₀) ≫ g := by
      simp [e₁]
    have he₂ (h : I.obj (mk q_lp) ⟶ (mapHomotopyCategory G).obj (mk y)) :
        e₂ h = P.map (ff_incl.preimage (h ≫ eG.inv.app (mk y))) := by
      simp only [e₂, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
        Category.id_comp, Functor.FullyFaithful.homEquiv_apply,
        Functor.FullyFaithful.homEquiv_symm_apply]
      rfl
    have he₃ (k : P.obj (mk q_lp) ⟶ P.obj (T.obj (mk y))) :
        e₃ k = k ≫ eId.hom.app (mk y) := by
      simp [e₃]
    have hcomp_eq : (fun g : P.obj (T.obj (mk y₀)) ⟶ mk y ↦ P.map u ≫ g) =
        e₃ ∘ e₂ ∘ (fun f : mk y₀ ⟶ mk y ↦ ηq ≫ (mapHomotopyCategory G).map f) ∘ e₁ := by
      funext g
      let f : mk y₀ ⟶ mk y := eId.inv.app (mk y₀) ≫ g
      have harg : (ηq ≫ (mapHomotopyCategory G).map f) ≫ eG.inv.app (mk y) =
          I.map (u ≫ T.map f) :=
        calc
          (ηq ≫ (mapHomotopyCategory G).map f) ≫ eG.inv.app (mk y)
            = ηq ≫ ((mapHomotopyCategory G).map f ≫ eG.inv.app (mk y)) :=
              Category.assoc _ _ _
          _ = ηq ≫ (eG.inv.app (mk y₀) ≫ I.map (T.map f)) :=
              congrArg (ηq ≫ ·) (eG.inv.naturality f)
          _ = η_hom ≫ I.map (T.map f) := (Category.assoc _ _ _).symm
          _ = I.map u ≫ I.map (T.map f) := congrArg (· ≫ _) hu.symm
          _ = I.map (u ≫ T.map f) := (I.map_comp u (T.map f)).symm
      have hnat : P.map (T.map f) ≫ eId.hom.app (mk y) = eId.hom.app (mk y₀) ≫ f :=
        eId.hom.naturality f
      have hf_eq : eId.hom.app (mk y₀) ≫ f = g :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g) (Iso.hom_inv_id_app eId (mk y₀))).trans (Category.id_comp g))
      calc
        P.map u ≫ g
          = P.map u ≫ (eId.hom.app (mk y₀) ≫ f) := congrArg (P.map u ≫ ·) hf_eq.symm
        _ = P.map u ≫ (P.map (T.map f) ≫ eId.hom.app (mk y)) := congrArg (P.map u ≫ ·) hnat.symm
        _ = (P.map u ≫ P.map (T.map f)) ≫ eId.hom.app (mk y) := (Category.assoc _ _ _).symm
        _ = P.map (u ≫ T.map f) ≫ eId.hom.app (mk y) :=
            congrArg (· ≫ _) (P.map_comp u (T.map f)).symm
        _ = P.map (ff_incl.preimage (I.map (u ≫ T.map f))) ≫ eId.hom.app (mk y) :=
            congrArg (fun x ↦ P.map x ≫ eId.hom.app (mk y)) (ff_incl.preimage_map (u ≫ T.map f)).symm
        _ = P.map (ff_incl.preimage ((ηq ≫ (mapHomotopyCategory G).map f) ≫
              eG.inv.app (mk y))) ≫ eId.hom.app (mk y) :=
            congrArg (fun x ↦ P.map (ff_incl.preimage x) ≫ eId.hom.app (mk y)) harg.symm
        _ = e₃ (P.map (ff_incl.preimage ((ηq ≫ (mapHomotopyCategory G).map f) ≫
              eG.inv.app (mk y)))) := (he₃ _).symm
        _ = e₃ (e₂ (ηq ≫ (mapHomotopyCategory G).map f)) :=
            congrArg e₃ (he₂ (ηq ≫ (mapHomotopyCategory G).map f)).symm
        _ = e₃ (e₂ (ηq ≫ (mapHomotopyCategory G).map (e₁ g))) :=
            congrArg (fun (x : mk y₀ ⟶ mk y) ↦ e₃ (e₂ (ηq ≫ (mapHomotopyCategory G).map x)))
              (he₁ g).symm
    rw [hcomp_eq]
    exact e₃.bijective.comp (e₂.bijective.comp (hbij.comp e₁.bijective))
  have : IsIso u := ff_proj.isIso_of_isIso_map u
  have hη_hom : IsIso η_hom := by rw [← hu]; exact I.map_isIso u
  have heq : ηq = η_hom ≫ eG.hom.app (mk y₀) :=
    ((Category.comp_id _).symm.trans
      (congrArg (ηq ≫ ·) (Iso.inv_hom_id_app eG (mk y₀)).symm)).trans
      (Category.assoc _ _ _).symm
  change IsIso ηq
  exact heq.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hη_hom (eG.app (mk y₀)).isIso_hom

/-- The full subcategory of squares with zero objects at `10` and `01`. -/
private abbrev zeroSquares (C : SSet.{u}) : ((ihom SquareShape.{u}).obj C).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun q ↦
    ∃ X Y, IsZeroSquare X Y (HomotopyCategory.objEquiv q)

/-- The evaluation at `11` on `zeroSquares C` is left adjoint to a lifted loop section, and its
adjunction unit is an equivalence at every loop square. -/
private theorem exists_zeroSquares_loopUnit (hC : IsPointed C) (hpull : AdmitsPullbacks C)
    {t : C ⟶ (ihom SquareShape.{u}).obj C} (ht : IsLoopSection t) :
    let Z := zeroSquares C
    let t' : C ⟶ (Z : SSet.{u}) :=
      Subcomplex.lift t (range_le_fullSubcategory_of_vertices _ _ fun x ↦
        ⟨_, _, (ht.isLoopSquare x).toIsZeroSquare⟩)
    ∃ η : AdjunctionUnitTransformation (Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) t',
      ∀ (q : (Z : SSet.{u}) _⦋0⦌),
        IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm q.1) →
        IsIso (homMk ((η.component q).map (Z.ι ≫ evalAtVertex (squareShapeVertex 0 0) C))) := by
  intro Z t'
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  have : (Z : SSet.{u}).Quasicategory := by unfold Z zeroSquares; infer_instance
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : (Z : SSet.{u}).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : ((ihom SquareShape.{u}).obj C).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have : ((ihom SquareShape.{u}).obj C.op).Quasicategory := quasicategory_ihom _ C.op
  have ht' : t' ≫ Z.ι = t := Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful Z.ι := isFullyFaithful_fullSubcategory_ι _
  have hZ (q : (Z : SSet.{u}) _⦋0⦌) : ∃ X Y, IsZeroSquare X Y (Z.ι.app _ q) :=
    (mem_fullSubcategory_obj_zero _ _).1 q.2
  have hadj : IsQuasicategoryLeftAdjoint (Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) t' := by
    have hj : SimplicialMap.IsFullyFaithful (opFunctor.map Z.ι ≫ (squaresOpIso C).hom) := by
      rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
      exact fun x y ↦ hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
        ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          _).1 (SimplicialMap.isFullyFaithful_op hι) x y)
        (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
    have hsec : opFunctor.map t' ≫
        (opFunctor.map Z.ι ≫ (squaresOpIso C).hom) ≫ evalAtVertex (squareShapeVertex 0 0) C.op =
        𝟙 C.op := by
      have h := ht.isSuspensionSection_oppositeSection.comp_evalAtVertex_zero_zero
      rwa [oppositeSection, ← ht', Functor.map_comp, Category.assoc, Category.assoc] at h
    have hop : IsQuasicategoryLeftAdjoint (opFunctor.map t')
        ((opFunctor.map Z.ι ≫ (squaresOpIso C).hom) ≫ evalAtVertex (squareShapeVertex 0 0) C.op) := by
      refine isQuasicategoryLeftAdjoint_of_section ((Category.assoc _ _ _).symm.trans hsec)
        fun x q ↦ ?_
      refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
        ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          _).1 hj _ _) ?_
      obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
      obtain ⟨q, rfl⟩ := opObjEquiv.symm.surjective q
      obtain ⟨X, Y, hq⟩ := hZ q
      have hq' := isZeroSquare_squaresOpIso_iff.2 hq
      have hx' := (ht.isSuspensionSection_oppositeSection.isSuspensionSquare
        (opObjEquiv.symm x)).isPushoutSquare
      have hfx : (opFunctor.map Z.ι ≫ (squaresOpIso C).hom).app (op ⦋0⦌)
          ((opFunctor.map t').app (op ⦋0⦌) (opObjEquiv.symm x)) =
          (oppositeSection t).app (op ⦋0⦌) (opObjEquiv.symm x) := by
        rw [← NatTrans.comp_app_apply, ← Category.assoc, ← Functor.map_comp, ht']; rfl
      rw [hfx]
      obtain ⟨σ, hσ⟩ := (functionSpaceVertexEquiv _ C.op).surjective
        ((oppositeSection t).app (op ⦋0⦌) (opObjEquiv.symm x))
      obtain ⟨τ, hτ⟩ := (functionSpaceVertexEquiv _ C.op).surjective
        ((opFunctor.map Z.ι ≫ (squaresOpIso C).hom).app (op ⦋0⦌) (opObjEquiv.symm q))
      rw [← hσ, Equiv.symm_apply_apply] at hx'
      have h₁₀ : IsFinal C.op ((evalAtVertex (squareShapeVertex 1 0) C.op).app (op ⦋0⦌)
          ((opFunctor.map Z.ι ≫ (squaresOpIso C).hom).app (op ⦋0⦌) (opObjEquiv.symm q))) :=
        hq'.one_zero.2
      have h₀₁ : IsFinal C.op ((evalAtVertex (squareShapeVertex 0 1) C.op).app (op ⦋0⦌)
          ((opFunctor.map Z.ι ≫ (squaresOpIso C).hom).app (op ⦋0⦌) (opObjEquiv.symm q))) :=
        hq'.zero_one.2
      rw [← hτ, evalAtVertex_app_functionSpaceVertexEquiv] at h₁₀ h₀₁
      have h := hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero hx' h₁₀ h₀₁
      rwa [hσ, hτ] at h
    rw [Category.assoc, squaresOpIso_hom_comp_evalAtVertex, ← Functor.map_comp] at hop
    exact isQuasicategoryLeftAdjoint_of_op hop
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hadj
  refine ⟨η, fun q hpb ↦ ?_⟩
  obtain ⟨L, X, hq_zero⟩ := hZ q
  have hq_loop : IsLoopSquare L X q.1 := ⟨hq_zero, hpb⟩
  let P_loop : ObjectProperty ((ihom SquareShape.{u}).obj C).HomotopyCategory := fun v ↦
    ∃ l y, IsLoopSquare l y (HomotopyCategory.objEquiv v)
  let Lp := HigherToposTheory.fullSubcategory _ P_loop
  have : (Lp : SSet.{u}).Quasicategory := by unfold Lp; infer_instance
  let incl : (Lp : SSet.{u}) ⟶ (Z : SSet.{u}) :=
    Subcomplex.lift Lp.ι (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨l, y, hv⟩ := (mem_fullSubcategory_obj_zero P_loop _).1 v.2
      exact ⟨l, y, hv.toIsZeroSquare⟩)
  have hincl : incl ≫ Z.ι = Lp.ι := Subcomplex.lift_ι _ _
  have htriv : trivialKanFibrations (incl ≫ Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) := by
    rw [← Category.assoc, hincl, trivialKanFibrations, ← SSet.rlp_monomorphisms]
    intro A B i hi
    have : Mono i := hi
    refine ⟨fun {f b} sq ↦ ?_⟩
    obtain ⟨c, h₁, h₂, h₃⟩ := exists_extension_isLoopSquare hC (hasFiber_of_admitsPullbacks hC hpull)
      i (f ≫ Lp.ι) (fun x ↦ (mem_fullSubcategory_obj_zero P_loop _).1 (f.app _ x).2) b
      ((Category.assoc _ _ _).trans sq.w)
    exact ⟨⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices P_loop _ h₁),
      (cancel_mono Lp.ι).1 h₂, h₃⟩⟩
  have hproj_eq : SSet.categoricalEquivalences
      (incl ≫ Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact htriv)
  obtain ⟨ff_proj⟩ := (isFullyFaithful_of_categoricalEquivalences hproj_eq).ordinary
  obtain ⟨ffZ⟩ := hι.ordinary
  obtain ⟨ffLp⟩ := (isFullyFaithful_fullSubcategory_ι P_loop).ordinary
  let eComp : mapHomotopyCategory incl ⋙ mapHomotopyCategory Z.ι ≅ mapHomotopyCategory Lp.ι :=
    eqToIso (congrArg Cat.Hom.toFunctor
      ((SSet.hoFunctor.map_comp incl Z.ι).symm.trans (congrArg SSet.hoFunctor.map hincl)))
  have hcomp_ff : (mapHomotopyCategory incl ⋙ mapHomotopyCategory Z.ι).FullyFaithful :=
    ffLp.ofIso eComp.symm
  let ff_incl : (mapHomotopyCategory incl).FullyFaithful :=
    { preimage := fun f ↦ hcomp_ff.preimage ((mapHomotopyCategory Z.ι).map f)
      map_preimage := fun f ↦ ffZ.map_injective (hcomp_ff.map_preimage _)
      preimage_map := fun f ↦ hcomp_ff.preimage_map f }
  let tLp : C ⟶ (Lp : SSet.{u}) :=
    Subcomplex.lift t (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ⟨_, x, ht.isLoopSquare x⟩)
  have htLp : tLp ≫ incl = t' := (cancel_mono Z.ι).1 (by
    rw [Category.assoc, hincl, Subcomplex.lift_ι, ht'])
  have htLp_proj : tLp ≫ (incl ≫ Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) = 𝟙 C := by
    rw [← Category.assoc, htLp, ← Category.assoc, ht', ht.comp_evalAtVertex_one_one]
  let q_lp : (Lp : SSet.{u}) _⦋0⦌ := ⟨q.1, (mem_fullSubcategory_obj_zero _ _).2 ⟨L, X, hq_loop⟩⟩
  have hq_lp : incl.app (op ⦋0⦌) q_lp = q := Subtype.ext rfl
  have hiso_comp : IsIso (homMk (η.component q)) := by
    have h := isIso_adjunctionUnit_of_retract_subcat η (η.bijective_component_comp hη)
      ff_incl ff_proj htLp htLp_proj q_lp
    rwa [hq_lp] at h
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact (mapHomotopyCategory (Z.ι ≫ evalAtVertex (squareShapeVertex 0 0) C)).map_isIso _

/-- If a map of pullback squares `r : Δ[1] ⟶ Fun(Square, C)` is an equivalence on the three
cospan vertices `10`, `01`, `11`, then it is also an equivalence on the `00` vertex. -/
private theorem isEquivalenceEdge_evalAtVertex_zero_zero_of_pullback_edge
    (hpull : AdmitsPullbacks C) (r : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj C)
    (hr₀ : IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm
      (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (hr₁ : IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm
      (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (h10 : IsEquivalenceEdge (r ≫ evalAtVertex (squareShapeVertex 1 0) C))
    (h01 : IsEquivalenceEdge (r ≫ evalAtVertex (squareShapeVertex 0 1) C))
    (h11 : IsEquivalenceEdge (r ≫ evalAtVertex (squareShapeVertex 1 1) C)) :
    IsEquivalenceEdge (r ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  have : ((ihom SquareShape.{u}).obj C.op).Quasicategory := quasicategory_ihom _ C.op
  have : (Λ[2, 0] : SSet.{u}).Quasicategory := Span.quasicategory_span
  have : ((ihom (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))).obj C.op).Quasicategory :=
    quasicategory_ihom _ C.op
  have : ((ihom (Λ[2, 0] : SSet.{u})).obj C.op).Quasicategory := quasicategory_ihom _ C.op
  let rOp : (Δ[1] : SSet.{u}) ⟶
      (ihom (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))).obj C.op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map r ≫ (squaresOpIso C).hom ≫
      (pre horn20RightConeIsoSquare.hom).app C.op
  let L : ObjectProperty
      ((ihom (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))).obj C.op).HomotopyCategory :=
    fun X ↦ IsColimitDiagram ((functionSpaceVertexEquiv _ C.op).symm (HomotopyCategory.objEquiv X))
  have hrOp_mem (j : Fin 2) :
      rOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) ∈ (fullSubcategory _ L).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero]
    change IsColimitDiagram ((functionSpaceVertexEquiv _ C.op).symm _)
    have h0 : ((stdSimplex.opIso ⦋1⦌).inv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        opObjEquiv.symm (stdSimplex.obj₀Equiv.symm j.rev) := by
      fin_cases j <;> rfl
    have hstep : rOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        functionSpaceVertexEquiv _ C.op (horn20RightConeIsoSquare.hom ≫
          oppositeSquare ((functionSpaceVertexEquiv _ C).symm
            (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j.rev)))) := by
      dsimp only [rOp]
      rw [NatTrans.comp_app_apply, h0, NatTrans.comp_app_apply]
      change ((pre horn20RightConeIsoSquare.hom).app C.op).app (op ⦋0⦌)
        ((squaresOpIso C).hom.app (op ⦋0⦌)
          (opObjEquiv.symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j.rev)))) = _
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv SquareShape.{u} C)
        (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j.rev)), squaresOpIso_hom_app,
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    change IsColimitDiagram ((functionSpaceVertexEquiv _ C.op).symm
      (rOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
    rw [hstep, Equiv.symm_apply_apply]
    change IsPushoutSquare (oppositeSquare _)
    rw [isPushoutSquare_oppositeSquare_iff]
    fin_cases j
    · exact hr₁
    · exact hr₀
  let rL : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory _ L : SSet.{u}) :=
    Subcomplex.lift rOp (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      exact (mem_fullSubcategory_obj_zero _ _).1 (hrOp_mem j))
  have hrL : rL ≫ (fullSubcategory _ L).ι = rOp := Subcomplex.lift_ι _ _
  let Top : ObjectProperty ((ihom (Λ[2, 0] : SSet.{u})).obj C.op).HomotopyCategory := ⊤
  let hLT : ∀ c : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C.op,
      functionSpaceVertexEquiv _ C.op c ∈ (fullSubcategory _ L).obj (op ⦋0⦌) →
      functionSpaceVertexEquiv _ C.op (simplicialJoinInl _ Δ[0] ≫ c) ∈
        (fullSubcategory _ Top).obj (op ⦋0⦌) :=
    fun _ _ ↦ (mem_fullSubcategory_obj_zero _ _).2 trivial
  let res : (fullSubcategory _ L : SSet.{u}) ⟶ (fullSubcategory _ Top : SSet.{u}) :=
    fullSubcategoryPre (C := C.op) (P := L) (Q := Top) (simplicialJoinInl _ Δ[0]) hLT
  have hresι : res ≫ (fullSubcategory _ Top).ι =
      (fullSubcategory _ L).ι ≫ (pre (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])).app C.op :=
    fullSubcategoryPre_ι (P := L) (Q := Top) (simplicialJoinInl _ Δ[0]) hLT
  have htriv : trivialKanFibrations res :=
    trivialKanFibrations_colimitCones (C := C.op) (L := L) (M := Top)
      (fun c ↦ by
        change IsColimitDiagram ((functionSpaceVertexEquiv _ C.op).symm
          (functionSpaceVertexEquiv _ C.op c)) ↔ _ ∧ True
        rw [Equiv.symm_apply_apply, and_true])
      (fun d _ ↦ admitsPushouts_op_of_admitsPullbacks hpull d)
      hresι
  have hres_eq : SSet.categoricalEquivalences res :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact htriv)
  have hbase_eq : IsEquivalenceEdge
      (rOp ≫ (pre (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])).app C.op) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    rw [← comp_evalAtVertex, Category.assoc, pre_app_comp_evalAtVertex]
    have hcomp : rOp ≫ evalAtVertex ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌) v) C.op =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map r ≫ (squaresOpIso C).hom ≫
          evalAtVertex ((simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) v)
            C.op := by
      dsimp only [rOp]
      rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex]
      rfl
    rw [hcomp]
    let w := (simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) v
    have hw : w = squareShapeVertex 0 0 ∨ w = squareShapeVertex 1 0 ∨ w = squareShapeVertex 0 1 := by
      have hin := congrArg (fun f : (Λ[2, 0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦ f.app (op ⦋0⦌) v)
        horn20RightConeIsoSquare_hom_inl.{u}
      change (squareIsoNerve.hom).app (op ⦋0⦌) w = _ at hin
      obtain ⟨i, j, hw'⟩ : ∃ i j : Fin 2, w = squareShapeVertex i j :=
        ⟨stdSimplex.obj₀Equiv w.1, stdSimplex.obj₀Equiv w.2,
          Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
      rw [hw'] at hin ⊢
      rw [squareIsoNerve_app_vertex] at hin
      have hne : (i, j) ≠ (1, 1) := by
        have hobj : (i, j) = ((horn20IsoNerveSpan.hom.app (op ⦋0⦌) v).obj 0).down.1 :=
          congrArg (fun x : ComposableArrows SquarePoset.{u} 0 ↦ (x.obj 0).down) hin
        rw [hobj]
        exact ((horn20IsoNerveSpan.hom.app (op ⦋0⦌) v).obj 0).down.2
      fin_cases i <;> fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact (hne rfl).elim
    have h00_op : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 0 0) C.op =
        opFunctor.map (evalAtVertex (squareShapeVertex 1 1) C) :=
      squaresOpIso_hom_comp_evalAtVertex 0 0
    have h10_op : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 1 0) C.op =
        opFunctor.map (evalAtVertex (squareShapeVertex 1 0) C) :=
      squaresOpIso_hom_comp_evalAtVertex 1 0
    have h01_op : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 0 1) C.op =
        opFunctor.map (evalAtVertex (squareShapeVertex 0 1) C) :=
      squaresOpIso_hom_comp_evalAtVertex 0 1
    change IsEquivalenceEdge ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map r ≫
      (squaresOpIso C).hom ≫ evalAtVertex w C.op)
    rcases hw with hw | hw | hw
    · rw [hw, h00_op, ← Functor.map_comp]
      exact (isEquivalenceEdge_op_iff (f := r ≫ evalAtVertex (squareShapeVertex 1 1) C)).2 h11
    · rw [hw, h10_op, ← Functor.map_comp]
      exact (isEquivalenceEdge_op_iff (f := r ≫ evalAtVertex (squareShapeVertex 1 0) C)).2 h10
    · rw [hw, h01_op, ← Functor.map_comp]
      exact (isEquivalenceEdge_op_iff (f := r ≫ evalAtVertex (squareShapeVertex 0 1) C)).2 h01
  have hrL_eq : IsEquivalenceEdge rL := by
    have : (fullSubcategory _ L : SSet.{u}).Quasicategory := inferInstance
    have : (fullSubcategory _ Top : SSet.{u}).Quasicategory := inferInstance
    have hres_edge : IsEquivalenceEdge (rL ≫ res) := by
      obtain ⟨ff_top⟩ := (isFullyFaithful_fullSubcategory_ι Top).ordinary
      have := ff_top.full
      have := ff_top.faithful
      have htop : rL ≫ res ≫ (fullSubcategory _ Top).ι =
          rOp ≫ (pre (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])).app C.op := by
        rw [hresι, ← Category.assoc, hrL]
      have h1 : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv (rL ≫ res))).map
          (fullSubcategory _ Top).ι)) := by
        refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _ ?_ hbase_eq
        rw [← htop, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl
      rw [← SSet.mapHomotopyCategory_map_homMk] at h1
      have : IsIso ((mapHomotopyCategory (fullSubcategory _ Top).ι).map _) := h1
      exact isIso_of_fully_faithful (mapHomotopyCategory (fullSubcategory _ Top).ι) _
    obtain ⟨ff_res⟩ := (isFullyFaithful_of_categoricalEquivalences hres_eq).ordinary
    have := ff_res.full
    have := ff_res.faithful
    have : IsIso ((mapHomotopyCategory res).map (homMk (Edge.mk' (SSet.yonedaEquiv rL)))) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (rL ≫ res))) _ ?_ hres_edge
      rw [SSet.yonedaEquiv_comp]; rfl
    exact isIso_of_fully_faithful (mapHomotopyCategory res) _
  have hrOp_eq : IsEquivalenceEdge rOp := by
    rw [← hrL]
    have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv rL))) := hrL_eq
    have h := (mapHomotopyCategory (fullSubcategory _ L).ι).map_isIso
      (homMk (Edge.mk' (SSet.yonedaEquiv rL)))
    rw [SSet.mapHomotopyCategory_map_homMk] at h
    exact isIso_homMk_of_edge_eq _ (Edge.mk' (SSet.yonedaEquiv (rL ≫ _)))
      (by rw [SSet.yonedaEquiv_comp]; rfl) h
  have h11_op : IsEquivalenceEdge
      (rOp ≫ evalAtVertex (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0])) C.op) := by
    have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv rOp))) := hrOp_eq
    have h := (mapHomotopyCategory (evalAtVertex
      (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0])) C.op)).map_isIso
      (homMk (Edge.mk' (SSet.yonedaEquiv rOp)))
    rw [SSet.mapHomotopyCategory_map_homMk] at h
    exact isIso_homMk_of_edge_eq _ (Edge.mk' (SSet.yonedaEquiv _))
      (by rw [SSet.yonedaEquiv_comp]; rfl) h
  have hcone : (horn20RightConeIsoSquare.hom).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0])) =
      squareShapeVertex 1 1 := by
    rw [← SSet.yonedaEquiv_comp, SaturatedPushoutSquares.inr_horn20RightConeIsoSquare]
    rfl
  have hcomp : rOp ≫ evalAtVertex (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0])) C.op =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (r ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
    have h11_op' : (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex 1 1) C.op =
        opFunctor.map (evalAtVertex (squareShapeVertex 0 0) C) :=
      squaresOpIso_hom_comp_evalAtVertex 1 1
    dsimp only [rOp]
    rw [Category.assoc, Category.assoc, Category.assoc, pre_app_comp_evalAtVertex, hcone,
      h11_op', ← Functor.map_comp]
  rw [hcomp] at h11_op
  exact (isEquivalenceEdge_op_iff (f := r ≫ evalAtVertex (squareShapeVertex 0 0) C)).1 h11_op

/-! ### Step 4: Pullback replacement on `Grid14`, Slice 2 comparison, and main theorem -/

private abbrev Grid14K : Type u := { p : Grid14.{u} // p ≠ g00 }

private def grid14InclK : Grid14K.{u}ᵒᵖ ⥤ Grid14.{u}ᵒᵖ where
  obj x := op x.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

private def grid14CospanMap : CospanPoset.{u}ᵒᵈ → Grid14K.{u} := fun p ↦
  ⟨gMk ⟨(ofDual p).down.1.1.val, by omega⟩ ⟨(ofDual p).down.1.2.val, by omega⟩
    (by simp only [Fin.ext_iff]; omega)
    (by simp only [Fin.ext_iff]; omega),
    fun h ↦ (ofDual p).down.2 (Prod.ext
      (Fin.ext (by have := congrArg (fun x : Grid14.{u} ↦ (gFst x).val) h; dsimp at this; exact this))
      (Fin.ext (by have := congrArg (fun x : Grid14.{u} ↦ (gSnd x).val) h; dsimp at this; exact this)))⟩

private theorem monotone_grid14CospanMap : Monotone grid14CospanMap.{u} := fun _ _ h ↦
  ⟨h.1, h.2⟩

private def grid14CospanIsoOd : CospanPoset.{u} ⥤ (CospanPoset.{u}ᵒᵈ)ᵒᵖ where
  obj p := op (toDual p)
  map f := (homOfLE (leOfHom f)).op

private def grid14CospanToK : CospanPoset.{u} ⥤ Grid14K.{u}ᵒᵖ :=
  grid14CospanIsoOd ⋙ monotone_grid14CospanMap.functor.op

/-- Left cone decomposition and op-cofinality of the cospan `(1,0) ← (1,1) → (0,1)` inside
`Grid14 \ {(0,0)}`. -/
private theorem exists_grid14_coneData :
    ∃ eCone : simplicialJoin (Δ[0] : SSet.{u}) (nerve Grid14K.{u}ᵒᵖ) ≅ nerve Grid14.{u}ᵒᵖ,
      simplicialJoinInr (Δ[0] : SSet.{u}) (nerve Grid14K.{u}ᵒᵖ) ≫ eCone.hom =
        nerveMap grid14InclK ∧
      simplicialJoinInl (Δ[0] : SSet.{u}) (nerve Grid14K.{u}ᵒᵖ) ≫ eCone.hom =
        SSet.const (posetOpVertex g00) ∧
      IsCofinal.{u} (opFunctor.map (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ∧
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫
          eCone.hom =
        horn22LeftConeIsoSquare.hom ≫
          posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
            gMk_le gMk_le gMk_le gMk_le := by
  have : grid14InclK.{u}.Full := ⟨fun f ↦ ⟨(homOfLE (leOfHom f.unop)).op, Subsingleton.elim _ _⟩⟩
  have : grid14InclK.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨eCone, heCone_inr, heCone_inl⟩ := exists_leftConeIso_nerve grid14InclK.{u}
    (fun x y h ↦ Opposite.unop_injective (Subtype.ext (Opposite.op_injective h)))
    (op g00)
    (fun d ↦ ⟨fun h ↦ ⟨op ⟨d.unop, fun h' ↦ h (congrArg op h')⟩, rfl⟩,
      fun ⟨a, ha⟩ h ↦ a.unop.2 (Opposite.op_injective (ha.trans h))⟩)
    (fun d ↦ ⟨⟨⟨(homOfLE (show (0 : Fin 4) ≤ gFst d.unop ∧ (0 : Fin 4) ≤ gSnd d.unop from
      ⟨Fin.zero_le _, Fin.zero_le _⟩)).op⟩,
      fun _ ↦ Subsingleton.elim _ _⟩⟩)
    (fun d f ↦ by
      apply Opposite.unop_injective
      have hle : gFst d.unop ≤ 0 ∧ gSnd d.unop ≤ 0 := leOfHom f.unop
      exact Subtype.ext (toDual.injective (ULift.ext (Prod.ext (Fin.le_zero_iff.1 hle.1)
        (Fin.le_zero_iff.1 hle.2)))))
  have : grid14CospanIsoOd.{u}.Full :=
    ⟨fun f ↦ ⟨homOfLE (leOfHom f.unop), Subsingleton.elim _ _⟩⟩
  have : grid14CospanIsoOd.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (nerveMap grid14CospanIsoOd.{u}) := isIso_nerveMap grid14CospanIsoOd
    ⟨fun _ _ h ↦ toDual.injective (Opposite.op_injective h), fun x ↦ ⟨ofDual x.unop, rfl⟩⟩
  have hcof_cospan :
      IsCofinal (opFunctor.map (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK.{u})) := by
    change IsCofinal (opFunctor.map (horn22IsoNerveCospan.hom ≫
      nerveMap grid14CospanIsoOd ≫ nerveMap monotone_grid14CospanMap.functor.op))
    rw [Functor.map_comp, Functor.map_comp]
    refine (isCofinal_of_isIso _).comp ((isCofinal_of_isIso _).comp ?_)
    refine isCofinal_op_nerveMap_op_of_directedOn monotone_grid14CospanMap fun k ↦ ?_
    let best : CospanPoset.{u}ᵒᵈ :=
      if gFst k.1 = 0 then toDual ⟨⟨(0, 1), by decide⟩⟩
      else if gSnd k.1 = 0 then toDual ⟨⟨(1, 0), by decide⟩⟩
      else toDual ⟨⟨(1, 1), by decide⟩⟩
    have hbest_le : k ≤ grid14CospanMap best := by
      change (gFst (grid14CospanMap best)).val ≤ (gFst k.1).val ∧
        (gSnd (grid14CospanMap best)).val ≤ (gSnd k.1).val
      dsimp only [best, grid14CospanMap]
      split_ifs with hi hj
      · have hj0 : (gSnd k.1).val ≠ 0 := fun h ↦ k.2 (Subtype.ext (toDual.injective
          (ULift.ext (Prod.ext hi (Fin.ext h)))))
        exact ⟨show 0 ≤ (gFst k.1).val by omega, show 1 ≤ (gSnd k.1).val by omega⟩
      · have hi0 : (gFst k.1).val ≠ 0 := fun h ↦ hi (Fin.ext h)
        exact ⟨show 1 ≤ (gFst k.1).val by omega, show 0 ≤ (gSnd k.1).val by omega⟩
      · have hi0 : (gFst k.1).val ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hj0 : (gSnd k.1).val ≠ 0 := fun h ↦ hj (Fin.ext h)
        exact ⟨show 1 ≤ (gFst k.1).val by omega, show 1 ≤ (gSnd k.1).val by omega⟩
    have hbest_min (q : CospanPoset.{u}ᵒᵈ) (hq : k ≤ grid14CospanMap q) : best ≤ q := by
      have ha : (ofDual q).down.1.1.val ≤ (gFst k.1).val := hq.1
      have hb : (ofDual q).down.1.2.val ≤ (gSnd k.1).val := hq.2
      change (ofDual q).down.1.1.val ≤ (ofDual best).down.1.1.val ∧
        (ofDual q).down.1.2.val ≤ (ofDual best).down.1.2.val
      dsimp only [best]
      split_ifs with hi hj
      · have hi0 : (gFst k.1).val = 0 := congrArg Fin.val hi
        exact ⟨show (ofDual q).down.1.1.val ≤ 0 by omega,
          show (ofDual q).down.1.2.val ≤ 1 by omega⟩
      · have hj0 : (gSnd k.1).val = 0 := congrArg Fin.val hj
        exact ⟨show (ofDual q).down.1.1.val ≤ 1 by omega,
          show (ofDual q).down.1.2.val ≤ 0 by omega⟩
      · exact ⟨show (ofDual q).down.1.1.val ≤ 1 by omega,
          show (ofDual q).down.1.2.val ≤ 1 by omega⟩
    exact ⟨⟨best, hbest_le⟩, Or.inr fun x hx y hy ↦ ⟨best, hbest_le, hbest_min x hx, hbest_min y hy⟩⟩
  let sq00 := posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
    gMk_le gMk_le gMk_le gMk_le
  have hCone_sq : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫ eCone.hom =
      horn22LeftConeIsoSquare.hom ≫ sq00 := by
    refine nerve_thin_hom_ext fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨v, rfl⟩
    · have h1 : simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫
            eCone.hom = SSet.const (posetOpVertex g00) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, heCone_inl]
      have h2 : simplicialJoinInl _ _ ≫ horn22LeftConeIsoSquare.hom ≫ sq00 =
          SSet.const (posetOpVertex g00) := by
        rw [← Category.assoc, inl_horn22LeftConeIsoSquare_eq, SSet.const_comp,
          (posetSquare_app _ _ _ _).1]
      have h12 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve Grid14.{u}ᵒᵖ ↦ f.app (op ⦋0⦌) x)
        (h1.trans h2.symm)
      simpa only [NatTrans.comp_app_apply] using h12
    · have h1 : simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫
            eCone.hom = horn22IsoNerveCospan.hom ≫ nerveMap (grid14CospanToK ⋙ grid14InclK) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, heCone_inr]; rfl
      have h2 : simplicialJoinInr _ _ ≫ horn22LeftConeIsoSquare.hom ≫ sq00 =
          horn22IsoNerveCospan.hom ≫ nerveMap (grid14CospanToK ⋙ grid14InclK) := by
        dsimp only [sq00, posetSquare]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInr _ _),
          simplicialJoinInr_horn22LeftConeIsoSquare, Category.assoc, Category.assoc]
        congr 1
        refine nerve_thin_hom_ext fun y ↦ ?_
        obtain ⟨y, rfl⟩ := nerveVertex_surjective y
        have hji : (nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
            joinCospanNerveIsoSquare.hom).app (op ⦋0⦌) (nerveVertex y) =
            nerveVertex (⟨y.down.1⟩ : SquarePoset.{u}) := ComposableArrows.ext₀ rfl
        rw [← Category.assoc, NatTrans.comp_app_apply, hji, nerveMap_app_vertex,
          nerveMap_app_vertex]
        apply congrArg nerveVertex
        apply congrArg op
        apply Subtype.ext
        apply toDual.injective
        apply ULift.ext
        rcases y with ⟨⟨⟨a, b⟩, hne⟩⟩
        fin_cases a <;> fin_cases b
        · exact (hne rfl).elim
        · rfl
        · rfl
        · rfl
      have h12 := congrArg (fun f : (Λ[2, 2] : SSet.{u}) ⟶ nerve Grid14.{u}ᵒᵖ ↦ f.app (op ⦋0⦌) v)
        (h1.trans h2.symm)
      simpa only [NatTrans.comp_app_apply] using h12
  exact ⟨eCone, heCone_inr, heCone_inl, hcof_cospan, hCone_sq⟩

/-- Replace the initial vertex `(0, 0)` of a `Grid14`-diagram `GW` by the limit of its restriction
to `Grid14 \ {(0, 0)}`, yielding a cylinder `H : nerve Grid14ᵒᵖ ⊗ Δ[1] ⟶ C` from `GW` to `GP`
that is constant away from `(0, 0)`, agrees with `GW` on `{1,0} × ...`, has a pullback on
`{0, 1} × {0, 1}` in `GP`, and whose `(0, 0)`-edge detects whether `τ` is a pullback square. -/
private theorem exists_grid14_pullbackHomotopy (hpull : AdmitsPullbacks C)
    (GW : nerve Grid14.{u}ᵒᵖ ⟶ C) (τ : SquareShape.{u} ⟶ C)
    (hGW_sq : posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
      gMk_le gMk_le gMk_le gMk_le ≫ GW = τ) :
    ∃ (GP : nerve Grid14.{u}ᵒᵖ ⟶ C) (H : nerve Grid14.{u}ᵒᵖ ⊗ Δ[1] ⟶ C)
      (a b : C _⦋0⦌) (ηEdge : Edge a b),
      SSet.ι₀ ≫ H = GW ∧ SSet.ι₁ ≫ H = GP ∧
      IsPullbackSquare (posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
        gMk_le gMk_le gMk_le gMk_le ≫ GP) ∧
      lift (SSet.const (posetOpVertex g00)) (𝟙 Δ[1]) ≫ H = SSet.yonedaEquiv.symm ηEdge.edge ∧
      (∀ (p : Grid14.{u}), p ≠ g00 →
        lift (SSet.const (posetOpVertex p)) (𝟙 Δ[1]) ≫ H =
          SSet.const (GW.app (op ⦋0⦌) (posetOpVertex p))) ∧
      (∀ (F : SquarePoset.{u} ⥤ Grid14.{u}ᵒᵖ),
        (∀ q, (F.obj q).unop ≠ g00) →
        squareIsoNerve.hom ≫ nerveMap F ≫ GP = squareIsoNerve.hom ≫ nerveMap F ≫ GW) ∧
      (IsIso (homMk ηEdge) → IsPullbackSquare τ) := by
  let K := Grid14K.{u}
  let inclK := grid14InclK.{u}
  let cospanToK := grid14CospanToK.{u}
  obtain ⟨eCone, heCone_inr, heCone_inl, hcof_cospan, hCone_sq⟩ := exists_grid14_coneData.{u}
  let pK : nerve Kᵒᵖ ⟶ C := nerveMap inclK ≫ GW
  have hCone_GW : simplicialJoinInr Δ[0] (nerve Kᵒᵖ) ≫ eCone.hom ≫ GW = pK := by
    rw [← Category.assoc, heCone_inr]
  obtain ⟨q_pb, hq_pb, hlim_pb⟩ := hpull (horn22IsoNerveCospan.hom ≫ nerveMap cospanToK ≫ pK)
  obtain ⟨q_K, hq_K, hlim_K⟩ := exists_limitDiagram_of_op_cofinal_restriction hcof_cospan pK
    (by rw [Category.assoc]; exact hq_pb) hlim_pb
  let GP : nerve Grid14.{u}ᵒᵖ ⟶ C := eCone.inv ≫ q_K
  let cK := (simplicialOvercategoryVertexEquiv pK).symm ⟨eCone.hom ≫ GW, hCone_GW⟩
  let lK := (simplicialOvercategoryVertexEquiv pK).symm ⟨q_K, hq_K⟩
  have hlK : IsInfinityLimit pK lK := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hlim_K
  have hGW_lim_iff : IsInfinityLimit pK cK ↔ IsPullbackSquare τ := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [cK]; rw [Equiv.apply_symm_apply]
    let dGW : simplicialLeftCone (nerve Grid14K.{u}ᵒᵖ) ⟶ C := eCone.hom ≫ GW
    change IsLimitDiagram dGW ↔ IsPullbackSquare τ
    rw [isLimitDiagram_restrict_iff_of_op_cofinal hcof_cospan dGW]
    have hcomp : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫ dGW =
        horn22LeftConeIsoSquare.hom ≫ τ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ GW) hCone_sq).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hGW_sq)))
    rw [hcomp, IsPullbackSquare]
  have hGP_pb : IsPullbackSquare (posetSquare (P := Grid14.{u}) (t := g00) (x := g10)
      (y := g01) (w := g11) gMk_le gMk_le gMk_le gMk_le ≫ GP) := by
    let dGP : simplicialLeftCone (nerve Grid14K.{u}ᵒᵖ) ⟶ C := eCone.hom ≫ GP
    have hdGP_eq : dGP = q_K :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q_K) eCone.hom_inv_id).trans (Category.id_comp q_K))
    have hGP_cone : IsLimitDiagram dGP := hdGP_eq.symm ▸ hlim_K
    have h := (isLimitDiagram_restrict_iff_of_op_cofinal hcof_cospan dGP).1 hGP_cone
    have hcomp : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn22IsoNerveCospan.hom ≫ nerveMap grid14CospanToK)) ≫ dGP =
        horn22LeftConeIsoSquare.hom ≫
          (posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
            gMk_le gMk_le gMk_le gMk_le ≫ GP) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ GP) hCone_sq).trans (Category.assoc _ _ _))
    rw [IsPullbackSquare]
    exact hcomp ▸ h
  obtain ⟨eK⟩ := exists_limitComparison_edge cK hlK
  obtain ⟨H0, hH0_0, hH0_1, hH0_inr, hH0_inl⟩ := exists_cylinder_of_overcategoryEdge eK
  let H : nerve Grid14.{u}ᵒᵖ ⊗ Δ[1] ⟶ C := (eCone.inv ▷ Δ[1]) ≫ H0
  have hH_0 : SSet.ι₀ ≫ H = GW := by
    dsimp only [H]
    rw [← Category.assoc]
    have hi : SSet.ι₀ ≫ (eCone.inv ▷ Δ[1]) = eCone.inv ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [hi, Category.assoc, hH0_0, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hH_1 : SSet.ι₁ ≫ H = GP := by
    dsimp only [H]
    rw [← Category.assoc]
    have hi : SSet.ι₁ ≫ (eCone.inv ▷ Δ[1]) = eCone.inv ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [hi, Category.assoc, hH0_1, Equiv.apply_symm_apply]
  have hH_K : (nerveMap inclK ▷ Δ[1]) ≫ H = fst _ _ ≫ pK := by
    dsimp only [H]
    rw [← Category.assoc, ← comp_whiskerRight]
    have hki : nerveMap inclK ≫ eCone.inv = simplicialJoinInr Δ[0] (nerve Kᵒᵖ) := by
      rw [← heCone_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hki, hH0_inr]
  let ηEdge := eK.map (simplicialOvercategoryProjection pK)
  have hH_00 : lift (SSet.const (posetOpVertex g00)) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ηEdge.edge := by
    have h0i : SSet.const (posetOpVertex g00) ≫ eCone.inv =
        simplicialJoinInl Δ[0] (nerve Kᵒᵖ) := by
      rw [← heCone_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hl_eq : lift (SSet.const (posetOpVertex g00)) (𝟙 Δ[1]) ≫ (eCone.inv ▷ Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 Δ[1]) ≫
          (simplicialJoinInl Δ[0] (nerve Kᵒᵖ) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc]
        have h1 : (SSet.const (posetOpVertex g00) : (Δ[1] : SSet.{u}) ⟶ nerve Grid14.{u}ᵒᵖ) =
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
              SSet.const (posetOpVertex g00) :=
          (SSet.comp_const _ _).symm
        rw [h1, Category.assoc, h0i]
      · simp only [K, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
    dsimp only [H]
    rw [← Category.assoc, hl_eq, Category.assoc, hH0_inl, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp]
  have hH_const_of_ne (p : Grid14.{u}) (hp : p ≠ g00) :
      lift (SSet.const (posetOpVertex p)) (𝟙 Δ[1]) ≫ H =
        SSet.const (GW.app (op ⦋0⦌) (posetOpVertex p)) := by
    let kp : Kᵒᵖ := op ⟨p, hp⟩
    have hv : (SSet.const (nerveVertex kp) : (Δ[1] : SSet.{u}) ⟶ nerve Kᵒᵖ) ≫ nerveMap inclK =
        SSet.const (posetOpVertex p) := by
      rw [SSet.const_comp]; exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    have hl_eq : lift (SSet.const (posetOpVertex p)) (𝟙 Δ[1]) =
        lift (SSet.const (nerveVertex kp)) (𝟙 Δ[1]) ≫ (nerveMap inclK ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, hv]
      · simp
    rw [hl_eq, Category.assoc, hH_K, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    change SSet.const ((nerveMap inclK ≫ GW).app (op ⦋0⦌) (nerveVertex kp)) = _
    rw [NatTrans.comp_app_apply, nerveMap_app_vertex]
    rfl
  have hGP_eq_GW (F : SquarePoset.{u} ⥤ Grid14.{u}ᵒᵖ) (hne : ∀ q, (F.obj q).unop ≠ g00) :
      squareIsoNerve.hom ≫ nerveMap F ≫ GP = squareIsoNerve.hom ≫ nerveMap F ≫ GW := by
    let liftK : SquarePoset.{u} ⥤ Kᵒᵖ :=
      { obj := fun q ↦ op ⟨(F.obj q).unop, hne q⟩
        map := fun {p q} f ↦ (homOfLE (show (⟨(F.obj q).unop, hne q⟩ : K) ≤
          ⟨(F.obj p).unop, hne p⟩ from leOfHom (F.map f).unop)).op
        map_id := fun _ ↦ Subsingleton.elim _ _
        map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
    have hfac : nerveMap F = nerveMap liftK ≫ nerveMap inclK :=
      nerve_thin_hom_ext fun q ↦ by
        obtain ⟨q, rfl⟩ := nerveVertex_surjective q
        rw [NatTrans.comp_app_apply, nerveMap_app_vertex, nerveMap_app_vertex, nerveMap_app_vertex]
        rfl
    have hGP_K : nerveMap inclK ≫ GP = pK :=
      calc
        nerveMap inclK ≫ GP
          = (nerveMap inclK ≫ eCone.inv) ≫ q_K := (Category.assoc _ _ _).symm
        _ = simplicialJoinInr (Δ[0] : SSet.{u}) (nerve Kᵒᵖ) ≫ q_K :=
            congrArg (· ≫ q_K) (by rw [← heCone_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        _ = pK := hq_K
    rw [hfac, Category.assoc, Category.assoc, hGP_K]
  exact ⟨GP, H, _, _, ηEdge, hH_0, hH_1, hGP_pb, hH_00, hH_const_of_ne, hGP_eq_GW,
    fun h ↦ hGW_lim_iff.1 ((isIso_limitComparison_iff hlK eK).1 h)⟩

/-- Given a map of squares `sV : Δ[1] ⟶ Fun(Square, C)` whose source square is a pullback square
and whose `10`, `01`, `11` edges are equivalences, there is a square `sq₂ : Square ⟶ C` with
top edge `sV ≫ ev_00` whose left and bottom edges are equivalences. -/
private theorem exists_slice2_square (hpull : AdmitsPullbacks C)
    (sV : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj C)
    (hpb0 : IsPullbackSquare ((functionSpaceVertexEquiv SquareShape.{u} C).symm
      (sV.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (h10 : IsEquivalenceEdge (sV ≫ evalAtVertex (squareShapeVertex 1 0) C))
    (h01 : IsEquivalenceEdge (sV ≫ evalAtVertex (squareShapeVertex 0 1) C))
    (h11 : IsEquivalenceEdge (sV ≫ evalAtVertex (squareShapeVertex 1 1) C)) :
    ∃ sq₂ : SquareShape.{u} ⟶ C,
      SSet.ι₀ ≫ sq₂ = sV ≫ evalAtVertex (squareShapeVertex 0 0) C ∧
      IsEquivalenceEdge (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sq₂) ∧
      IsEquivalenceEdge (SSet.ι₁ ≫ sq₂) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  let qV := horn22LeftConeIsoSquare.hom ≫ swapFamily sV
  let pV := simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ qV
  let cV := (simplicialOvercategoryVertexEquiv pV).symm ⟨qV, rfl⟩
  obtain ⟨dV, hdV, hlimV, hptV⟩ := exists_pointwiseLimitDiagram pV fun j ↦ hpull (pV ≫ evalAtVertex j C)
  let lV := (simplicialOvercategoryVertexEquiv pV).symm ⟨dV, hdV⟩
  have hlV : IsInfinityLimit pV lV := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hlimV
  obtain ⟨eV⟩ := exists_limitComparison_edge cV hlV
  let rV : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj C :=
    swapFamily (horn22LeftConeIsoSquare.inv ≫ dV)
  let sq₂ : SquareShape.{u} ⟶ C :=
    uncurry (SSet.yonedaEquiv.symm (eV.map (simplicialOvercategoryProjection pV)).edge)
  have hsq₂_top : SSet.ι₀ ≫ sq₂ = sV ≫ evalAtVertex (squareShapeVertex 0 0) C := by
    have h1 : SSet.ι₀ ≫ sq₂ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((simplicialOvercategoryProjection pV).app (op ⦋0⦌) cV) := by
      have h0 := curry_app_vertex sq₂ (stdSimplex.obj₀Equiv.symm 0)
      rw [show curry sq₂ = SSet.yonedaEquiv.symm (eV.map (simplicialOvercategoryProjection pV)).edge
        from curry_uncurry _] at h0
      have h0' : (SSet.yonedaEquiv.symm
          (eV.map (simplicialOvercategoryProjection pV)).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialOvercategoryProjection pV).app (op ⦋0⦌) cV := by
        refine Eq.trans ?_ (eV.map (simplicialOvercategoryProjection pV)).src_eq
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
          (eV.map (simplicialOvercategoryProjection pV)).edge,
          ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      exact (Equiv.symm_apply_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) _).symm.trans
        (congrArg (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (h0.symm.trans h0'))
    have hproj_c : (simplicialOvercategoryProjection pV).app (op ⦋0⦌) cV =
        (swapFamily sV).app (op ⦋0⦌) (squareShapeVertex 0 0) :=
      squareCone_projection (swapFamily sV)
    rw [h1, hproj_c, ← swapFamily_evaluation, swapFamily_swapFamily]
  have hsq₂_bot : SSet.ι₁ ≫ sq₂ = rV ≫ evalAtVertex (squareShapeVertex 0 0) C := by
    have h1 : SSet.ι₁ ≫ sq₂ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((simplicialOvercategoryProjection pV).app (op ⦋0⦌) lV) := by
      have h1' := curry_app_vertex sq₂ (stdSimplex.obj₀Equiv.symm 1)
      rw [show curry sq₂ = SSet.yonedaEquiv.symm (eV.map (simplicialOvercategoryProjection pV)).edge
        from curry_uncurry _] at h1'
      have h1'' : (SSet.yonedaEquiv.symm
          (eV.map (simplicialOvercategoryProjection pV)).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialOvercategoryProjection pV).app (op ⦋0⦌) lV := by
        refine Eq.trans ?_ (eV.map (simplicialOvercategoryProjection pV)).tgt_eq
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
          (eV.map (simplicialOvercategoryProjection pV)).edge,
          ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      exact (Equiv.symm_apply_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) _).symm.trans
        (congrArg (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (h1'.symm.trans h1''))
    have hproj_l : (simplicialOvercategoryProjection pV).app (op ⦋0⦌) lV =
        (horn22LeftConeIsoSquare.inv ≫ dV).app (op ⦋0⦌) (squareShapeVertex 0 0) := by
      have hs := squareOfCone_spec (swapFamily sV) lV
      have hρ : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv pV lV).val =
          horn22LeftConeIsoSquare.inv ≫ dV := by
        dsimp only [lV]; rw [Equiv.apply_symm_apply]
      rw [hρ] at hs
      exact hs.2.2.1.symm
    rw [h1, hproj_l, ← swapFamily_evaluation]
  have hrV_cospan (v : SquareShape.{u} _⦋0⦌)
      (hv : v = squareShapeVertex 1 0 ∨ v = squareShapeVertex 0 1 ∨ v = squareShapeVertex 1 1) :
      rV ≫ evalAtVertex v C = sV ≫ evalAtVertex v C := by
    have hspec := squareOfCone_spec (swapFamily sV) lV
    have hρ : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv pV lV).val =
        horn22LeftConeIsoSquare.inv ≫ dV := by
      dsimp only [lV]; rw [Equiv.apply_symm_apply]
    rw [hρ] at hspec
    have happ : (horn22LeftConeIsoSquare.inv ≫ dV).app (op ⦋0⦌) v =
        (swapFamily sV).app (op ⦋0⦌) v := by
      rcases hv with rfl | rfl | rfl
      · exact hspec.2.2.2.1
      · exact hspec.2.2.2.2.1
      · exact hspec.2.2.2.2.2
    have h1 := congrArg (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm happ
    rwa [← swapFamily_evaluation, ← swapFamily_evaluation, swapFamily_swapFamily] at h1
  have hrV_pb (j : Fin 2) : IsPullbackSquare ((functionSpaceVertexEquiv SquareShape.{u} C).symm
      (rV.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))) := by
    have h1 : (functionSpaceVertexEquiv SquareShape.{u} C).symm
        (rV.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
        horn22LeftConeIsoSquare.inv ≫ dV ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C :=
      calc
        (functionSpaceVertexEquiv SquareShape.{u} C).symm
            (rV.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
          = swapFamily rV ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C :=
            (swapFamily_evaluation rV _).symm
        _ = (horn22LeftConeIsoSquare.inv ≫ dV) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C :=
            congrArg (· ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C) (swapFamily_swapFamily _)
        _ = horn22LeftConeIsoSquare.inv ≫ dV ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C :=
            Category.assoc _ _ _
    rw [h1, IsPullbackSquare]
    have h2 : horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv ≫
        dV ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C =
        dV ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) horn22LeftConeIsoSquare.hom_inv_id).trans (Category.id_comp _))
    exact h2.symm ▸ hptV (stdSimplex.obj₀Equiv.symm j)
  have hsq₂_bot_eq : IsEquivalenceEdge (SSet.ι₁ ≫ sq₂) := by
    rw [hsq₂_bot]
    refine isEquivalenceEdge_evalAtVertex_zero_zero_of_pullback_edge hpull rV (hrV_pb 0) (hrV_pb 1)
      ?_ ?_ ?_
    · rwa [hrV_cospan _ (Or.inl rfl)]
    · rwa [hrV_cospan _ (Or.inr (Or.inl rfl))]
    · rwa [hrV_cospan _ (Or.inr (Or.inr rfl))]
  have hsq₂_left_eq : IsEquivalenceEdge
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sq₂) := by
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sq₂ =
        SSet.yonedaEquiv.symm (eV.map (simplicialOvercategoryProjection pV)).edge ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C := by
      dsimp only [sq₂]; rw [comp_evalAtVertex]
    rw [h1]
    let ev0 := evalAtVertex (K := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) C
    let e0 := eV.map (simplicialOvercategoryPostcomp pV ev0)
    have hproj : (e0.map (simplicialOvercategoryProjection (pV ≫ ev0))).edge =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          (eV.map (simplicialOvercategoryProjection pV)).edge ≫ ev0) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialOvercategoryPostcomp_projection pV ev0) (op ⦋1⦌)) eV.edge
    have hl0 : IsInfinityLimit (pV ≫ ev0)
        ((simplicialOvercategoryPostcomp pV ev0).app (op ⦋0⦌) lV) := by
      rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_postcomp]
      dsimp only [lV]; rw [Equiv.apply_symm_apply]
      exact hptV (stdSimplex.obj₀Equiv.symm 0)
    have hc0 : IsInfinityLimit (pV ≫ ev0)
        ((simplicialOvercategoryPostcomp pV ev0).app (op ⦋0⦌) cV) := by
      rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_postcomp]
      dsimp only [cV, qV, ev0]; rw [Equiv.apply_symm_apply, Category.assoc, swapFamily_evaluation]
      exact hpb0
    have hiso0 := (isIso_limitComparison_iff hl0 e0).2 hc0
    exact isIso_homMk_of_edge_eq (e0.map (simplicialOvercategoryProjection (pV ≫ ev0))) _
      hproj hiso0
  exact ⟨sq₂, hsq₂_top, hsq₂_left_eq, hsq₂_bot_eq⟩

/-- **Higher Algebra, Proposition 1.4.2.11(1).** In a pointed quasicategory with pushouts and
pullbacks, if a functorial suspension functor is fully faithful, then every pushout square is a
pullback square. -/
theorem isPullbackSquare_of_isFullyFaithful_suspension (hC : IsPointed C)
    (hpush : AdmitsPushouts C) (hpull : AdmitsPullbacks C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (hff : SimplicialMap.IsFullyFaithful (suspension s))
    (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hτ : IsPushoutSquare τ) : IsPullbackSquare τ := by
  have : ((ihom SquareShape.{u}).obj C).Quasicategory := quasicategory_ihom _ C
  -- 1. Build the 14-vertex diagram `GW` extending `τ`, and its pullback replacement homotopy `H`.
  obtain ⟨GW, hGW_sq, hz20, hz31, hz02, hz13, hpoW, hpoX, hpoY, hpoZ⟩ :=
    exists_grid14_diagram hC hpush τ hτ
  obtain ⟨GP, H, _, _, ηEdge, hH_0, hH_1, hGP_pb, hH_00, hH_const_of_ne, hGP_eq_GW, hdetect⟩ :=
    exists_grid14_pullbackHomotopy hpull GW τ hGW_sq
  -- 2. Pull back `H` along `gridPhi` to get a family of zero squares `M : Square ⊗ Δ[1] ⟶ Z`.
  let HPhi : SquareShape.{u} ⊗ (SquareShape.{u} ⊗ Δ[1]) ⟶ C :=
    (α_ _ _ _).inv ≫
      (((β_ SquareShape.{u} SquareShape.{u}).hom ≫
        (squareIsoNerve.hom ⊗ₘ squareIsoNerve.hom) ≫ nerveProdMap gridPhi) ▷ Δ[1]) ≫ H
  let mv (a b j : Fin 2) : (SquareShape.{u} ⊗ Δ[1]) _⦋0⦌ :=
    (squareShapeVertex a b, stdSimplex.obj₀Equiv.symm j)
  let slicePhi (a b : Fin 2) : SquarePoset.{u} ⥤ Grid14.{u}ᵒᵖ :=
    { obj := fun q ↦ gridPhi.obj (⟨(a, b)⟩, q)
      map := fun f ↦ gridPhi.map (𝟙 _, f)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let Z := zeroSquares C
  have hM_range : Subcomplex.range (curry HPhi) ≤ Z := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, z.1 = squareShapeVertex a b :=
      ⟨stdSimplex.obj₀Equiv z.1.1, stdSimplex.obj₀Equiv z.1.2,
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective z.2
    have hz : z = mv a b j := Prod.ext hab hj.symm
    subst hz
    let sq := (functionSpaceVertexEquiv SquareShape.{u} C).symm ((curry HPhi).app (op ⦋0⦌) (mv a b j))
    have hcorner (u w : Fin 2) :
        sq.app (op ⦋0⦌) (squareShapeVertex u w) =
          H.app (op ⦋0⦌) (posetOpVertex ((slicePhi a b).obj ⟨(u, w)⟩).unop,
            stdSimplex.obj₀Equiv.symm j) := by
      dsimp only [sq]
      rw [curry_app_vertex, Equiv.symm_apply_apply]
      change H.app (op ⦋0⦌) (_, stdSimplex.obj₀Equiv.symm j) = _
      refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ rfl)
      change (nerveProdMap gridPhi).app (op ⦋0⦌)
        (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex a b),
          squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex u w)) = _
      rw [squareIsoNerve_app_vertex, squareIsoNerve_app_vertex, nerveProdMap_app_zero]
    have hzero_at (p : Grid14.{u}) (hp : p ≠ g00)
        (hz0 : IsZero C (GW.app (op ⦋0⦌) (posetOpVertex p))) :
        IsZero C (H.app (op ⦋0⦌) (posetOpVertex p, stdSimplex.obj₀Equiv.symm j)) := by
      let pv : (nerve Grid14.{u}ᵒᵖ ⊗ Δ[1]) _⦋0⦌ := (posetOpVertex p, stdSimplex.obj₀Equiv.symm j)
      have hl : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (SSet.const (posetOpVertex p)) (𝟙 Δ[1]) = SSet.const pv := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [SSet.const_comp]; rfl
        · simp only [SSet.const_comp]; rfl
      have hc := congrArg SSet.yonedaEquiv
        (show (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const (posetOpVertex p)) (𝟙 Δ[1]) ≫ H =
            SSet.const (GW.app (op ⦋0⦌) (posetOpVertex p)) by
          rw [hH_const_of_ne p hp, SSet.comp_const])
      rw [← Category.assoc, hl, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_const] at hc
      change IsZero C (H.app (op ⦋0⦌) pv)
      rwa [hc]
    refine ⟨_, _, ⟨rfl, rfl, ?_, ?_⟩⟩
    · change IsZero C ((evalAtVertex (squareShapeVertex 1 0) C).app (op ⦋0⦌)
        ((curry HPhi).app (op ⦋0⦌) (mv a b j)))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv SquareShape.{u} C)
        ((curry HPhi).app (op ⦋0⦌) (mv a b j)), evalAtVertex_app_functionSpaceVertexEquiv]
      change IsZero C (sq.app (op ⦋0⦌) (squareShapeVertex 1 0))
      rw [hcorner]
      fin_cases a <;> fin_cases b
      · exact hzero_at g20 (fun h ↦ absurd (congrArg gFst h) (by decide)) hz20
      · exact hzero_at g31 (fun h ↦ absurd (congrArg gFst h) (by decide)) hz31
      · exact hzero_at g20 (fun h ↦ absurd (congrArg gFst h) (by decide)) hz20
      · exact hzero_at g31 (fun h ↦ absurd (congrArg gFst h) (by decide)) hz31
    · change IsZero C ((evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌)
        ((curry HPhi).app (op ⦋0⦌) (mv a b j)))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv SquareShape.{u} C)
        ((curry HPhi).app (op ⦋0⦌) (mv a b j)), evalAtVertex_app_functionSpaceVertexEquiv]
      change IsZero C (sq.app (op ⦋0⦌) (squareShapeVertex 0 1))
      rw [hcorner]
      fin_cases a <;> fin_cases b
      · exact hzero_at g02 (fun h ↦ absurd (congrArg gSnd h) (by decide)) hz02
      · exact hzero_at g02 (fun h ↦ absurd (congrArg gSnd h) (by decide)) hz02
      · exact hzero_at g13 (fun h ↦ absurd (congrArg gSnd h) (by decide)) hz13
      · exact hzero_at g13 (fun h ↦ absurd (congrArg gSnd h) (by decide)) hz13
  let M : SquareShape.{u} ⊗ Δ[1] ⟶ (Z : SSet.{u}) := Subcomplex.lift (curry HPhi) hM_range
  have hM : M ≫ Z.ι = curry HPhi := Subcomplex.lift_ι _ _
  have hM_vertex_eq (a b : Fin 2) (j : Fin 2) :
      (functionSpaceVertexEquiv SquareShape.{u} C).symm ((M ≫ Z.ι).app (op ⦋0⦌) (mv a b j)) =
      squareIsoNerve.hom ≫ nerveMap (slicePhi a b) ≫ (if j = 0 then GW else GP) := by
    rw [hM, curry_app_vertex, Equiv.symm_apply_apply]
    have hproj : lift (𝟙 SquareShape.{u}) (SSet.const (mv a b j)) ≫ HPhi =
        ((squareIsoNerve.hom ≫ nerveMap (slicePhi a b)) ≫
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j))) ≫ H := by
      dsimp only [HPhi]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
        refine posetSquare_hom_ext fun u w ↦ ?_
        change (nerveProdMap gridPhi).app (op ⦋0⦌)
          (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex a b),
            squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex u w)) = _
        rw [squareIsoNerve_app_vertex, squareIsoNerve_app_vertex, nerveProdMap_app_zero,
          NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        rfl
    rw [hproj, Category.assoc, Category.assoc]
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hfin2 j with rfl | rfl
    · simp only [↓reduceIte]
      exact congrArg (fun f ↦ squareIsoNerve.hom ≫ nerveMap (slicePhi a b) ≫ f) hH_0
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact congrArg (fun f ↦ squareIsoNerve.hom ≫ nerveMap (slicePhi a b) ≫ f) hH_1
  have hM_pb (a b j : Fin 2) (h : ¬(a = 0 ∧ b = 0 ∧ j = 1)) :
      IsPullbackSquare ((functionSpaceVertexEquiv SquareShape.{u} C).symm
        ((M ≫ Z.ι).app (op ⦋0⦌) (mv a b j))) := by
    rw [hM_vertex_eq a b j]
    have hne_of (a' b' : Fin 2) (hab : a' = 0 → b' = 0 → False) (q : SquarePoset.{u}) :
        ((slicePhi a' b').obj q).unop ≠ g00 := by
      rcases q with ⟨⟨u, w⟩⟩
      intro heq
      have h1 := congrArg (fun p : Grid14.{u} ↦ (gFst p).val) heq
      have h2 := congrArg (fun p : Grid14.{u} ↦ (gSnd p).val) heq
      rw [show (gFst g00).val = 0 from rfl] at h1
      rw [show (gSnd g00).val = 0 from rfl] at h2
      dsimp only [slicePhi, gridPhi] at h1 h2
      rw [gFst_gMk] at h1
      rw [gSnd_gMk] at h2
      split_ifs at h1 h2
      · exact hab (Fin.ext h1) (Fin.ext h2)
      · change 2 + a'.val = 0 at h2; omega
      · change 2 + b'.val = 0 at h1; omega
      · change 2 + b'.val = 0 at h1; omega
    have hbig (sq : SquareShape.{u} ⟶ C) (hpo : IsPushoutSquare sq)
        (hz1 : IsZero C (sq.app (op ⦋0⦌) (squareShapeVertex 1 0)))
        (hz2 : IsZero C (sq.app (op ⦋0⦌) (squareShapeVertex 0 1))) : IsPullbackSquare sq :=
      isPullbackSquare_of_isSuspensionSquare_of_isFullyFaithful hC hpush hpull hs hff
        ⟨⟨evalAtVertex_app_functionSpaceVertexEquiv _ _, evalAtVertex_app_functionSpaceVertexEquiv _ _,
          by rwa [evalAtVertex_app_functionSpaceVertexEquiv],
          by rwa [evalAtVertex_app_functionSpaceVertexEquiv]⟩,
          by rwa [Equiv.symm_apply_apply]⟩
    have hbig_poset {t x y w : Grid14.{u}} (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y)
        (hpo : IsPushoutSquare (posetSquare hxt hyt hwx hwy ≫ GW))
        (hz1 : IsZero C (GW.app (op ⦋0⦌) (posetOpVertex x)))
        (hz2 : IsZero C (GW.app (op ⦋0⦌) (posetOpVertex y))) :
        IsPullbackSquare (posetSquare hxt hyt hwx hwy ≫ GW) :=
      hbig _ hpo
        (by rw [NatTrans.comp_app_apply, (posetSquare_app hxt hyt hwx hwy).2.1]; exact hz1)
        (by rw [NatTrans.comp_app_apply, (posetSquare_app hxt hyt hwx hwy).2.2.1]; exact hz2)
    have hmatch (a' b' : Fin 2) (t x y w : Grid14.{u})
        (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y)
        (h00 : ((slicePhi a' b').obj ⟨(0, 0)⟩).unop = t)
        (h10 : ((slicePhi a' b').obj ⟨(1, 0)⟩).unop = x)
        (h01 : ((slicePhi a' b').obj ⟨(0, 1)⟩).unop = y)
        (h11 : ((slicePhi a' b').obj ⟨(1, 1)⟩).unop = w) :
        squareIsoNerve.hom ≫ nerveMap (slicePhi a' b') = posetSquare hxt hyt hwx hwy := by
      refine posetSquare_hom_ext fun u v ↦ ?_
      rw [NatTrans.comp_app_apply, squareIsoNerve_app_vertex, nerveMap_app_vertex]
      fin_cases u <;> fin_cases v
      · exact (congrArg (fun p ↦ nerveVertex (op p)) h00).trans (posetSquare_app _ _ _ _).1.symm
      · exact (congrArg (fun p ↦ nerveVertex (op p)) h01).trans (posetSquare_app _ _ _ _).2.2.1.symm
      · exact (congrArg (fun p ↦ nerveVertex (op p)) h10).trans (posetSquare_app _ _ _ _).2.1.symm
      · exact (congrArg (fun p ↦ nerveVertex (op p)) h11).trans (posetSquare_app _ _ _ _).2.2.2.symm
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;>
      rcases hfin2 j with rfl | rfl
    · simp only [↓reduceIte]
      rw [← Category.assoc,
        hmatch 0 0 g00 g20 g02 g22 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoW hz20 hz02
    · exact (h ⟨rfl, rfl, rfl⟩).elim
    · simp only [↓reduceIte]
      rw [← Category.assoc,
        hmatch 0 1 g01 g31 g02 g32 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoY hz31 hz02
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hGP_eq_GW _ (hne_of 0 1 (by decide)), ← Category.assoc,
        hmatch 0 1 g01 g31 g02 g32 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoY hz31 hz02
    · simp only [↓reduceIte]
      rw [← Category.assoc,
        hmatch 1 0 g10 g20 g13 g23 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoX hz20 hz13
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hGP_eq_GW _ (hne_of 1 0 (by decide)), ← Category.assoc,
        hmatch 1 0 g10 g20 g13 g23 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoX hz20 hz13
    · simp only [↓reduceIte]
      rw [← Category.assoc,
        hmatch 1 1 g11 g31 g13 g33 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoZ hz31 hz13
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hGP_eq_GW _ (hne_of 1 1 (by decide)), ← Category.assoc,
        hmatch 1 1 g11 g31 g13 g33 gMk_le gMk_le gMk_le gMk_le rfl rfl rfl rfl]
      exact hbig_poset _ _ _ _ hpoZ hz31 hz13
  -- 3. Choose a loop section `t` and take the adjunction unit `η : Z ⊗ Δ[1] ⟶ Z`.
  obtain ⟨t, ht⟩ := exists_isLoopSection hC (hasFiber_of_admitsPullbacks hC hpull)
  obtain ⟨η, hη_iso⟩ := exists_zeroSquares_loopUnit hC hpull ht
  let ev00 := Z.ι ≫ evalAtVertex (squareShapeVertex 0 0) C
  let ev11 := Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C
  let uEdge (a b j : Fin 2) := (η.component (M.app (op ⦋0⦌) (mv a b j))).map ev00
  have hcomp_ev00 (x : (Z : SSet.{u}) _⦋0⦌) :
      SSet.yonedaEquiv.symm ((η.component x).map ev00).edge =
        lift (SSet.const x) (𝟙 Δ[1]) ≫ η.h ≫ ev00 := by
    have hmap : SSet.yonedaEquiv.symm ((η.component x).map ev00).edge =
        SSet.yonedaEquiv.symm (η.component x).edge ≫ ev00 :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
    rw [hmap, AdjunctionUnitTransformation.component_yoneda, Category.assoc]
  -- 4. Slice 1: Fix `(a, b) = (0, 0)` to get `sq₁` showing `η_τ ≫ θ_τ = u_W` (an iso).
  let m₀ : (Δ[1] : SSet.{u}) ⟶ (Z : SSet.{u}) :=
    lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) ≫ M
  let sq₁ : SquareShape.{u} ⟶ C := (m₀ ▷ Δ[1]) ≫ η.h ≫ ev00
  have hsq₁_top : SSet.ι₀ ≫ sq₁ = SSet.yonedaEquiv.symm ηEdge.edge := by
    have h1 : SSet.ι₀ ≫ (m₀ ▷ Δ[1]) = m₀ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    dsimp only [sq₁]
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₀, η.h₀, Category.id_comp]
    dsimp only [m₀, ev00]
    rw [Category.assoc, ← Category.assoc M, hM, comp_evalAtVertex, uncurry_curry]
    dsimp only [HPhi]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    convert hH_00 using 2
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst]
      refine nerve_thin_hom_ext fun x ↦ ?_
      change (nerveProdMap gridPhi).app (op ⦋0⦌)
        (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 0 0),
          squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 0 0)) = _
      rw [squareIsoNerve_app_vertex, nerveProdMap_app_zero]; rfl
    · simp
  have hsq₁_bot : SSet.ι₁ ≫ sq₁ =
      SSet.const ((loopFunctor t).app (op ⦋0⦌) (GW.app (op ⦋0⦌) (posetOpVertex g22))) := by
    have h1 : SSet.ι₁ ≫ (m₀ ▷ Δ[1]) = m₀ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    have hcomp : ((Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) ≫
        Subcomplex.lift t (range_le_fullSubcategory_of_vertices _ _ fun x ↦
          ⟨_, _, (ht.isLoopSquare x).toIsZeroSquare⟩)) ≫ ev00 =
        ev11 ≫ loopFunctor t :=
      calc
        ((Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) ≫
            Subcomplex.lift t (range_le_fullSubcategory_of_vertices _ _ fun x ↦
              ⟨_, _, (ht.isLoopSquare x).toIsZeroSquare⟩)) ≫ ev00
          = ev11 ≫ Subcomplex.lift t _ ≫ Z.ι ≫ evalAtVertex (squareShapeVertex 0 0) C :=
            Category.assoc _ _ _
        _ = ev11 ≫ (Subcomplex.lift t _ ≫ Z.ι) ≫ evalAtVertex (squareShapeVertex 0 0) C :=
            congrArg (ev11 ≫ ·) (Category.assoc _ _ _).symm
        _ = ev11 ≫ t ≫ evalAtVertex (squareShapeVertex 0 0) C :=
            congrArg (fun f ↦ ev11 ≫ f ≫ evalAtVertex (squareShapeVertex 0 0) C)
              (Subcomplex.lift_ι _ _)
        _ = ev11 ≫ loopFunctor t := rfl
    have hm₀_11 : m₀ ≫ ev11 = SSet.const (GW.app (op ⦋0⦌) (posetOpVertex g22)) := by
      dsimp only [m₀, ev11]
      rw [Category.assoc, ← Category.assoc M, hM, comp_evalAtVertex, uncurry_curry]
      dsimp only [HPhi]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      convert hH_const_of_ne g22 (fun h ↦ absurd (congrArg gFst h) (by decide)) using 2
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst]
        refine nerve_thin_hom_ext fun x ↦ ?_
        change (nerveProdMap gridPhi).app (op ⦋0⦌)
          (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 0 0),
            squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 1 1)) = _
        rw [squareIsoNerve_app_vertex, squareIsoNerve_app_vertex, nerveProdMap_app_zero]; rfl
      · simp
    calc
      SSet.ι₁ ≫ sq₁
        = (SSet.ι₁ ≫ (m₀ ▷ Δ[1])) ≫ η.h ≫ ev00 := (Category.assoc _ _ _).symm
      _ = (m₀ ≫ SSet.ι₁) ≫ η.h ≫ ev00 := congrArg (· ≫ _) h1
      _ = m₀ ≫ (SSet.ι₁ ≫ η.h) ≫ ev00 :=
          (Category.assoc _ _ _).trans (congrArg (m₀ ≫ ·) (Category.assoc _ _ _).symm)
      _ = m₀ ≫ (((Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) ≫
            Subcomplex.lift t (range_le_fullSubcategory_of_vertices _ _ fun x ↦
              ⟨_, _, (ht.isLoopSquare x).toIsZeroSquare⟩)) ≫ ev00) :=
          congrArg (fun f ↦ m₀ ≫ f ≫ ev00) η.h₁
      _ = m₀ ≫ ev11 ≫ loopFunctor t := congrArg (m₀ ≫ ·) hcomp
      _ = (m₀ ≫ ev11) ≫ loopFunctor t := (Category.assoc _ _ _).symm
      _ = SSet.const (GW.app (op ⦋0⦌) (posetOpVertex g22)) ≫ loopFunctor t :=
          congrArg (· ≫ _) hm₀_11
      _ = SSet.const ((loopFunctor t).app (op ⦋0⦌) (GW.app (op ⦋0⦌) (posetOpVertex g22))) :=
          SSet.const_comp _ _
  have hsq₁_side (j : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ sq₁ =
        SSet.yonedaEquiv.symm (uEdge 0 0 j).edge := by
    dsimp only [sq₁, uEdge]
    rw [hcomp_ev00, ← Category.assoc]
    refine congrArg (· ≫ η.h ≫ ev00) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
      have hl : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Δ[1]) = SSet.const (mv 0 0 j) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [SSet.const_comp]; rfl
        · simp only [SSet.const_comp]; rfl
      dsimp only [m₀]
      rw [← Category.assoc, hl, SSet.const_comp]
    · simp
  obtain ⟨e_top, e_left, e_right, e_bot, hsq₁_sides⟩ := exists_isSquareWithSides sq₁
  have hsq₁_comm := hsq₁_sides.homMk_comp_eq
  have h_e_top : e_top.edge = ηEdge.edge :=
    SSet.yonedaEquiv.symm.injective (hsq₁_sides.left.trans hsq₁_top)
  have h_e_left : e_left.edge = (uEdge 0 0 0).edge :=
    SSet.yonedaEquiv.symm.injective (hsq₁_sides.top.trans (hsq₁_side 0))
  have h_e_right : e_right.edge = (uEdge 0 0 1).edge :=
    SSet.yonedaEquiv.symm.injective (hsq₁_sides.bottom.trans (hsq₁_side 1))
  have h_e_bot : e_bot.edge =
      (Edge.id ((loopFunctor t).app (op ⦋0⦌) (GW.app (op ⦋0⦌) (posetOpVertex g22)))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [HigherToposTheory.yonedaEquiv_symm_id_edge]
    exact hsq₁_sides.right.trans hsq₁_bot
  have h_isIso_left : IsIso (homMk e_left) :=
    isIso_homMk_of_edge_eq (uEdge 0 0 0) e_left h_e_left.symm
      (hη_iso _ (hM_pb 0 0 0 (by decide)))
  have h_isIso_bot : IsIso (homMk e_bot) :=
    isIso_homMk_of_edge_eq (Edge.id _) e_bot h_e_bot.symm (by
      rw [HomotopyCategory.homMk_id]; infer_instance)
  have h_isIso_top_right : IsIso (homMk e_top ≫ homMk e_right) := by
    rw [hsq₁_comm]
    exact inferInstance
  -- 5. Slice 2: Fix `t = 1` to get `sV : Δ[1] ⟶ Fun(Square, C)` and apply `exists_slice2_square`.
  let m₁ : SquareShape.{u} ⟶ (Z : SSet.{u}) := SSet.ι₁ ≫ M
  let V : SquareShape.{u} ⊗ Δ[1] ⟶ C := (m₁ ▷ Δ[1]) ≫ η.h ≫ ev00
  let sV : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj C := curry V
  have hsV_0 : (functionSpaceVertexEquiv SquareShape.{u} C).symm
      (sV.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
        gMk_le gMk_le gMk_le gMk_le ≫ GP := by
    dsimp only [sV, V, m₁, ev00]
    rw [curry_app_vertex, Equiv.symm_apply_apply]
    have h1 : lift (𝟙 SquareShape.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        ((SSet.ι₁ ≫ M) ▷ Δ[1]) = (SSet.ι₁ ≫ M) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₀, η.h₀, Category.id_comp,
      Category.assoc, ← Category.assoc M, hM, comp_evalAtVertex, uncurry_curry]
    dsimp only [HPhi]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hH_1]
    have h2 : SSet.ι₁ ≫ lift (SSet.const (squareShapeVertex 0 0)) (𝟙 (SquareShape.{u} ⊗ Δ[1])) ≫
        (α_ _ _ _).inv ≫
        (((β_ SquareShape.{u} SquareShape.{u}).hom ≫
          (squareIsoNerve.hom ⊗ₘ squareIsoNerve.hom) ≫ nerveProdMap gridPhi) ▷ Δ[1]) =
        posetSquare (P := Grid14.{u}) (t := g00) (x := g10) (y := g01) (w := g11)
          gMk_le gMk_le gMk_le gMk_le ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, SSet.ι₁,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
        refine posetSquare_hom_ext fun a b ↦ ?_
        change (nerveProdMap gridPhi).app (op ⦋0⦌)
          (squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex a b),
            squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex 0 0)) = _
        rw [squareIsoNerve_app_vertex, squareIsoNerve_app_vertex, nerveProdMap_app_zero]
        fin_cases a <;> fin_cases b <;> exact (ComposableArrows.ext₀ rfl).symm
      · simp [SSet.ι₁]
    exact (congrArg (· ≫ H) (by simp only [Category.assoc]; exact h2)).trans (Category.assoc _ _ _)
  have hsV_eval (a b : Fin 2) : sV ≫ evalAtVertex (squareShapeVertex a b) C =
      SSet.yonedaEquiv.symm (uEdge a b 1).edge := by
    dsimp only [sV, V, m₁, uEdge]
    rw [comp_evalAtVertex, uncurry_curry, hcomp_ev00, ← Category.assoc]
    refine congrArg (· ≫ η.h ≫ ev00) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
      have hl : (SSet.const (squareShapeVertex a b) : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u}) ≫
          SSet.ι₁ = SSet.const (mv a b 1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [SSet.const_comp]; rfl
        · simp only [SSet.const_comp]; rfl
      rw [← Category.assoc, hl, SSet.const_comp]
    · simp
  obtain ⟨sq₂, hsq₂_top', hsq₂_left_eq, hsq₂_bot_eq⟩ := exists_slice2_square hpull sV
    (by rw [hsV_0]; exact hGP_pb)
    (by
      rw [hsV_eval]
      exact isIso_homMk_of_edge_eq (uEdge 1 0 1) _ (Equiv.apply_symm_apply _ _).symm
        (hη_iso _ (hM_pb 1 0 1 (by decide))))
    (by
      rw [hsV_eval]
      exact isIso_homMk_of_edge_eq (uEdge 0 1 1) _ (Equiv.apply_symm_apply _ _).symm
        (hη_iso _ (hM_pb 0 1 1 (by decide))))
    (by
      rw [hsV_eval]
      exact isIso_homMk_of_edge_eq (uEdge 1 1 1) _ (Equiv.apply_symm_apply _ _).symm
        (hη_iso _ (hM_pb 1 1 1 (by decide))))
  have hsq₂_top : SSet.ι₀ ≫ sq₂ = SSet.yonedaEquiv.symm (uEdge 0 0 1).edge :=
    hsq₂_top'.trans (hsV_eval 0 0)
  obtain ⟨f_top, f_left, f_right, f_bot, hsq₂_sides⟩ := exists_isSquareWithSides sq₂
  have hsq₂_comm := hsq₂_sides.homMk_comp_eq
  have h_f_top : f_top.edge = (uEdge 0 0 1).edge :=
    SSet.yonedaEquiv.symm.injective (hsq₂_sides.left.trans hsq₂_top)
  have h_isIso_f_left : IsIso (homMk f_left) :=
    isIso_homMk_of_edge_eq _ f_left (by rw [← hsq₂_sides.top, Equiv.apply_symm_apply]; rfl)
      hsq₂_left_eq
  have h_isIso_f_bot : IsIso (homMk f_bot) :=
    isIso_homMk_of_edge_eq _ f_bot
      (by dsimp only [SSet.ι₁]; rw [← hsq₂_sides.right, Equiv.apply_symm_apply]; rfl) hsq₂_bot_eq
  have h_isIso_f_top_right : IsIso (homMk f_top ≫ homMk f_right) := by
    rw [hsq₂_comm]
    exact inferInstance
  -- 6. Combine Slice 1 and Slice 2.
  have h_eq_edge : e_right.edge = f_top.edge := h_e_right.trans h_f_top.symm
  have h_src_eq : sq₁.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      sq₂.app (op ⦋0⦌) (squareShapeVertex 0 0) :=
    e_right.src_eq.symm.trans ((congrArg (C.δ 1) h_eq_edge).trans f_top.src_eq)
  have h_tgt_eq : sq₁.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      sq₂.app (op ⦋0⦌) (squareShapeVertex 1 0) :=
    e_right.tgt_eq.symm.trans ((congrArg (C.δ 0) h_eq_edge).trans f_top.tgt_eq)
  have h_isIso_e_right : IsIso (homMk e_right) := by
    refine isIso_of_has_left_and_right_inverse (homMk e_right)
      ⟨inv (homMk e_top ≫ homMk e_right) ≫ homMk e_top, by
        rw [Category.assoc, IsIso.inv_hom_id]⟩ ?_
    have heq : homMk e_right =
        (eqToIso (congrArg mk h_src_eq)).hom ≫ homMk f_top ≫
          (eqToIso (congrArg mk h_tgt_eq.symm)).hom :=
      (show ∀ {a₁ b₁ a₂ b₂ : C _⦋0⦌} (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂)
          (ha : a₁ = a₂) (hb : b₁ = b₂), e₁.edge = e₂.edge →
          homMk e₁ = (eqToIso (congrArg mk ha)).hom ≫ homMk e₂ ≫
            (eqToIso (congrArg mk hb.symm)).hom from by
        rintro a₁ b₁ _ _ e₁ e₂ rfl rfl h
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext h)) e_right f_top h_src_eq h_tgt_eq h_eq_edge
    refine ⟨(eqToIso (congrArg mk h_tgt_eq)).hom ≫ homMk f_right ≫
      inv (homMk f_top ≫ homMk f_right) ≫ (eqToIso (congrArg mk h_src_eq.symm)).hom, ?_⟩
    rw [heq]
    simp only [Category.assoc]
    have hmid : (eqToIso (congrArg mk h_tgt_eq.symm)).hom ≫ (eqToIso (congrArg mk h_tgt_eq)).hom =
        𝟙 _ := by simp
    rw [← Category.assoc ((eqToIso (congrArg mk h_tgt_eq.symm)).hom), hmid, Category.id_comp,
      ← Category.assoc (homMk f_top) (homMk f_right), IsIso.hom_inv_id_assoc]
    simp
  have h_isIso_e_top : IsIso (homMk e_top) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (homMk e_top) (homMk e_right)
      h_isIso_e_right h_isIso_top_right
  exact hdetect (isIso_homMk_of_edge_eq e_top ηEdge h_e_top h_isIso_e_top)

end HigherAlgebra.Pointed
