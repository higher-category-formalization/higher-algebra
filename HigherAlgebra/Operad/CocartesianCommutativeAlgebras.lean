module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.AlgebraFiberRestriction
import HigherAlgebra.Operad.CocartesianOperadAlgebras
import HigherAlgebra.Operad.CoproductDiagramAlgebras
import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Operad.CoproductDiagramFibers
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Commutative algebras in the ∞-operad of coproduct diagrams

Let `C` be a quasicategory. We show that `C` is equivalent to the quasicategory of commutative
algebras in the ∞-operad of coproduct diagrams with values in `C`
(`exists_isCategoricalEquivalence_commutativeAlgebras`). The equivalence sends an object `c` to the
algebra that classifies the constant diagram with value `c`.

The nerve of finite pointed sets is a unital ∞-operad whose fiber over `⟨1⟩` is a point. Hence
restriction to this fiber is an equivalence from the commutative algebras to the fiber of the family
over `⟨1⟩`, which is `C`. The composite with the functor from `C` is the identity.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed.ChosenInput

variable {C : SSet.{u}}

private theorem isInitial_zero (x : FinitePointed.nerve.{u} _⦋0⦌)
    (hx : (𝟙 FinitePointed.nerve.{u} : FinitePointed.nerve ⟶ FinitePointed.nerve).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsInitial FinitePointed.nerve.{u} x := by
  obtain rfl : x = ComposableArrows.mk₀ (FinitePointed.obj 0) := hx
  exact (HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial _).2
    ⟨FinitePointed.zero_isZero_obj.isInitial⟩

/-- For a terminal simplicial set `T`, the map that takes an object to the constant map on `T` is
an isomorphism. -/
private theorem isIso_curry_snd {T : SSet.{u}} (hT : IsTerminal T) (C : SSet.{u}) :
    IsIso (curry (snd T C)) := by
  refine ⟨lift (hT.from _) (𝟙 _) ≫ (ihom.ev T).app C, ?_, ?_⟩
  · have h : curry (snd T C) ≫ lift (hT.from _) (𝟙 _) =
        lift (hT.from _) (𝟙 _) ≫ T ◁ curry (snd T C) :=
      CartesianMonoidalCategory.hom_ext _ _ (hT.hom_ext _ _) (by simp)
    rw [reassoc_of% h, ← uncurry_eq, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev,
      CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
    refine (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ (𝟙 _) (hT.hom_ext _ _) ?_)).trans
      (Category.id_comp _)
    simp

private noncomputable def isTerminalFiber (M : FinitePointed.{u}) :
    IsTerminal (nerveFiber (𝟙 FinitePointed.nerve.{u}) M) :=
  .ofUniqueHom (fun K ↦ pullback.lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.const _)
      (stdSimplex.isTerminalObj₀.from K) (Category.comp_id _)) fun K m ↦ by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst, ← stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ _)
      (stdSimplex.isTerminalObj₀.from K), Category.assoc, ← pullback.condition, Category.comp_id]

private theorem isIso_nerveFiberMap {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {q : Y ⟶ FinitePointed.nerve.{u}} (F : Y ⟶ X) (h : F ≫ p = q) [IsIso F]
    (M : FinitePointed.{u}) :
    IsIso (nerveFiberMap F h M) :=
  ⟨nerveFiberMap (inv F) (by rw [← h, IsIso.inv_hom_id_assoc]) M,
    pullback.hom_ext (by simp) (by simp), pullback.hom_ext (by simp) (by simp)⟩

variable [C.Quasicategory] {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

private theorem exists_lift_algebra (e : ∀ K : Over FinitePointed.nerve.{u},
      (K ⟶ Over.mk p) ≃ (pullback K.hom (nerveMap projection) ⟶ C))
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g)
    {γ : Over.mk (snd C FinitePointed.nerve.{u}) ⟶ Over.mk p}
    (hγ : e _ γ = pullback.fst _ _ ≫ fst C FinitePointed.nerve.{u}) :
    ∃ Φ : C ⟶ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}),
      Φ ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) =
        curry ((β_ FinitePointed.nerve.{u} C).hom ≫ γ.left) := by
  have hγ' : γ.left ≫ p = snd C FinitePointed.nerve.{u} := Over.w γ
  refine (exists_comp_mapsOverInclusion_iff _).2 ⟨?_, fun c ↦ ?_⟩
  · rw [Category.assoc, hγ']
    simp
  · obtain ⟨θ, hθ⟩ := exists_iso_family e he
    obtain ⟨_, hp⟩ := exists_isInfinityOperad_of_classify e he
    have hθ' : θ.hom.left ≫ (family C).hom = p := Over.w θ.hom
    let α : Over.mk (𝟙 FinitePointed.nerve.{u}) ⟶ Over.mk (snd C FinitePointed.nerve.{u}) :=
      Over.homMk (lift (SSet.const c) (𝟙 _)) (CartesianMonoidalCategory.lift_snd _ _)
    have hα : lift (𝟙 _) (SSet.const c) ≫ (β_ FinitePointed.nerve.{u} C).hom ≫ γ.left =
        (α ≫ γ).left := by
      rw [← Category.assoc]
      refine congrArg (· ≫ γ.left) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [α]
    -- The map of ∞-operads given by `c` classifies the constant diagram with value `c`.
    have h : classify (𝟙 _) C ((α ≫ γ) ≫ θ.hom) = SSet.const c := by
      refine (hθ (Over.mk (𝟙 _)) (α ≫ γ)).trans ((he α γ).trans ?_)
      rw [hγ]
      simp [restrict, α]
    have h' : IsOperadMap (𝟙 _) (family C).hom ((α ≫ γ) ≫ θ.hom).left := by
      refine (isOperadMap_iff_invertsColocalizing isInfinityOperad_id isInitial_zero _).2 ?_
      rw [h]
      intro d x k _
      refine (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
      have hk : SSet.yonedaEquiv.symm (k.map (SSet.const c)).edge =
          stdSimplex.σ 0 ≫ (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SSet.comp_const, SSet.comp_const]
      rw [hk]
      exact isEquivalenceEdge_σ_comp _
    rw [hα]
    refine ⟨Over.w (α ≫ γ), fun k hk ↦ ?_⟩
    refine (isInertEdge_comp_iff_of_isCategoricalEquivalence hp isInfinityOperad_family hθ'
      ((isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (categoricalEquivalences.of_isIso _)) _).1 ?_
    rw [Category.assoc]
    exact h'.2 k hk

/-- Let `p` be an object over the nerve of finite pointed sets that classifies diagrams in the
quasicategory `C`. The map from the product of `C` with this nerve that classifies the projection to
`C` gives an equivalence from `C` to the ∞-category of commutative algebras in `p`. -/
theorem exists_isCategoricalEquivalence_commutativeAlgebras
    (e : ∀ K : Over FinitePointed.nerve.{u},
      (K ⟶ Over.mk p) ≃ (pullback K.hom (nerveMap projection) ⟶ C))
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g)
    {γ : Over.mk (snd C FinitePointed.nerve.{u}) ⟶ Over.mk p}
    (hγ : e _ γ = pullback.fst _ _ ≫ fst C FinitePointed.nerve.{u}) :
    ∃ Φ : C ⟶ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}),
      Φ ≫ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p).ι ≫ pullback.fst _ _ =
        curry ((β_ FinitePointed.nerve.{u} C).hom ≫ γ.left) ∧ IsCategoricalEquivalence Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_lift_algebra e he hγ
  obtain ⟨θ, hθ⟩ := exists_iso_family e he
  obtain ⟨_, hp⟩ := exists_isInfinityOperad_of_classify e he
  have hθ' : θ.hom.left ≫ (family C).hom = p := Over.w θ.hom
  obtain ⟨R, hR, hR'⟩ := exists_isCategoricalEquivalence_restriction isInfinityOperad_id
    isInitial_zero hp e he (F := 𝟙 X) (Category.id_comp p)
      ((isCategoricalEquivalence_iff_categoricalEquivalences _).2 (MorphismProperty.id_mem _ _))
  refine ⟨Φ, hΦ, ?_⟩
  let κ : nerveFiber p (FinitePointed.obj 1) ⟶ C :=
    nerveFiberMap θ.hom.left hθ' _ ≫ fiberProjection C (FinitePointed.obj 1) ⟨0⟩
  have : IsIso (nerveFiberMap θ.hom.left hθ' (FinitePointed.obj 1)) :=
    isIso_nerveFiberMap _ hθ' _
  have hκ : IsIso κ := inferInstance
  -- The composite with the restriction to the fiber over `⟨1⟩` takes objects to constant maps.
  have h : Φ ≫ R ≫ (ihom _).map κ = curry (snd _ C) := by
    have hU : uncurry (Φ ≫ R) ≫ nerveFiberι p _ =
        nerveFiberι (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1) ▷ C ≫
          (β_ FinitePointed.nerve.{u} C).hom ≫ γ.left := by
      rw [← uncurry_natural_right, Category.assoc, hR]
      refine (congrArg uncurry ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·)
        (Category.assoc _ _ _))).symm).trans ?_
      refine (uncurry_pre_app _ _ _).trans ?_
      rw [show Φ ≫ (algebraSubcomplex _ p).ι ≫ pullback.fst _ _ = _ from hΦ, uncurry_curry]
    let m : nerveFiber (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1) ⊗ C ⟶
        pullback (snd C FinitePointed.nerve.{u}) (nerveMap projection) :=
      pullback.lift (nerveFiberι (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1) ▷ C ≫
          (β_ FinitePointed.nerve.{u} C).hom)
        (SSet.const (chosenInputVertex (FinitePointed.obj 1) ⟨0⟩)) (by
          have h₁ : nerveFiberι (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1) =
              SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :=
            (Category.comp_id _).symm.trans (pullback.condition.trans (SSet.comp_const _ _))
          rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
            CartesianMonoidalCategory.whiskerRight_fst, h₁]
          exact (SSet.comp_const _ _).trans <|
            (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
            (SSet.const_comp _ _).symm)
    have hm : uncurry (Φ ≫ R) ≫ nerveFiberMap θ.hom.left hθ' _ ≫
        fiberInput C (FinitePointed.obj 1) ⟨0⟩ =
          m ≫ restrict (k := snd C _) (l := (family C).hom) (γ ≫ θ.hom) := by
      have hn : nerveFiberMap θ.hom.left hθ' (FinitePointed.obj 1) ≫ nerveFiberι _ _ =
          nerveFiberι p _ ≫ θ.hom.left := pullback.lift_fst _ _ _
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, fiberInput_fst, hn, reassoc_of% hU]
        simp [m, restrict]
      · rw [Category.assoc, Category.assoc, fiberInput_snd]
        simp [m, restrict]
    have hF : restrict (k := snd C _) (l := (family C).hom) (γ ≫ θ.hom) ≫ evaluation C =
        pullback.fst _ _ ≫ fst C FinitePointed.nerve.{u} :=
      (classify_eq_restrict (k := snd C _) (γ ≫ θ.hom)).symm.trans
        ((hθ (Over.mk (snd C _)) γ).trans hγ)
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_right, uncurry_curry]
    change _ ≫ nerveFiberMap θ.hom.left hθ' _ ≫ _ = _
    rw [fiberProjection_eq_evaluation, ← Category.assoc (nerveFiberMap _ _ _), ← Category.assoc]
    refine (congrArg (· ≫ evaluation C) hm).trans ((Category.assoc _ _ _).trans ?_)
    rw [hF]
    simp [m]
  have h₁ : IsIso (curry (snd (nerveFiber (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1)) C)) :=
    isIso_curry_snd (isTerminalFiber _) C
  rw [← h] at h₁
  have h₂ : categoricalEquivalences (R ≫ (ihom _).map κ) := MorphismProperty.comp_mem _ _ _
    ((isCategoricalEquivalence_iff_categoricalEquivalences R).1 hR')
      (categoricalEquivalences.of_isIso _)
  exact (isCategoricalEquivalence_iff_categoricalEquivalences Φ).2
    (MorphismProperty.of_postcomp _ _ _ h₂ (categoricalEquivalences.of_isIso _))

end HigherAlgebra.Operad.CoproductDiagrams
