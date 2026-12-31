module

public import HigherAlgebra.FinitePointed.SmashLaws
public import HigherAlgebra.Operad.SmashBaseChange
public import HigherToposTheory.Chapter3.MarkedInternalHom
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.NerveProductComparison

/-!
# The monoidal structure on ∞-preoperads

The lexicographic smash product on finite pointed sets is strictly associative and unital
(`FinitePointed.smashFunctor_strict`). This endows the category `POp = MarkedOver inertEdges`
of ∞-preoperads with a monoidal structure whose underlying marked simplicial sets are the
cartesian products of marked simplicial sets and whose unit is the point over `⟨1⟩`.

The tensor product factors as `box : POp ⥤ POp ⥤ ProdOp` followed by base change
`push : ProdOp ⥤ POp` along the nerve of smash. Both `push` and the one-variable functors
of `box` admit right adjoints, constructed explicitly from pullbacks and internal homs of
marked simplicial sets. Consequently the monoidal structure on `POp` is closed on both sides,
and `box` participates in two-variable parametrized adjunctions.

We also record the symmetry involution on `ProdOp` exchanging the two copies of `N(Fin∗)`,
which preserves `TestObject` and `ProductEquivalence` and swaps the two arguments of `box`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.Operad.SmashPattern HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveProdComparison
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

/-! ### Smash laws on the nerve -/

/-- The canonical smash functor satisfies the arrow rule of `SmashPattern.Action`. -/
theorem smashAction : Action FinitePointed.smashFunctor.{u} (fun _ _ ↦ rfl) :=
  fun f g i j ↦ by
    change (FinitePointed.smashFunctor.map (CategoryTheory.Prod.mkHom f g)).toFun
        (some (FinitePointed.smashPair (i, j))) = _
    exact FinitePointed.smashFunctor_map_pair f g i j

/-- The canonical smash functor preserves pairs of inert morphisms. -/
theorem smashInert {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    (hf : FinitePointed.IsInert f) (hg : FinitePointed.IsInert g) :
    FinitePointed.IsInert (FinitePointed.smashFunctor.map (CategoryTheory.Prod.mkHom f g)) :=
  isInert_map_of_smash FinitePointed.smashFunctor (fun _ _ ↦ rfl) smashAction f g hf hg

/-- The constant map from the terminal simplicial set to the object `⟨1⟩` in `N(Fin∗)`. -/
abbrev unitPt : (𝟙_ SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))

private theorem baseMap_app (n : SimplexCategoryᵒᵖ)
    (x y : (nerve FinitePointed.{u}).obj n) :
    (baseMap FinitePointed.smashFunctor.{u}).app n (x, y) =
      (x.prod' y) ⋙ FinitePointed.smashFunctor.{u} := by
  change (nerveMap FinitePointed.smashFunctor.{u}).app n
    ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (x, y)) = _
  erw [HigherToposTheory.nerveProdComparison_app]
  rfl

private theorem baseMap_assoc :
    (baseMap FinitePointed.smashFunctor.{u} ▷ FinitePointed.nerve.{u}) ≫
        baseMap FinitePointed.smashFunctor.{u} =
      (α_ FinitePointed.nerve.{u} FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom ≫
        (FinitePointed.nerve.{u} ◁ baseMap FinitePointed.smashFunctor.{u}) ≫
          baseMap FinitePointed.smashFunctor.{u} := by
  have h := FinitePointed.smashFunctor_strict.{u}.1
  ext n ⟨⟨a, b⟩, c⟩
  change (baseMap FinitePointed.smashFunctor.{u}).app n
      ((baseMap FinitePointed.smashFunctor.{u}).app n (a, b), c) =
    (baseMap FinitePointed.smashFunctor.{u}).app n
      (a, (baseMap FinitePointed.smashFunctor.{u}).app n (b, c))
  erw [baseMap_app, baseMap_app, baseMap_app, baseMap_app]
  change ((a.prod' b).prod' c) ⋙
      (FinitePointed.smashFunctor.{u}.prod (𝟭 _) ⋙ FinitePointed.smashFunctor.{u}) =
    ((a.prod' b).prod' c) ⋙
      (CategoryTheory.prod.associator _ _ _ ⋙ (𝟭 _).prod FinitePointed.smashFunctor.{u} ⋙
        FinitePointed.smashFunctor.{u})
  rw [h]

private theorem baseMap_leftUnitor :
    (unitPt.{u} ▷ FinitePointed.nerve.{u}) ≫ baseMap FinitePointed.smashFunctor.{u} =
      (λ_ FinitePointed.nerve.{u}).hom := by
  have h := FinitePointed.smashFunctor_strict.{u}.2.1
  ext n ⟨p, a⟩
  change (baseMap FinitePointed.smashFunctor.{u}).app n (unitPt.{u}.app n p, a) = a
  erw [baseMap_app]
  let unitF : FinitePointed.{u} ⥤ FinitePointed.{u} :=
    (Functor.const FinitePointed.{u}).obj (FinitePointed.obj.{u} 1)
  have hpair : (unitPt.{u}.app n p).prod' a = a ⋙ (unitF.prod' (𝟭 _)) := by
    refine ComposableArrows.ext (fun i ↦ rfl) (fun i hi ↦ ?_)
    ext
    · change 𝟙 (FinitePointed.obj.{u} 1) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    · change a.map' i (i + 1) = 𝟙 _ ≫ a.map' i (i + 1) ≫ 𝟙 _
      simp
  rw [hpair]
  change (a ⋙ (unitF.prod' (𝟭 _) ⋙ FinitePointed.smashFunctor.{u})) = a
  rw [h]
  exact Functor.comp_id a

private theorem baseMap_rightUnitor :
    (FinitePointed.nerve.{u} ◁ unitPt.{u}) ≫ baseMap FinitePointed.smashFunctor.{u} =
      (ρ_ FinitePointed.nerve.{u}).hom := by
  have h := FinitePointed.smashFunctor_strict.{u}.2.2
  ext n ⟨a, p⟩
  change (baseMap FinitePointed.smashFunctor.{u}).app n (a, unitPt.{u}.app n p) = a
  erw [baseMap_app]
  let unitF : FinitePointed.{u} ⥤ FinitePointed.{u} :=
    (Functor.const FinitePointed.{u}).obj (FinitePointed.obj.{u} 1)
  have hpair : a.prod' (unitPt.{u}.app n p) = a ⋙ ((𝟭 _).prod' unitF) := by
    refine ComposableArrows.ext (fun i ↦ rfl) (fun i hi ↦ ?_)
    ext
    · change a.map' i (i + 1) = 𝟙 _ ≫ a.map' i (i + 1) ≫ 𝟙 _
      simp
    · change 𝟙 (FinitePointed.obj.{u} 1) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
  rw [hpair]
  change (a ⋙ (((𝟭 _).prod' unitF) ⋙ FinitePointed.smashFunctor.{u})) = a
  rw [h]
  exact Functor.comp_id a

/-! ### The monoidal structure on `POp` -/

/-- The monoidal unit of `POp`: the terminal marked simplicial set over `⟨1⟩`. -/
def preoperadUnit : POp.{u} :=
  ⟨MarkedSSetOver.mk (𝟙_ MarkedSSet.{u}) unitPt.{u}, by
    intro e _
    have h : e ≫ unitPt.{u} = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :=
      SSet.comp_const e _
    change e ≫ unitPt.{u} ∈ inertEdges.{u}
    rw [h]
    exact const_mem_inertEdges _⟩

/-- The monoidal structure on `POp` given by the marked product over lexicographic smash. -/
@[implicit_reducible]
def preoperadMonoidalCategory : MonoidalCategory POp.{u} where
  tensorObj A B := preoperadProductOver FinitePointed.smashFunctor smashInert A B
  whiskerLeft A {B B'} j := preoperadProductMap FinitePointed.smashFunctor smashInert (𝟙 A) j
  whiskerRight {A A'} i B := preoperadProductMap FinitePointed.smashFunctor smashInert i (𝟙 B)
  tensorHom i j := preoperadProductMap FinitePointed.smashFunctor smashInert i j
  tensorUnit := preoperadUnit
  associator A B C := ObjectProperty.isoMk _ (Over.isoMk
    (α_ A.obj.left B.obj.left C.obj.left :
      (A.obj.left ⊗ B.obj.left) ⊗ C.obj.left ≅ A.obj.left ⊗ (B.obj.left ⊗ C.obj.left))
    (MarkedSSet.hom_ext (by
      change (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).hom ≫
        (A.obj.hom.hom ⊗ₘ ((B.obj.hom.hom ⊗ₘ C.obj.hom.hom) ≫
          baseMap FinitePointed.smashFunctor)) ≫ baseMap FinitePointed.smashFunctor =
        (((A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ baseMap FinitePointed.smashFunctor) ⊗ₘ
          C.obj.hom.hom) ≫ baseMap FinitePointed.smashFunctor
      have hL : A.obj.hom.hom ⊗ₘ ((B.obj.hom.hom ⊗ₘ C.obj.hom.hom) ≫
          baseMap FinitePointed.smashFunctor) =
          (A.obj.hom.hom ⊗ₘ (B.obj.hom.hom ⊗ₘ C.obj.hom.hom)) ≫
            (FinitePointed.nerve.{u} ◁ baseMap FinitePointed.smashFunctor) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      have hR : ((A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ baseMap FinitePointed.smashFunctor) ⊗ₘ
          C.obj.hom.hom =
          ((A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ⊗ₘ C.obj.hom.hom) ≫
            (baseMap FinitePointed.smashFunctor ▷ FinitePointed.nerve.{u}) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [hL, hR, Category.assoc, Category.assoc,
        ← Category.assoc _ (A.obj.hom.hom ⊗ₘ _), ← associator_naturality,
        Category.assoc, ← baseMap_assoc])))
  leftUnitor A := ObjectProperty.isoMk _ (Over.isoMk
    (λ_ A.obj.left : (𝟙_ MarkedSSet.{u}) ⊗ A.obj.left ≅ A.obj.left)
    (MarkedSSet.hom_ext (by
      change (λ_ A.obj.left.obj).hom ≫ A.obj.hom.hom =
        (unitPt.{u} ⊗ₘ A.obj.hom.hom) ≫ baseMap FinitePointed.smashFunctor
      rw [tensorHom_def', Category.assoc, baseMap_leftUnitor, leftUnitor_naturality])))
  rightUnitor A := ObjectProperty.isoMk _ (Over.isoMk
    (ρ_ A.obj.left : A.obj.left ⊗ (𝟙_ MarkedSSet.{u}) ≅ A.obj.left)
    (MarkedSSet.hom_ext (by
      change (ρ_ A.obj.left.obj).hom ≫ A.obj.hom.hom =
        (A.obj.hom.hom ⊗ₘ unitPt.{u}) ≫ baseMap FinitePointed.smashFunctor
      rw [tensorHom_def, Category.assoc, baseMap_rightUnitor, rightUnitor_naturality])))
  tensorHom_def i j := MarkedOver.hom_ext (by
    change i.hom.left.hom ⊗ₘ j.hom.left.hom =
      (i.hom.left.hom ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ j.hom.left.hom)
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp])
  id_tensorHom_id A B := MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj B.obj.left.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := MarkedOver.hom_ext (by
    change (f₁.hom.left.hom ⊗ₘ f₂.hom.left.hom) ≫ (g₁.hom.left.hom ⊗ₘ g₂.hom.left.hom) =
      (f₁.hom.left.hom ≫ g₁.hom.left.hom) ⊗ₘ (f₂.hom.left.hom ≫ g₂.hom.left.hom)
    exact tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id A B := MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj B.obj.left.obj)
  id_whiskerRight A B := MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj B.obj.left.obj)
  associator_naturality f₁ f₂ f₃ := MarkedOver.hom_ext (associator_naturality _ _ _)
  leftUnitor_naturality f := MarkedOver.hom_ext (by
    change (𝟙 _ ⊗ₘ f.hom.left.hom) ≫ (λ_ _).hom = (λ_ _).hom ≫ f.hom.left.hom
    rw [id_tensorHom, leftUnitor_naturality])
  rightUnitor_naturality f := MarkedOver.hom_ext (by
    change (f.hom.left.hom ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f.hom.left.hom
    rw [tensorHom_id, rightUnitor_naturality])
  pentagon A B C D := MarkedOver.hom_ext (by
    change ((α_ _ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom
    rw [tensorHom_id, id_tensorHom]
    exact pentagon _ _ _ _)
  triangle A B := MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom (by
    change (α_ A.obj.left (𝟙_ MarkedSSet.{u}) B.obj.left).hom ≫
        (𝟙 A.obj.left ⊗ₘ (λ_ B.obj.left).hom) =
      (ρ_ A.obj.left).hom ⊗ₘ 𝟙 B.obj.left
    rw [tensorHom_id, id_tensorHom]
    exact triangle A.obj.left B.obj.left))

/-- The forgetful functor `POp ⥤ MarkedSSet` is strictly monoidal for `preoperadMonoidalCategory`. -/
def forgetBaseCoreMonoidal :
    letI := preoperadMonoidalCategory.{u}
    (forgetBase inertEdges.{u}).CoreMonoidal :=
  letI := preoperadMonoidalCategory.{u}
  { εIso := Iso.refl (𝟙_ MarkedSSet.{u})
    μIso := fun A B ↦ Iso.refl (A.obj.left ⊗ B.obj.left)
    μIso_hom_natural_left := fun f B ↦ by
      change (f.hom.left ▷ B.obj.left) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom.left ⊗ₘ 𝟙 B.obj.left)
      rw [Category.comp_id, Category.id_comp, tensorHom_id]
    μIso_hom_natural_right := fun A g ↦ by
      change (A.obj.left ◁ g.hom.left) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 A.obj.left ⊗ₘ g.hom.left)
      rw [Category.comp_id, Category.id_comp, id_tensorHom]
    associativity := fun A B C ↦ by
      change (𝟙 _ ▷ C.obj.left) ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ (A.obj.left ◁ 𝟙 _) ≫ 𝟙 _
      simp
    left_unitality := fun A ↦ by
      change (λ_ A.obj.left).hom = (𝟙 _ ▷ A.obj.left) ≫ 𝟙 _ ≫ (λ_ A.obj.left).hom
      simp
    right_unitality := fun A ↦ by
      change (ρ_ A.obj.left).hom = (A.obj.left ◁ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ A.obj.left).hom
      simp }

/-! ### Base change adjunction `push ⊣ pull` -/

/-- Composition along the nerve of smash as a functor `ProdOp ⥤ POp`. -/
def pushFunctor : ProdOp.{u} ⥤ POp.{u} where
  obj A := push smashAction A
  map i := pushMap smashAction i
  map_id _ := MarkedOver.hom_ext rfl
  map_comp _ _ := MarkedOver.hom_ext rfl

/-- Pullback along the nerve of smash as a functor `POp ⥤ ProdOp`. -/
def pullFunctor : POp.{u} ⥤ ProdOp.{u} where
  obj Z := pull FinitePointed.smashFunctor Z
  map {Y Z} f :=
    let p := Y.obj.hom.hom
    let q := Z.obj.hom.hom
    let m : pullback p (baseMap FinitePointed.smashFunctor) ⟶
        pullback q (baseMap FinitePointed.smashFunctor) :=
      pullback.lift (pullback.fst _ _ ≫ f.hom.left.hom) (pullback.snd _ _)
        (by rw [Category.assoc, MarkedOver.hom_comp, pullback.condition])
    ObjectProperty.homMk (Over.homMk ⟨m, fun {e} he ↦ by
      change (e ≫ m) ≫ pullback.fst q _ ∈ Z.obj.left.marked ∧
        (e ≫ m) ≫ pullback.snd q _ ∈ productEdges
      dsimp only [m]
      erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_snd, ← Category.assoc]
      exact ⟨f.hom.left.map_mem he.1, he.2⟩⟩ (MarkedSSet.hom_ext (pullback.lift_snd _ _ _)))
  map_id Y := MarkedOver.hom_ext (by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.id_comp, Category.comp_id]
    · erw [pullback.lift_snd, Category.id_comp])
  map_comp f g := MarkedOver.hom_ext (by
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact (Category.assoc _ _ _).symm
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd])

/-- Base change `pushFunctor` is left adjoint to pullback `pullFunctor`. -/
def pushPullAdjunction : pushFunctor.{u} ⊣ pullFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv A Z :=
        { toFun f :=
            let h : f.hom.left.hom ≫ Z.obj.hom.hom =
                A.obj.hom.hom ≫ baseMap FinitePointed.smashFunctor := MarkedOver.hom_comp f
            let m : A.obj.left.obj ⟶ pullback Z.obj.hom.hom (baseMap FinitePointed.smashFunctor) :=
              pullback.lift f.hom.left.hom A.obj.hom.hom h
            ObjectProperty.homMk (Over.homMk ⟨m, fun {e} he ↦ by
              change (e ≫ m) ≫ pullback.fst _ _ ∈ Z.obj.left.marked ∧
                (e ≫ m) ≫ pullback.snd _ _ ∈ productEdges
              dsimp only [m]
              erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_snd]
              exact ⟨f.hom.left.map_mem he, A.property _ he⟩⟩
              (MarkedSSet.hom_ext (pullback.lift_snd _ _ h)))
          invFun g := ObjectProperty.homMk (Over.homMk
            (g.hom.left ≫ ⟨pullback.fst Z.obj.hom.hom (baseMap FinitePointed.smashFunctor),
              fun he ↦ he.1⟩) (MarkedSSet.hom_ext (by
              change (g.hom.left.hom ≫ pullback.fst _ _) ≫ Z.obj.hom.hom =
                A.obj.hom.hom ≫ baseMap FinitePointed.smashFunctor
              erw [Category.assoc, pullback.condition, ← Category.assoc]
              exact congrArg (· ≫ baseMap FinitePointed.smashFunctor) (MarkedOver.hom_comp g))))
          left_inv f := MarkedOver.hom_ext (pullback.lift_fst _ _ _)
          right_inv g := MarkedOver.hom_ext (pullback.hom_ext (pullback.lift_fst _ _ _)
            ((pullback.lift_snd _ _ _).trans (MarkedOver.hom_comp g).symm)) }
      homEquiv_naturality_left_symm _ _ := MarkedOver.hom_ext (Category.assoc _ _ _)
      homEquiv_naturality_right _ _ := MarkedOver.hom_ext (by
        apply pullback.hom_ext
        · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          rfl
        · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]) }

/-! ### The external product bifunctor `box` and its right adjoints -/

/-- The external product `POp ⥤ POp ⥤ ProdOp`. -/
def boxFunctor : POp.{u} ⥤ POp.{u} ⥤ ProdOp.{u} where
  obj A :=
    { obj B := box A B
      map j := boxMap (𝟙 A) j
      map_id B := MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj B.obj.left.obj)
      map_comp j₁ j₂ := MarkedOver.hom_ext (by
        change 𝟙 A.obj.left.obj ⊗ₘ (j₁.hom.left.hom ≫ j₂.hom.left.hom) =
          (𝟙 A.obj.left.obj ⊗ₘ j₁.hom.left.hom) ≫ (𝟙 A.obj.left.obj ⊗ₘ j₂.hom.left.hom)
        rw [tensorHom_comp_tensorHom, Category.id_comp]) }
  map i :=
    { app B := boxMap i (𝟙 B)
      naturality _ _ j := MarkedOver.hom_ext (by
        change (i.hom.left.hom ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ j.hom.left.hom) =
          (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ (i.hom.left.hom ⊗ₘ 𝟙 _)
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id]) }
  map_id A := by
    ext B : 2
    exact MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj B.obj.left.obj)
  map_comp i₁ i₂ := by
    ext B : 2
    exact MarkedOver.hom_ext (by
      change (i₁.hom.left.hom ≫ i₂.hom.left.hom) ⊗ₘ 𝟙 _ =
        (i₁.hom.left.hom ⊗ₘ 𝟙 _) ≫ (i₂.hom.left.hom ⊗ₘ 𝟙 _)
      rw [tensorHom_comp_tensorHom, Category.id_comp])

/-- The base `N(Fin∗)` with inert edges marked. -/
abbrev inertBase : MarkedSSet.{u} :=
  (base const_mem_inertEdges.{u}).obj.left

/-- The product base `N(Fin∗) × N(Fin∗)` with pairs of inert edges marked. -/
abbrev prodBase : MarkedSSet.{u} :=
  inertBase.{u} ⊗ inertBase.{u}

/-- The structure map of an ∞-preoperad into `inertBase`. -/
def toInertBase (A : POp.{u}) : A.obj.left ⟶ inertBase.{u} :=
  ⟨A.obj.hom.hom, fun he ↦ A.property _ he⟩

/-- The structure map of an object of `ProdOp` into `prodBase`. -/
def toProdBase (W : ProdOp.{u}) : W.obj.left ⟶ prodBase.{u} :=
  ⟨W.obj.hom.hom, fun he ↦ W.property _ he⟩

/-- The internal hom object in `POp` representing maps `box A - ⟶ W`. -/
def boxRightHomObj (A : POp.{u}) (W : ProdOp.{u}) : POp.{u} :=
  let β : (ihom A.obj.left).obj W.obj.left ⟶ (ihom A.obj.left).obj prodBase.{u} :=
    (ihom A.obj.left).map (toProdBase W)
  let α : inertBase.{u} ⟶ (ihom A.obj.left).obj prodBase.{u} :=
    MonoidalClosed.curry (toInertBase A ⊗ₘ 𝟙 inertBase.{u})
  let P : MarkedSSet.{u} := pullback β α
  ⟨MarkedSSetOver.mk P (pullback.snd β α).hom, fun _ he ↦ (pullback.snd β α).map_mem he⟩

/-- The adjunction bijection `(box A B ⟶ W) ≃ (B ⟶ boxRightHomObj A W)`. -/
def boxRightHomEquiv (A B : POp.{u}) (W : ProdOp.{u}) :
    (box A B ⟶ W) ≃ (B ⟶ boxRightHomObj A W) :=
  let β : (ihom A.obj.left).obj W.obj.left ⟶ (ihom A.obj.left).obj prodBase.{u} :=
    (ihom A.obj.left).map (toProdBase W)
  let α : inertBase.{u} ⟶ (ihom A.obj.left).obj prodBase.{u} :=
    MonoidalClosed.curry (toInertBase A ⊗ₘ 𝟙 inertBase.{u})
  { toFun f := by
      let fl : A.obj.left ⊗ B.obj.left ⟶ W.obj.left := f.hom.left
      have hw : MonoidalClosed.curry fl ≫ β = toInertBase B ≫ α := by
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry]
        apply MarkedSSet.hom_ext
        change f.hom.left.hom ≫ W.obj.hom.hom =
          (A.obj.left.obj ◁ B.obj.hom.hom) ≫ (A.obj.hom.hom ⊗ₘ 𝟙 _)
        rw [MarkedOver.hom_comp, ← id_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
        rfl
      exact ObjectProperty.homMk (Over.homMk
        (pullback.lift (MonoidalClosed.curry fl) (toInertBase B) hw)
        (MarkedSSet.hom_ext (by
          change (pullback.lift (MonoidalClosed.curry fl) (toInertBase B) hw ≫
            pullback.snd β α).hom = (toInertBase B).hom
          rw [pullback.lift_snd])))
    invFun g := by
      let gl : B.obj.left ⟶ pullback β α := g.hom.left
      let u : A.obj.left ⊗ B.obj.left ⟶ W.obj.left :=
        MonoidalClosed.uncurry (gl ≫ pullback.fst β α)
      have hw : u.hom ≫ W.obj.hom.hom = A.obj.hom.hom ⊗ₘ B.obj.hom.hom := by
        have h1 : u ≫ toProdBase W = (A.obj.left ◁ toInertBase B) ≫
            (toInertBase A ⊗ₘ 𝟙 inertBase.{u}) := by
          dsimp only [u]
          rw [← uncurry_natural_right, Category.assoc, pullback.condition,
            ← Category.assoc, uncurry_natural_left, uncurry_curry]
          have h2 : gl ≫ pullback.snd β α = toInertBase B :=
            MarkedSSet.hom_ext (MarkedOver.hom_comp g)
          rw [h2]
        have h3 := congrArg MarkedSSet.Hom.hom h1
        refine h3.trans ?_
        change (A.obj.left.obj ◁ B.obj.hom.hom) ≫ (A.obj.hom.hom ⊗ₘ 𝟙 _) = _
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      exact ObjectProperty.homMk (Over.homMk u (MarkedSSet.hom_ext hw))
    left_inv f := MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom (by
      let fl : A.obj.left ⊗ B.obj.left ⟶ W.obj.left := f.hom.left
      change MonoidalClosed.uncurry (pullback.lift (MonoidalClosed.curry fl) _ _ ≫
        pullback.fst _ _) = fl
      rw [pullback.lift_fst, uncurry_curry]))
    right_inv g := MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom (by
      let gl : B.obj.left ⟶ pullback β α := g.hom.left
      change pullback.lift (MonoidalClosed.curry (MonoidalClosed.uncurry (gl ≫ pullback.fst β α)))
        (toInertBase B) _ = gl
      apply pullback.hom_ext
      · erw [pullback.lift_fst, curry_uncurry]
      · erw [pullback.lift_snd]
        exact MarkedSSet.hom_ext (MarkedOver.hom_comp g).symm)) }

theorem boxRightHomEquiv_natural (A : POp.{u}) {B B' : POp.{u}} {W : ProdOp.{u}}
    (j : B ⟶ B') (f : box A B' ⟶ W) :
    boxRightHomEquiv A B W (boxMap (𝟙 A) j ≫ f) =
      j ≫ boxRightHomEquiv A B' W f :=
  MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom (by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← curry_natural_left]
      rfl
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact MarkedSSet.hom_ext (MarkedOver.hom_comp j).symm))

/-- The right adjoint of `boxFunctor.obj A : POp ⥤ ProdOp`. -/
def boxRightAdj (A : POp.{u}) : ProdOp.{u} ⥤ POp.{u} where
  obj W := boxRightHomObj A W
  map {W W'} p := boxRightHomEquiv A (boxRightHomObj A W) W'
    ((boxRightHomEquiv A (boxRightHomObj A W) W).symm (𝟙 _) ≫ p)
  map_id W := by
    rw [Category.comp_id, Equiv.apply_symm_apply]
  map_comp {W₁ W₂ W₃} p q := by
    rw [← boxRightHomEquiv_natural]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (boxRightHomEquiv A (boxRightHomObj A W₁) W₂).injective
    rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]

/-- `boxFunctor.obj A` is left adjoint to `boxRightAdj A`. -/
def boxLeftAdjunction (A : POp.{u}) : boxFunctor.obj A ⊣ boxRightAdj A :=
  Adjunction.mkOfHomEquiv
    { homEquiv B W := boxRightHomEquiv A B W
      homEquiv_naturality_left_symm {B B' W} j g := by
        let g' : B' ⟶ boxRightHomObj A W := g
        apply (boxRightHomEquiv A B W).injective
        change (boxRightHomEquiv A B W) ((boxRightHomEquiv A B W).symm (j ≫ g')) =
          (boxRightHomEquiv A B W) (boxMap (𝟙 A) j ≫ (boxRightHomEquiv A B' W).symm g')
        rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      homEquiv_naturality_right {B W W'} f p := by
        let f' : box A B ⟶ W := f
        change boxRightHomEquiv A B W' (f' ≫ p) =
          boxRightHomEquiv A B W f' ≫ boxRightHomEquiv A (boxRightHomObj A W) W'
            ((boxRightHomEquiv A (boxRightHomObj A W) W).symm (𝟙 _) ≫ p)
        rw [← boxRightHomEquiv_natural]
        congr 1
        rw [← Category.assoc]
        congr 1
        apply (boxRightHomEquiv A B W).injective
        rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id] }

private theorem boxRightHomEquiv_symm_comp {A B B' : POp.{u}} {W : ProdOp.{u}}
    (j : B ⟶ B') (g : B' ⟶ boxRightHomObj A W) :
    (boxRightHomEquiv A B W).symm (j ≫ g) =
      boxMap (𝟙 A) j ≫ (boxRightHomEquiv A B' W).symm g := by
  apply (boxRightHomEquiv A B W).injective
  rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem boxRightHomEquiv_symm_map {A : POp.{u}} {W W' : ProdOp.{u}} (p : W ⟶ W') :
    let mp : boxRightHomObj A W ⟶ boxRightHomObj A W' := (boxRightAdj A).map p
    boxMap (𝟙 A) mp ≫ (boxRightHomEquiv A (boxRightHomObj A W') W').symm (𝟙 _) =
      (boxRightHomEquiv A (boxRightHomObj A W) W).symm (𝟙 _) ≫ p := by
  intro mp
  apply (boxRightHomEquiv A (boxRightHomObj A W) W').injective
  rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  rfl

private theorem boxMap_comm {A A' B B' : POp.{u}} (i : A ⟶ A') (j : B ⟶ B') :
    boxMap (𝟙 A) j ≫ boxMap i (𝟙 B') = boxMap i (𝟙 B) ≫ boxMap (𝟙 A') j :=
  MarkedOver.hom_ext (by
    change (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ (i.hom.left.hom ⊗ₘ 𝟙 _) =
      (i.hom.left.hom ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ j.hom.left.hom)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id])

/-- The two-variable right adjoint `POpᵒᵖ ⥤ ProdOp ⥤ POp` of `boxFunctor`. -/
def boxRightHom : POp.{u}ᵒᵖ ⥤ ProdOp.{u} ⥤ POp.{u} where
  obj A := boxRightAdj A.unop
  map {A A'} i :=
    { app W := (boxRightHomEquiv A'.unop (boxRightHomObj A.unop W) W)
        (boxMap i.unop (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W).symm (𝟙 _))
      naturality W W' p := by
        symm
        let mp : boxRightHomObj A.unop W ⟶ boxRightHomObj A.unop W' := (boxRightAdj A.unop).map p
        change boxRightHomEquiv A'.unop (boxRightHomObj A.unop W) W
            (boxMap i.unop (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W).symm (𝟙 _)) ≫
          boxRightHomEquiv A'.unop (boxRightHomObj A'.unop W) W'
            ((boxRightHomEquiv A'.unop _ W).symm (𝟙 _) ≫ p) =
          mp ≫ boxRightHomEquiv A'.unop (boxRightHomObj A.unop W') W'
            (boxMap i.unop (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W').symm (𝟙 _))
        rw [← boxRightHomEquiv_natural, ← boxRightHomEquiv_natural]
        congr 1
        rw [← Category.assoc, ← Category.assoc (boxMap (𝟙 A'.unop) mp), boxMap_comm,
          Category.assoc (boxMap i.unop _), boxRightHomEquiv_symm_map, ← Category.assoc]
        congr 1
        apply (boxRightHomEquiv A'.unop (boxRightHomObj A.unop W) W).injective
        rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id] }
  map_id A := NatTrans.ext (funext fun W ↦ by
    change boxRightHomEquiv A.unop (boxRightHomObj A.unop W) W
      (boxMap (𝟙 A.unop) (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W).symm (𝟙 _)) = 𝟙 _
    apply (boxRightHomEquiv A.unop _ W).symm.injective
    rw [Equiv.symm_apply_apply]
    have hid : boxMap (𝟙 A.unop) (𝟙 (boxRightHomObj A.unop W)) = 𝟙 _ :=
      MarkedOver.hom_ext (id_tensorHom_id A.unop.obj.left.obj (boxRightHomObj A.unop W).obj.left.obj)
    rw [hid, Category.id_comp])
  map_comp {A B C} i j := NatTrans.ext (funext fun W ↦ by
    change boxRightHomEquiv C.unop (boxRightHomObj A.unop W) W
        (boxMap (j.unop ≫ i.unop) (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W).symm (𝟙 _)) =
      boxRightHomEquiv B.unop (boxRightHomObj A.unop W) W
          (boxMap i.unop (𝟙 _) ≫ (boxRightHomEquiv A.unop _ W).symm (𝟙 _)) ≫
        boxRightHomEquiv C.unop (boxRightHomObj B.unop W) W
          (boxMap j.unop (𝟙 _) ≫ (boxRightHomEquiv B.unop _ W).symm (𝟙 _))
    rw [← boxRightHomEquiv_natural]
    congr 1
    rw [← Category.assoc, boxMap_comm, Category.assoc]
    have hcomp : boxMap (j.unop ≫ i.unop) (𝟙 (boxRightHomObj A.unop W)) =
        boxMap j.unop (𝟙 _) ≫ boxMap i.unop (𝟙 _) :=
      MarkedOver.hom_ext (by
        change (j.unop.hom.left.hom ≫ i.unop.hom.left.hom) ⊗ₘ 𝟙 _ =
          (j.unop.hom.left.hom ⊗ₘ 𝟙 _) ≫ (i.unop.hom.left.hom ⊗ₘ 𝟙 _)
        rw [tensorHom_comp_tensorHom, Category.id_comp])
    rw [hcomp, Category.assoc]
    congr 1
    apply (boxRightHomEquiv B.unop (boxRightHomObj A.unop W) W).injective
    rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id])

/-- The parametrized adjunction `boxFunctor ⊣₂ boxRightHom`. -/
def boxRightParamAdj : boxFunctor.{u} ⊣₂ boxRightHom.{u} :=
  ParametrizedAdjunction.mk' boxLeftAdjunction (fun {A A'} i {B W} g ↦ by
    let g' : box A' B ⟶ W := g
    have hL : (boxLeftAdjunction A).homEquiv B W ((boxFunctor.map i).app B ≫ g) =
        boxRightHomEquiv A B W (boxMap i (𝟙 B) ≫ g') := by
      unfold boxLeftAdjunction
      erw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    have hR : (boxLeftAdjunction A').homEquiv B W g = boxRightHomEquiv A' B W g' := by
      unfold boxLeftAdjunction
      erw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    refine hL.trans (Eq.trans ?_ (congrArg (· ≫ (boxRightHom.map i.op).app W) hR.symm))
    change boxRightHomEquiv A B W (boxMap i (𝟙 B) ≫ g') =
      boxRightHomEquiv A' B W g' ≫
        boxRightHomEquiv A (boxRightHomObj A' W) W
          (boxMap i (𝟙 _) ≫ (boxRightHomEquiv A' _ W).symm (𝟙 _))
    rw [← boxRightHomEquiv_natural]
    congr 1
    rw [← Category.assoc, boxMap_comm, Category.assoc]
    congr 1
    apply (boxRightHomEquiv A' B W).injective
    rw [boxRightHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id])

/-! ### Symmetry of `ProdOp` -/

/-- The symmetry involution on `ProdOp` exchanging the two copies of `N(Fin∗)`. -/
def swapFunctor : ProdOp.{u} ⥤ ProdOp.{u} where
  obj W := ⟨MarkedSSetOver.mk W.obj.left
    (W.obj.hom.hom ≫ (β_ FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom), by
    intro e he
    obtain ⟨h₁, h₂⟩ := W.property e he
    change (e ≫ W.obj.hom.hom ≫ (β_ _ _).hom) ≫ fst _ _ ∈ inertEdges ∧
      (e ≫ W.obj.hom.hom ≫ (β_ _ _).hom) ≫ snd _ _ ∈ inertEdges
    have e1 : (e ≫ W.obj.hom.hom ≫ (β_ _ _).hom) ≫ fst _ _ = e ≫ W.obj.hom.hom ≫ snd _ _ := by
      rw [Category.assoc, Category.assoc, braiding_hom_fst]
    have e2 : (e ≫ W.obj.hom.hom ≫ (β_ _ _).hom) ≫ snd _ _ = e ≫ W.obj.hom.hom ≫ fst _ _ := by
      rw [Category.assoc, Category.assoc, braiding_hom_snd]
    rw [e1, e2, ← Category.assoc, ← Category.assoc]
    exact ⟨h₂, h₁⟩⟩
  map f := ObjectProperty.homMk (Over.homMk f.hom.left (MarkedSSet.hom_ext (by
    change f.hom.left.hom ≫ _ ≫ (β_ _ _).hom = _ ≫ (β_ _ _).hom
    rw [← Category.assoc, MarkedOver.hom_comp])))
  map_id _ := MarkedOver.hom_ext rfl
  map_comp _ _ := MarkedOver.hom_ext rfl

/-- `swapFunctor` is an involution. -/
def swapInvolutive : swapFunctor.{u} ⋙ swapFunctor.{u} ≅ 𝟭 ProdOp.{u} :=
  NatIso.ofComponents (fun W ↦ ObjectProperty.isoMk _ (Over.isoMk (Iso.refl W.obj.left)
    (MarkedSSet.hom_ext (by
      change 𝟙 _ ≫ W.obj.hom.hom = (W.obj.hom.hom ≫ (β_ _ _).hom) ≫ (β_ _ _).hom
      rw [Category.id_comp, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]))))
    (fun f ↦ MarkedOver.hom_ext (by
      change f.hom.left.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left.hom
      rw [Category.comp_id, Category.id_comp]))

/-- `swapFunctor` is an equivalence of categories. -/
def swapEquiv : ProdOp.{u} ≌ ProdOp.{u} where
  functor := swapFunctor
  inverse := swapFunctor
  unitIso := swapInvolutive.symm
  counitIso := swapInvolutive
  functor_unitIso_comp W := MarkedOver.hom_ext (by
    change 𝟙 W.obj.left.obj ≫ 𝟙 W.obj.left.obj = 𝟙 W.obj.left.obj
    exact Category.id_comp _)

/-- `swapFunctor` exchanges the two arguments of `box`. -/
def swapBoxIso (A B : POp.{u}) : swapFunctor.obj (box A B) ≅ box B A :=
  ObjectProperty.isoMk _ (Over.isoMk (β_ A.obj.left B.obj.left) (MarkedSSet.hom_ext (by
    change (β_ A.obj.left.obj B.obj.left.obj).hom ≫ (B.obj.hom.hom ⊗ₘ A.obj.hom.hom) =
      (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ (β_ _ _).hom
    exact (BraidedCategory.braiding_naturality A.obj.hom.hom B.obj.hom.hom).symm)))

/-- Naturality of `swapBoxIso` in both arguments. -/
theorem swapBoxIso_naturality {A A' B B' : POp.{u}} (i : A ⟶ A') (j : B ⟶ B') :
    swapFunctor.map (boxMap i j) ≫ (swapBoxIso A' B').hom =
      (swapBoxIso A B).hom ≫ boxMap j i :=
  MarkedOver.hom_ext (BraidedCategory.braiding_naturality i.hom.left.hom j.hom.left.hom)

/-- `swapFunctor` preserves the product-pattern test objects. -/
theorem TestObject.swap {W : ProdOp.{u}} (hW : TestObject W) :
    TestObject (swapFunctor.obj W) := by
  let f := (isTerminalBase productEdges_const).from W
  let f' := (isTerminalBase productEdges_const).from (swapFunctor.obj W)
  let βN := (β_ FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom
  have hβ : ∀ c ∈ productEdges.{u}, c ≫ βN ∈ productEdges.{u} := fun c ⟨h₁, h₂⟩ ↦
    ⟨by change (c ≫ βN) ≫ fst _ _ ∈ inertEdges; rw [Category.assoc, braiding_hom_fst]; exact h₂,
     by change (c ≫ βN) ≫ snd _ _ ∈ inertEdges; rw [Category.assoc, braiding_hom_snd]; exact h₁⟩
  refine ⟨?_, fun {J} d hd ↦ ?_⟩
  · rw [leftMarkedAnodyneOver_rlp_iff]
    have h1 := (leftMarkedAnodyneOver_rlp_iff f).1 hW.1
    let e : (base productEdges_const.{u}).obj.left ≅ (base productEdges_const.{u}).obj.left :=
      { hom := ⟨βN, fun he ↦ hβ _ he⟩
        inv := ⟨βN, fun he ↦ hβ _ he⟩
        hom_inv_id := MarkedSSet.hom_ext (SymmetricCategory.symmetry _ _)
        inv_hom_id := MarkedSSet.hom_ext (SymmetricCategory.symmetry _ _) }
    have hcomp : f'.hom.left = f.hom.left ≫ e.hom :=
      MarkedSSet.hom_ext (by
        change f'.hom.left.hom = f.hom.left.hom ≫ βN
        rw [hom_base, hom_base]; rfl)
    rw [hcomp]
    intro A B i hi
    have := h1 i hi
    exact (HasLiftingProperty.iff_of_arrow_iso_right i
      (Arrow.isoMk (f := Arrow.mk f.hom.left) (g := Arrow.mk (f.hom.left ≫ e.hom))
        (Iso.refl _) e (Category.id_comp _))).1 this
  · have : InnerFibration W.obj.hom.hom :=
      ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
    have hswap_cone : ∀ (d d' : shape J ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}),
        ProductCone d' → d' ≫ βN = d →
          HasMarkedLimits d f' ∧ LiftsMarkedCones d f' := by
      intro d d' hd' hdeq
      obtain ⟨hlim, hext⟩ := hW.2 d' hd'
      have hsq : IsPullback (𝟙 W.obj.left.obj) (W.obj.hom.hom ≫ βN) W.obj.hom.hom βN :=
        IsPullback.of_horiz_isIso ⟨by simp [βN, SymmetricCategory.symmetry]⟩
      unfold HasMarkedLimits at hlim ⊢
      unfold LiftsMarkedCones at hext ⊢
      rw [hom_base] at hlim hext ⊢
      constructor
      · intro γ ⟨hγ₁, hγ₂⟩
        apply HigherAlgebra.Quasicategory.isRelativeLimitDiagram_of_isPullback hsq
        erw [Category.comp_id]
        have hγ' : γ ≫ W.obj.hom.hom = d' := by
          apply (cancel_mono βN).1
          erw [Category.assoc, hdeq]
          exact hγ₁
        exact hlim γ ⟨hγ', hγ₂⟩
      · intro z γ' ⟨hγ'₁, hγ'₂⟩ hz
        have hγ'eq : γ' = d := (Category.comp_id _).symm.trans hγ'₁
        subst hγ'eq
        have hz' : z ≫ W.obj.hom.hom =
            HigherToposTheory.simplicialLeftConeDiagram.app _ ≫ d' := by
          apply (cancel_mono βN).1
          erw [Category.assoc, Category.assoc, hdeq]
          exact hz
        have hd'c : IsMarkedCone d' (base productEdges_const) d' :=
          ⟨Category.comp_id _, fun i ↦ by
            have hmem : discreteConeLeg i ≫ (d' ≫ βN) ∈ productEdges := hdeq ▸ hγ'₂ i
            have heq : (discreteConeLeg i ≫ (d' ≫ βN)) ≫ βN = discreteConeLeg i ≫ d' := by
              rw [Category.assoc, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
            exact heq ▸ hβ _ hmem⟩
        obtain ⟨γ, ⟨hγ₁, hγ₂⟩, hγ₃, _⟩ := hext z d' hd'c hz'
        have hγw : γ ≫ (swapFunctor.obj W).obj.hom.hom = γ' := by
          change γ ≫ W.obj.hom.hom ≫ βN = γ'
          rw [← Category.assoc, hγ₁, hdeq]
        exact ⟨γ, ⟨hγw, hγ₂⟩, hγ₃, hγw⟩
    obtain ⟨c, s, hc, rfl | rfl⟩ := hd
    · exact hswap_cone _ (lift (SSet.const s) c) ⟨c, s, hc, Or.inr rfl⟩ (lift_braiding_hom _ _)
    · exact hswap_cone _ (lift c (SSet.const s)) ⟨c, s, hc, Or.inl rfl⟩ (lift_braiding_hom _ _)

/-- Transport a family of maps in `ProdOp` across `swapFunctor`. -/
private def swapFam (X W : ProdOp.{u}) (K : SSet.{u}) :
    (K ⟶ (swapFunctor.obj X ⟶[SSet.{u}] swapFunctor.obj W)) ≃ (K ⟶ (X ⟶[SSet.{u}] W)) :=
  (tensorHomEquiv K (swapFunctor.obj X) (swapFunctor.obj W)).trans
    (({ toFun f := ObjectProperty.homMk (Over.homMk f.hom.left (MarkedSSet.hom_ext (by
          have h := MarkedOver.hom_comp f
          change f.hom.left.hom ≫ W.obj.hom.hom ≫ (β_ _ _).hom =
            fst X.obj.left.obj K ≫ X.obj.hom.hom ≫ (β_ _ _).hom at h
          erw [← Category.assoc, ← Category.assoc] at h
          exact (cancel_mono (β_ _ _).hom).1 h)))
        invFun g := ObjectProperty.homMk (Over.homMk g.hom.left (MarkedSSet.hom_ext (by
          change g.hom.left.hom ≫ W.obj.hom.hom ≫ (β_ _ _).hom =
            fst X.obj.left.obj K ≫ X.obj.hom.hom ≫ (β_ _ _).hom
          erw [← Category.assoc, ← Category.assoc, MarkedOver.hom_comp g]
          rfl)))
        left_inv _ := MarkedOver.hom_ext rfl
        right_inv _ := MarkedOver.hom_ext rfl } :
      (((tensor productEdges).obj (swapFunctor.obj X)).obj K ⟶ swapFunctor.obj W) ≃
        (((tensor productEdges).obj X).obj K ⟶ W)).trans
      (tensorHomEquiv K X W).symm)

private def swapMapping (X W : ProdOp.{u}) :
    (swapFunctor.obj X ⟶[SSet.{u}] swapFunctor.obj W) ⟶ (X ⟶[SSet.{u}] W) :=
  swapFam X W _ (𝟙 _)

private theorem comp_swapMapping (X W : ProdOp.{u}) {K : SSet.{u}}
    (f : K ⟶ (swapFunctor.obj X ⟶[SSet.{u}] swapFunctor.obj W)) :
    f ≫ swapMapping X W = swapFam X W K f := by
  apply (tensorHomEquiv K X W).injective
  rw [tensorHomEquiv_comp_left]
  unfold swapMapping swapFam
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply MarkedOver.hom_ext
  have h1 := congrArg (fun m ↦ m.hom.left.hom)
    (tensorHomEquiv_comp_left f (swapFunctor.obj X) (swapFunctor.obj W) (𝟙 _))
  rw [Category.comp_id] at h1
  exact h1.symm

private theorem isIso_swapMapping (X W : ProdOp.{u}) : IsIso (swapMapping X W) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  change Function.Bijective (fun f : K ⟶ _ ↦ f ≫ swapMapping X W)
  rw [funext (comp_swapMapping X W (K := K))]
  exact (swapFam X W K).bijective

private theorem swapMapping_natural {X Y : ProdOp.{u}} (f : X ⟶ Y) (W : ProdOp.{u}) :
    swapMapping Y W ≫ precomp f W =
      precomp (swapFunctor.map f) (swapFunctor.obj W) ≫ swapMapping X W := by
  rw [comp_swapMapping]
  apply (tensorHomEquiv _ X W).injective
  rw [precomp, tensorHomEquiv_naturality_left]
  unfold swapMapping swapFam
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply MarkedOver.hom_ext
  have h2 := congrArg (fun m ↦ m.hom.left.hom)
    (tensorHomEquiv_naturality_left (swapFunctor.obj Y ⟶[SSet.{u}] swapFunctor.obj W)
      (swapFunctor.map f) (swapFunctor.obj W) (𝟙 _))
  rw [Category.id_comp] at h2
  exact h2.symm

/-- `swapFunctor` reflects `ProductEquivalence`. -/
theorem productEquivalence_of_swap {X Y : ProdOp.{u}} (f : X ⟶ Y)
    (hf : ProductEquivalence (swapFunctor.map f)) : ProductEquivalence f := by
  intro W hW
  have := isIso_swapMapping X W
  have := isIso_swapMapping Y W
  have h1 := hf (swapFunctor.obj W) (TestObject.swap hW)
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (swapMapping Y W)) (asIso (swapMapping X W))
      (swapMapping_natural f W))).1 h1

/-! ### Closedness of `POp` -/

/-- `boxFunctor.flip.obj B` is naturally isomorphic to `boxFunctor.obj B ⋙ swapFunctor`. -/
def boxFlipIso (B : POp.{u}) : boxFunctor.flip.obj B ≅ boxFunctor.obj B ⋙ swapFunctor.{u} :=
  NatIso.ofComponents (fun A ↦ (swapBoxIso B A).symm)
    (fun {A A'} i ↦ by
      change boxMap i (𝟙 B) ≫ (swapBoxIso B A').inv =
        (swapBoxIso B A).inv ≫ swapFunctor.map (boxMap (𝟙 B) i)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (swapBoxIso_naturality (𝟙 B) i).symm)

/-- The one-variable functor `boxFunctor.flip.obj B` has a right adjoint. -/
theorem boxFunctor_flip_isLeftAdjoint (B : POp.{u}) : (boxFunctor.flip.obj B).IsLeftAdjoint := by
  have : (boxFunctor.obj B).IsLeftAdjoint := (boxLeftAdjunction B).isLeftAdjoint
  have : swapFunctor.{u}.IsLeftAdjoint := swapEquiv.toAdjunction.isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso (boxFlipIso B).symm

/-- Both one-variable tensor functors of `preoperadMonoidalCategory` have right adjoints. -/
theorem preoperad_tensor_isLeftAdjoint (A : POp.{u}) :
    letI := preoperadMonoidalCategory.{u}
    (tensorLeft A).IsLeftAdjoint ∧ (tensorRight A).IsLeftAdjoint := by
  let := preoperadMonoidalCategory.{u}
  have hpush : pushFunctor.{u}.IsLeftAdjoint := pushPullAdjunction.isLeftAdjoint
  have hleft : (boxFunctor.obj A).IsLeftAdjoint := (boxLeftAdjunction A).isLeftAdjoint
  have hright : (boxFunctor.flip.obj A).IsLeftAdjoint := boxFunctor_flip_isLeftAdjoint A
  have eL : tensorLeft A ≅ boxFunctor.obj A ⋙ pushFunctor.{u} :=
    NatIso.ofComponents (fun B ↦ ObjectProperty.isoMk _ (Over.isoMk
      (Iso.refl (A.obj.left ⊗ B.obj.left))
      (MarkedSSet.hom_ext (Category.id_comp _)))) (fun f ↦ MarkedOver.hom_ext (by
        change (𝟙 A.obj.left.obj ⊗ₘ f.hom.left.hom) ≫ 𝟙 _ =
          𝟙 _ ≫ (𝟙 A.obj.left.obj ⊗ₘ f.hom.left.hom)
        rw [Category.comp_id, Category.id_comp]))
  have eR : tensorRight A ≅ boxFunctor.flip.obj A ⋙ pushFunctor.{u} :=
    NatIso.ofComponents (fun B ↦ ObjectProperty.isoMk _ (Over.isoMk
      (Iso.refl (B.obj.left ⊗ A.obj.left))
      (MarkedSSet.hom_ext (Category.id_comp _)))) (fun f ↦ MarkedOver.hom_ext (by
        change (f.hom.left.hom ⊗ₘ 𝟙 A.obj.left.obj) ≫ 𝟙 _ =
          𝟙 _ ≫ (f.hom.left.hom ⊗ₘ 𝟙 A.obj.left.obj)
        rw [Category.comp_id, Category.id_comp]))
  exact ⟨Functor.isLeftAdjoint_of_iso eL.symm, Functor.isLeftAdjoint_of_iso eR.symm⟩

end

end HigherAlgebra.Operad
