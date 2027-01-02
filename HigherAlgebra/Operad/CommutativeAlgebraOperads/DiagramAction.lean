module

public import HigherAlgebra.Operad.CommutativeAlgebraOperads.SmashAction
public import HigherAlgebra.Operad.CoproductDiagrams
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.NerveCommaObject
-- The private definition `chain` of this module and its private properties are used.
import all HigherAlgebra.Operad.ChosenInputSections
-- The private theorem `component_eq` of this module is used.
import all HigherAlgebra.Operad.CoproductDiagramAlgebras

/-!
# The action of the smash product on families of coproduct diagrams

Let `C` be a quasicategory. An object of the family of coproduct diagrams with values in `C` over a
finite pointed set `M` is a family of objects `x i` of `C` indexed by the ordinary elements of `M`.
We construct an action of the smash product on this ∞-operad (`exists_isSmashAction_family`): for a
finite pointed set `N`, the value at `x` and `N` is the family of the objects `x i`, indexed by the
pairs of ordinary elements `(i, j)` of `M` and `N`.

To define it as a map of simplicial sets, we use that a compatible choice of ordinary elements in
the smash products of two chains of finite pointed sets gives a compatible choice of ordinary
elements in the first chain (`firstChoice`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed
  HigherAlgebra.FinitePointed.ChosenInput Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Operad.CoproductDiagrams
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts
  (isCocartesianEdge_id isOperadBifunctor_baseMap_smash)
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherAlgebra.Quasicategory
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge nerveVertex)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraOperads

/-! ### Choices of elements in smash products -/

variable {d : ℕ}

/-- The number of the chosen element in the pointed set with index `k`. -/
private def value (γ : ComposableArrows ChosenInput.{u} d) (k : Fin (d + 1)) : ℕ :=
  (γ.obj k).2.down.val

/-- A compatible choice of elements is determined by the chain of pointed sets and the numbers of
the chosen elements. -/
private theorem eq_of_value {γ γ' : ComposableArrows ChosenInput.{u} d}
    (h : γ ⋙ projection = γ' ⋙ projection) (h' : ∀ k, value γ k = value γ' k) : γ = γ' := by
  obtain ⟨e, he, rfl⟩ := exists_eq_chain h
  obtain ⟨e', he', hγ'⟩ := exists_eq_chain (γ := γ') rfl
  obtain rfl : e = e' := funext fun k ↦ ULift.down_injective (Fin.ext ((h' k).trans
    (congrArg (fun γ ↦ value γ k) hγ')))
  exact hγ'.symm

/-- A compatible choice of elements in the smash products of two chains of pointed sets gives a
compatible choice of elements in the first chain. -/
private theorem existsUnique_firstChoice (F G : ComposableArrows FinitePointed.{u} d)
    (γ : ComposableArrows ChosenInput.{u} d) (h : γ ⋙ projection = F.prod' G ⋙ smashFunctor) :
    ∃! y : ComposableArrows ChosenInput.{u} d, y ⋙ projection = F ∧
      ∀ k, value y k = value γ k / (G.obj k).arity := by
  obtain ⟨e, he, rfl⟩ := exists_eq_chain h
  let a (k) := (smashPair (m := (F.obj k).arity) (n := (G.obj k).arity)).symm (e k)
  have ha (k) : smashPair (a k) = e k := Equiv.apply_symm_apply _ _
  refine ⟨chain F (fun k ↦ (a k).1) fun k l f ↦ ?_, ⟨rfl, fun k ↦ rfl⟩, fun y hy ↦
    eq_of_value hy.1 hy.2⟩
  have hf := he k l f
  rw [← ha k, ← ha l] at hf
  have hf' := (smashFunctor_map_pair (F.map f) (G.map f) (a k).1 (a k).2).symm.trans hf
  obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 hf'
  obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hi'
  exact hi.trans (congrArg (fun x ↦ some x.1) (smashPair.injective hj))

/-- The pairs of chains of pointed sets with a compatible choice of elements in the smash
products. -/
private noncomputable abbrev Choices : SSet.{u} :=
  pullback (baseMap smashFunctor.{u}) (nerveMap projection.{u})

/-- The pair of chains. -/
private noncomputable abbrev chains :
    Choices.{u} ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
  pullback.fst (baseMap smashFunctor.{u}) (nerveMap projection.{u})

/-- The compatible choice of elements in the smash products. -/
private noncomputable abbrev choice : Choices.{u} ⟶ nerve ChosenInput.{u} :=
  pullback.snd (baseMap smashFunctor.{u}) (nerveMap projection.{u})

/-- The condition on the value of `firstChoice` at a simplex. -/
private def IsFirstChoice {n : SimplexCategoryᵒᵖ} (x : Choices.{u}.obj n)
    (y : (nerve ChosenInput.{u}).obj n) : Prop :=
  (nerveMap projection).app n y = (chains.app n x).1 ∧ ∀ k : Fin (n.unop.len + 1),
    value y k = value (choice.app n x) k /
      ((show ComposableArrows FinitePointed.{u} _ from (chains.app n x).2).obj k).arity

private theorem existsUnique_isFirstChoice {n : SimplexCategoryᵒᵖ} (x : Choices.{u}.obj n) :
    ∃! y, IsFirstChoice x y :=
  existsUnique_firstChoice (chains.app n x).1 (chains.app n x).2 (choice.app n x)
    ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := baseMap smashFunctor.{u})
      (g := nerveMap projection.{u})) n) x).symm.trans (congrArg ((nerveMap smashFunctor.{u}).app n)
          (HigherToposTheory.nerveProdComparison_app _ _ n (chains.app n x))))

/-- A compatible choice of ordinary elements in the smash products of two chains of finite pointed
sets gives a compatible choice of ordinary elements in the first chain. -/
private noncomputable def firstChoice :
    Choices.{u} ⟶ nerve ChosenInput.{u} where
  app n := ↾fun x ↦ (existsUnique_isFirstChoice x).choose
  naturality n m f := by
    ext x
    refine (existsUnique_isFirstChoice (Choices.map f x)).unique
      (existsUnique_isFirstChoice _).choose_spec.1 ?_
    have h := (existsUnique_isFirstChoice x).choose_spec.1
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [NatTrans.naturality_apply]
      exact congrArg (fun y ↦ (nerve FinitePointed.{u}).map f y) h.1
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact h.2 _

private theorem isFirstChoice_firstChoice {n : SimplexCategoryᵒᵖ} (x : Choices.{u}.obj n) :
    IsFirstChoice x (firstChoice.app n x) :=
  (existsUnique_isFirstChoice x).choose_spec.1

private theorem firstChoice_projection :
    firstChoice.{u} ≫ nerveMap projection = chains ≫ fst _ _ := by
  ext n x
  exact (isFirstChoice_firstChoice x).1

/-- If the second chain is constant with value `⟨1⟩`, then the choice in the first chain is the
choice in the smash products. -/
private theorem lift_firstChoice_of_one {K : SSet.{u}} (m : K ⟶ FinitePointed.nerve.{u})
    (g : K ⟶ nerve ChosenInput.{u})
    (h : lift m (SSet.const (nerveVertex (FinitePointed.obj 1))) ≫ baseMap smashFunctor.{u} =
      g ≫ nerveMap projection) (h' : m = g ≫ nerveMap projection) :
    pullback.lift _ g h ≫ firstChoice = g := by
  ext n x
  have h₁ : chains.app n ((pullback.lift _ g h).app n x) =
      (lift m (SSet.const (nerveVertex (FinitePointed.obj 1)))).app n x :=
    ConcreteCategory.congr_hom (congr_app (pullback.lift_fst _ g h) n) x
  have h₂ : choice.app n ((pullback.lift _ g h).app n x) = g.app n x :=
    ConcreteCategory.congr_hom (congr_app (pullback.lift_snd _ g h) n) x
  refine (existsUnique_isFirstChoice ((pullback.lift _ g h).app n x)).unique
    (isFirstChoice_firstChoice _) ⟨?_, fun k ↦ ?_⟩
  · have h₃ : (chains.app n ((pullback.lift _ g h).app n x)).1 = m.app n x := congrArg Prod.fst h₁
    exact (h₃.trans (ConcreteCategory.congr_hom (congr_app h' n) x)).symm
  · refine (Nat.div_one _).symm.trans (congrArg₂ (fun y (z : FinitePointed.nerve.{u}.obj n) ↦
      value y k / ((show ComposableArrows FinitePointed.{u} _ from z).obj k).arity) h₂
        (congrArg Prod.snd h₁)).symm

/-! ### The action -/

variable {C : SSet.{u}}

/-- The component of a pair of a diagram and a chain of pointed sets at a compatible choice of
elements in the smash products, as a component of the diagram. -/
private noncomputable def firstInput :
    pullback (((family C).hom ⊗ₘ 𝟙 _) ≫ baseMap smashFunctor.{u}) (nerveMap projection.{u}) ⟶
      pullback (family C).hom (nerveMap projection.{u}) :=
  pullback.lift (pullback.fst _ _ ≫ fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ ((family C).hom ⊗ₘ 𝟙 _)) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition]) ≫ firstChoice)
    (by rw [Category.assoc, Category.assoc, firstChoice_projection, pullback.lift_fst_assoc,
      Category.assoc, tensorHom_fst])

/-- The action of the smash product on the family of coproduct diagrams with values in `C`. -/
private noncomputable def diagramAction :
    (family C).left ⊗ FinitePointed.nerve.{u} ⟶ (family C).left :=
  ((classify (((family C).hom ⊗ₘ 𝟙 _) ≫ baseMap smashFunctor.{u}) C).symm
    (firstInput ≫ evaluation C)).left

private theorem diagramAction_comp :
    diagramAction ≫ (family C).hom = ((family C).hom ⊗ₘ 𝟙 _) ≫ baseMap smashFunctor.{u} :=
  Over.w ((classify (((family C).hom ⊗ₘ 𝟙 _) ≫ baseMap smashFunctor.{u}) C).symm
    (firstInput ≫ evaluation C))

/-- The components of a value of the action are components of the given diagram. -/
private theorem component_diagramAction {K : SSet.{u}} (a : K ⟶ (family C).left)
    (c : K ⟶ FinitePointed.nerve.{u}) (g : K ⟶ nerve ChosenInput.{u})
    (h : (lift a c ≫ diagramAction) ≫ (family C).hom = g ≫ nerveMap projection) :
    ∃ (h₁ : lift (a ≫ (family C).hom) c ≫ baseMap smashFunctor.{u} = g ≫ nerveMap projection)
      (h₂ : a ≫ (family C).hom = (pullback.lift _ g h₁ ≫ firstChoice) ≫ nerveMap projection),
      component (lift a c ≫ diagramAction) g h =
        component a (pullback.lift _ g h₁ ≫ firstChoice) h₂ := by
  have h₀ : lift a c ≫ ((family C).hom ⊗ₘ 𝟙 _) ≫ baseMap smashFunctor.{u} =
      g ≫ nerveMap projection := by rw [← diagramAction_comp, ← Category.assoc, h]
  have h₁ : lift (a ≫ (family C).hom) c ≫ baseMap smashFunctor.{u} = g ≫ nerveMap projection := by
    rw [← h₀, lift_map_assoc, Category.comp_id]
  refine ⟨h₁, by rw [Category.assoc, firstChoice_projection, pullback.lift_fst_assoc, lift_fst],
    (component_classify_symm _ _ (lift a c) g h₀).trans ?_⟩
  rw [component_eq, ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [firstInput, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_fst,
      pullback.lift_fst]
  · rw [firstInput, Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
    congr 1
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        lift_map, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

private theorem lift_const_diagramAction :
    lift (𝟙 _) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ diagramAction =
      𝟙 (family C).left := by
  have h₀ {K : SSet.{u}} (x : K ⟶ (family C).left) :
      x ≫ lift (𝟙 _) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ diagramAction =
        lift x (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ diagramAction := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  refine hom_ext ?_ fun n x g hg ↦ ?_
  · rw [Category.assoc, diagramAction_comp, lift_map_assoc, Category.id_comp, Category.comp_id,
      lift_const_one_baseMap]
  · obtain ⟨h₁, h₂, h₃⟩ := component_diagramAction x _ g ((congrArg (· ≫ _) (h₀ x)).symm.trans hg)
    refine (component_congr (h₀ x) rfl hg).trans (h₃.trans (component_congr
      (Category.comp_id x).symm (lift_firstChoice_of_one _ g h₁ ?_) _))
    rw [← h₁, lift_const_one_baseMap]

/-- The components of an inert edge are equivalences. -/
private theorem isEquivalenceEdge_component [C.Quasicategory] {e : Δ[1] ⟶ (family C).left}
    (he : IsInertEdge (family C).hom e) (g : Δ[1] ⟶ nerve ChosenInput.{u})
    (hg : e ≫ (family C).hom = g ≫ nerveMap projection) : IsEquivalenceEdge (component e g hg) := by
  obtain ⟨⟨M, N, α, hα, hαi⟩, hc⟩ := he
  obtain ⟨A, B, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv g)
  obtain rfl : g = nerveEdge f := (Equiv.eq_symm_apply _).2 hf
  have hg' : e ≫ (family C).hom = nerveEdge (projection.map f) :=
    hg.trans (nerveEdge_comp_nerveMap _ _)
  have hfi : IsInert (projection.map f) := by
    cases HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq (hα.symm.trans hg')
    exact hαi
  -- Regard `e` together with the chosen elements as an edge with given source and target.
  obtain ⟨t, ht⟩ := Quasicategories.exists_edge_yonedaEquiv_symm
    (pullback.lift e (nerveEdge f) hg) rfl rfl
  have h₁ : SSet.yonedaEquiv.symm (t.map (pullback.fst _ _)).edge = e := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ht, pullback.lift_fst]
  have h₂ : EdgeOver (pullback.snd _ _) t f := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp, ht, pullback.lift_snd]
    rfl
  have := (isEquivalenceEdge_edge_iff _).2 (isIso_homMk_map_evaluation hfi h₂
    ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (h₁.symm ▸ hg'), h₁.symm ▸ hc⟩)
  rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ht, ← component_eq] at this

/-- The smash product acts on the family of coproduct diagrams with values in a quasicategory. -/
theorem exists_isSmashAction_family (C : SSet.{u}) [C.Quasicategory] :
    ∃ T, IsSmashAction (family C).hom T := by
  refine ⟨diagramAction, ⟨diagramAction_comp, fun α β hα hβ ↦ ?_⟩, lift_const_diagramAction⟩
  have hα' : IsInertEdge (𝟙 _) (α ≫ (family C).hom) := by
    obtain ⟨⟨M, N, f, hf, hfi⟩, -⟩ := hα
    exact ⟨⟨M, N, f, by rw [Category.comp_id, hf], hfi⟩,
      isCocartesianEdge_id _⟩
  obtain ⟨M, N, f, hf, hfi⟩ := (isOperadBifunctor_baseMap_smash.2 _ β hα' hβ).1
  have h : (lift α β ≫ diagramAction) ≫ (family C).hom = nerveEdge f := by
    rw [← hf, Category.comp_id, Category.assoc, diagramAction_comp, lift_map_assoc,
      Category.comp_id]
  refine ⟨⟨M, N, f, h, hfi⟩, isCocartesianEdge_of_components hfi _ h fun g hg ↦ ?_⟩
  obtain ⟨_, h₂, h₃⟩ := component_diagramAction α β g hg
  exact h₃ ▸ isEquivalenceEdge_component hα _ h₂

end HigherAlgebra.Operad.CommutativeAlgebraOperads
