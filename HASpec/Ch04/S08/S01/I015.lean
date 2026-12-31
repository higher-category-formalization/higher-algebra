module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory EnrichedCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsPresentableQuasicategory
  MarkedSSet SmallQuasicategory SmallSimplicialCategory coherentNerveEdgeEquiv
  coherentNerveVertexEquiv discreteSimplicialCategory discreteSimplicialHom_restrict
  discreteSimplicialNerveIso nerveEdge simplicialNerveFunctor smallQuasicategoryMarkedValue)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace PresentableTensorOp

noncomputable section

/-- Objects of the large simplicial category of operators `Ĉat∞⊗` (HA Variant 4.8.1.11). -/
abbrev Obj : Type (u + 2) :=
  Σ S : FinitePointed.{u + 2}, ULift.{u + 2} (Fin S.arity) → SmallQuasicategory.{u + 1}

/-- The fiber `α⁻¹({j})` of a morphism `α : S ⟶ T` in `Fin∗` over an active element `j`. -/
abbrev Fiber {S T : FinitePointed.{u + 2}} (α : S ⟶ T) (j : ULift.{u + 2} (Fin T.arity)) :
    Type (u + 2) :=
  {i : ULift.{u + 2} (Fin S.arity) // α.toFun (some i) = some j}

/-- Cartesian product of a family of marked simplicial sets in `SSet.{u + 2}`. -/
def markedProd {I : Type (u + 2)} (M : I → MarkedSSet.{u + 2}) : MarkedSSet.{u + 2} where
  obj :=
    { obj n := ∀ i : I, (M i).obj.obj n
      map f := ↾fun x i ↦ (M i).obj.map f (x i) }
  marked :=
    { e | ∀ i : I,
        e ≫ { app := fun _ ↦ ↾fun x ↦ x i, naturality := fun _ _ _ ↦ rfl } ∈ (M i).marked }
  const_mem x i := (M i).const_comp_mem x
    { app := fun _ ↦ ↾fun y ↦ y i, naturality := fun _ _ _ ↦ rfl }

/-- Product `X × K♯` of a marked simplicial set with a sharply marked simplicial set. -/
def prodSharp (X : MarkedSSet.{u + 2}) (K : SSet.{u + 2}) : MarkedSSet.{u + 2} where
  obj := X.obj ⊗ K
  marked := { e | e ≫ fst X.obj K ∈ X.marked }
  const_mem x := X.const_comp_mem x (fst X.obj K)

/-- Fiberwise product `∏_{α(i)=j} X_i^♮` of naturally marked large ∞-categories. -/
def prodMarked (A : Obj.{u}) {T : FinitePointed.{u + 2}} (α : A.1 ⟶ T)
    (j : ULift.{u + 2} (Fin T.arity)) : MarkedSSet.{u + 2} :=
  markedProd fun i : Fiber α j ↦ smallQuasicategoryMarkedValue (A.2 i.1)

/-- Simplicial reindexing `X × (Δⁿ)♯ ⟶ X × (Δᵐ)♯` along `s : ⦋m⦌ᵒᵖ ⟶ ⦋n⦌ᵒᵖ`. -/
def reindex (X : MarkedSSet.{u + 2}) {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) :
    prodSharp X (stdSimplex.{u + 2}.obj n.unop) ⟶
      prodSharp X (stdSimplex.{u + 2}.obj m.unop) :=
  let hom : X.obj ⊗ stdSimplex.{u + 2}.obj n.unop ⟶ X.obj ⊗ stdSimplex.{u + 2}.obj m.unop :=
    { app k := ↾fun p ↦ (p.1, (stdSimplex.{u + 2}.map s.unop).app k p.2)
      naturality _ _ t := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, y⟩
        exact Prod.ext rfl (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          ((stdSimplex.{u + 2}.map s.unop).naturality t) y) }
  { hom := hom
    map_mem := fun {e} he ↦ by
      have h : (e ≫ hom) ≫ fst X.obj (stdSimplex.{u + 2}.obj m.unop) =
          e ≫ fst X.obj (stdSimplex.{u + 2}.obj n.unop) :=
        NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      change (e ≫ hom) ≫ fst X.obj (stdSimplex.{u + 2}.obj m.unop) ∈ X.marked
      rw [h]
      exact he }

/-- Simplicial mapping space `Map(A, B)` in the large category of operators. -/
def homSpace (A B : Obj.{u}) : SSet.{u + 2} where
  obj n := Σ α : A.1 ⟶ B.1, ∀ j : ULift.{u + 2} (Fin B.1.arity),
    prodSharp (prodMarked A α j) (stdSimplex.{u + 2}.obj n.unop) ⟶
      smallQuasicategoryMarkedValue (B.2 j)
  map {m n} s := ↾fun f ↦ ⟨f.1, fun j ↦ reindex (prodMarked A f.1 j) s ≫ f.2 j⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun k ↦ ?_))))
    apply ConcreteCategory.hom_ext
    intro p
    change (f.2 j).hom.app k (p.1, (stdSimplex.{u + 2}.map (𝟙 m.unop)).app k p.2) =
      (f.2 j).hom.app k p
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp s t := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun k ↦ ?_))))
    apply ConcreteCategory.hom_ext
    intro p
    change (f.2 j).hom.app k (p.1, (stdSimplex.{u + 2}.map (t.unop ≫ s.unop)).app k p.2) =
      (f.2 j).hom.app k (p.1, (stdSimplex.{u + 2}.map s.unop).app k
        ((stdSimplex.{u + 2}.map t.unop).app k p.2))
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- Identity morphism in the large simplicial category of operators. -/
def idMap (A : Obj.{u}) : 𝟙_ SSet.{u + 2} ⟶ homSpace A A where
  app _ := ↾fun _ ↦ ⟨𝟙 A.1, fun j ↦
    { hom := { app _ := ↾fun p ↦ p.1 ⟨j, rfl⟩, naturality _ _ _ := rfl }
      map_mem := fun he ↦ he ⟨j, rfl⟩ }⟩
  naturality _ _ _ := rfl

/-- Composition in the large simplicial category of operators. -/
def compMap (A B C : Obj.{u}) : homSpace A B ⊗ homSpace B C ⟶ homSpace A C where
  app n := ↾fun fg ↦ ⟨fg.1.1 ≫ fg.2.1, fun k ↦
    let step : prodSharp (prodMarked A (fg.1.1 ≫ fg.2.1) k) (stdSimplex.{u + 2}.obj n.unop) ⟶
        prodSharp (prodMarked B fg.2.1 k) (stdSimplex.{u + 2}.obj n.unop) :=
      { hom :=
          { app m := ↾fun p ↦
              (fun j : Fiber fg.2.1 k ↦
                (fg.1.2 j.1).hom.app m
                  (fun i : Fiber fg.1.1 j.1 ↦
                    p.1 ⟨i.1, (congrArg fg.2.1.toFun i.2).trans j.2⟩, p.2),
               p.2)
            naturality m₁ m₂ s := by
              apply ConcreteCategory.hom_ext
              intro p
              refine Prod.ext (funext fun j ↦ ?_) rfl
              let arg : (prodSharp (prodMarked A fg.1.1 j.1)
                  (stdSimplex.{u + 2}.obj n.unop)).obj.obj m₁ :=
                (fun i : Fiber fg.1.1 j.1 ↦
                  p.1 ⟨i.1, (congrArg fg.2.1.toFun i.2).trans j.2⟩, p.2)
              exact NatTrans.naturality_apply (fg.1.2 j.1).hom s arg }
        map_mem := fun {e} he j ↦
          (fg.1.2 j.1).map_mem (e := e ≫
            { app _ := ↾fun p ↦
                (fun i : Fiber fg.1.1 j.1 ↦
                  p.1 ⟨i.1, (congrArg fg.2.1.toFun i.2).trans j.2⟩, p.2)
              naturality _ _ _ := rfl })
            fun i ↦ he ⟨i.1, (congrArg fg.2.1.toFun i.2).trans j.2⟩ }
    step ≫ fg.2.2 k⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    Sigma.ext rfl (heq_of_eq (funext fun _ ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))))

/-- The enriched category structure on `Obj`. -/
@[instance_reducible]
def enrichedCat : EnrichedCategory SSet.{u + 2} Obj.{u} where
  Hom := homSpace
  id := idMap
  comp := compMap
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    Sigma.ext (Category.id_comp p.1) (heq_of_eq (funext fun _ ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))))
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    Sigma.ext (Category.comp_id p.1) (heq_of_eq (funext fun _ ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))))
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    Sigma.ext (Category.assoc p.1.1 p.2.1.1 p.2.2.1) (heq_of_eq (funext fun _ ↦
      MarkedSSet.hom_ext
        (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))))

/-- The large simplicial category of operators `Â⊗,∘`. -/
def catHatSimp : SmallSimplicialCategory.{u + 2} :=
  @EnrichedCat.of SSet.{u + 2} _ _ Obj.{u} enrichedCat.{u}

/-- Forgetful simplicial functor from `Â⊗,∘` to `Fin∗`. -/
def forget : catHatSimp.{u} ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{u + 2}) where
  obj A := A.1
  map A B :=
    { app _ := ↾Sigma.fst
      naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦
        (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{u + 2})
          (x := A.1) (y := B.1) s p.1).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The large symmetric monoidal ∞-category `Ĉat∞⊗ = N(Â⊗,∘)`. -/
def catHatOp : SSet.{u + 2} :=
  simplicialNerveFunctor.obj catHatSimp.{u}

/-- The projection `Ĉat∞⊗ ⟶ N(Fin∗)`. -/
def piCat : catHatOp.{u} ⟶ FinitePointed.nerve.{u + 2} :=
  simplicialNerveFunctor.map forget.{u} ≫ (discreteSimplicialNerveIso FinitePointed.{u + 2}).inv

/-- Fixing all variables except `i₀` in the fiber `α⁻¹(j)` gives a map into the sharp product. -/
def sliceIncl {A B : Obj.{u}} (f : (homSpace A B) _⦋0⦌) (j : ULift.{u + 2} (Fin B.1.arity))
    (i₀ : Fiber f.1 j) (x : ∀ i : Fiber f.1 j, i ≠ i₀ → (A.2 i.1).1 _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (A.2 i₀.1).1 ⟶
      (prodSharp (prodMarked A f.1 j) (stdSimplex.{u + 2}.obj ⦋0⦌)).obj :=
  let toProd : (SSet.uliftFunctor.{u + 2, u + 1}).obj (A.2 i₀.1).1 ⟶ (prodMarked A f.1 j).obj :=
    { app m := ↾fun σ i ↦
        if h : i = i₀ then ULift.up (h ▸ σ.down)
        else ULift.up ((A.2 i.1).1.map (m.unop.const ⦋0⦌ 0).op (x i h))
      naturality m₁ m₂ s := by
        apply ConcreteCategory.hom_ext
        intro σ
        funext i
        by_cases h : i = i₀
        · subst h
          change (if h : i = i then ULift.up (h ▸ (A.2 i.1).1.map s σ.down)
              else ULift.up ((A.2 i.1).1.map (m₂.unop.const ⦋0⦌ 0).op (x i h))) =
            ULift.up ((A.2 i.1).1.map s
              (if h : i = i then ULift.up (h ▸ σ.down)
                else ULift.up ((A.2 i.1).1.map (m₁.unop.const ⦋0⦌ 0).op (x i h))).down)
          simp only [↓reduceDIte]
        · change (if h : i = i₀ then ULift.up (h ▸ (A.2 i₀.1).1.map s σ.down)
              else ULift.up ((A.2 i.1).1.map (m₂.unop.const ⦋0⦌ 0).op (x i h))) =
            ULift.up ((A.2 i.1).1.map s
              (if h : i = i₀ then ULift.up (h ▸ σ.down)
                else ULift.up ((A.2 i.1).1.map (m₁.unop.const ⦋0⦌ 0).op (x i h))).down)
          simp only [h, ↓reduceDIte]
          have hcomp : ((m₁.unop.const ⦋0⦌ 0).op ≫ s) = (m₂.unop.const ⦋0⦌ 0).op := by
            apply Quiver.Hom.op_inj
            ext k
            exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
          exact congrArg ULift.up
            ((congrArg (fun g ↦ (A.2 i.1).1.map g (x i h)) hcomp.symm).trans
              (ConcreteCategory.congr_hom (CC := fun X ↦ X)
                ((A.2 i.1).1.map_comp _ _) (x i h))) }
  lift toProd (stdSimplex.isTerminalObj₀.from _)

/-- The single-variable functor `X_{i₀} ⟶ Y_j` obtained by fixing all other inputs `x`. -/
def sliceFunctor {A B : Obj.{u}} (f : (homSpace A B) _⦋0⦌) (j : ULift.{u + 2} (Fin B.1.arity))
    (i₀ : Fiber f.1 j) (x : ∀ i : Fiber f.1 j, i ≠ i₀ → (A.2 i.1).1 _⦋0⦌) :
    (A.2 i₀.1).1 ⟶ (B.2 j).1 where
  app m := ↾fun σ ↦ ((sliceIncl f j i₀ x ≫ (f.2 j).hom).app m (ULift.up σ)).down
  naturality _ _ s := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact congrArg ULift.down
      (ConcreteCategory.congr_hom (CC := fun X ↦ X)
        ((sliceIncl f j i₀ x ≫ (f.2 j).hom).naturality s) (ULift.up.{u + 2, u + 1} σ))

end

end PresentableTensorOp

/-- Higher Algebra, Proposition 4.8.1.15 (p. 712), using Variant 4.8.1.11.

Let `K` denote the collection of all small (`u`-small) simplicial sets. Working in the large
universe `SSet.{u + 1}` of not-necessarily-small ∞-categories (Variant 4.8.1.11), let
`Ĉat∞⊗` be the operadic nerve of the fibrant-cofibrant marked simplicial sets in `SSet.{u + 1}`,
and let `Ĉat∞(K)⊗ ⊆ Ĉat∞⊗` be the subcategory whose objects are finite sequences `[X₁, …, Xₙ]`
of ∞-categories admitting all `u`-small colimits (`PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`)
and whose morphisms over `α : ⟨n⟩ ⟶ ⟨m⟩` have each associated functor `∏_{α(i)=j} Xᵢ ⟶ Yⱼ`
preserving `u`-small colimits separately in each variable.

Let `(Pr^L)⊗ ⊆ Ĉat∞(K)⊗` be the full subcategory spanned by sequences `[X₁, …, Xₙ]` of
`u`-presentable ∞-categories (`IsPresentableQuasicategory.{u, u + 1}`).

Proposition 4.8.1.15 asserts:
1. `Pr^L` is closed under tensor products in `Ĉat∞(K)`: for every `N ∈ Fin∗` (including `N = ⟨0⟩`
   for the unit object and `N = ⟨2⟩` for binary tensor products), every family `Xᵢ` of presentable
   ∞-categories, and every coCartesian edge `[X₁, …, Xₙ] ⟶ [Y]` in `Ĉat∞(K)⊗` covering the unique
   active map `β_N : N ⟶ ⟨1⟩`, the tensor product `Y` is presentable.
2. `(Pr^L)⊗` inherits a symmetric monoidal structure from `Ĉat∞(K)⊗`: `(Pr^L)⊗` is a quasicategory,
   the projection `(Pr^L)⊗ ⟶ N(Fin∗)` is a symmetric monoidal ∞-category, and the inclusion
   `(Pr^L)⊗ ↪ Ĉat∞(K)⊗` is a symmetric monoidal functor (as in Proposition 2.2.1.1). -/
def presentableTensorSymmetricMonoidal : Prop :=
  let CatHatOp : SSet.{u + 2} := PresentableTensorOp.catHatOp.{u}
  let πCat : CatHatOp ⟶ FinitePointed.nerve.{u + 2} := PresentableTensorOp.piCat.{u}
  let edgeOf (e : (Δ[1] : SSet.{u + 2}) ⟶ CatHatOp) :=
    coherentNerveEdgeEquiv
      (coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e)))
      (coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e)))
      ⟨e, rfl, rfl⟩
  let CatHatK : CatHatOp.Subcomplex :=
    { obj n :=
        { σ |
          (∀ i : ⦋0⦌ ⟶ n.unop,
            let A : PresentableTensorOp.Obj.{u} :=
              coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
                (SSet.yonedaEquiv (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ))
            ∀ k : ULift.{u + 2} (Fin A.1.arity),
              AdmitsSmallColimits.{u, u + 1} (A.2 k).1) ∧
          (∀ θ : ⦋1⦌ ⟶ n.unop,
            let f := edgeOf (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)
            ∀ j, ∀ i₀ : PresentableTensorOp.Fiber f.1 j,
              ∀ x : ∀ i : PresentableTensorOp.Fiber f.1 j, i ≠ i₀ → _,
                PreservesSmallColimits.{u, u + 1}
                  (PresentableTensorOp.sliceFunctor f j i₀ x)) }
      map {n m} α σ hσ :=
        let hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
            stdSimplex.map β ≫ SSet.yonedaEquiv.symm (CatHatOp.map α σ) =
              stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          have hα : SSet.yonedaEquiv.symm (CatHatOp.map α σ) =
              stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
          rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
        ⟨fun i ↦ hMap ⦋0⦌ i ▸ hσ.1 (i ≫ α.unop), fun θ ↦ hMap ⦋1⦌ θ ▸ hσ.2 (θ ≫ α.unop)⟩ }
  let PrLOp : (CatHatK : SSet.{u + 2}).Subcomplex :=
    { obj n :=
        { σ | ∀ i : ⦋0⦌ ⟶ n.unop,
            let A : PresentableTensorOp.Obj.{u} :=
              coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
                (SSet.yonedaEquiv (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ.1))
            ∀ k : ULift.{u + 2} (Fin A.1.arity),
              IsPresentableQuasicategory.{u, u + 1} (A.2 k).1 }
      map {n m} α σ hσ i :=
        let hMap : stdSimplex.map i ≫ SSet.yonedaEquiv.symm (CatHatOp.map α σ.1) =
            stdSimplex.map (i ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ.1 := by
          have hα : SSet.yonedaEquiv.symm (CatHatOp.map α σ.1) =
              stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ.1 :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
          rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
        hMap ▸ hσ (i ≫ α.unop) }
  let pK : (CatHatK : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} := CatHatK.ι ≫ πCat
  let pPrL : (PrLOp : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} := PrLOp.ι ≫ pK
  let inert {S T : FinitePointed.{u + 2}} (f : S ⟶ T) : Prop :=
    ∀ i : ULift.{u + 2} (Fin T.arity), ∃! x : Option (ULift.{u + 2} (Fin S.arity)), f.toFun x = some i
  let ρ (T : FinitePointed.{u + 2}) (i : ULift.{u + 2} (Fin T.arity)) : T ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (T : FinitePointed.{u + 2}) : T ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u + 2}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 2}) : Prop :=
    let over (x : X _⦋0⦌) (S : FinitePointed.{u + 2}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {S T : FinitePointed.{u + 2}} (f : S ⟶ T) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {S T : FinitePointed.{u + 2}} (f : S ⟶ T) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {S T : FinitePointed.{u + 2}} (f : S ⟶ T) (x y : X _⦋0⦌)
        (z : ULift.{u + 2} (Fin T.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u + 2}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ T i) : SSet.{u + 2}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ T i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let cond1 : Prop := ∀ (S T : FinitePointed.{u + 2}) (f : S ⟶ T), inert f →
      ∀ x, over x S → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let cond2 : Prop := ∀ (S T : FinitePointed.{u + 2}) (f : S ⟶ T) (x y : X _⦋0⦌),
      over x S → over y T → ∀ (z : ULift.{u + 2} (Fin T.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ T i) ∧ cocartesian (e i)) → comparison f x y z e
    let cond3 : Prop := ∀ (T : FinitePointed.{u + 2}) (z : ULift.{u + 2} (Fin T.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y T ∧ ∀ i, edgeOver (e i) (ρ T i) ∧ cocartesian (e i)
    cond1 ∧ cond2 ∧ cond3
  let inertEdge {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (e : (Δ[1] : SSet.{u + 2}) ⟶ X) : Prop :=
    (∃ (S T : FinitePointed.{u + 2}) (f : S ⟶ T), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isSymmetricMonoidalFunctor {X Y : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (q : Y ⟶ FinitePointed.nerve.{u + 2}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧
      (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)) ∧
      ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  (∀ (N : FinitePointed.{u + 2}) (X : ULift.{u + 2} (Fin N.arity) → SmallQuasicategory.{u + 1})
      (Y : SmallQuasicategory.{u + 1}),
    (∀ i, IsPresentableQuasicategory.{u, u + 1} (X i).1) →
    ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ (CatHatK : SSet.{u + 2}),
      IsCocartesianEdge pK e →
      e ≫ pK = nerveEdge (β N) →
      coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e ≫ CatHatK.ι)) = ⟨N, X⟩ →
      coherentNerveVertexEquiv PresentableTensorOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e ≫ CatHatK.ι)) =
          ⟨FinitePointed.obj 1, fun _ ↦ Y⟩ →
      IsPresentableQuasicategory.{u, u + 1} Y.1) ∧
  (∃ _ : (PrLOp : SSet.{u + 2}).Quasicategory,
    IsCocartesianFibration pPrL ∧ isInfinityOperad PrLOp pPrL) ∧
  isSymmetricMonoidalFunctor pPrL pK PrLOp.ι

end HASpec
