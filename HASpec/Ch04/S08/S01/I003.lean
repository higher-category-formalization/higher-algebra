module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter5.FreeCocompletionProperty

@[expose] public section

open CategoryTheory EnrichedCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (AdmitsColimitsIndexedBy IsCocartesianFibration MarkedSSet
  PreservesColimitsIndexedBy SmallQuasicategory SmallSimplicialCategory coherentNerveEdgeEquiv
  coherentNerveVertexEquiv discreteSimplicialCategory discreteSimplicialHom_restrict
  discreteSimplicialNerveIso simplicialNerveFunctor smallQuasicategoryMarkedValue)
open scoped Simplicial

universe u

namespace HASpec

namespace ColimitCategoriesFibrationOp

noncomputable section

/-- Objects of the simplicial category of operators `Cat∞⊗` of naturally marked small ∞-categories
(HA Notation 4.8.1.2). -/
abbrev Obj : Type (u + 1) :=
  Σ S : FinitePointed.{u + 1}, ULift.{u + 1} (Fin S.arity) → SmallQuasicategory.{u}

/-- The fiber `α⁻¹({j})` of a morphism `α : S ⟶ T` in `Fin∗` over an active element `j`. -/
abbrev Fiber {S T : FinitePointed.{u + 1}} (α : S ⟶ T) (j : ULift.{u + 1} (Fin T.arity)) :
    Type (u + 1) :=
  {i : ULift.{u + 1} (Fin S.arity) // α.toFun (some i) = some j}

/-- Cartesian product of a family of marked simplicial sets. -/
def markedProd {I : Type (u + 1)} (M : I → MarkedSSet.{u + 1}) : MarkedSSet.{u + 1} where
  obj :=
    { obj n := ∀ i : I, (M i).obj.obj n
      map f := ↾fun x i ↦ (M i).obj.map f (x i) }
  marked :=
    { e | ∀ i : I,
        e ≫ { app := fun _ ↦ ↾fun x ↦ x i, naturality := fun _ _ _ ↦ rfl } ∈ (M i).marked }
  const_mem x i := (M i).const_comp_mem x
    { app := fun _ ↦ ↾fun y ↦ y i, naturality := fun _ _ _ ↦ rfl }

/-- Product `X × K♯` of a marked simplicial set with a sharply marked simplicial set. -/
def prodSharp (X : MarkedSSet.{u + 1}) (K : SSet.{u + 1}) : MarkedSSet.{u + 1} where
  obj := X.obj ⊗ K
  marked := { e | e ≫ fst X.obj K ∈ X.marked }
  const_mem x := X.const_comp_mem x (fst X.obj K)

/-- Fiberwise product `∏_{α(i)=j} X_i^♮` of naturally marked small ∞-categories. -/
def prodMarked (A : Obj.{u}) {T : FinitePointed.{u + 1}} (α : A.1 ⟶ T)
    (j : ULift.{u + 1} (Fin T.arity)) : MarkedSSet.{u + 1} :=
  markedProd fun i : Fiber α j ↦ smallQuasicategoryMarkedValue (A.2 i.1)

/-- Simplicial reindexing `X × (Δⁿ)♯ ⟶ X × (Δᵐ)♯` along `s : ⦋m⦌ᵒᵖ ⟶ ⦋n⦌ᵒᵖ`. -/
def reindex (X : MarkedSSet.{u + 1}) {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) :
    prodSharp X (stdSimplex.{u + 1}.obj n.unop) ⟶
      prodSharp X (stdSimplex.{u + 1}.obj m.unop) :=
  let hom : X.obj ⊗ stdSimplex.{u + 1}.obj n.unop ⟶ X.obj ⊗ stdSimplex.{u + 1}.obj m.unop :=
    { app k := ↾fun p ↦ (p.1, (stdSimplex.{u + 1}.map s.unop).app k p.2)
      naturality _ _ t := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, y⟩
        exact Prod.ext rfl (ConcreteCategory.congr_hom (CC := fun X ↦ X)
          ((stdSimplex.{u + 1}.map s.unop).naturality t) y) }
  { hom := hom
    map_mem := fun {e} he ↦ by
      have h : (e ≫ hom) ≫ fst X.obj (stdSimplex.{u + 1}.obj m.unop) =
          e ≫ fst X.obj (stdSimplex.{u + 1}.obj n.unop) :=
        NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      change (e ≫ hom) ≫ fst X.obj (stdSimplex.{u + 1}.obj m.unop) ∈ X.marked
      rw [h]
      exact he }

/-- Simplicial mapping space `Map(A, B)` in the category of operators of naturally marked small
∞-categories. -/
def homSpace (A B : Obj.{u}) : SSet.{u + 1} where
  obj n := Σ α : A.1 ⟶ B.1, ∀ j : ULift.{u + 1} (Fin B.1.arity),
    prodSharp (prodMarked A α j) (stdSimplex.{u + 1}.obj n.unop) ⟶
      smallQuasicategoryMarkedValue (B.2 j)
  map {m n} s := ↾fun f ↦ ⟨f.1, fun j ↦ reindex (prodMarked A f.1 j) s ≫ f.2 j⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun k ↦ ?_))))
    apply ConcreteCategory.hom_ext
    intro p
    change (f.2 j).hom.app k (p.1, (stdSimplex.{u + 1}.map (𝟙 m.unop)).app k p.2) =
      (f.2 j).hom.app k p
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp s t := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ MarkedSSet.hom_ext
      (NatTrans.ext (funext fun k ↦ ?_))))
    apply ConcreteCategory.hom_ext
    intro p
    change (f.2 j).hom.app k (p.1, (stdSimplex.{u + 1}.map (t.unop ≫ s.unop)).app k p.2) =
      (f.2 j).hom.app k (p.1, (stdSimplex.{u + 1}.map s.unop).app k
        ((stdSimplex.{u + 1}.map t.unop).app k p.2))
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- Identity morphism in the simplicial category of operators. -/
def idMap (A : Obj.{u}) : 𝟙_ SSet.{u + 1} ⟶ homSpace A A where
  app _ := ↾fun _ ↦ ⟨𝟙 A.1, fun j ↦
    { hom := { app _ := ↾fun p ↦ p.1 ⟨j, rfl⟩, naturality _ _ _ := rfl }
      map_mem := fun he ↦ he ⟨j, rfl⟩ }⟩
  naturality _ _ _ := rfl

/-- Composition in the simplicial category of operators. -/
def compMap (A B C : Obj.{u}) : homSpace A B ⊗ homSpace B C ⟶ homSpace A C where
  app n := ↾fun fg ↦ ⟨fg.1.1 ≫ fg.2.1, fun k ↦
    let step : prodSharp (prodMarked A (fg.1.1 ≫ fg.2.1) k) (stdSimplex.{u + 1}.obj n.unop) ⟶
        prodSharp (prodMarked B fg.2.1 k) (stdSimplex.{u + 1}.obj n.unop) :=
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
                  (stdSimplex.{u + 1}.obj n.unop)).obj.obj m₁ :=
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
def enrichedCat : EnrichedCategory SSet.{u + 1} Obj.{u} where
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

/-- The simplicial category of operators `A⊗,∘` of naturally marked small ∞-categories. -/
def catOpSimp : SmallSimplicialCategory.{u + 1} :=
  @EnrichedCat.of SSet.{u + 1} _ _ Obj.{u} enrichedCat.{u}

/-- Forgetful simplicial functor from `A⊗,∘` to `Fin∗`. -/
def forget : catOpSimp.{u} ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{u + 1}) where
  obj A := A.1
  map A B :=
    { app _ := ↾Sigma.fst
      naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦
        (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{u + 1})
          (x := A.1) (y := B.1) s p.1).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The symmetric monoidal ∞-category `Cat∞⊗ = N(A⊗,∘)`. -/
def catOp : SSet.{u + 1} :=
  simplicialNerveFunctor.obj catOpSimp.{u}

/-- The projection `Cat∞⊗ ⟶ N(Fin∗)`. -/
def piCat : catOp.{u} ⟶ FinitePointed.nerve.{u + 1} :=
  simplicialNerveFunctor.map forget.{u} ≫ (discreteSimplicialNerveIso FinitePointed.{u + 1}).inv

/-- Fixing all variables except `i₀` in the fiber `α⁻¹(j)` gives a map into the sharp product. -/
def sliceIncl {A B : Obj.{u}} (f : (homSpace A B) _⦋0⦌) (j : ULift.{u + 1} (Fin B.1.arity))
    (i₀ : Fiber f.1 j) (x : ∀ i : Fiber f.1 j, i ≠ i₀ → (A.2 i.1).1 _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (A.2 i₀.1).1 ⟶
      (prodSharp (prodMarked A f.1 j) (stdSimplex.{u + 1}.obj ⦋0⦌)).obj :=
  let toProd : (SSet.uliftFunctor.{u + 1, u}).obj (A.2 i₀.1).1 ⟶ (prodMarked A f.1 j).obj :=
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
def sliceFunctor {A B : Obj.{u}} (f : (homSpace A B) _⦋0⦌) (j : ULift.{u + 1} (Fin B.1.arity))
    (i₀ : Fiber f.1 j) (x : ∀ i : Fiber f.1 j, i ≠ i₀ → (A.2 i.1).1 _⦋0⦌) :
    (A.2 i₀.1).1 ⟶ (B.2 j).1 where
  app m := ↾fun σ ↦ ((sliceIncl f j i₀ x ≫ (f.2 j).hom).app m (ULift.up σ)).down
  naturality _ _ s := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact congrArg ULift.down
      (ConcreteCategory.congr_hom (CC := fun X ↦ X)
        ((sliceIncl f j i₀ x ≫ (f.2 j).hom).naturality s) (ULift.up.{u + 1, u} σ))

end

end ColimitCategoriesFibrationOp

/-- Higher Algebra, Proposition 4.8.1.3 (pp. 707–708), using Notation 4.8.1.2.

Let `A` be the category of marked simplicial sets (`MarkedSSet`) with Cartesian product and sharp
simplicial enrichment. Its fibrant-cofibrant objects are the naturally marked small ∞-categories
(`smallQuasicategoryMarkedValue C` for `C : SmallQuasicategory.{u}`). The symmetric monoidal
∞-category `Cat∞⊗ = N(A⊗,∘)` is the simplicial nerve of the simplicial category of operators of
this fibrant-cofibrant simplicial colored operad:
- objects are pairs `⟨S, X⟩` with `S ∈ Fin∗` and `X` a family of small ∞-categories indexed by the
  ordinary elements of `S`;
- an `n`-simplex of `Map(⟨S, X⟩, ⟨T, Y⟩)` consists of a morphism `α : S ⟶ T` in `Fin∗` together
  with, for each ordinary element `j` of `T`, a marked map
  `(∏_{α(i)=j} X_i^♮) × (Δⁿ)♯ ⟶ Y_j^♮`, which identifies canonically with an `n`-simplex of the
  sharp mapping space `Map♯(∏_{α(i)=j} X_i^♮, Y_j^♮)`.

Let `P` be the poset of all small (`u`-small) sets of small (`u`-small) simplicial sets, partially
ordered by inclusion. The subcategory `M ⊆ Cat∞⊗ × N(P)` consists of those simplices all of whose
vertices `([X₁, …, Xₙ], K)` have each `Xᵢ` admitting `K`-indexed colimits, and all of whose edges
`([X₁, …, Xₙ], K) ⟶ ([Y₁, …, Yₘ], K')` covering `α : ⟨n⟩ ⟶ ⟨m⟩` have each associated functor
`ηⱼ : ∏_{α(i)=j} Xᵢ ⟶ Yⱼ` preserving `K`-indexed colimits separately in each variable.

Proposition 4.8.1.3 asserts that the forgetful functor `p : M ⟶ N(Fin∗) × N(P)` is a coCartesian
fibration. -/
def colimitCategoriesCocartesianFibration : Prop :=
  let P : Type (u + 1) := { 𝒦 : Set SSet.{u} // Small.{u} 𝒦 }
  letI : PartialOrder P := Subtype.partialOrder _
  let NP : SSet.{u + 1} := nerve P
  let CatOp : SSet.{u + 1} := ColimitCategoriesFibrationOp.catOp.{u}
  let edgeOf (e : (Δ[1] : SSet.{u + 1}) ⟶ CatOp) :=
    coherentNerveEdgeEquiv
      (coherentNerveVertexEquiv ColimitCategoriesFibrationOp.catOpSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e)))
      (coherentNerveVertexEquiv ColimitCategoriesFibrationOp.catOpSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e)))
      ⟨e, rfl, rfl⟩
  let M : (CatOp ⊗ NP).Subcomplex :=
    { obj n :=
        { σ |
          (∀ i : ⦋0⦌ ⟶ n.unop,
            let v := (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)
            let A : ColimitCategoriesFibrationOp.Obj.{u} :=
              coherentNerveVertexEquiv ColimitCategoriesFibrationOp.catOpSimp.{u}
                (SSet.yonedaEquiv (v ≫ fst CatOp NP))
            let 𝒦 : P := (SSet.yonedaEquiv (v ≫ snd CatOp NP)).obj 0
            ∀ k : ULift.{u + 1} (Fin A.1.arity),
              AdmitsColimitsIndexedBy (fun K ↦ K ∈ 𝒦.1) (A.2 k).1) ∧
          (∀ θ : ⦋1⦌ ⟶ n.unop,
            let e := (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)
            let f := edgeOf (e ≫ fst CatOp NP)
            let 𝒦 : P := (SSet.yonedaEquiv (e ≫ snd CatOp NP)).obj 0
            ∀ j, ∀ i₀ : ColimitCategoriesFibrationOp.Fiber f.1 j,
              ∀ x : ∀ i : ColimitCategoriesFibrationOp.Fiber f.1 j, i ≠ i₀ → _,
                PreservesColimitsIndexedBy (fun K ↦ K ∈ 𝒦.1)
                  (ColimitCategoriesFibrationOp.sliceFunctor f j i₀ x)) }
      map {n m} α σ hσ :=
        let hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
            stdSimplex.map β ≫ SSet.yonedaEquiv.symm ((CatOp ⊗ NP).map α σ) =
              stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          have hα : SSet.yonedaEquiv.symm ((CatOp ⊗ NP).map α σ) =
              stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
          rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
        ⟨fun i ↦ hMap ⦋0⦌ i ▸ hσ.1 (i ≫ α.unop), fun θ ↦ hMap ⦋1⦌ θ ▸ hσ.2 (θ ≫ α.unop)⟩ }
  let p : (M : SSet.{u + 1}) ⟶ FinitePointed.nerve.{u + 1} ⊗ NP :=
    M.ι ≫ (ColimitCategoriesFibrationOp.piCat.{u} ⊗ₘ 𝟙 NP)
  IsCocartesianFibration p

end HASpec
