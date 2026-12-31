module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

@[expose] public section

open CategoryTheory EnrichedCategory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite
  SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsPresentableQuasicategory
  IsQuasicategoryLeftAdjoint MarkedSSet SmallQuasicategory SmallSimplicialCategory
  coherentNerveEdgeEquiv coherentNerveVertexEquiv discreteSimplicialCategory
  discreteSimplicialHom_restrict discreteSimplicialNerveIso evalAtVertex fullSubcategory nerveEdge
  quasicategory_ihom simplicialNerveFunctor smallQuasicategoryMarkedValue)
open HigherToposTheory.AdjointFunctorCategories (Paired leftEndpoint leftFamily rightEndpoint
  rightFamily)
open HigherToposTheory.PointwiseKanExtension (quasicategory_fullSubcategory)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesSmallColimitsSeparately funL funLL
  sliceRight)
open scoped Simplicial

universe u

namespace HASpec

namespace PresentableRightAdjointsOp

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

/-- The pair object `[C, D]` over `⟨2⟩` in `Â⊗,∘`. -/
abbrev pairObj (C D : SmallQuasicategory.{u + 1}) : Obj.{u} :=
  ⟨FinitePointed.obj 2, fun i ↦ @Fin.cases 1 (fun _ ↦ SmallQuasicategory.{u + 1}) C (fun _ ↦ D) i.down⟩

/-- The singleton object `[T]` over `⟨1⟩` in `Â⊗,∘`. -/
abbrev singleObj (T : SmallQuasicategory.{u + 1}) : Obj.{u} :=
  ⟨FinitePointed.obj 1, fun _ ↦ T⟩

/-- Canonical map `(C × D)↑ ⟶ (∏_{α(i)=0} X_i^♮) × (Δ⁰)♯` for an edge `[C, D] ⟶ [T]`. -/
def bifunctorIncl {C D T : SmallQuasicategory.{u + 1}}
    (f : (homSpace (pairObj C D) (singleObj T)) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (C.1 ⊗ D.1) ⟶
      (prodSharp (prodMarked (pairObj C D) f.1 ⟨0⟩) (stdSimplex.{u + 2}.obj ⦋0⦌)).obj :=
  let toProd : (SSet.uliftFunctor.{u + 2, u + 1}).obj (C.1 ⊗ D.1) ⟶
      (prodMarked (pairObj C D) f.1 ⟨0⟩).obj :=
    { app m := ↾fun p i ↦
        ULift.up (@Fin.cases 1
          (fun k ↦ (@Fin.cases 1 (fun _ ↦ SmallQuasicategory.{u + 1}) C (fun _ ↦ D) k).1.obj m)
          p.down.1 (fun _ ↦ p.down.2) i.1.down)
      naturality _ _ s := by
        apply ConcreteCategory.hom_ext
        intro p
        funext ⟨⟨k⟩, hk⟩
        cases k using Fin.cases with
        | zero => rfl
        | succ _ => rfl }
  lift toProd (stdSimplex.isTerminalObj₀.from _)

/-- Underlying bifunctor `C × D ⟶ T` of a morphism `[C, D] ⟶ [T]` in `Â⊗,∘`. -/
def bifunctorOf {C D T : SmallQuasicategory.{u + 1}}
    (f : (homSpace (pairObj C D) (singleObj T)) _⦋0⦌) : C.1 ⊗ D.1 ⟶ T.1 where
  app m := ↾fun p ↦ ((bifunctorIncl f ≫ (f.2 ⟨0⟩).hom).app m (ULift.up p)).down
  naturality _ _ s := by
    apply ConcreteCategory.hom_ext
    intro p
    exact congrArg ULift.down
      (ConcreteCategory.congr_hom (CC := fun X ↦ X)
        ((bifunctorIncl f ≫ (f.2 ⟨0⟩).hom).naturality s) (ULift.up.{u + 2, u + 1} p))

end

end PresentableRightAdjointsOp

/-- Higher Algebra, Proposition 4.8.1.17 (p. 714).

Let `C` and `D` be presentable ∞-categories (`SmallQuasicategory.{u + 1}` satisfying
`IsPresentableQuasicategory.{u, u + 1}`). Let `RFun(Cᵒᵖ, D)` denote the full subcategory of
`Fun(Cᵒᵖ, D)` spanned by those functors `Cᵒᵖ ⟶ D` which admit left adjoints (Notation and
Terminology, p. 13; for presentable `C` and `D`, this coincides with the full subcategory of
`u`-small-limit-preserving functors by Proposition HTT.5.5.2.2).

Proposition 4.8.1.17 asserts a canonical equivalence `C ⊗ D ≃ RFun(Cᵒᵖ, D)` in `Pr^L`:
1. `RFun(Cᵒᵖ, D)` is a presentable ∞-category (Lemma 4.8.1.16);
2. there exists a coCartesian edge `e : [C, D] ⟶ [RFun(Cᵒᵖ, D)]` in `(Pr^L)⊗` covering the unique
   active map `β₂ : ⟨2⟩ ⟶ ⟨1⟩`, exhibiting `RFun(Cᵒᵖ, D)` as a tensor product of `C` and `D` in
   `Pr^L`;
3. its underlying bifunctor `g : C × D ⟶ RFun(Cᵒᵖ, D)` preserves `u`-small colimits separately in
   each variable, is canonically pinned as the left-adjoint family to evaluation on `RFun(Cᵒᵖ, D)`
   — specifically, for every vertex `c` of `C`, `g(c, -) : D ⟶ RFun(Cᵒᵖ, D)` is left adjoint to
   evaluation `ev_c : RFun(Cᵒᵖ, D) ⟶ D` at `c`, and coherently over `C` via a map
   `s : C ⟶ Paired D RFun(Cᵒᵖ, D)` whose left family is `g` (with swapped variables) and whose
   right family is the canonical evaluation `RFun(Cᵒᵖ, D) × Cᵒᵖ ⟶ D` (pinning `g` uniquely up to
   homotopy, following the proof of Proposition 4.8.1.17 via `Fun^L(D, R) ≃ Fun^R(R, D)ᵒᵖ`) — and
   induces, for every presentable ∞-category `E`, a categorical equivalence
   `Fun^L(RFun(Cᵒᵖ, D), E) ⟶ Fun^{L,L}(C × D, E)`;
4. for any presentable ∞-category `T` and any coCartesian edge `e' : [C, D] ⟶ [T]` in `(Pr^L)⊗`
   covering `β₂` (with underlying bifunctor `u : C × D ⟶ T`), there is a categorical equivalence
   `Φ : T ⟶ RFun(Cᵒᵖ, D)` with `u ≫ Φ` homotopic to `g`, and `Φ` is unique up to homotopy among
   small-colimit-preserving functors `T ⟶ RFun(Cᵒᵖ, D)` with `u ≫ Φ` homotopic to `g`. -/
def presentableTensorRightAdjoints : Prop :=
  let CatHatOp : SSet.{u + 2} := PresentableRightAdjointsOp.catHatOp.{u}
  let πCat : CatHatOp ⟶ FinitePointed.nerve.{u + 2} := PresentableRightAdjointsOp.piCat.{u}
  let edgeOf (e : (Δ[1] : SSet.{u + 2}) ⟶ CatHatOp) :=
    coherentNerveEdgeEquiv
      (coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e)))
      (coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e)))
      ⟨e, rfl, rfl⟩
  let CatHatK : CatHatOp.Subcomplex :=
    { obj n :=
        { σ |
          (∀ i : ⦋0⦌ ⟶ n.unop,
            let A : PresentableRightAdjointsOp.Obj.{u} :=
              coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
                (SSet.yonedaEquiv (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ))
            ∀ k : ULift.{u + 2} (Fin A.1.arity),
              AdmitsSmallColimits.{u, u + 1} (A.2 k).1) ∧
          (∀ θ : ⦋1⦌ ⟶ n.unop,
            let f := edgeOf (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)
            ∀ j, ∀ i₀ : PresentableRightAdjointsOp.Fiber f.1 j,
              ∀ x : ∀ i : PresentableRightAdjointsOp.Fiber f.1 j, i ≠ i₀ → _,
                PreservesSmallColimits.{u, u + 1}
                  (PresentableRightAdjointsOp.sliceFunctor f j i₀ x)) }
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
            let A : PresentableRightAdjointsOp.Obj.{u} :=
              coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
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
  let pPrL : (PrLOp : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} :=
    PrLOp.ι ≫ CatHatK.ι ≫ πCat
  let β₂ : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let RFun (C D : SSet.{u + 1}) : ((ihom C.op).obj D).Subcomplex :=
    fullSubcategory ((ihom C.op).obj D) fun x ↦
      ∃ L : D ⟶ C.op, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv C.op D).symm (HomotopyCategory.objEquiv x))
  ∀ (C D : SmallQuasicategory.{u + 1}),
    IsPresentableQuasicategory.{u, u + 1} C.1 →
    IsPresentableQuasicategory.{u, u + 1} D.1 →
    letI : C.1.Quasicategory := C.2
    letI : D.1.Quasicategory := D.2
    letI : ((ihom C.1.op).obj D.1).Quasicategory := quasicategory_ihom _ _
    let R : SSet.{u + 1} := (RFun C.1 D.1 : SSet.{u + 1})
    let Rsq : SmallQuasicategory.{u + 1} := ⟨R, quasicategory_fullSubcategory _⟩
    IsPresentableQuasicategory.{u, u + 1} R ∧
    ∃ (e : (Δ[1] : SSet.{u + 2}) ⟶ (PrLOp : SSet.{u + 2}))
      (hsrc : coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e ≫ PrLOp.ι ≫ CatHatK.ι)) =
          PresentableRightAdjointsOp.pairObj C D)
      (htgt : coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e ≫ PrLOp.ι ≫ CatHatK.ι)) =
          PresentableRightAdjointsOp.singleObj Rsq),
      IsCocartesianEdge pPrL e ∧
      e ≫ pPrL = nerveEdge β₂ ∧
      let g : C.1 ⊗ D.1 ⟶ R :=
        PresentableRightAdjointsOp.bifunctorOf
          (coherentNerveEdgeEquiv (PresentableRightAdjointsOp.pairObj C D)
            (PresentableRightAdjointsOp.singleObj Rsq)
            ⟨e ≫ PrLOp.ι ≫ CatHatK.ι, hsrc, htgt⟩)
      PreservesSmallColimitsSeparately.{u, u + 1} g ∧
      (∀ c : C.1 _⦋0⦌,
        IsQuasicategoryLeftAdjoint (sliceRight g c)
          ((RFun C.1 D.1).ι ≫ evalAtVertex (opObjEquiv.symm c) D.1)) ∧
      (∃ s : C.1 ⟶ Paired D.1 R,
        leftFamily (s ≫ leftEndpoint D.1 R) = lift (snd D.1 C.1) (fst D.1 C.1) ≫ g ∧
        rightFamily (s ≫ rightEndpoint D.1 R) =
          lift (snd R C.1.op) (fst R C.1.op) ≫ uncurry (RFun C.1 D.1).ι) ∧
      (∀ (E : SSet.{u + 1}) [E.Quasicategory], IsPresentableQuasicategory.{u, u + 1} E →
        ∃ res : (funL.{u, u + 1} R E : SSet.{u + 1}) ⟶ (funLL.{u, u + 1} C.1 D.1 E : SSet.{u + 1}),
          res ≫ (funLL.{u, u + 1} C.1 D.1 E).ι =
            (funL.{u, u + 1} R E).ι ≫ (pre g).app E ∧
          categoricalEquivalences res) ∧
      ∀ (T : SmallQuasicategory.{u + 1}) (e' : (Δ[1] : SSet.{u + 2}) ⟶ (PrLOp : SSet.{u + 2}))
        (hsrc' : coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e' ≫ PrLOp.ι ≫ CatHatK.ι)) =
            PresentableRightAdjointsOp.pairObj C D)
        (htgt' : coherentNerveVertexEquiv PresentableRightAdjointsOp.catHatSimp.{u}
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e' ≫ PrLOp.ι ≫ CatHatK.ι)) =
            PresentableRightAdjointsOp.singleObj T),
        IsCocartesianEdge pPrL e' →
        e' ≫ pPrL = nerveEdge β₂ →
        let uMap : C.1 ⊗ D.1 ⟶ T.1 :=
          PresentableRightAdjointsOp.bifunctorOf
            (coherentNerveEdgeEquiv (PresentableRightAdjointsOp.pairObj C D)
              (PresentableRightAdjointsOp.singleObj T)
              ⟨e' ≫ PrLOp.ι ≫ CatHatK.ι, hsrc', htgt'⟩)
        (∃ Φ : T.1 ⟶ R, categoricalEquivalences Φ ∧ AreHomotopic (uMap ≫ Φ) g) ∧
        ∀ Φ₁ Φ₂ : T.1 ⟶ R,
          PreservesSmallColimits.{u, u + 1} Φ₁ →
          PreservesSmallColimits.{u, u + 1} Φ₂ →
          AreHomotopic (uMap ≫ Φ₁) g → AreHomotopic (uMap ≫ Φ₂) g →
          AreHomotopic Φ₁ Φ₂

end HASpec
