module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open HigherAlgebra HigherToposTheory Opposite SSet
open HigherToposTheory.CocartesianSliceExponentials (exponential transposeEquiv)
open LeanFormalizations.Quasicategories (simplicialSliceMonoidalClosed)
open scoped Simplicial

universe u

namespace HASpec

attribute [local instance] Over.cartesianMonoidalCategory simplicialSliceMonoidalClosed

/-- Higher Algebra, Construction 2.4.1.4, p. 284. The slice exponential classifies diagrams on
chosen subsets, naturally in the test simplicial set over the pointed nerve. Its fiber identifies
with the functor simplicial set on the reverse-inclusion poset. The Cartesian diagrams span the
full subcomplex and their product cones use the actual reverse inclusions into the singletons.
The empty subset gives an empty product. The construction applies to every quasicategory `C`. -/
def cartesianSubsetDiagramConstruction : Prop :=
  let Γ := Σ M : FinitePointed.{u}, Set (ULift.{u} (Fin M.arity))
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // ∀ x y, f.toFun (some x) = some y → y ∈ B.2 → x ∈ A.2}
      id := fun A ↦ ⟨𝟙 A.1, fun _ _ h hy ↦ (Option.some.inj h).symm ▸ hy⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        intro x z h hz
        change g.1.toFun (f.1.toFun (some x)) = some z at h
        cases he : f.1.toFun (some x) with
        | none =>
          rw [he, show g.1.toFun none = none from g.1.map_point] at h
          contradiction
        | some y =>
          rw [he] at h
          exact f.2 x y he (g.2 y z h hz)⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let pΓ : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  let p := nerveMap pΓ
  let P (M : FinitePointed.{u}) := (Set (ULift.{u} (Fin M.arity)))ᵒᵖ
  let i (M : FinitePointed.{u}) : P M ⥤ Γ :=
    { obj := fun S ↦ ⟨M, S.unop⟩
      map := fun f ↦ ⟨𝟙 M, by
        intro x y h hy
        obtain rfl : x = y := Option.some.inj h
        exact leOfHom f.unop hy⟩
      map_id := fun _ ↦ Subtype.ext rfl
      map_comp := fun _ _ ↦ Subtype.ext (Category.id_comp _).symm }
  let base (M : FinitePointed.{u}) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ M)
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let E := exponential p C
    let classify {K : SSet.{u}} (k : K ⟶ FinitePointed.nerve.{u}) :
        (Over.mk k ⟶ E) ≃ (pullback k p ⟶ C) :=
      (transposeEquiv p k C).trans ((pullbackSymmetry k p).homCongr (Iso.refl C)).symm
    let ev := classify E.hom (𝟙 E)
    (∀ (K L : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}) (l : L ⟶ FinitePointed.nerve.{u})
        (a : Over.mk k ⟶ Over.mk l) (F : Over.mk l ⟶ E),
      classify k (a ≫ F) = pullback.map k p l p a.left (𝟙 _) (𝟙 _)
        (by simpa using (Over.w a).symm) (by simp) ≫ classify l F) ∧
    ∃ (hIndex : ∀ M, IsPullback (nerveMap (i M)) (stdSimplex.isTerminalObj₀.from _) p (base M)),
      let fiber (M : FinitePointed.{u}) := pullback E.hom (base M)
      let inc (M : FinitePointed.{u}) : fiber M ⟶ E.left := pullback.fst _ _
      let fiberDiagram (M : FinitePointed.{u}) : fiber M ⟶ (ihom (nerve (P M))).obj C :=
        curry (pullback.lift (snd (nerve (P M)) (fiber M) ≫ inc M)
          (fst _ _ ≫ nerveMap (i M)) (by
            rw [Category.assoc, Category.assoc, show inc M ≫ E.hom = _ from pullback.condition,
              (hIndex M).w]
            exact ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)).trans
              ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)).symm) ≫ ev)
      (∀ M, IsIso (fiberDiagram M)) ∧
      ∃ Cart : E.left.Subcomplex, Cart = fullSubcategory E.left fun w ↦
        ∀ (M : FinitePointed.{u}) (x : fiber M _⦋0⦌),
          (inc M).app (op ⦋0⦌) x = HomotopyCategory.objEquiv w →
          let F := (functionSpaceVertexEquiv (nerve (P M)) C).symm
            ((fiberDiagram M).app (op ⦋0⦌) x)
          ∀ S : Set (ULift.{u} (Fin M.arity)),
            ∃ g : simplicialLeftCone (nerve (Discrete S)) ⟶ C,
              simplicialLeftConePoint.app _ ≫ g =
                SSet.const (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (op S))) ∧
              (∀ j : S,
                let a : op S ⟶ (op ({j.1} : Set _) : P M) :=
                  (homOfLE (Set.singleton_subset_iff.mpr j.2)).op
                (simplicialJoinStdIso 0 0).inv ≫
                    simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk j))) ≫ g =
                  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ a) ≫ F) ∧
              IsProductDiagram g

end HASpec
