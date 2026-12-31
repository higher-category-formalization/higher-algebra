module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsProductDiagram fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv simplicialLeftConeFunctor trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinInl
  simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.4.1.7 (pp. 285–286). Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let
`D` be an ∞-category which admits finite products (`AdmitsFiniteProducts D`), and let
`π : D× ⟶ D` be the Cartesian structure of Construction 2.4.1.4 and Proposition 2.4.1.5.

Here `Γ` is the category `Γ×` of Notation 2.4.1.2 with projection `pΓ : Γ ⥤ Fin∗` and section
`s : Fin∗ ⥤ Γ` of Remark 2.4.1.3. `IsCartesianTilde Dtilde qTilde ev` states the defining universal
property of `D̃×` (Construction 2.4.1.4), `Dcart ⊆ Dtilde` is the full simplicial subset `D×`
spanned by the product-preserving functors on subset posets, `q : Dcart ⟶ N(Fin∗)` is its
projection, and `π : Dcart ⟶ D` is induced by `s` and `ev`.

The proposition states:
* A model `(Dtilde, qTilde, ev)` of `D̃×` exists.
* For every model of `D̃×`, composition with `π` induces a trivial Kan fibration
  `θ : Alg_O(D×) ⟶ Fun^{lax}(O, D)` from the ∞-category of ∞-operad maps `O ⟶ D×` over `N(Fin∗)`
  to the full subcategory of `Fun(O, D)` spanned by the lax Cartesian structures.
* If `O` is a symmetric monoidal ∞-category, then composition with `π` induces a trivial Kan
  fibration `θ₀ : Fun⊗(O, D×) ⟶ Fun×(O, D)` from the ∞-category of symmetric monoidal functors
  to the full subcategory of `Fun(O, D)` spanned by the weak Cartesian structures. -/
def cartesianStructureAlgebras : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X p
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let discreteVertex {J : Type u} (j : J) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete J) :=
    SSet.const (ComposableArrows.mk₀ (Discrete.mk j))
  let discreteConeLeg {J : Type u} (j : J) :
      (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (discreteVertex j)
  let isProductCone {D : SSet.{u}} {J : Type u} (x : D _⦋0⦌)
      (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) : Prop :=
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) ⟶ D,
      simplicialJoinInl _ _ ≫ g = SSet.const x ∧
      (∀ j : J, discreteConeLeg j ≫ g = e j) ∧
      IsProductDiagram g
  let isLaxCartesian {X D : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
    ∀ (n : ℕ) (c : X _⦋0⦌), p.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj n) →
      ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
        (∀ i, stdSimplex.δ 1 ≫ e i = SSet.const c ∧
          e i ≫ p = nerveEdge (ρ (FinitePointed.obj n) i) ∧ IsCocartesianEdge p (e i)) →
        isProductCone (π.app (op ⦋0⦌) c) (fun i ↦ e i ≫ π)
  let isWeakCartesian {X D : SSet.{u}} [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
    isLaxCartesian p π ∧ isSymmetricMonoidal X p ∧
    ∀ (n : ℕ) (α : FinitePointed.obj n ⟶ FinitePointed.obj 1), active α →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ≫ p = nerveEdge α → IsCocartesianEdge p f →
        IsEquivalenceEdge (f ≫ π)
  let Γ := Σ X : FinitePointed.{u}, Set (ULift.{u} (Fin X.arity))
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
  let s : FinitePointed.{u} ⥤ Γ :=
    { obj := fun X ↦ ⟨X, Set.univ⟩
      map := fun f ↦ ⟨f, fun _ _ _ _ ↦ trivial⟩ }
  have hs : nerveMap s ≫ nerveMap pΓ = 𝟙 FinitePointed.nerve.{u} := by
    ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change (x.map _) = 𝟙 _ ≫ x.map _ ≫ 𝟙 _
      simp)
  ∀ (O D : SSet.{u}) [O.Quasicategory] [D.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O r → AdmitsFiniteProducts D →
      let IsCartesianTilde (Dtilde : SSet.{u}) (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
          (ev : pullback qTilde (nerveMap pΓ) ⟶ D) : Prop :=
        ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
          Function.Bijective fun f : {f : K ⟶ Dtilde // f ≫ qTilde = k} ↦
            pullback.lift (pullback.fst k (nerveMap pΓ) ≫ f.1) (pullback.snd k (nerveMap pΓ))
              (by rw [Category.assoc, f.2, pullback.condition]) ≫ ev
      (∃ Dtilde qTilde ev, IsCartesianTilde Dtilde qTilde ev) ∧
      ∀ (Dtilde : SSet.{u}) (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
        (ev : pullback qTilde (nerveMap pΓ) ⟶ D), IsCartesianTilde Dtilde qTilde ev →
        let isCartVertex (v : Dtilde _⦋0⦌) : Prop :=
          let N : FinitePointed.{u} := (qTilde.app (op ⦋0⦌) v).obj 0
          ∀ S : Set (ULift.{u} (Fin N.arity)),
            let objV : (Δ[0] : SSet.{u}) ⟶ pullback qTilde (nerveMap pΓ) :=
              pullback.lift (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Dtilde)
                (SSet.const (ComposableArrows.mk₀ (⟨N, S⟩ : Γ)) : (Δ[0] : SSet.{u}) ⟶ nerve Γ)
                (by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
                    show SSet.yonedaEquiv
                      (SSet.const (ComposableArrows.mk₀ (⟨N, S⟩ : Γ)) :
                        (Δ[0] : SSet.{u}) ⟶ nerve Γ) =
                      ComposableArrows.mk₀ (⟨N, S⟩ : Γ) from SSet.yonedaEquiv_const _]
                  exact ComposableArrows.ext₀ rfl)
            let legEdge (j : S) : (Δ[1] : SSet.{u}) ⟶ pullback qTilde (nerveMap pΓ) :=
              let m : (⟨N, S⟩ : Γ) ⟶ ⟨N, {j.1}⟩ :=
                ⟨𝟙 N, fun x y hx hy ↦ by
                  have hxy : x = y := Option.some.inj hx
                  rw [hxy, Set.mem_singleton_iff.1 hy]
                  exact j.2⟩
              pullback.lift (SSet.const v : (Δ[1] : SSet.{u}) ⟶ Dtilde) (nerveEdge m)
                (by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.const_comp, SSet.yonedaEquiv_comp,
                    show SSet.yonedaEquiv (nerveEdge m) = ComposableArrows.mk₁ m from
                      Equiv.apply_symm_apply _ _]
                  exact ComposableArrows.ext₁ rfl rfl (by
                    change (qTilde.app (op ⦋0⦌) v).map (𝟙 0) = 𝟙 N ≫ pΓ.map m ≫ 𝟙 N
                    rw [(qTilde.app (op ⦋0⦌) v).map_id 0, Category.id_comp, Category.comp_id]))
            isProductCone (ev.app (op ⦋0⦌) (SSet.yonedaEquiv objV)) (fun j : S ↦ legEdge j ≫ ev)
        let Dcart : Dtilde.Subcomplex :=
          fullSubcategory Dtilde fun v ↦ isCartVertex (HomotopyCategory.objEquiv v)
        let q : (Dcart : SSet.{u}) ⟶ FinitePointed.nerve.{u} := Dcart.ι ≫ qTilde
        let πTilde : Dtilde ⟶ D :=
          pullback.lift (𝟙 Dtilde) (qTilde ≫ nerveMap s)
            (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id]) ≫ ev
        let π : (Dcart : SSet.{u}) ⟶ D := Dcart.ι ≫ πTilde
        let FunOver : SSet.{u} := overMappingSpace (Over.mk r) (Over.mk q)
        let mapOver (F : FunOver _⦋0⦌) : O ⟶ (Dcart : SSet.{u}) :=
          (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) F).left
        let overInc : FunOver ⟶ (ihom O).obj (Dcart : SSet.{u}) := pullback.fst _ _
        let Alg : FunOver.Subcomplex :=
          fullSubcategory FunOver fun F ↦ isOperadMap r q (mapOver (HomotopyCategory.objEquiv F))
        let FunLax : ((ihom O).obj D).Subcomplex :=
          fullSubcategory ((ihom O).obj D) fun F ↦
            isLaxCartesian r ((SSet.functionSpaceVertexEquiv O D).symm (HomotopyCategory.objEquiv F))
        let Sym : FunOver.Subcomplex :=
          fullSubcategory FunOver fun F ↦
            isOperadMap r q (mapOver (HomotopyCategory.objEquiv F)) ∧
            preserves r q (mapOver (HomotopyCategory.objEquiv F))
        let FunWeak : ((ihom O).obj D).Subcomplex :=
          fullSubcategory ((ihom O).obj D) fun F ↦
            isWeakCartesian r
              ((SSet.functionSpaceVertexEquiv O D).symm (HomotopyCategory.objEquiv F))
        (∃ θ : (Alg : SSet.{u}) ⟶ (FunLax : SSet.{u}),
          θ ≫ FunLax.ι = Alg.ι ≫ overInc ≫ (ihom O).map π ∧ trivialKanFibrations θ) ∧
        (isSymmetricMonoidal O r →
          ∃ θ₀ : (Sym : SSet.{u}) ⟶ (FunWeak : SSet.{u}),
            θ₀ ≫ FunWeak.ι = Sym.ι ≫ overInc ≫ (ihom O).map π ∧ trivialKanFibrations θ₀)

end HASpec
