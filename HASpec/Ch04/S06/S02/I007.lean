module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.6.2.7 (September 18, 2017, p. 623).

Let `p : M⊗ ⟶ LM⊗` and `q : N⊗ ⟶ LM⊗` be coCartesian fibrations of ∞-operads exhibiting
`M = M⊗_m` and `N = N⊗_m` as left-tensored over the same monoidal ∞-category
`M⊗ ×_{LM⊗} Assoc⊗ —α,≃→ C⊗ —β,≃→ N⊗ ×_{LM⊗} Assoc⊗`.

A `C`-linear functor from `M` to `N` is a functor `F : M⊗ ⟶ N⊗` satisfying:
(i) `F ≫ q = p` (commutes over `LM⊗`),
(ii) `F` carries `p`-coCartesian edges of `M⊗` to `q`-coCartesian edges of `N⊗`,
(iii) the restriction of `F` to `M⊗ ×_{LM⊗} Assoc⊗` equals `β ∘ α`.

The simplicial set `LinFun_C(M, N)` is the full subcategory of the fiber of the restriction map
`Fun_{LM⊗}(M⊗, N⊗) ⟶ Fun_{Assoc⊗}(M⊗_a, N⊗_a)` over `β ∘ α` spanned by the `C`-linear functors.
When `α` and `β` identify `M⊗_a` and `N⊗_a` with `C⊗`, this fiber is
`Fun_{LM⊗}(M⊗, N⊗) ×_{Fun_{Assoc⊗}(C⊗, C⊗)} {id}`.

This definition specification asserts:
1. `LinFun_C(M, N)` is a quasicategory, and its underlying maps are precisely the `C`-linear
   functors satisfying (i)–(iii).
2. For `M⊗ = N⊗` with `C⊗ = M⊗_a` and `α = β = id`, the identity `𝟙 M⊗` is `C`-linear.
3. Homotopy-coherent composition: given `M, N, P` left-tensored over `C` via categorical
   equivalences `α : M⊗_a ≃ C⊗`, `β : C⊗ ≃ N⊗_a`, `γ : N⊗_a ≃ C⊗`, `δ : C⊗ ≃ P⊗_a` over
   `Assoc⊗` such that `β ≫ γ ≃ id_{C⊗}` in `Fun_{Assoc⊗}(C⊗, C⊗)`, if `F : M⊗ ⟶ N⊗` is
   `C`-linear (for `α, β`) and `G : N⊗ ⟶ P⊗` is `C`-linear (for `γ, δ`), then `F ≫ G` is
   equivalent in `Fun_{LM⊗}(M⊗, P⊗)` to a `C`-linear functor `H : M⊗ ⟶ P⊗` (for `α, δ`). -/
def linearFunctorsCategory : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let AssocHom (X Y : FinitePointed.{u}) : Type u :=
    { p : (X ⟶ Y) × (ULift.{u} (Fin Y.arity) → List (ULift.{u} (Fin X.arity))) //
      (∀ j, (p.2 j).Nodup) ∧
      (∀ j i, i ∈ p.2 j ↔ p.1.toFun (some i) = some j) }
  let assocId (X : FinitePointed.{u}) : AssocHom X X :=
    ⟨(𝟙 X, fun j ↦ [j]),
      ⟨fun _ ↦ List.nodup_singleton _, fun _ _ ↦ by simp [CategoryStruct.id, Pointed.Hom.id]⟩⟩
  let assocComp {X Y Z : FinitePointed.{u}} (α : AssocHom X Y) (β : AssocHom Y Z) :
      AssocHom X Z :=
    ⟨(α.1.1 ≫ β.1.1, fun k ↦ (β.1.2 k).flatMap α.1.2),
      ⟨fun k ↦ List.nodup_flatMap.2
        ⟨fun j _ ↦ α.2.1 j,
          (β.2.1 k).imp fun {j₁ j₂} hne i hi₁ hi₂ ↦
            hne (Option.some.inj (((α.2.2 j₁ i).1 hi₁).symm.trans ((α.2.2 j₂ i).1 hi₂)))⟩,
       fun k i ↦ by
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨j, hj, hij⟩
          change β.1.1.toFun (α.1.1.toFun (some i)) = some k
          rw [(α.2.2 j i).1 hij, (β.2.2 k j).1 hj]
        · intro hik
          change β.1.1.toFun (α.1.1.toFun (some i)) = some k at hik
          cases h1 : α.1.1.toFun (some i) with
          | none => rw [h1, β.1.1.map_point] at hik; cases hik
          | some j => exact ⟨j, (β.2.2 k j).2 (by rwa [h1] at hik), (α.2.2 j i).2 h1⟩⟩⟩
  let assocCat : SmallCategory FinitePointed.{u} :=
    { Hom := AssocHom
      id := assocId
      comp := @assocComp
      id_comp α := Subtype.ext (Prod.ext (Category.id_comp α.1.1)
        (funext fun j ↦ by simp [assocComp, assocId]))
      comp_id α := Subtype.ext (Prod.ext (Category.comp_id α.1.1)
        (funext fun j ↦ by simp [assocComp, assocId]))
      assoc α β γ := Subtype.ext (Prod.ext (Category.assoc α.1.1 β.1.1 γ.1.1)
        (funext fun k ↦ by simp [assocComp, List.flatMap_assoc])) }
  let assocProj : @Functor FinitePointed.{u} assocCat FinitePointed.{u} FinitePointed.instCategory :=
    @CategoryTheory.Functor.mk FinitePointed.{u} assocCat FinitePointed.{u} FinitePointed.instCategory
      (fun X ↦ X) (fun α ↦ α.1.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let AssocNerve : SSet.{u} := @nerve FinitePointed.{u} assocCat
  let assocMap : AssocNerve ⟶ FinitePointed.nerve.{u} :=
    @nerveMap FinitePointed.{u} FinitePointed.{u} assocCat FinitePointed.instCategory assocProj
  let LMObj : Type u := Σ S : FinitePointed.{u}, ULift.{u} (Fin S.arity) → Bool
  let LMHom (X Y : LMObj) : Type u :=
    { α : AssocHom X.1 Y.1 //
      (∀ i j, X.2 i = true → α.1.1.toFun (some i) = some j → Y.2 j = true) ∧
      ∀ j, Y.2 j = true →
        ∃ (es : List (ULift.{u} (Fin X.1.arity))) (m : ULift.{u} (Fin X.1.arity)),
          α.1.2 j = es ++ [m] ∧ (∀ i ∈ es, X.2 i = false) ∧ X.2 m = true }
  let lmId (X : LMObj) : LMHom X X :=
    ⟨assocId X.1,
      ⟨fun i j hi hj ↦ by
        have h : i = j := Option.some.inj hj
        exact h ▸ hi,
       fun j hj ↦ ⟨[], j, rfl, (fun _ h ↦ by cases h), hj⟩⟩⟩
  let lmComp {X Y Z : LMObj} (α : LMHom X Y) (β : LMHom Y Z) : LMHom X Z :=
    ⟨assocComp α.1 β.1,
      ⟨fun i k hi hik ↦ by
        change β.1.1.1.toFun (α.1.1.1.toFun (some i)) = some k at hik
        cases h1 : α.1.1.1.toFun (some i) with
        | none => rw [h1, β.1.1.1.map_point] at hik; cases hik
        | some j =>
          rw [h1] at hik
          exact β.2.1 j k (α.2.1 i j hi h1) hik,
       fun k hk ↦ by
        obtain ⟨esY, mY, hβ, hesY, hmY⟩ := β.2.2 k hk
        obtain ⟨esX, mX, hα, hesX, hmX⟩ := α.2.2 mY hmY
        refine ⟨esY.flatMap α.1.1.2 ++ esX, mX, ?_, ?_, hmX⟩
        · change (β.1.1.2 k).flatMap α.1.1.2 = _
          rw [hβ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hα,
            List.append_assoc]
        · intro i hi
          rcases List.mem_append.1 hi with h1 | h2
          · obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 h1
            cases hmod : X.2 i with
            | false => rfl
            | true =>
              have hjt := α.2.1 i j hmod ((α.1.2.2 j i).1 hij)
              have hjf := hesY j hj
              rw [hjt] at hjf
              cases hjf
          · exact hesX i h2⟩⟩
  let lmCat : SmallCategory LMObj :=
    { Hom := LMHom
      id := lmId
      comp := @lmComp
      id_comp α := Subtype.ext (assocCat.id_comp α.1)
      comp_id α := Subtype.ext (assocCat.comp_id α.1)
      assoc α β γ := Subtype.ext (assocCat.assoc α.1 β.1 γ.1) }
  let lmToAssoc : @Functor LMObj lmCat FinitePointed.{u} assocCat :=
    { obj X := X.1
      map α := α.1
      map_id _ := rfl
      map_comp _ _ := rfl }
  let assocToLM : @Functor FinitePointed.{u} assocCat LMObj lmCat :=
    { obj S := ⟨S, fun _ ↦ false⟩
      map α := ⟨α, ⟨(fun _ _ h _ ↦ by cases h), (fun _ h ↦ by cases h)⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  let LMNerve : SSet.{u} := @nerve LMObj lmCat
  let lmMap : LMNerve ⟶ FinitePointed.nerve.{u} :=
    @nerveMap LMObj FinitePointed.{u} lmCat FinitePointed.instCategory
      (@CategoryTheory.Functor.comp _ lmCat _ assocCat _ FinitePointed.instCategory
        lmToAssoc assocProj)
  let assocInc : AssocNerve ⟶ LMNerve :=
    @nerveMap FinitePointed.{u} LMObj assocCat lmCat assocToLM
  let FunOver {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let overMap {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let IsCLinear {M N C : SSet.{u}} (p : M ⟶ LMNerve) (q : N ⟶ LMNerve)
      (α : pullback p assocInc ⟶ C) (β : C ⟶ pullback q assocInc) (F : M ⟶ N) : Prop :=
    F ≫ q = p ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ M, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)) ∧
    pullback.fst p assocInc ≫ F = (α ≫ β) ≫ pullback.fst q assocInc
  let restrict {M N : SSet.{u}} (p : M ⟶ LMNerve) (q : N ⟶ LMNerve) :
      FunOver p q ⟶ FunOver (pullback.snd p assocInc) (pullback.snd q assocInc) :=
    (overMappingSpaceHomEquiv (Over.mk (pullback.snd p assocInc))
        (Over.mk (pullback.snd q assocInc)) (FunOver p q)).symm
      ⟨pullback.lift
        ((pullback.fst p assocInc ▷ FunOver p q) ≫
          (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (FunOver p q) (𝟙 (FunOver p q))).val)
        (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd p assocInc)
        (by
          have hprop :=
            (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (FunOver p q) (𝟙 (FunOver p q))).property
          dsimp only [Over.mk_left, Over.mk_hom] at hprop ⊢
          rw [Category.assoc, hprop, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            Category.assoc, pullback.condition, ← Category.assoc]),
        pullback.lift_snd _ _ _⟩
  (∀ (M N C : SSet.{u}) [M.Quasicategory] [N.Quasicategory] [C.Quasicategory]
      (p : M ⟶ LMNerve) (q : N ⟶ LMNerve) (r : C ⟶ AssocNerve)
      (α : pullback p assocInc ⟶ C) (β : C ⟶ pullback q assocInc),
      isOperadCocartesianFibration lmMap p →
      isOperadCocartesianFibration lmMap q →
      isOperadCocartesianFibration assocMap r →
      ∀ (hα : α ≫ r = pullback.snd p assocInc)
        (hβ : β ≫ pullback.snd q assocInc = r),
      SSet.categoricalEquivalences α →
      SSet.categoricalEquivalences β →
      let res := restrict p q
      let βαVert : (FunOver (pullback.snd p assocInc) (pullback.snd q assocInc)) _⦋0⦌ :=
        (overMappingSpaceVertexEquiv (Over.mk (pullback.snd p assocInc))
          (Over.mk (pullback.snd q assocInc))).symm
          (Over.homMk (α ≫ β) (by
            dsimp only [Over.mk_hom]
            rw [Category.assoc, hβ, hα]))
      let FunFixed : SSet.{u} := pullback res (SSet.const (X := (Δ[0] : SSet.{u})) βαVert)
      let LinFun : FunFixed.Subcomplex :=
        fullSubcategory FunFixed fun x ↦
          IsCLinear p q α β
            (overMap ((pullback.fst res (SSet.const (X := (Δ[0] : SSet.{u})) βαVert)).app (op ⦋0⦌)
              (HomotopyCategory.objEquiv x)))
      Nonempty (LinFun : SSet.{u}).Quasicategory ∧
      ∀ F : M ⟶ N,
        IsCLinear p q α β F ↔
          ∃ x : (LinFun : SSet.{u}) _⦋0⦌,
            overMap ((LinFun.ι ≫ pullback.fst res (SSet.const (X := (Δ[0] : SSet.{u})) βαVert)).app (op ⦋0⦌) x) = F) ∧
  (∀ (M : SSet.{u}) [M.Quasicategory] (p : M ⟶ LMNerve),
      isOperadCocartesianFibration lmMap p →
      IsCLinear p p (𝟙 (pullback p assocInc)) (𝟙 (pullback p assocInc)) (𝟙 M)) ∧
  (∀ (M N P C : SSet.{u}) [M.Quasicategory] [N.Quasicategory] [P.Quasicategory] [C.Quasicategory]
      (p : M ⟶ LMNerve) (q : N ⟶ LMNerve) (s : P ⟶ LMNerve) (r : C ⟶ AssocNerve)
      (α : pullback p assocInc ⟶ C) (β : C ⟶ pullback q assocInc)
      (γ : pullback q assocInc ⟶ C) (δ : C ⟶ pullback s assocInc)
      (F : M ⟶ N) (G : N ⟶ P),
      isOperadCocartesianFibration lmMap p →
      isOperadCocartesianFibration lmMap q →
      isOperadCocartesianFibration lmMap s →
      isOperadCocartesianFibration assocMap r →
      ∀ (hα : α ≫ r = pullback.snd p assocInc)
        (hβ : β ≫ pullback.snd q assocInc = r)
        (hγ : γ ≫ r = pullback.snd q assocInc)
        (hδ : δ ≫ pullback.snd s assocInc = r),
      SSet.categoricalEquivalences α →
      SSet.categoricalEquivalences β →
      SSet.categoricalEquivalences γ →
      SSet.categoricalEquivalences δ →
      let vertβγ : (FunOver r r) _⦋0⦌ :=
        (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r)).symm
          (Over.homMk (β ≫ γ) (by dsimp only [Over.mk_hom]; rw [Category.assoc, hγ, hβ]))
      let vertId : (FunOver r r) _⦋0⦌ :=
        (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r)).symm
          (Over.homMk (𝟙 C) (by dsimp only [Over.mk_hom]; exact Category.id_comp r))
      (∃ eInv : Edge vertβγ vertId, IsIso (homMk eInv)) →
      ∀ (hF : IsCLinear p q α β F) (hG : IsCLinear q s γ δ G),
      let vertFG : (FunOver p s) _⦋0⦌ :=
        (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk s)).symm
          (Over.homMk (F ≫ G) (by dsimp only [Over.mk_hom]; rw [Category.assoc, hG.1, hF.1]))
      ∃ (H : M ⟶ P) (hH : IsCLinear p s α δ H),
        let vertH : (FunOver p s) _⦋0⦌ :=
          (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk s)).symm
            (Over.homMk H hH.1)
        ∃ e : Edge vertFG vertH, IsIso (homMk e))

end HASpec
