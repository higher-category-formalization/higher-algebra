module

public import HigherAlgebra.ColoredOperad.OperatorsFibers
public import HigherAlgebra.Operad.OfArities
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The operad of a preorder with a chosen element

Let `α` be a preorder and let `a` be an element of `α`. We define a colored operad
`ColoredOperad.ofPointedPreorder a` whose colors are the elements of `α`. There are no operations
with more than one input. There is one operation from `x` to `y` if `x ≤ y`, and there is one
operation without inputs with output `y` if `a ≤ y`. So `a` plays the role of a unit object.

Forgetting the colors gives a functor from the category of operators to that of the operad with one
operation in each of the arities `0` and `1` (`PointedPreorder.forget`). Every morphism has a
strongly coCartesian lift for this functor (`PointedPreorder.exists_isStronglyCocartesian_forget`):
the colors of the target are the colors of the preimages, or `a` where there is no preimage.

If `a ≤ b`, then an operation for `b` is also an operation for `a`. This gives a functor
`PointedPreorder.changePoint` between the categories of operators. It is the identity on objects.
A diagram of operators for `a` comes from a unique diagram for `b` if its morphisms lie over
isomorphisms of finite pointed sets (`PointedPreorder.exists_comp_changePoint_eq`,
`PointedPreorder.comp_changePoint_injective`).
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor (IsStronglyCocartesian)

universe u

namespace HigherAlgebra.ColoredOperad

variable {α : Type u} [Preorder α]

/-- The condition for an operation with inputs `X` and output `Y`: there is at most one input, each
input is at most `Y`, and `a` is at most `Y` if there is no input. -/
structure IsPointedLE (a : α) {I : Type u} (X : I → α) (Y : α) : Prop where
  /-- There is at most one input. -/
  card_le_one : Nat.card I ≤ 1
  /-- Each input is at most `Y`. -/
  le (i : I) : X i ≤ Y
  /-- If there is no input, then `a` is at most `Y`. -/
  le_of_isEmpty : IsEmpty I → a ≤ Y

/-- The operations of the operad of a preorder with a chosen element. -/
abbrev PointedPreorderMul (a : α) (I : Type u) [Finite I] (X : I → α) (Y : α) : Type u :=
  ULift.{u} (PLift (IsPointedLE a X Y))

/-- The condition is closed under composition of operations. -/
theorem IsPointedLE.comp {a : α} {I J : Type u} [Finite J] {F : J → Type u}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → α} {W : ∀ j, F j → α} {Y : J → α} {Z : α}
    (hW : ∀ j x, W j x = X (e ⟨j, x⟩)) (hF : ∀ j, IsPointedLE a (W j) (Y j))
    (hJ : IsPointedLE a Y Z) : IsPointedLE a X Z where
  card_le_one := IsOperadicArity.le_one.card_of_sigma_equiv e (fun j ↦ (hF j).card_le_one)
    hJ.card_le_one
  le i := by
    obtain ⟨⟨j, x⟩, rfl⟩ := e.surjective i
    exact (hW j x) ▸ ((hF j).le x).trans (hJ.le j)
  le_of_isEmpty hI := by
    rcases isEmpty_or_nonempty J with h | ⟨⟨j⟩⟩
    · exact hJ.le_of_isEmpty h
    · exact ((hF j).le_of_isEmpty ⟨fun x ↦ hI.false (e ⟨j, x⟩)⟩).trans (hJ.le j)

/-- The colored operad of a preorder with the chosen element `a`. -/
def ofPointedPreorder (a : α) : ColoredOperad α (PointedPreorderMul a) where
  one X := ⟨⟨by simp, fun _ ↦ le_rfl, fun h ↦ h.elim ⟨⟩⟩⟩
  comp e _ _ _ _ hW φ ψ := ⟨⟨.comp e hW (fun j ↦ (φ j).down.down) ψ.down.down⟩⟩
  comp_one _ := rfl
  one_comp _ := rfl
  assoc _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- If there is at most one operation with given inputs and output, then a morphism of the category
of operators is determined by the map of finite pointed sets. -/
theorem Operators.hom_ext_of_subsingleton {O : Type u}
    {Mul : ∀ (I : Type u) [Finite I], (I → O) → O → Type u} {C : ColoredOperad O Mul}
    [∀ (I : Type u) [Finite I] (X : I → O) (Y : O), Subsingleton (Mul I X Y)]
    {A B : C.Operators} {f g : A ⟶ B} (h : f.1 = g.1) : f = g := by
  obtain ⟨f, φ⟩ := f
  obtain ⟨g, ψ⟩ := g
  obtain rfl : f = g := h
  exact congrArg (Sigma.mk f) (funext fun _ ↦ Subsingleton.elim _ _)

namespace PointedPreorder

variable (a b : α)

/-- The category of operators of the operad of a preorder with a chosen element. -/
abbrev Operators : Type u :=
  (ofPointedPreorder a).Operators

/-- The category of operators of the operad with one operation in the arities `0` and `1`. -/
abbrev PointedOperators : Type u :=
  (ofArities.{u, u, u} IsOperadicArity.le_one).Operators

/-- The functor that forgets the colors. -/
noncomputable def forget : Operators a ⥤ PointedOperators.{u} where
  obj A := ⟨A.1, fun _ ↦ ⟨⟩⟩
  map f := ⟨f.1, fun j ↦ ⟨⟨(f.2 j).down.down.card_le_one⟩⟩⟩

variable {a b}

/-! ### CoCartesian morphisms -/

/-- Let `φ : A ⟶ B` be a morphism such that the color at each `j` is the least element that is
at least the colors of the preimages of `j`, and at least `a` if `j` has no preimage. Then `φ` is
strongly coCartesian over the operators without colors. -/
theorem isStronglyCocartesian_forget {A B : Operators a} (φ : A ⟶ B)
    (h : ∀ j c, IsPointedLE a (fun i : FinitePointed.Fiber φ.1 j ↦ A.2 i.1) c → B.2 j ≤ c) :
    IsStronglyCocartesian (forget a) ((forget a).map φ) φ where
  universal_property' {C} g ψ _ := by
    have hψ : φ.1 ≫ g.1 = ψ.1 := congrArg Sigma.fst
      (IsHomLift.eq_of_isHomLift (forget a) ((forget a).map φ ≫ g) ψ)
    have hc (k : ULift.{u} (Fin C.1.arity)) :
        IsPointedLE a (fun j : FinitePointed.Fiber g.1 k ↦ B.2 j.1) (C.2 k) := by
      have hk := (ψ.2 k).down.down
      have key (i : FinitePointed.Fiber (φ.1 ≫ g.1) k) : A.2 i.1 ≤ C.2 k :=
        hk.le ⟨i.1, by rw [← hψ]; exact i.2⟩
      have key' (hi : IsEmpty (FinitePointed.Fiber (φ.1 ≫ g.1) k)) : a ≤ C.2 k :=
        hk.le_of_isEmpty (by rwa [← hψ])
      have hg : Nat.card (FinitePointed.Fiber g.1 k) ≤ 1 := (g.2 k).down.down
      have hs : Subsingleton (FinitePointed.Fiber g.1 k) := Finite.card_le_one_iff_subsingleton.1 hg
      refine ⟨hg, fun j ↦ h j.1 _ ⟨(φ.2 j.1).down.down.card_le_one, fun i ↦ ?_, fun hi ↦ ?_⟩,
        fun hj ↦ ?_⟩
      · exact key ⟨i.1, (congrArg g.1.toFun i.2).trans j.2⟩
      · refine key' ⟨fun i ↦ ?_⟩
        obtain ⟨⟨j', i'⟩, -⟩ := (FinitePointed.sigmaFiberComp φ.1 g.1 k).surjective i
        exact hi.false (hs.elim j' j ▸ i')
      · refine key' ⟨fun i ↦ ?_⟩
        obtain ⟨⟨j', -⟩, -⟩ := (FinitePointed.sigmaFiberComp φ.1 g.1 k).surjective i
        exact hj.false j'
    let χ : B ⟶ C := ⟨g.1, fun k ↦ ⟨⟨hc k⟩⟩⟩
    have hχ : (forget a).map χ = g := Operators.hom_ext_of_subsingleton rfl
    refine ⟨χ, ⟨hχ ▸ IsHomLift.map (p := forget a) χ, Operators.hom_ext_of_subsingleton hψ⟩,
      fun χ' ⟨_, _⟩ ↦ Operators.hom_ext_of_subsingleton ?_⟩
    exact (congrArg Sigma.fst (IsHomLift.eq_of_isHomLift (forget a) g χ')).symm

/-- Every morphism from the image of an object has a strongly coCartesian lift. -/
theorem exists_isStronglyCocartesian_forget (A : Operators a) {N : PointedOperators.{u}}
    (f : (forget a).obj A ⟶ N) :
    ∃ (B : Operators a) (φ : A ⟶ B), IsStronglyCocartesian (forget a) f φ := by
  classical
  let Y (j : ULift.{u} (Fin N.1.arity)) : α :=
    if h : Nonempty (FinitePointed.Fiber f.1 j) then A.2 h.some.1 else a
  have hs (j) : Subsingleton (FinitePointed.Fiber f.1 j) :=
    Finite.card_le_one_iff_subsingleton.1 (f.2 j).down.down
  have hY (j) (i : FinitePointed.Fiber f.1 j) : Y j = A.2 i.1 := by
    have h : Nonempty (FinitePointed.Fiber f.1 j) := ⟨i⟩
    simp only [Y, dite_eq_left h, Subsingleton.elim h.some i]
  have hY' (j) (h : IsEmpty (FinitePointed.Fiber f.1 j)) : Y j = a :=
    dite_eq_right (not_nonempty_iff.2 h)
  let φ : A ⟶ (⟨N.1, Y⟩ : Operators a) :=
    ⟨f.1, fun j ↦ ⟨⟨(f.2 j).down.down, fun i ↦ (hY j i).ge, fun h ↦ (hY' j h).ge⟩⟩⟩
  have hφ := isStronglyCocartesian_forget φ fun j c hc ↦ by
    rcases isEmpty_or_nonempty (FinitePointed.Fiber f.1 j) with h | ⟨⟨i⟩⟩
    · exact (hY' j h).le.trans (hc.le_of_isEmpty h)
    · exact (hY j i).le.trans (hc.le i)
  exact ⟨_, φ, hφ⟩

/-! ### Change of the chosen element -/

/-- If `a ≤ b`, then an operation for the chosen element `b` is an operation for `a`. The functor
is the identity on objects. -/
noncomputable def changePoint (h : a ≤ b) : Operators b ⥤ Operators a where
  obj A := ⟨A.1, A.2⟩
  map f := ⟨f.1, fun j ↦ ⟨⟨(f.2 j).down.down.card_le_one, (f.2 j).down.down.le,
    fun hj ↦ h.trans ((f.2 j).down.down.le_of_isEmpty hj)⟩⟩⟩

/-- Diagrams of operators for `b` agree if the corresponding diagrams for `a` agree. -/
theorem comp_changePoint_injective (h : a ≤ b) {J : Type*} [Category* J] {G G' : J ⥤ Operators b}
    (e : G ⋙ changePoint h = G' ⋙ changePoint h) : G = G' := by
  have ho : G.obj = G'.obj := congrArg (fun K : J ⥤ Operators a ↦ K.obj) e
  obtain ⟨o, m, h₁, h₂⟩ := G
  obtain ⟨o', m', h₁', h₂'⟩ := G'
  obtain rfl : o = o' := ho
  have hm : @m = @m' := by
    funext i j f
    have := Functor.congr_hom e f
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at this
    exact Operators.hom_ext_of_subsingleton (congrArg Sigma.fst this :)
  subst hm
  rfl

/-- A morphism over an isomorphism of finite pointed sets has no component without inputs. -/
private theorem not_isEmpty_fiber {A B : Operators a} {f : A ⟶ B} (hf : IsIso f.1)
    (j : ULift.{u} (Fin B.1.arity)) : ¬IsEmpty (FinitePointed.Fiber f.1 j) := by
  intro hj
  obtain ⟨g, -, hg⟩ := hf.out
  have h₁ : f.1.toFun (g.toFun (some j)) = some j :=
    congrArg (fun k : B.1 ⟶ B.1 ↦ k.toFun (some j)) hg
  cases h₂ : g.toFun (some j) with
  | none => rw [h₂, f.1.map_point] at h₁; cases h₁
  | some i => exact hj.elim ⟨i, h₂ ▸ h₁⟩

/-- A diagram of operators for `a` lifts to a diagram of operators for `b` if its morphisms lie over
isomorphisms of finite pointed sets. -/
theorem exists_comp_changePoint_eq (h : a ≤ b) {J : Type*} [Category* J] (G : J ⥤ Operators a)
    (hG : ∀ {i j : J} (f : i ⟶ j), IsIso (G.map f).1) :
    ∃ G' : J ⥤ Operators b, G' ⋙ changePoint h = G :=
  ⟨{ obj i := ⟨(G.obj i).1, (G.obj i).2⟩
     map f := ⟨(G.map f).1, fun j ↦ ⟨⟨((G.map f).2 j).down.down.card_le_one,
      ((G.map f).2 j).down.down.le, fun hj ↦ absurd hj (not_isEmpty_fiber (hG f) j)⟩⟩⟩
     map_id i := Operators.hom_ext_of_subsingleton (congrArg Sigma.fst (G.map_id i) :)
     map_comp f g := Operators.hom_ext_of_subsingleton (congrArg Sigma.fst (G.map_comp f g) :) },
    rfl⟩

end PointedPreorder

end HigherAlgebra.ColoredOperad
