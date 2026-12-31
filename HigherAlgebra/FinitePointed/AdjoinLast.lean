module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Operad.InfinityOperad

/-!
# Adjoining an element to a finite pointed set

The functor `adjoinLast` adds one ordinary element to each finite pointed set. A morphism
`f : M ⟶ N` goes to the active morphism that agrees with `f` where `f` is not the basepoint and
sends all other ordinary elements to the new element of `N`. There are two natural transformations
from `adjoinLast`. The first one, `adjoinLastToId`, is inert and goes to the identity functor. It
sends the new element to the basepoint. The second one, `adjoinLastToOne`, is active and goes to the
constant functor with value `⟨1⟩`.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

variable {M N : FinitePointed.{u}}

/-- The value of `adjoinLast.map f` at an ordinary element. -/
@[expose] def adjoinLastFun (f : M ⟶ N) :
    Fin (M.arity + 1) → Fin (N.arity + 1) :=
  Fin.lastCases (Fin.last _) fun i ↦
    (f.toFun (some ⟨i⟩)).elim (Fin.last _) fun y ↦ y.down.castSucc

@[simp]
theorem adjoinLastFun_last (f : M ⟶ N) : adjoinLastFun f (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last ..

@[simp]
theorem adjoinLastFun_castSucc (f : M ⟶ N) (i : Fin M.arity) :
    adjoinLastFun f i.castSucc =
      (f.toFun (some ⟨i⟩)).elim (Fin.last _) fun y ↦ y.down.castSucc :=
  Fin.lastCases_castSucc ..

/-- Adding a new ordinary element to finite pointed sets. The new element of the target receives the
new element of the source and all ordinary elements that `f` sends to the basepoint. -/
@[expose] def adjoinLast : FinitePointed.{u} ⥤ FinitePointed.{u} where
  obj N := .obj (N.arity + 1)
  map {M N} f := ⟨Option.map fun x ↦ ⟨adjoinLastFun f x.down⟩, rfl⟩
  map_id N := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    rcases x with - | ⟨⟨x⟩⟩
    · rfl
    · refine congrArg (fun y ↦ some (ULift.up y)) ?_
      induction x using Fin.lastCases with
      | last => exact adjoinLastFun_last _
      | cast i => exact adjoinLastFun_castSucc _ i
  map_comp {M N L} f g := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    rcases x with - | ⟨⟨x⟩⟩
    · rfl
    · refine congrArg (fun y ↦ some (ULift.up y)) (?_ : _ = adjoinLastFun g (adjoinLastFun f x))
      induction x using Fin.lastCases with
      | last => simp
      | cast i =>
        have h : (f ≫ g).toFun (some ⟨i⟩) = g.toFun (f.toFun (some ⟨i⟩)) := rfl
        rcases hx : f.toFun (some ⟨i⟩) with - | y
        · simp [h, hx, show g.toFun none = none from g.map_point]
        · simp [h, hx]

/-- The value of `adjoinLastToId` at an ordinary element. -/
@[expose] def adjoinLastToIdFun (N : FinitePointed.{u}) :
    Fin (N.arity + 1) → Option (ULift.{u} (Fin N.arity)) :=
  Fin.lastCases none fun i ↦ some ⟨i⟩

@[simp]
theorem adjoinLastToIdFun_last (N : FinitePointed.{u}) : adjoinLastToIdFun N (Fin.last _) = none :=
  Fin.lastCases_last ..

@[simp]
theorem adjoinLastToIdFun_castSucc (N : FinitePointed.{u}) (i : Fin N.arity) :
    adjoinLastToIdFun N i.castSucc = some ⟨i⟩ :=
  Fin.lastCases_castSucc ..

/-- The natural transformation that sends the new element to the basepoint. Its component at `⟨n⟩`
is the map `⟨n + 1⟩ ⟶ ⟨n⟩` that drops the last element. -/
@[expose] def adjoinLastToId : adjoinLast.{u} ⟶ 𝟭 FinitePointed.{u} where
  app N := ⟨fun x ↦ x.bind fun x ↦ adjoinLastToIdFun N x.down, rfl⟩
  naturality M N f := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    rcases x with - | ⟨⟨x⟩⟩
    · exact f.map_point.symm
    · change adjoinLastToIdFun N (adjoinLastFun f x) = f.toFun (adjoinLastToIdFun M x)
      induction x using Fin.lastCases with
      | last => simpa using f.map_point.symm
      | cast i => rcases hx : f.toFun (some ⟨i⟩) with - | y <;> simp [hx]

/-- The morphism `adjoinLastToId` is inert. -/
theorem isInert_adjoinLastToId (N : FinitePointed.{u}) : IsInert (adjoinLastToId.app N) := by
  refine fun i ↦ ⟨some ⟨i.down.castSucc⟩, adjoinLastToIdFun_castSucc N i.down, fun x hx ↦ ?_⟩
  rcases x with - | ⟨⟨x⟩⟩
  · cases hx
  · replace hx : adjoinLastToIdFun N x = some i := hx
    induction x using Fin.lastCases with
    | last => simp at hx
    | cast j =>
      rw [adjoinLastToIdFun_castSucc, Option.some.injEq] at hx
      exact hx ▸ rfl

/-- The composite of `adjoinLastToId` with the projection to `i` is the projection to `i`. -/
theorem adjoinLastToId_app_comp_ρ (N : FinitePointed.{u}) (i : Fin N.arity) :
    adjoinLastToId.app N ≫ ρ N ⟨i⟩ = ρ (adjoinLast.obj N) ⟨i.castSucc⟩ := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · exact (ρ N ⟨i⟩).map_point.trans (ρ (adjoinLast.obj N) ⟨i.castSucc⟩).map_point.symm
  · refine Option.ext fun a ↦ (comp_ρ_toFun_eq_some_iff _ _ _ _).trans ?_
    change adjoinLastToIdFun N x = _ ↔ _
    rw [ρ_toFun]
    induction x using Fin.lastCases with
    | last => simp [adjoinLast, (Fin.castSucc_lt_last i).ne']
    | cast j =>
      obtain ⟨a⟩ := a
      simp [adjoinLast, Subsingleton.elim a 0, ULift.ext_iff]

/-- The morphism `adjoinLast.map f` sends an ordinary element to the new element if and only if the
element is new or `f` sends it to the basepoint. -/
theorem adjoinLast_map_toFun_eq_last_iff (f : M ⟶ N)
    (x : ULift.{u} (Fin (adjoinLast.obj M).arity)) :
    (adjoinLast.map f).toFun (some x) = some ⟨Fin.last N.arity⟩ ↔
      (adjoinLastToId.app M ≫ f).toFun (some x) = none := by
  obtain ⟨x⟩ := x
  have h : (some (ULift.up.{u} (adjoinLastFun f x)) = some ⟨Fin.last N.arity⟩) ↔
      adjoinLastFun f x = Fin.last N.arity := by simp
  refine h.trans (?_ : _ ↔ f.toFun (adjoinLastToIdFun M x) = none)
  induction x using Fin.lastCases with
  | last => simp [show f.toFun none = none from f.map_point]
  | cast i =>
    rcases hx : f.toFun (some ⟨i⟩) with - | y <;> simp [hx, (Fin.castSucc_lt_last _).ne]

/-- The morphism to `⟨1⟩` that sends no ordinary element to the basepoint. -/
@[expose] def adjoinLastToOne :
    adjoinLast.{u} ⟶ (Functor.const FinitePointed.{u}).obj (FinitePointed.obj 1) where
  app N := toOne _
  naturality M N f := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    rcases x with - | ⟨⟨x⟩⟩ <;> rfl

/-- The inclusion of the old elements, which is a section of `adjoinLastToId`. -/
@[expose] def oldElements (N : FinitePointed.{u}) : N ⟶ adjoinLast.obj N :=
  ⟨Option.map fun i ↦ ⟨i.down.castSucc⟩, rfl⟩

theorem oldElements_comp_adjoinLastToId (N : FinitePointed.{u}) :
    oldElements N ≫ adjoinLastToId.app N = 𝟙 N := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · exact adjoinLastToIdFun_castSucc N x

theorem oldElements_comp_adjoinLastToOne (N : FinitePointed.{u}) :
    oldElements N ≫ adjoinLastToOne.app N = toOne N := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩ <;> rfl

/-- The inclusion of the old elements followed by the projection to the new element is zero, so it
factors through `⟨0⟩`. -/
theorem oldElements_comp_ρ_last (N : FinitePointed.{u}) :
    oldElements N ≫ ρ (adjoinLast.obj N) ⟨Fin.last _⟩ =
      (⟨fun _ ↦ none, rfl⟩ : N ⟶ .obj 0) ≫ toOne (.obj 0) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · change (ρ (adjoinLast.obj N) ⟨Fin.last _⟩).toFun (some ⟨x.castSucc⟩) = none
    rw [ρ_toFun]
    simp [adjoinLast, (Fin.castSucc_lt_last x).ne]

end HigherAlgebra.FinitePointed
