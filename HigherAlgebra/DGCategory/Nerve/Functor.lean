module

public import HigherAlgebra.DGCategory.Elements
public import HigherAlgebra.DGCategory.Nerve.Basic

/-!
# The differential graded nerve as a functor

A differential graded functor `F` acts on the families of a differential graded category. This
action preserves coherent families and commutes with the action of monotone maps. So the
differential graded nerve is a functor from differential graded categories to simplicial sets.
-/

@[expose] public section

open CategoryTheory Finset

universe w₁ w₂ w v u

namespace HigherAlgebra

open DGCategory DGNerve

namespace DGFunctor

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂} {D₁ : DGCategory.{w₁, v} k C₁}
  {D₂ : DGCategory.{w₂, v} k C₂} (F : DGFunctor D₁ D₂) {n : ℕ}

/-- The action of a differential graded functor on families. -/
def mapFamily (x : D₁.Family n) : D₂.Family n :=
  ⟨fun i => F.obj (x.1 i), fun I {_ _ _} h => F.mapHom (x.2 I h)⟩

/-- The coefficients of the image of a family. -/
theorem coeff_mapFamily (x : D₁.Family n) (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) :
    D₂.coeff (F.mapFamily x) I a b m = F.mapHom (D₁.coeff x I a b m) := by
  by_cases h : HasEnds I a b m
  · rw [coeff_of _ h, coeff_of _ h]
    rfl
  · exact (dite_eq_right h).trans
      ((congrArg F.mapHom (dite_eq_right h)).trans (F.mapHom_zero)).symm

/-- The image of a composite, with the convention that a composite is zero if the degrees do not add
up. -/
theorem mapHom_compose {X Y Z : C₁} {p q m : ℤ} (g : (D₁.Map Y Z).X p) (f : (D₁.Map X Y).X q) :
    F.mapHom (D₁.compose m g f) = D₂.compose m (F.mapHom g) (F.mapHom f) := by
  by_cases h : p + q = m
  · rw [compose_of h, compose_of h, mapHom_comp]
  · simp [compose, h]

/-- The image of the boundary of a family is the boundary of the image. -/
theorem mapHom_boundary (x : D₁.Family n) (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) :
    F.mapHom (D₁.boundary x.1 (D₁.coeff x) I a b m) =
      D₂.boundary (F.mapFamily x).1 (D₂.coeff (F.mapFamily x)) I a b m := by
  refine (F.mapHom_sum _ _).trans (sum_congr rfl fun i _ => ?_)
  refine (map_zsmul ((F.map _ _).f _).hom _ _).trans (congrArg _ ?_)
  refine (F.mapHom_sub _ _).trans (congrArg₂ _ (F.coeff_mapFamily x _ _ _ _).symm ?_)
  rw [coeff_mapFamily, coeff_mapFamily]
  exact F.mapHom_compose _ _

/-- The image of a coherent family is coherent. -/
theorem isCoherent_mapFamily {x : D₁.Family n} (hx : D₁.IsCoherent x) :
    D₂.IsCoherent (F.mapFamily x) := by
  refine (isCoherent_iff _).2 fun I a b m h => ?_
  rw [← mapHom_boundary, ← (isCoherent_iff x).1 hx I a b m h, coeff_mapFamily]
  exact (F.mapHom_d _ _).symm

/-- The image of an identity between equal objects. -/
theorem mapHom_castOne {X Y : C₁} {m : ℤ} (h : X = Y ∧ m = 0) :
    F.mapHom (D₁.castOne X Y m h) = D₂.castOne (F.obj X) (F.obj Y) m ⟨congrArg F.obj h.1, h.2⟩ := by
  obtain ⟨rfl, rfl⟩ := h
  exact F.mapHom_one X

/-- The action of functors on families commutes with the action of monotone maps. -/
theorem pullback_mapFamily {m : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : D₁.Family n) :
    D₂.pullback α (F.mapFamily x) = F.mapFamily (D₁.pullback α x) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h
  refine (pullback_snd h).trans (Eq.trans ?_ (congrArg F.mapHom (pullback_snd h)).symm)
  by_cases h₁ : Set.InjOn α J
  · rw [pullbackCoeff_of_injOn α _ h h₁, pullbackCoeff_of_injOn α _ h h₁]
    exact F.coeff_mapFamily _ _ _ _ _
  · by_cases h₂ : α a = α b ∧ q = 0
    · rw [pullbackCoeff_of_eq α _ h h₂.1 h₂.2, pullbackCoeff_of_eq α _ h h₂.1 h₂.2]
      exact (F.mapHom_castOne _).symm
    · rw [pullbackCoeff_eq_zero α _ h₁ h₂, pullbackCoeff_eq_zero α _ h₁ h₂]
      exact F.mapHom_zero.symm

end DGFunctor

namespace DGCat

/-- The differential graded nerve as a functor. -/
noncomputable def nerveFunctor (k : Type u) [CommRing k] : DGCat.{w, v} k ⥤ SSet.{max w v} where
  obj D := D.str.nerve
  map F :=
    { app := fun _ => ↾fun x => ⟨DGFunctor.mapFamily F x.1, DGFunctor.isCoherent_mapFamily F x.2⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (DGFunctor.pullback_mapFamily F f.unop.toOrderHom x.1).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

end DGCat

end HigherAlgebra
