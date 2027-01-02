module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import HigherAlgebra.Monoidal.InternalHomComposition

/-!
# Enriched functors given by a formula on internal homs

Let `V` be a closed monoidal category, and let `U : A ⟶ V` and `W : B ⟶ V` be enriched functors
(`Realization`). Let `F` be a map from the objects of `A` to the objects of `B` with morphisms
`β a : W (F a) ⟶ U a`. Let `k a b` be maps from the morphism objects of `A` to those of `B`. We say
that `k` satisfies the formula for `β` if the following two maps from `a ⟶[V] b` to the internal hom
of `W (F a)` and `U b` agree.

* Apply `k a b` and `W`, and compose with `β b`.
* Apply `U`, and compose with `β a`.

So `k a b` sends `f` to a morphism `f'` such that `W f' ≫ β b = β a ≫ U f`. If composition with
`β b` is a monomorphism on the morphism objects `F a ⟶[V] F b`, then the formula determines `k`, and
`k` is compatible with identities and composition (`eId_comp_of_formula`, `eComp_comp_of_formula`).

The formulas for two such families give a formula for their composite (`formula_comp`). If `F` is a
map from the objects of `A` to themselves, and the `β a` come from morphisms `e a : F a ⟶ a` of `A`,
then these morphisms form an enriched natural transformation (`naturality_of_formula`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe v u u₁ u₂ u₃

namespace HigherAlgebra.InternalHom

/-- A realization of an enriched category `A` by objects and internal homs of `V`. It is an enriched
functor from `A` to `V`, where `V` is enriched in itself by its internal homs. -/
abbrev Realization (V : Type u) [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
    (A : Type u₁) [EnrichedCategory V A] :=
  @EnrichedFunctor V _ _ A _ V (enrichedCategorySelf V)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
  (U : Realization V A) (W : Realization V B)

/-- Composition with the morphism of `B` given by `e` is composition with its image under `W`. -/
theorem tensorHom_comp_eComp_map {b b' b'' : B} {P : V} (g : P ⟶ (b ⟶[V] b'))
    (e : 𝟙_ V ⟶ (b' ⟶[V] b'')) {f : W.obj b' ⟶ W.obj b''} (he : e ≫ W.map b' b'' = curry' f) :
    (g ⊗ₘ e) ≫ eComp V b b' b'' ≫ W.map b b'' =
      (ρ_ P).hom ≫ g ≫ W.map b b' ≫ (ihom (W.obj b)).map f := by
  rw [W.map_comp, tensorHom_comp_tensorHom_assoc, he, tensorHom_def, Category.assoc]
  refine (congrArg (_ ≫ ·) (whiskerLeft_curry'_comp (X := W.obj b) f)).trans ?_
  exact (rightUnitor_naturality_assoc _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Composition with the morphism of `B` given by `e` is composition with its image under `W`. -/
theorem tensorHom_comp_eComp_map' {b b' b'' : B} {P : V} (e : 𝟙_ V ⟶ (b ⟶[V] b'))
    (g : P ⟶ (b' ⟶[V] b'')) {f : W.obj b ⟶ W.obj b'} (he : e ≫ W.map b b' = curry' f) :
    (e ⊗ₘ g) ≫ eComp V b b' b'' ≫ W.map b b'' =
      (λ_ P).hom ≫ g ≫ W.map b' b'' ≫ (pre f).app (W.obj b'') := by
  rw [W.map_comp, tensorHom_comp_tensorHom_assoc, he, tensorHom_def', Category.assoc]
  refine (congrArg (_ ≫ ·) (curry'_whiskerRight_comp (Z := W.obj b'') f)).trans ?_
  exact (leftUnitor_naturality_assoc _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

section Formula

variable {F : A → B} (β : ∀ a, W.obj (F a) ⟶ U.obj a) (k : ∀ a b : A, (a ⟶[V] b) ⟶ (F a ⟶[V] F b))
  (hk : ∀ a b : A, k a b ≫ W.map (F a) (F b) ≫ (ihom (W.obj (F a))).map (β b) =
    U.map a b ≫ (pre (β a)).app (U.obj b))

include hk

/-- Maps of morphism objects that satisfy the formula preserve identities. -/
theorem eId_comp_of_formula (a : A)
    [Mono (W.map (F a) (F a) ≫ (ihom (W.obj (F a))).map (β a))] :
    eId V a ≫ k a a = eId V (F a) := by
  rw [← cancel_mono (W.map (F a) (F a) ≫ (ihom (W.obj (F a))).map (β a)), Category.assoc, hk,
    reassoc_of% U.map_id, reassoc_of% W.map_id]
  exact id_comp_pre_app _

/-- Maps of morphism objects that satisfy the formula are compatible with composition. -/
theorem eComp_comp_of_formula (a b c : A)
    [Mono (W.map (F a) (F c) ≫ (ihom (W.obj (F a))).map (β c))] :
    eComp V a b c ≫ k a c = (k a b ⊗ₘ k b c) ≫ eComp V (F a) (F b) (F c) := by
  rw [← cancel_mono (W.map (F a) (F c) ≫ (ihom (W.obj (F a))).map (β c)), Category.assoc, hk,
    reassoc_of% U.map_comp, Category.assoc, reassoc_of% W.map_comp, tensorHom_comp_tensorHom_assoc]
  refine (Category.assoc _ _ _).symm.trans ((tensorHom_comp_pre_app _ _ _).trans ?_)
  rw [← hk a b, ← Category.assoc]
  refine (ihom_map_tensorHom_comp _ _ _).trans ?_
  rw [← hk b c, ← Category.assoc]
  exact (tensorHom_comp_ihom_map _ _ _).symm.trans (Category.assoc _ _ _)

/-- The composite of two families of maps that satisfy formulas satisfies the composite formula. -/
theorem formula_comp {C : Type u₃} [EnrichedCategory V C] (T : Realization V C) {G : B → C}
    (γ : ∀ b, T.obj (G b) ⟶ W.obj b) (l : ∀ a b : B, (a ⟶[V] b) ⟶ (G a ⟶[V] G b))
    (hl : ∀ a b : B, l a b ≫ T.map (G a) (G b) ≫ (ihom (T.obj (G a))).map (γ b) =
      W.map a b ≫ (pre (γ a)).app (W.obj b)) (a b : A) :
    (k a b ≫ l (F a) (F b)) ≫ T.map (G (F a)) (G (F b)) ≫
        (ihom (T.obj (G (F a)))).map (γ (F b) ≫ β b) =
      U.map a b ≫ (pre (γ (F a) ≫ β a)).app (U.obj b) := by
  have h := congrArg (fun t ↦ k a b ≫ t ≫ (ihom (T.obj (G (F a)))).map (β b)) (hl (F a) (F b))
  simp only [Category.assoc, ← Functor.map_comp] at h ⊢
  rw [h, ← (pre (γ (F a))).naturality, reassoc_of% hk a b, pre_map]
  rfl

end Formula

/-- Let `k` satisfy the formula for a map `F` from the objects of `A` to themselves. If the
morphisms `β a` are the images of morphisms `F a ⟶ a` of `A`, then these morphisms are natural. -/
theorem naturality_of_formula {F : A → A} (β : ∀ a, U.obj (F a) ⟶ U.obj a)
    (k : ∀ a b : A, (a ⟶[V] b) ⟶ (F a ⟶[V] F b))
    (hk : ∀ a b : A, k a b ≫ U.map (F a) (F b) ≫ (ihom (U.obj (F a))).map (β b) =
      U.map a b ≫ (pre (β a)).app (U.obj b))
    (e : ∀ a : A, 𝟙_ V ⟶ (F a ⟶[V] a)) (he : ∀ a, e a ≫ U.map (F a) a = curry' (β a)) (a b : A)
    [Mono (U.map (F a) b)] :
    (λ_ (a ⟶[V] b)).hom ≫ (ρ_ _).inv ≫ (k a b ⊗ₘ e b) ≫ eComp V (F a) (F b) b =
      (e a ⊗ₘ 𝟙 _) ≫ eComp V (F a) a b := by
  rw [← cancel_mono (U.map (F a) b)]
  simp only [Category.assoc]
  rw [tensorHom_comp_eComp_map U _ _ (he b), tensorHom_comp_eComp_map' U _ _ (he a), hk,
    Iso.inv_hom_id_assoc, Category.id_comp]

end HigherAlgebra.InternalHom
