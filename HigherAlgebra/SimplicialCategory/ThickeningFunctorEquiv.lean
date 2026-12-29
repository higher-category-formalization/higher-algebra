module

public import HigherAlgebra.SimplicialCategory.ThickeningPaths

/-!
# Simplicial functors on the simplicial thickening of a finite linear order

Let `J` be a finite linear order and `C` a simplicial category. A simplicial functor from the
simplicial thickening of `J` to `C` is the same as a family of objects `X a` together with maps from
the nerves of the partially ordered sets `EndpointSets a b` to the mapping spaces from `X a` to
`X b`. These maps have to respect the identities and the composition. For `J = Fin (n + 1)` this
describes the simplices of the homotopy coherent nerve.
-/

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open scoped Simplicial

universe w v

namespace HigherAlgebra.SimplicialCategory

variable {J : Type v} [LinearOrder J] [Finite J] {C : Type w} [EnrichedCategory SSet.{v} C]

/-- Objects `X a` for the elements of `J` and maps from the nerves of the partially ordered sets
`EndpointSets a b` to the mapping spaces of `C`. -/
abbrev ThickeningData (J : Type v) [LinearOrder J] (C : Type w) [EnrichedCategory SSet.{v} C] :
    Type (max w v) :=
  Σ X : J → C, ∀ a b : J, nerve (EndpointSets a b) ⟶ (X a ⟶[SSet.{v}] X b)

/-- The maps respect the identities and the composition. -/
def ThickeningData.IsFunctorial (x : ThickeningData J C) : Prop :=
  (∀ (a : J) (m : ℕ) (z : (𝟙_ SSet.{v}) _⦋m⦌),
    (x.2 a a).app (op ⦋m⦌) ((homIsoNerve a a).hom.app (op ⦋m⦌)
      ((eId SSet.{v} (mk a)).app (op ⦋m⦌) z)) = (eId SSet.{v} (x.1 a)).app (op ⦋m⦌) z) ∧
  ∀ (a b c : J) (m : ℕ) (s : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (t : (mk b ⟶[SSet.{v}] mk c) _⦋m⦌),
    (x.2 a c).app (op ⦋m⦌) ((homIsoNerve a c).hom.app (op ⦋m⦌)
      ((eComp SSet.{v} (mk a) (mk b) (mk c)).app (op ⦋m⦌) (s, t))) =
        (eComp SSet.{v} (x.1 a) (x.1 b) (x.1 c)).app (op ⦋m⦌)
          ((x.2 a b).app (op ⦋m⦌) ((homIsoNerve a b).hom.app (op ⦋m⦌) s),
            (x.2 b c).app (op ⦋m⦌) ((homIsoNerve b c).hom.app (op ⦋m⦌) t))

variable (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)

/-- The objects and the maps of a simplicial functor. -/
noncomputable def thickeningData : ThickeningData J C :=
  ⟨fun a => F.obj (mk a), fun a b => (homIsoNerve a b).inv ≫ F.map (mk a) (mk b)⟩

private theorem thickeningData_app {a b : J} {m : ℕ} (s : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) :
    ((thickeningData F).2 a b).app (op ⦋m⦌) ((homIsoNerve a b).hom.app (op ⦋m⦌) s) =
      (F.map (mk a) (mk b)).app (op ⦋m⦌) s :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app ((homIsoNerve a b).hom_inv_id_assoc (F.map (mk a) (mk b))) (op ⦋m⦌)) s

private theorem isFunctorial_thickeningData : (thickeningData F).IsFunctorial := by
  refine ⟨fun a m z => ?_, fun a b c m s t => ?_⟩
  · rw [thickeningData_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (mk a)) (op ⦋m⦌)) z
  · rw [thickeningData_app, thickeningData_app, thickeningData_app]
    let z : ((mk a ⟶[SSet.{v}] mk b) ⊗ (mk b ⟶[SSet.{v}] mk c)) _⦋m⦌ := (s, t)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_comp (mk a) (mk b) (mk c)) (op ⦋m⦌)) z

/-- The simplicial functor of a family of maps that respect the identities and the composition. -/
noncomputable def ThickeningData.IsFunctorial.toFunctor {x : ThickeningData J C}
    (h : x.IsFunctorial) : EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj a := x.1 a.as
  map a b := (homIsoNerve a.as b.as).hom ≫ x.2 a.as b.as
  map_id a := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact h.1 a.as Δ.unop.len z
  map_comp a b c := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact h.2 a.as b.as c.as Δ.unop.len z.1 z.2

/-- Simplicial functors on the simplicial thickening of `J` are the same as families of maps that
respect the identities and the composition. -/
noncomputable def thickeningFunctorEquiv :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C ≃
      {x : ThickeningData J C // x.IsFunctorial} where
  toFun F := ⟨thickeningData F, by exact isFunctorial_thickeningData F⟩
  invFun x := x.2.toFunctor
  left_inv F := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
    exact (Category.comp_id _).trans ((homIsoNerve a.as b.as).hom_inv_id_assoc _)
  right_inv x := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    funext a b
    exact (homIsoNerve a b).inv_hom_id_assoc _

/-- The maps of the composite of a simplicial functor with the simplicial functor of a monotone map
`α`. They are the maps of the given functor after taking images under `α`. -/
theorem thickeningData_functor_comp {K : Type v} [LinearOrder K] [Finite K] (α : K →o J) :
    thickeningData (EnrichedFunctor.comp SSet.{v} (functor α) F) =
      ⟨fun a => F.obj (mk (α a)), fun a b =>
        nerveMap (Monotone.functor (f := fun S : EndpointSets a b =>
          (⟨S.1.image α, by
            simpa using ⟨α.monotone.map_isLeast S.2.1, α.monotone.map_isGreatest S.2.2⟩⟩ :
              EndpointSets (α a) (α b))) fun _ _ h => Finset.image_subset_image h) ≫
          (thickeningData F).2 (α a) (α b)⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext a b
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ F.map (mk (α a)) (mk (α b))) ?_
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine pathSets_injective (a := α a) (b := α b) (m := Δ.unop.len)
    (funext fun r => Finset.coe_injective ?_)
  refine (coe_pathSets _ r).trans (Eq.trans ?_ (coe_pathSets _ r).symm)
  exact Finset.coe_image.symm

end HigherAlgebra.SimplicialCategory
