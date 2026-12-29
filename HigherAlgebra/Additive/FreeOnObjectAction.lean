module

public import HigherAlgebra.Additive.FreeOnObject

/-!
# The action of a free additive category on an additive category

Let `L` be an additive category that is free on an object `z`, and let `A` be an additive category.
We construct a biadditive functor from `L × A` to `A` for which `z` acts as the identity. It
corresponds to the additive functor from `L` to the endofunctors of `A` that sends `z` to the
identity functor.

Two such functors are isomorphic by a unique isomorphism that is compatible with the action of `z`.
In the same way there is a unique associativity isomorphism that is compatible with the action
of `z`. Both statements follow from the uniqueness of natural transformations between functors of
two variables that are additive in the first variable.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherAlgebra.IsFreeAdditiveOn

variable {L : Type u₁} [Category.{v₁} L] [Preadditive L] [HasFiniteBiproducts L] {z : L}
  (hz : IsFreeAdditiveOn z)

include hz

section TwoVariables

variable {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- Let `F` and `G` be functors of two variables that are additive in the first variable. An
isomorphism between their restrictions to `z` in the first variable extends to a unique isomorphism
between `F` and `G`. -/
theorem existsUnique_iso_of_curry_additive {F G : L × D ⥤ E} (hF : (Functor.curry.obj F).Additive)
    (hG : (Functor.curry.obj G).Additive) (τ : Prod.sectR z D ⋙ F ≅ Prod.sectR z D ⋙ G) :
    ∃! φ : F ≅ G, ∀ d, φ.hom.app (z, d) = τ.hom.app d := by
  let τ' : (Functor.curry.obj F).obj z ≅ (Functor.curry.obj G).obj z :=
    NatIso.ofComponents (fun d => τ.app d) fun f => τ.hom.naturality f
  obtain ⟨ψ, hψ, h⟩ := hz.existsUnique_iso τ'
  refine ⟨Functor.curry.preimageIso ψ, fun d => ?_, fun χ hχ => ?_⟩
  · have h : Functor.curry.map (Functor.curry.preimageIso ψ).hom = ψ.hom :=
      Functor.map_preimage _ _
    exact congrArg (fun ψ => (ψ.app z).app d) h |>.trans (congrArg (·.app d) hψ)
  · have h' : Functor.curry.mapIso χ = ψ := h _ (NatTrans.ext (funext hχ))
    refine Iso.ext (Functor.curry.map_injective ?_)
    exact (congrArg Iso.hom h').trans (Functor.map_preimage _ _).symm

end TwoVariables

/-- If an additive functor `F` with values in a category of functors sends `z` to an additive
functor, then all values of `F` are additive functors. -/
theorem additive_obj {A : Type u₂} [Category.{v₂} A] [Preadditive A] {B : Type u₃}
    [Category.{v₃} B] [Preadditive B] (F : L ⥤ A ⥤ B) [F.Additive] [(F.obj z).Additive] (x : L) :
    (F.obj x).Additive := by
  obtain ⟨n, p, i, h⟩ := hz.exists_sum_eq_id x
  have key {a b : A} (f : a ⟶ b) : (F.obj x).map f =
      ∑ k, (F.map (p k)).app a ≫ (F.obj z).map f ≫ (F.map (i k)).app b := by
    have h' : ∑ k, (F.map (p k)).app b ≫ (F.map (i k)).app b = 𝟙 _ := by
      have h' := congrArg (fun φ => (F.map φ).app b) h
      simpa only [F.map_sum, F.map_comp, F.map_id, NatTrans.app_sum, NatTrans.comp_app,
        NatTrans.id_app] using h'
    rw [← Category.comp_id ((F.obj x).map f), ← h', Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun k _ => NatTrans.naturality_assoc _ _ _
  refine ⟨fun {a b f g} => ?_⟩
  simp only [key, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
    Finset.sum_add_distrib]

section Action

variable {A : Type u₂} [Category.{v₂} A] [Preadditive A]

variable (A) in
/-- A free additive category on `z` acts on every additive category `A` by a biadditive functor for
which `z` acts as the identity. -/
theorem exists_action [HasFiniteBiproducts A] :
    ∃ T : L × A ⥤ A, IsBiadditive T ∧ Nonempty (Prod.sectR z A ⋙ T ≅ 𝟭 A) := by
  have : HasFiniteProducts (A ⥤ A) := ⟨fun _ => inferInstance⟩
  have : HasFiniteBiproducts (A ⥤ A) := .of_hasFiniteProducts
  obtain ⟨F, hF, ⟨e⟩⟩ := hz.exists_functor (𝟭 A)
  have : (F.obj z).Additive := Functor.additive_of_iso e.symm
  have := hz.additive_obj F
  refine ⟨Functor.uncurry.obj F, .of_additive (fun a => ?_) fun x => ?_, ⟨?_⟩⟩
  · refine ⟨fun {x y f g} => ?_⟩
    change (F.map (f + g)).app a ≫ (F.obj y).map (𝟙 a) =
      (F.map f).app a ≫ (F.obj y).map (𝟙 a) + (F.map g).app a ≫ (F.obj y).map (𝟙 a)
    rw [F.map_add, NatTrans.app_add, Preadditive.add_comp]
  · refine ⟨fun {a b f g} => ?_⟩
    change (F.map (𝟙 x)).app a ≫ (F.obj x).map (f + g) =
      (F.map (𝟙 x)).app a ≫ (F.obj x).map f + (F.map (𝟙 x)).app a ≫ (F.obj x).map g
    rw [(F.obj x).map_add, Preadditive.comp_add]
  · refine NatIso.ofComponents (fun a => e.app a) fun {a b} f => ?_
    change ((F.map (𝟙 z)).app a ≫ (F.obj z).map f) ≫ e.hom.app b = e.hom.app a ≫ f
    rw [F.map_id, NatTrans.id_app, Category.id_comp]
    exact e.hom.naturality f

variable {T : L × A ⥤ A} (hT : IsBiadditive T) (r : Prod.sectR z A ⋙ T ≅ 𝟭 A)

include hT

omit [HasFiniteBiproducts L] hz in
/-- Let `z` act as the identity on `A`. If `b` exhibits an object as a finite direct sum of copies
of `z`, then this object sends `a` to the direct sum of as many copies of `a`. -/
theorem nonempty_isColimit_action {J : Type} [Finite J] {b : Bicone fun _ : J => z}
    (hb : b.IsBilimit) (a : A) :
    Nonempty (IsColimit (Cofan.mk (T.obj (b.pt, a))
      fun j => r.inv.app a ≫ map₂ T (b.ι j) (𝟙 a))) := by
  have := hT.additive_sectL a
  have h := (isBilimitOfPreserves (Prod.sectL L a ⋙ T) hb).isColimit
  refine ⟨((IsColimit.precomposeInvEquiv (Discrete.natIso fun _ => r.app a) _).symm h).ofIsoColimit
    (Cofan.ext (Iso.refl _) fun _ => ?_)⟩
  exact Category.comp_id _

/-- An action for which `z` acts as the identity is unique up to a unique isomorphism. -/
theorem existsUnique_action_iso {T' : L × A ⥤ A} (hT' : IsBiadditive T')
    (r' : Prod.sectR z A ⋙ T' ≅ 𝟭 A) :
    ∃! φ : T ≅ T', ∀ a, φ.hom.app (z, a) ≫ r'.hom.app a = r.hom.app a := by
  refine (existsUnique_congr fun φ => forall_congr' fun a => ?_).1
    (hz.existsUnique_iso_of_curry_additive hT.additive_curry hT'.additive_curry (r ≪≫ r'.symm))
  exact (Iso.eq_comp_inv (r'.app a)).trans Iff.rfl

variable {t : L × L ⥤ L} (ht : IsBiadditive t) (rt : Prod.sectR z L ⋙ t ≅ 𝟭 L)

include ht

/-- Let `t` and `T` be the actions of a free additive category on itself and on `A`. There is a
unique associativity isomorphism that is compatible with the action of `z`. -/
theorem exists_associator :
    ∃ α : t.prod (𝟭 A) ⋙ T ≅ prod.associator L L A ⋙ (𝟭 L).prod T ⋙ T,
      ∀ α' : t.prod (𝟭 A) ⋙ T ≅ prod.associator L L A ⋙ (𝟭 L).prod T ⋙ T,
        α' = α ↔ ∀ (x : L) (a : A), α'.hom.app ((z, x), a) ≫ r.hom.app (T.obj (x, a)) =
          map₂ T (rt.hom.app x) (𝟙 a) := by
  let F := prod.inverseAssociator L L A ⋙ t.prod (𝟭 A) ⋙ T
  let G := (𝟭 L).prod T ⋙ T
  have hF : (Functor.curry.obj F).Additive := ⟨fun {_ _ f f'} => NatTrans.ext <| funext fun X =>
    (congrArg (map₂ T · (𝟙 X.2)) (ht.map_add_left f f' (𝟙 X.1))).trans (hT.map_add_left _ _ _)⟩
  have hG : (Functor.curry.obj G).Additive := ⟨fun {_ _ f f'} => NatTrans.ext <| funext fun X =>
    hT.map_add_left f f' (T.map (𝟙 X))⟩
  let τ : Prod.sectR z (L × A) ⋙ F ≅ Prod.sectR z (L × A) ⋙ G :=
    NatIso.ofComponents (fun X => T.mapIso ((rt.app X.1).prod (Iso.refl X.2)) ≪≫
      (r.app (T.obj X)).symm) fun {X Y} f => by
        have h₁ : map₂ T (map₂ t (𝟙 z) f.1) f.2 ≫ map₂ T (rt.hom.app Y.1) (𝟙 Y.2) =
            map₂ T (rt.hom.app X.1) (𝟙 X.2) ≫ T.map f :=
          (map₂_comp T _ _ _ _).trans ((congrArg₂ (map₂ T) (rt.hom.naturality f.1)
            ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)).trans
              (map₂_comp T _ _ _ _).symm)
        have h₂ : r.inv.app (T.obj X) ≫ map₂ T (𝟙 z) (T.map f) = T.map f ≫ r.inv.app (T.obj Y) :=
          (r.inv.naturality (T.map f)).symm
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.inv.app (T.obj Y)) h₁).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans
            (Category.assoc _ _ _).symm)))
  obtain ⟨φ, hφ, h⟩ := hz.existsUnique_iso_of_curry_additive hF hG τ
  have key (α' : t.prod (𝟭 A) ⋙ T ≅ prod.associator L L A ⋙ (𝟭 L).prod T ⋙ T) (X : L × A) :
      α'.hom.app ((z, X.1), X.2) = τ.hom.app X ↔ α'.hom.app ((z, X.1), X.2) ≫ r.hom.app (T.obj X) =
        map₂ T (rt.hom.app X.1) (𝟙 X.2) := Iso.eq_comp_inv (r.app (T.obj X))
  let α : t.prod (𝟭 A) ⋙ T ≅ prod.associator L L A ⋙ (𝟭 L).prod T ⋙ T :=
    NatIso.ofComponents (fun X => φ.app (X.1.1, (X.1.2, X.2))) fun f =>
      φ.hom.naturality (X := (_, (_, _))) (Y := (_, (_, _))) (f.1.1, (f.1.2, f.2))
  refine ⟨α, fun α' => ⟨?_, fun h' => ?_⟩⟩
  · rintro rfl x a
    exact (key α (x, a)).1 (hφ (x, a))
  · let χ : F ≅ G := NatIso.ofComponents (fun X => α'.app ((X.1, X.2.1), X.2.2)) fun f =>
      α'.hom.naturality (X := ((_, _), _)) (Y := ((_, _), _)) ((f.1, f.2.1), f.2.2)
    have hχ : χ = φ := h χ fun X => (key α' X).2 (h' X.1 X.2)
    ext X
    exact congrArg (fun χ : F ≅ G => χ.hom.app (X.1.1, (X.1.2, X.2))) hχ

end Action

end HigherAlgebra.IsFreeAdditiveOn
