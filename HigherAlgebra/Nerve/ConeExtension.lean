module

public import HigherAlgebra.Nerve.SmallNerve
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# Extension of cones along cofinal inclusions

Let `D'` be a category with an object `t` such that every object has exactly one map to `t`, and
such that only `t` receives a map from `t`. Let `D` be the full subcategory of the other objects.
Then a functor from the nerve of `D'` to a quasicategory `C` is the same as a cone on its
restriction to the nerve of `D` (`IsConeInclusion`).

Let `A` be a full subcategory of `D` such that the inclusion has a left adjoint, and let `A'`
consist of `A` and `t`. Then every functor on `D` together with a cone on its restriction to `A`
extends to `D'` (`exists_extension_of_isConeInclusion`). Both restrictions are prescribed strictly.
The reason is that the inclusion of `A` into `D` is right anodyne. So the cones on a functor on `D`
are the objects of a trivial Kan fibration over the cones on its restriction to `A`.
-/

public section

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

/-- The functor `i` is the inclusion of the full subcategory of the objects different from `t`.
Every object has exactly one map to `t`, and only `t` receives a map from `t`. So the target of `i`
is the right cone on its source. -/
structure IsConeInclusion {A D : Type*} [Category* A] [Category* D] (i : A ⥤ D) (t : D) : Prop where
  full : i.Full
  faithful : i.Faithful
  injective : Function.Injective i.obj
  ne_iff : ∀ d, d ≠ t ↔ ∃ a, i.obj a = d
  unique : ∀ d, Nonempty (Unique (d ⟶ t))
  eq_of_hom : ∀ d, (t ⟶ d) → d = t

/-! ### Simplicial sets -/

/-- A cone on `A` and a diagram on `B` with the same restriction to `A` have a common extension. -/
private theorem exists_cone_extension {A B C : SSet.{u}} [C.Quasicategory] (f : A ⟶ B) [Mono f]
    (hf : IsCofinal f) (F : B ⟶ C) (r : simplicialJoin A Δ[0] ⟶ C)
    (hr : simplicialJoinInl _ _ ≫ r = f ≫ F) :
    ∃ q : simplicialJoin B Δ[0] ⟶ C, simplicialJoinInl _ _ ≫ q = F ∧
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 _) ≫ q = r := by
  have h := trivialKanFibrations_simplicialUndercategoryRestrict f
    ((isCofinal_iff_isRightAnodyne_of_mono f).1 hf) F
  let y : Δ[0] ⟶ simplicialUndercategory (f ≫ F) :=
    (simplicialUndercategoryHomEquiv (f ≫ F) Δ[0]).symm ⟨r, hr⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h (initial.to (Δ[0] : SSet.{u})) inferInstance
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u}))
    (simplicialUndercategoryChange (r := f ≫ F) F f (𝟙 C) (by simp)) y := ⟨initial.hom_ext _ _⟩
  have hq := simplicialUndercategoryHomEquiv_change (r := f ≫ F) F f (𝟙 C) (by simp) sq.lift
  rw [sq.fac_right, Equiv.apply_symm_apply, Category.comp_id] at hq
  exact ⟨_, (simplicialUndercategoryHomEquiv F Δ[0] sq.lift).2, hq.symm⟩

/-! ### Categories -/

section

variable {A A' D D' : Type u} [SmallCategory A] [SmallCategory A'] [SmallCategory D]
  [SmallCategory D'] {i : A ⥤ A'} {j : D ⥤ D'} {f : A ⥤ D} {g : A' ⥤ D'} {t : A'}

/-- A map of nerves is determined by its restriction to the base of the cone and by the image of the
cone point, if every object of the target has at most one map to this image. -/
private theorem eq_nerveMap (hi : IsConeInclusion i t) (φ : nerve A' ⟶ nerve D')
    (h : nerveMap i ≫ φ = nerveMap (i ⋙ g))
    (ht : (SSet.const (nerveVertex t) : Δ[0] ⟶ _) ≫ φ = SSet.const (nerveVertex (g.obj t)))
    (hs : ∀ d, Subsingleton (d ⟶ g.obj t)) : φ = nerveMap g := by
  obtain ⟨G, rfl⟩ : ∃ G : A' ⥤ D', nerveMap G = φ :=
    ⟨((nerveFunctor.{u, u}).preimage (X := Cat.of A') (Y := Cat.of D') φ).toFunctor,
      (nerveFunctor.{u, u}).map_preimage (X := Cat.of A') (Y := Cat.of D') φ⟩
  have hG : i ⋙ G = i ⋙ g := congrArg (·.toFunctor)
    ((nerveFunctor.{u, u}).map_injective (X := Cat.of A) (Y := Cat.of D')
      (a₁ := (i ⋙ G).toCatHom) (a₂ := (i ⋙ g).toCatHom) h)
  have ht' : G.obj t = g.obj t := by
    have := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ nerve D' ↦ (SSet.yonedaEquiv k).obj 0) ht
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  have ho (a) : G.obj a = g.obj a := by
    by_cases ha : a = t
    · rw [ha, ht']
    · obtain ⟨a, rfl⟩ := (hi.ne_iff a).1 ha
      exact CategoryTheory.Functor.congr_obj hG a
  have := hi.full
  refine congrArg _ (CategoryTheory.Functor.ext ho fun a b k ↦ ?_)
  by_cases hb : b = t
  · subst hb
    exact Subsingleton.elim (h := by rw [ht']; exact hs _) _ _
  · by_cases ha : a = t
    · subst ha
      exact absurd (hi.eq_of_hom b k) hb
    · obtain ⟨a, rfl⟩ := (hi.ne_iff a).1 ha
      obtain ⟨b, rfl⟩ := (hi.ne_iff b).1 hb
      obtain ⟨k, rfl⟩ := i.map_surjective k
      exact CategoryTheory.Functor.congr_hom hG k

private theorem exists_extension {C : SSet.{u}} [C.Quasicategory] (hi : IsConeInclusion i t)
    (hj : IsConeInclusion j (g.obj t)) (hfg : f ⋙ j = i ⋙ g) [f.Faithful]
    (hinj : Function.Injective f.obj) (hf : IsCofinal (nerveMap f))
    (F : nerve D ⟶ C) (V : nerve A' ⟶ C) (h : nerveMap f ≫ F = nerveMap i ≫ V) :
    ∃ W : nerve D' ⟶ C, nerveMap j ≫ W = F ∧ nerveMap g ≫ W = V := by
  have := hi.full
  have := hi.faithful
  have := hj.full
  have := hj.faithful
  have : Mono (nerveMap f) := ReedyStage.mono_nerveMap_of_obj_injective f hinj
  obtain ⟨a, ha, ha'⟩ := exists_rightConeIso_nerve i hi.injective t hi.ne_iff hi.unique hi.eq_of_hom
  obtain ⟨d, hd, hd'⟩ :=
    exists_rightConeIso_nerve j hj.injective _ hj.ne_iff hj.unique hj.eq_of_hom
  obtain ⟨q, hq, hq'⟩ := exists_cone_extension (nerveMap f) hf F (a.hom ≫ V)
    (by rw [← Category.assoc, ha, h])
  have key : a.inv ≫ simplicialJoinBifunctor.map (nerveMap f ×ₘ 𝟙 _) ≫ d.hom = nerveMap g := by
    refine eq_nerveMap hi _ ?_ ?_ fun x ↦ (hj.unique x).some.instSubsingleton
    · rw [← ha, Category.assoc, a.hom_inv_id_assoc, ← Category.assoc,
        simplicialJoinInl_naturality, Category.assoc, hd]
      exact congrArg nerveMap hfg
    · rw [← ha', Category.assoc, a.hom_inv_id_assoc, ← Category.assoc,
        simplicialJoinInr_naturality, Category.assoc, hd', Category.id_comp]
  refine ⟨d.inv ≫ q, by rw [← hd, Category.assoc, d.hom_inv_id_assoc, hq], ?_⟩
  rw [← key, Category.assoc, Category.assoc, d.hom_inv_id_assoc, hq', a.inv_hom_id_assoc]

end

/-! ### Small categories -/

section

variable {A A' D D' : Type} [SmallCategory A] [SmallCategory A'] [SmallCategory D]
  [SmallCategory D'] {i : A ⥤ A'} {j : D ⥤ D'} {f : A ⥤ D} {g : A' ⥤ D'} {t : A'}

private theorem IsConeInclusion.small (hi : IsConeInclusion i t) :
    IsConeInclusion (smallFunctor.{u} i) (AsSmall.up.obj t) where
  full := by
    have := hi.full
    exact ⟨fun k ↦ ⟨⟨i.preimage (ULift.down k)⟩, ULift.ext (i.map_preimage (ULift.down k))⟩⟩
  faithful := by
    have := hi.faithful
    exact ⟨fun h ↦ ULift.ext (i.map_injective (congrArg ULift.down h))⟩
  injective _ _ h := ULift.ext (hi.injective (congrArg ULift.down h))
  ne_iff d := (not_congr ⟨congrArg ULift.down, ULift.ext⟩).trans ((hi.ne_iff (ULift.down d)).trans
    ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, ULift.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨ULift.down a, congrArg ULift.down ha⟩⟩)
  unique d := (hi.unique (ULift.down d)).map fun h ↦
    { default := ⟨h.default⟩, uniq k := ULift.ext (h.uniq (ULift.down k)) }
  eq_of_hom _ k := ULift.ext (hi.eq_of_hom _ (ULift.down k))

/-- Let `i` and `j` be the inclusions of `A` and `D` into the right cones `A'` and `D'`. Let `f` be
the inclusion of a full subcategory `A` of `D`, and suppose that for every object `d` of `D` there
is an initial arrow from `d` to an object of `A`. Then a functor on `D` and a functor on `A'` with
the same restriction to `A` have a common extension to `D'`. -/
theorem exists_extension_of_isConeInclusion {C : SSet.{u}} [C.Quasicategory]
    (hi : IsConeInclusion i t) (hj : IsConeInclusion j (g.obj t)) (hfg : f ⋙ j = i ⋙ g)
    [f.Faithful] (hinj : Function.Injective f.obj)
    (hf : ∀ d, ∃ (a : A) (η : d ⟶ f.obj a), ∀ (b : A) (η' : d ⟶ f.obj b),
      ∃! k : a ⟶ b, η ≫ f.map k = η')
    (F : smallNerve.{u} D ⟶ C) (V : smallNerve A' ⟶ C)
    (h : smallNerveMap f ≫ F = smallNerveMap i ≫ V) :
    ∃ W : smallNerve D' ⟶ C, smallNerveMap j ≫ W = F ∧ smallNerveMap g ≫ W = V := by
  have : (smallFunctor.{u} f).Faithful :=
    ⟨fun h ↦ ULift.ext (f.map_injective (congrArg ULift.down h))⟩
  refine exists_extension (t := AsSmall.up.obj t) hi.small hj.small
    (congrArg (fun k : A ⥤ D' ↦ smallFunctor.{u} k) hfg)
    (fun _ _ h ↦ ULift.ext (hinj (congrArg ULift.down h)))
    ((isCofinal_nerveMap_iff _).2 fun d ↦ ?_) F V h
  obtain ⟨a, η, hη⟩ := hf (ULift.down d)
  refine isWeaklyContractible_nerve_of_isInitial (c := StructuredArrow.mk
    (Y := (AsSmall.up.obj a : AsSmall.{u} A)) (AsSmall.up.map η))
    (IsInitial.ofUniqueHom (fun x ↦ StructuredArrow.homMk
      (AsSmall.up.map (hη _ (ULift.down x.hom)).choose)
      (ULift.ext (hη _ (ULift.down x.hom)).choose_spec.1)) fun x m ↦ ?_)
  refine StructuredArrow.hom_ext _ _ (ULift.ext ?_)
  exact (hη _ (ULift.down x.hom)).choose_spec.2 _ (congrArg ULift.down (StructuredArrow.w m))

end

end HigherAlgebra.Nerve
