module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Cones on nerves

Let `t` be an object of a category `D` such that every object has exactly one map to `t`, and such
that only `t` receives a map from `t`. Let `A` be the full subcategory on the other objects. Then
the nerve of `D` is the right cone on the nerve of `A`, with cone point `t`
(`exists_rightConeIso_nerve`). The dual statement is about left cones (`exists_leftConeIso_nerve`).

The reason is that `D` is isomorphic to the join of `A` and the category with one object and one
map. The nerve of a join of categories is the join of the nerves. We also use that a fully faithful
functor which is bijective on objects induces an isomorphism of nerves (`isIso_nerveMap`).
-/

public section

open CategoryTheory HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

variable {A B D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory D]

/-- A fully faithful functor that is bijective on objects induces an isomorphism of nerves. -/
theorem isIso_nerveMap (F : A ⥤ B) [F.Full] [F.Faithful] (hF : Function.Bijective F.obj) :
    IsIso (nerveMap F) := by
  obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 hF
  let G : B ⥤ A :=
    { obj := g
      map f := F.preimage (eqToHom (hg' _) ≫ f ≫ eqToHom (hg' _).symm)
      map_id _ := F.map_injective (by simp)
      map_comp _ _ := F.map_injective (by simp) }
  have h₁ : F ⋙ G = 𝟭 A := CategoryTheory.Functor.ext hg fun _ _ _ ↦
    F.map_injective (by simp [G, eqToHom_map])
  have h₂ : G ⋙ F = 𝟭 B := CategoryTheory.Functor.ext hg' fun _ _ _ ↦ by simp [G]
  refine ⟨nerveMap G, ?_, ?_⟩
  · change nerveMap (F ⋙ G) = _
    rw [h₁]
    rfl
  · change nerveMap (G ⋙ F) = _
    rw [h₂]
    rfl

/-- Let `D` be the union of two full subcategories `A` and `B` without common objects. If there is
exactly one map from every object of `A` to every object of `B`, and no map in the other direction,
then the nerve of `D` is the join of the nerves of `A` and `B`. -/
theorem exists_nerveJoinIso (i : A ⥤ D) (j : B ⥤ D) [i.Full] [i.Faithful] [j.Full] [j.Faithful]
    (h : Function.Bijective (Sum.elim i.obj j.obj))
    (hu : ∀ a b, Nonempty (Unique (i.obj a ⟶ j.obj b))) (he : ∀ a b, IsEmpty (j.obj b ⟶ i.obj a)) :
    ∃ e : simplicialJoin (nerve A) (nerve B) ≅ nerve D,
      simplicialJoinInl _ _ ≫ e.hom = nerveMap i ∧ simplicialJoinInr _ _ ≫ e.hom = nerveMap j := by
  have hs (a b) : Subsingleton (i.obj a ⟶ j.obj b) := (hu a b).some.instSubsingleton
  let G : Join A B ⥤ D := Join.mkFunctor i j
    { app p := (hu p.1 p.2).some.default
      naturality _ _ _ := Subsingleton.elim (α := i.obj _ ⟶ j.obj _) _ _ }
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g hfg
    · obtain ⟨f, rfl⟩ := (Join.inclLeft A B).map_surjective f
      obtain ⟨g, rfl⟩ := (Join.inclLeft A B).map_surjective g
      exact congrArg _ (i.map_injective hfg)
    · exact Subsingleton.elim _ _
    · exact (Join.false_of_right_to_left f).elim
    · obtain ⟨f, rfl⟩ := (Join.inclRight A B).map_surjective f
      obtain ⟨g, rfl⟩ := (Join.inclRight A B).map_surjective g
      exact congrArg _ (j.map_injective hfg)⟩
  have : G.Full := ⟨by
    rintro (a | b) (a' | b') f
    · exact ⟨(Join.inclLeft A B).map (i.preimage f), i.map_preimage f⟩
    · exact ⟨Join.edge a b', Subsingleton.elim (α := i.obj a ⟶ j.obj b') _ _⟩
    · exact ((he a' b).false f).elim
    · exact ⟨(Join.inclRight A B).map (j.preimage f), j.map_preimage f⟩⟩
  have : IsIso (nerveMap G) := by
    refine isIso_nerveMap G ⟨?_, fun d ↦ ?_⟩
    · rintro (a | b) (a' | b') hab
      · exact congrArg _ (Sum.inl_injective (h.1 (a₁ := .inl a) (a₂ := .inl a') hab))
      · exact (Sum.inl_ne_inr (h.1 (a₁ := .inl a) (a₂ := .inr b') hab)).elim
      · exact (Sum.inr_ne_inl (h.1 (a₁ := .inr b) (a₂ := .inl a') hab)).elim
      · exact congrArg _ (Sum.inr_injective (h.1 (a₁ := .inr b) (a₂ := .inr b') hab))
    · obtain ⟨a | b, rfl⟩ := h.2 d
      exacts [⟨.left a, rfl⟩, ⟨.right b, rfl⟩]
  refine ⟨(LeanFormalizations.Quasicategories.nerveJoinIso A B).symm ≪≫ asIso (nerveMap G), ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap G)
      (LeanFormalizations.Quasicategories.nerveJoinIso_inl A B)).trans rfl)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap G)
      (LeanFormalizations.Quasicategories.nerveJoinIso_inr A B)).trans rfl)

/-! ### Cones -/

private abbrev Point : Type u := Discrete PUnit.{u + 1}

private theorem point_hom_ext {X : SSet.{u}} (f g : X ⟶ nerve Point.{u}) : f = g := by
  ext n x

private noncomputable def pointIso : (Δ[0] : SSet.{u}) ≅ nerve Point.{u} where
  hom := SSet.const (nerveVertex ⟨PUnit.unit⟩)
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := point_hom_ext _ _

private theorem pointIso_hom_comp (F : Point.{u} ⥤ D) :
    pointIso.hom ≫ nerveMap F = SSet.const (nerveVertex (F.obj ⟨PUnit.unit⟩)) := by
  rw [pointIso, SSet.const_comp]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

private theorem full_const (t : D) [Subsingleton (t ⟶ t)] :
    ((Functor.const Point.{u}).obj t).Full :=
  ⟨fun _ ↦ ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim (α := t ⟶ t) _ _⟩⟩

private theorem faithful_const (t : D) : ((Functor.const Point.{u}).obj t).Faithful :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩

variable (i : A ⥤ D) [i.Full] [i.Faithful] (hi : Function.Injective i.obj) (t : D)
  (ht : ∀ d, d ≠ t ↔ ∃ a, i.obj a = d)

include hi ht in
/-- Let `t` be an object of `D` such that every object has exactly one map to `t`, and such that
only `t` receives a map from `t`. Then the nerve of `D` is the right cone with cone point `t` on the
nerve of the full subcategory of the other objects. -/
theorem exists_rightConeIso_nerve (hu : ∀ d, Nonempty (Unique (d ⟶ t)))
    (he : ∀ d, (t ⟶ d) → d = t) :
    ∃ e : simplicialJoin (nerve A) Δ[0] ≅ nerve D,
      simplicialJoinInl _ _ ≫ e.hom = nerveMap i ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex t) := by
  have : Subsingleton (t ⟶ t) := (hu t).some.instSubsingleton
  have := full_const t
  have := faithful_const t
  have hne (a) : i.obj a ≠ t := (ht _).2 ⟨a, rfl⟩
  obtain ⟨e, he₁, he₂⟩ := exists_nerveJoinIso i ((Functor.const Point.{u}).obj t)
    ⟨by
      rintro (a | ⟨⟨⟩⟩) (a' | ⟨⟨⟩⟩) h
      · exact congrArg _ (hi h)
      · exact (hne a h).elim
      · exact (hne a' h.symm).elim
      · rfl, fun d ↦ by
      by_cases hd : d = t
      · exact ⟨.inr ⟨PUnit.unit⟩, hd.symm⟩
      · obtain ⟨a, rfl⟩ := (ht d).1 hd
        exact ⟨.inl a, rfl⟩⟩
    (fun a _ ↦ hu (i.obj a)) fun a _ ↦ ⟨fun f ↦ hne a (he _ f)⟩
  refine ⟨simplicialJoinBifunctor.mapIso ((Iso.refl _).prod pointIso) ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, ← Category.assoc]
    refine (congrArg (· ≫ e.hom) (simplicialJoinInl_naturality (𝟙 _) pointIso.hom)).trans ?_
    rw [Category.id_comp, he₁]
  · rw [Iso.trans_hom, ← Category.assoc]
    refine (congrArg (· ≫ e.hom) (simplicialJoinInr_naturality (𝟙 _) pointIso.hom)).trans ?_
    rw [Category.assoc, he₂, pointIso_hom_comp]
    rfl

include hi ht in
/-- Let `t` be an object of `D` such that every object receives exactly one map from `t`, and such
that only `t` has a map to `t`. Then the nerve of `D` is the left cone with cone point `t` on the
nerve of the full subcategory of the other objects. -/
theorem exists_leftConeIso_nerve (hu : ∀ d, Nonempty (Unique (t ⟶ d)))
    (he : ∀ d, (d ⟶ t) → d = t) :
    ∃ e : simplicialJoin Δ[0] (nerve A) ≅ nerve D,
      simplicialJoinInr _ _ ≫ e.hom = nerveMap i ∧
        simplicialJoinInl _ _ ≫ e.hom = SSet.const (nerveVertex t) := by
  have : Subsingleton (t ⟶ t) := (hu t).some.instSubsingleton
  have := full_const t
  have := faithful_const t
  have hne (a) : i.obj a ≠ t := (ht _).2 ⟨a, rfl⟩
  obtain ⟨e, he₁, he₂⟩ := exists_nerveJoinIso ((Functor.const Point.{u}).obj t) i
    ⟨by
      rintro (⟨⟨⟩⟩ | a) (⟨⟨⟩⟩ | a') h
      · rfl
      · exact (hne a' h.symm).elim
      · exact (hne a h).elim
      · exact congrArg _ (hi h), fun d ↦ by
      by_cases hd : d = t
      · exact ⟨.inl ⟨PUnit.unit⟩, hd.symm⟩
      · obtain ⟨a, rfl⟩ := (ht d).1 hd
        exact ⟨.inr a, rfl⟩⟩
    (fun _ a ↦ hu (i.obj a)) fun _ a ↦ ⟨fun f ↦ hne a (he _ f)⟩
  refine ⟨simplicialJoinBifunctor.mapIso (pointIso.prod (Iso.refl _)) ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, ← Category.assoc]
    refine (congrArg (· ≫ e.hom) (simplicialJoinInr_naturality pointIso.hom (𝟙 _))).trans ?_
    rw [Category.id_comp, he₂]
  · rw [Iso.trans_hom, ← Category.assoc]
    refine (congrArg (· ≫ e.hom) (simplicialJoinInl_naturality pointIso.hom (𝟙 _))).trans ?_
    rw [Category.assoc, he₁, pointIso_hom_comp]
    rfl

end HigherAlgebra.Nerve
