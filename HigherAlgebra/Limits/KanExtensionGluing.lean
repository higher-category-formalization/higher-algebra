module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
import HigherAlgebra.Nerve.KanExtensionRestriction
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Gluing of left Kan extensions

Let a category `J` be the union of two full subcategories `A` and `B` with the intersection `I`,
such that every arrow from an object of `B` to an object outside `B` starts in `A`. Let `Y` and `F`
be functors on `A` and `B` with values in a quasicategory which agree on `I`. If `Y` is a left Kan
extension of its restriction to `I`, then `Y` and `F` have a common extension to `J`
(`IsFullInclusion.exists_extension`). Both restrictions are prescribed strictly.

In the proof we first take a left Kan extension `W` of `F` to `J`. The necessary colimits exist,
because they are the values of `Y`. The restriction of `W` to `A` and the functor `Y` are left Kan
extensions of the same functor on `I`. So they are the ends of a cylinder which is constant on `I`.
We extend this cylinder by the constant cylinder on `B`, and then to `J`. The other end is the
functor that we want.

We also show that a functor with the necessary colimits has a left Kan extension
(`IsFullInclusion.exists_isPointwiseLeftKan`), and that a trivial Kan fibration given by restriction
is surjective on functors (`exists_extension_of_trivialKanFibrations`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (lift fst)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-! ### Simplicial sets -/

section

variable {K K' C : SSet.{u}} {R : (K ⟶ C) → Prop} {R' : (K' ⟶ C) → Prop}

private theorem vertex_curry (F : K ⟶ C) (b : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv _ C).symm ((curry (fst K Δ[0] ≫ F)).app _ b) = F := by
  rw [curry_app_vertex, Equiv.symm_apply_apply, CartesianMonoidalCategory.lift_fst_assoc,
    Category.id_comp]

/-- A map with the property `R` as a point of the simplicial set of these maps. -/
private noncomputable def point (F : K ⟶ C) (hF : R F) :
    (Δ[0] : SSet.{u}) ⟶ (functorSubcategory K C R : SSet.{u}) :=
  liftFunctors (curry (fst K Δ[0] ≫ F)) fun b ↦ by rwa [vertex_curry]

private theorem point_restrict (f : K' ⟶ K) (h : ∀ F, R F → R' (f ≫ F)) (F : K ⟶ C) (hF : R F) :
    point F hF ≫ restrictFunctors f h = point (f ≫ F) (h F hF) := by
  rw [← cancel_mono (functorSubcategory K' C R').ι, Category.assoc, restrictFunctors_ι, point,
    point, liftFunctors_ι_assoc, liftFunctors_ι, curry_pre_app,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

/-- If restriction along `f` is a trivial Kan fibration on the maps with the properties `R` and
`R'`, then every map with the property `R'` extends to a map with the property `R`. -/
theorem exists_extension_of_trivialKanFibrations {f : K' ⟶ K} {h : ∀ F, R F → R' (f ≫ F)}
    (ht : trivialKanFibrations (restrictFunctors f h)) (F : K' ⟶ C) (hF : R' F) :
    ∃ G, R G ∧ f ≫ G = F := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have := ht (initial.to (Δ[0] : SSet.{u})) inferInstance
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u})) (restrictFunctors f h)
    (point F hF) := ⟨initial.hom_ext _ _⟩
  let b : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  refine ⟨_, property_of_hom sq.lift b, ?_⟩
  rw [← functionSpaceVertexEquiv_symm_pre, ← NatTrans.comp_app_apply, Category.assoc,
    ← restrictFunctors_ι f h, ← Category.assoc, sq.fac_right, point, liftFunctors_ι, vertex_curry]

/-- If restriction along `f` is a trivial Kan fibration, then two maps with the same restriction are
the ends of a cylinder which is constant on this restriction. -/
private theorem exists_cylinder {f : K' ⟶ K} {h : ∀ F, R F → R' (f ≫ F)}
    (ht : trivialKanFibrations (restrictFunctors f h)) {F G : K ⟶ C} (hF : R F) (hG : R G)
    (e : f ≫ F = f ≫ G) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ C, lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = F ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = G ∧ f ▷ _ ≫ H = fst _ _ ≫ f ≫ F := by
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[0] ⊗ coherentIso.{u} :=
    coprod.desc (lift (𝟙 _) (SSet.const coherentIso.x₀)) (lift (𝟙 _) (SSet.const coherentIso.x₁))
  have hi : Mono i := mono_coprod_desc_const_endpoints _ _ coherentIso_x₀_ne_x₁
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have := ht i hi
  have he : point (f ≫ G) (h G hG) = point (f ≫ F) (h F hF) := by
    rw [← cancel_mono (functorSubcategory K' C R').ι, point, point, liftFunctors_ι, liftFunctors_ι,
      e]
  have sq : CommSq (coprod.desc (point F hF) (point G hG)) i (restrictFunctors f h)
    (fst _ _ ≫ point (f ≫ F) (h F hF)) := ⟨by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, point_restrict,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, point_restrict,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, he]⟩
  have hl (x : (coherentIso.{u}) _⦋0⦌) (E : K ⟶ C) (hE : R E)
      (hx : lift (𝟙 _) (SSet.const x) ≫ sq.lift = point E hE) :
      lift (𝟙 K) (SSet.const x) ≫ uncurry (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        sq.lift ≫ (functorSubcategory K C R).ι) = E := by
    apply (functionSpaceVertexEquiv K C).injective
    rw [← curry_app_vertex, curry_uncurry]
    have hc : (SSet.const x : Δ[0] ⟶ _) ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const x) := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
      exact congrArg (lift · _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hv {T : SSet.{u}} (g : coherentIso.{u} ⟶ T) :
        g.app _ x = yonedaEquiv ((SSet.const x : Δ[0] ⟶ _) ≫ g) := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hv, ← Category.assoc, hc, ← Category.assoc, hx, point, liftFunctors_ι,
      ← Equiv.symm_apply_eq, ← Category.id_comp (curry _), SSet.yonedaEquiv_comp, vertex_curry]
  refine ⟨uncurry (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ sq.lift ≫
    (functorSubcategory K C R).ι), hl _ F hF ?_, hl _ G hG ?_, ?_⟩
  · have := congrArg (coprod.inl ≫ ·) sq.fac_left
    simpa only [i, coprod.inl_desc_assoc, coprod.inl_desc] using this
  · have := congrArg (coprod.inr ≫ ·) sq.fac_left
    simpa only [i, coprod.inr_desc_assoc, coprod.inr_desc] using this
  · rw [← uncurry_pre_app, Category.assoc, Category.assoc, ← restrictFunctors_ι f h,
      sq.fac_right_assoc, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, point,
      liftFunctors_ι, ← curry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- Let `K'` be the pullback of two simplicial subsets `A` and `K` of `L`. Let `W` be a map on `L`
and let `H` be a cylinder on `A` which starts at the restriction of `W` and is constant on `K'`.
Then there is a map on `L` which agrees with the end of `H` on `A` and with `W` on `K`. -/
private theorem exists_of_cylinder {A B I J : SSet.{u}} [C.Quasicategory] {a : A ⟶ J} {b : B ⟶ J}
    {c : I ⟶ A} {e : I ⟶ B} [Mono a] [Mono b] (sq : IsPullback c e a b) (W : J ⟶ C)
    {H : A ⊗ coherentIso.{u} ⟶ C} {Y : A ⟶ C}
    (h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = a ≫ W)
    (h₁ : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = Y)
    (hc : c ▷ _ ≫ H = fst _ _ ≫ c ≫ a ≫ W) :
    ∃ E : J ⟶ C, a ≫ E = Y ∧ b ≫ E = b ≫ W := by
  have po := IsPushout.of_hasPushout c e
  have : Adhesive SSet.{u} := inferInstanceAs (Adhesive (SimplexCategoryᵒᵖ ⥤ Type u))
  have hm : Mono (po.desc a b sq.w) := IsPushout.desc_mono_of_isPullback po sq
  have po' := po.map (tensorRight coherentIso.{u})
  let h : pushout c e ⊗ coherentIso.{u} ⟶ C := po'.desc H (fst _ _ ≫ b ≫ W) (by
    refine hc.trans ?_
    change _ = e ▷ _ ≫ fst _ _ ≫ b ≫ W
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, sq.w_assoc])
  have ha : pushout.inl c e ▷ _ ≫ h = H := po'.inl_desc _ _ _
  have hb : pushout.inr c e ▷ _ ≫ h = fst _ _ ≫ b ≫ W := po'.inr_desc _ _ _
  have ev {S T : SSet.{u}} (x : (coherentIso.{u}) _⦋0⦌) (f : S ⟶ T) (G : T ⊗ coherentIso.{u} ⟶ C) :
      f ≫ lift (𝟙 _) (SSet.const x) ≫ G = lift (𝟙 _) (SSet.const x) ≫ f ▷ _ ≫ G := rfl
  obtain ⟨G, -, hG⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    (po.desc a b sq.w) W h (by
      apply po.hom_ext
      · rw [ev, ha, h₀, po.inl_desc_assoc]
      · rw [ev, hb, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, po.inr_desc_assoc])
  refine ⟨lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ G, ?_, ?_⟩
  · rw [← po.inl_desc a b sq.w, Category.assoc, ev _ (po.desc a b sq.w), hG, ev, ha, h₁]
  · refine (congrArg (· ≫ _) (po.inr_desc a b sq.w)).symm.trans ?_
    rw [Category.assoc, ev _ (po.desc a b sq.w), hG, ev, hb,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

end

/-! ### Functors on ordinary categories -/

variable {A B I J : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory I] [SmallCategory J]
  {a : A ⥤ J} {b : B ⥤ J} {c : I ⥤ A} {e : I ⥤ B} {C : SSet.{u}} [C.Quasicategory]
  {PA PB : ObjectProperty (nerve J).HomotopyCategory}
  {PI : ObjectProperty (nerve A).HomotopyCategory}

/-- If the functor `F` has the necessary colimits, then it has a left Kan extension along `j`. -/
theorem IsFullInclusion.exists_isPointwiseLeftKan (h : IsFullInclusion b PB) (F : nerve B ⟶ C)
    (hF : ∀ d, ¬ objectsOf PB d → HasColimitAt b d PB F) :
    ∃ G, nerveMap b ≫ G = F ∧ IsPointwiseLeftKan PB G := by
  obtain ⟨G, hG, hG'⟩ := exists_extension_of_trivialKanFibrations
    (h.trivialKanFibrations_restrictFunctors (R := fun G ↦ IsPointwiseLeftKan PB G ∧
      nerveMap b ≫ G = F) (R' := fun G ↦ G = F) (fun _ ↦ Iff.rfl) fun _ hG ↦ hG ▸ hF) F rfl
  exact ⟨G, hG', hG.1⟩

/-- Let `I` be the intersection of two full subcategories `A` and `B` of `J`. Let `x` be an object
of `A` such that every arrow from an object of `B` to `x` starts in `A`. If the functor `Y` on `A`
satisfies the condition for a left Kan extension from `I` at `x`, then every functor on `B` which
agrees with `Y` on `I` has the colimit that is necessary for a left Kan extension to `x`. -/
theorem HasColimitAt.of_isColimitDiagram (ha : IsFullInclusion a PA) (hb : IsFullInclusion b PB)
    (hc : IsFullInclusion c PI) (hPI : ∀ x, objectsOf PI x ↔ objectsOf PB (a.obj x))
    (hce : c ⋙ a = e ⋙ b) {x : A} (hx : ∀ y, objectsOf PB y → (y ⟶ a.obj x) → objectsOf PA y)
    {Y : nerve A ⟶ C} {F : nerve B ⟶ C} (hY : nerveMap c ≫ Y = nerveMap e ≫ F)
    (h : IsColimitDiagram (inducedCommaCone PI Y (nerveVertex x))) :
    HasColimitAt b (a.obj x) PB F := by
  have := ha.full; have := ha.faithful; have := hb.full; have := hb.faithful
  have := hc.full; have := hc.faithful
  let η : e ⋙ b ≅ c ⋙ a := eqToIso hce.symm
  let L : CostructuredArrow c x ⥤ CostructuredArrow b (a.obj x) :=
    { obj t := .mk (Y := e.obj t.left) (η.hom.app t.left ≫ a.map t.hom)
      map {t t'} f := CostructuredArrow.homMk (e.map f.left) (by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (η.hom.naturality _)).trans ?_)
        rw [Category.assoc, ← CostructuredArrow.w f, a.map_comp]
        rfl)
      map_id t := CostructuredArrow.hom_ext _ _ (e.map_id _)
      map_comp f g := CostructuredArrow.hom_ext _ _ (e.map_comp _ _) }
  have hL₀ : HasInitialFactorizations PI (𝟭 (CostructuredArrow c x)) := by
    intro y hy f
    obtain ⟨i, rfl⟩ := (hc.property_iff y).1 hy
    refine ⟨.mk f, 𝟙 _, Category.id_comp _, fun t' g' hg' ↦ ?_⟩
    refine ⟨CostructuredArrow.homMk (c.preimage g') ?_, ?_, fun k hk ↦ ?_⟩
    · exact (congrArg (· ≫ _) (c.map_preimage g')).trans hg'
    · exact (Category.id_comp _).trans (c.map_preimage g')
    · refine CostructuredArrow.hom_ext _ _ (c.map_injective ?_)
      exact ((Category.id_comp _).symm.trans hk).trans (c.map_preimage g').symm
  refine ⟨_, _, L, ?_, costructuredCone (𝟭 _) ≫ Y, ?_,
    (isColimitDiagram_inducedCommaCone_iff hc.property hL₀ Y).1 h⟩
  · intro y hy f
    obtain ⟨z, rfl⟩ := (ha.property_iff y).1 (hx y hy f)
    obtain ⟨i, rfl⟩ := (hc.property_iff z).1 ((hPI z).2 hy)
    refine ⟨.mk (Y := i) (a.preimage f), η.inv.app i, ?_, fun t' g' hg' ↦ ?_⟩
    · refine (Iso.inv_hom_id_app_assoc η i _).trans (a.map_preimage f)
    · let k : i ⟶ t'.left := c.preimage (a.preimage (g' ≫ η.hom.app _))
      have hk : a.map (c.map k) = g' ≫ η.hom.app _ := by rw [c.map_preimage, a.map_preimage]
      have hn (l : i ⟶ t'.left) : η.inv.app i ≫ b.map (e.map l) = a.map (c.map l) ≫ η.inv.app _ :=
        (η.inv.naturality l).symm
      refine ⟨CostructuredArrow.homMk k ?_, ?_, fun l hl ↦ ?_⟩
      · apply a.map_injective
        refine (a.map_comp _ _).trans ?_
        rw [hk, Category.assoc]
        exact hg'.trans (a.map_preimage f).symm
      · refine (hn k).trans ?_
        rw [hk, Category.assoc, Iso.hom_inv_id_app]
        exact Category.comp_id _
      · refine CostructuredArrow.hom_ext _ _ (c.map_injective (a.map_injective ?_))
        rw [← cancel_mono (η.inv.app t'.left)]
        refine (hn _).symm.trans (hl.trans ?_)
        change _ = a.map (c.map k) ≫ _
        rw [hk, Category.assoc, Iso.hom_inv_id_app]
        exact (Category.comp_id _).symm
  · rw [← Category.assoc, inl_costructuredCone]
    change nerveMap (CostructuredArrow.proj c x) ≫ nerveMap c ≫ Y =
      nerveMap (CostructuredArrow.proj c x) ≫ nerveMap e ≫ F
    rw [hY]

private theorem isPullback_nerveMap (ha : IsFullInclusion a PA) (hb : IsFullInclusion b PB)
    (hc : IsFullInclusion c PI) (hPI : ∀ x, objectsOf PI x ↔ objectsOf PB (a.obj x))
    (hce : c ⋙ a = e ⋙ b) :
    IsPullback (nerveMap c) (nerveMap e) (nerveMap a) (nerveMap b) := by
  have := ha.faithful; have := hb.faithful; have := hc.full; have := hc.faithful
  have := ReedyStage.mono_nerveMap_of_obj_injective b hb.injective
  have := ReedyStage.mono_nerveMap_of_obj_injective c hc.injective
  have hw : nerveMap c ≫ nerveMap a = nerveMap e ≫ nerveMap b := congrArg nerveMap hce
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, hw, NatTrans.comp_app]
  · exact fun x y h ↦ (mono_iff_injective ((nerveMap c).app n)).1 inferInstance h.1
  · intro (x : ComposableArrows A _) (y : ComposableArrows B _) h
    have hx i : ∃ z, c.obj z = x.obj i := (hc.property_iff _).1 ((hPI _).2 (by
      have : a.obj (x.obj i) = b.obj (y.obj i) :=
        congrArg (fun z : ComposableArrows J _ ↦ z.obj i) h
      rw [this]
      exact hb.property _))
    let z := ReedyStage.liftChainOfFull c x (fun i ↦ (hx i).choose) fun i ↦ (hx i).choose_spec
    refine ⟨z.1, z.2, (mono_iff_injective ((nerveMap b).app n)).1 inferInstance ?_⟩
    exact (ConcreteCategory.congr_hom (congr_app hw n) z.1).symm.trans
      ((congrArg ((nerveMap a).app n) z.2).trans h)

/-- **Gluing of left Kan extensions.** Let `J` be the union of two full subcategories `A` and `B`
with the intersection `I`, such that every arrow from an object of `B` to an object outside `B`
starts in `A`. Let `Y` be a functor on `A` which is a left Kan extension from `I`, and let `F` be a
functor on `B` which agrees with `Y` on `I`. Then `Y` and `F` have a common extension to `J`. -/
theorem IsFullInclusion.exists_extension (ha : IsFullInclusion a PA) (hb : IsFullInclusion b PB)
    (hc : IsFullInclusion c PI) (hPI : ∀ x, objectsOf PI x ↔ objectsOf PB (a.obj x))
    (hce : c ⋙ a = e ⋙ b) (hu : ∀ d, objectsOf PA d ∨ objectsOf PB d)
    (hs : ∀ x y, ¬ objectsOf PB (a.obj x) → objectsOf PB y → (y ⟶ a.obj x) → objectsOf PA y)
    {Y : nerve A ⟶ C} {F : nerve B ⟶ C} (hY : nerveMap c ≫ Y = nerveMap e ≫ F)
    (h : IsPointwiseLeftKan PI Y) :
    ∃ E, nerveMap a ≫ E = Y ∧ nerveMap b ≫ E = F := by
  have := ha.full; have := ha.faithful; have := hb.faithful
  have := ReedyStage.mono_nerveMap_of_obj_injective a ha.injective
  have := ReedyStage.mono_nerveMap_of_obj_injective b hb.injective
  have hw : nerveMap c ≫ nerveMap a = nerveMap e ≫ nerveMap b := congrArg nerveMap hce
  obtain ⟨W, rfl, hW⟩ := hb.exists_isPointwiseLeftKan F fun d hd ↦ by
    obtain ⟨x, rfl⟩ := (ha.property_iff d).1 ((hu d).resolve_right hd)
    exact .of_isColimitDiagram ha hb hc hPI hce (hs x · hd) hY (h _)
  have hW' : IsPointwiseLeftKan PI (nerveMap a ≫ W) := by
    refine (isPointwiseLeftKan_iff_forall _).2 fun x hx ↦ ?_
    refine (isColimitDiagram_inducedCommaCone_comp_iff_of_full (fun z hz ↦ (hPI z).1 hz)
      (fun y hy k ↦ ?_) W).2 (hW _)
    obtain ⟨z, rfl⟩ := (ha.property_iff y).1 (hs x y (fun h ↦ hx ((hPI x).2 h)) hy k)
    exact ⟨z, (hPI z).2 hy, rfl⟩
  have hY' : nerveMap c ≫ nerveMap a ≫ W = nerveMap c ≫ Y := by
    rw [reassoc_of% hw, hY]
  have ht := hc.trivialKanFibrations_restrictFunctors (C := C) (R := fun G ↦
    IsPointwiseLeftKan PI G ∧ nerveMap c ≫ G = nerveMap c ≫ Y) (R' := fun G ↦ G = nerveMap c ≫ Y)
    (fun _ ↦ Iff.rfl) fun G hG x _ ↦ by
      subst hG
      have h₁ : IsFullInclusion (𝟭 A) (⊤ : ObjectProperty (nerve A).HomotopyCategory) :=
        ⟨inferInstance, inferInstance, fun _ _ h ↦ h, fun d ↦ ⟨fun _ ↦ ⟨d, rfl⟩, fun _ ↦ trivial⟩⟩
      exact .of_isColimitDiagram (e := 𝟭 I) (Y := Y) h₁ hc hc (fun _ ↦ Iff.rfl) rfl
        (fun _ _ _ ↦ trivial) rfl (h _)
  obtain ⟨H, h₀, h₁, hH⟩ :=
    exists_cylinder ht (F := nerveMap a ≫ W) (G := Y) ⟨hW', hY'⟩ ⟨h, rfl⟩ hY'
  exact exists_of_cylinder (isPullback_nerveMap ha hb hc hPI hce) W h₀ h₁ hH

end HigherAlgebra.Limits
