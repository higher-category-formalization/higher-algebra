module

public import HigherAlgebra.Nerve.ArrowValues
public import HigherAlgebra.Nerve.SmallKanExtensions
public import HigherAlgebra.Limits.KanExtensionGluing
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherAlgebra.Limits.FiniteColimitsOfRealizations

/-!
# Left Kan extensions whose values are coproducts

Let `J` be a small category and let `P` be a property of its objects. Let `a i : x i ⟶ d` be a
family of arrows from objects with the property `P`. Suppose that every arrow to `d` from an object
with the property `P` factors through exactly one `a i`, and in exactly one way. Then the arrows
`a i` are a final discrete subcategory of the category of all arrows to `d` from objects with the
property `P`. So a functor on the nerve of `J` is a left Kan extension at `d` only if its value at
`d` is the coproduct of the values at the objects `x i`
(`IsLeftKanAt.nonempty_isColimit_cofan`). The injections are the values at the arrows `a i`.

For the proof we restrict the functor to the cone on the discrete category of the indices `i`. In
this category there is at most one arrow between two objects, so an edge of its nerve is known from
its ends. This identifies the legs of the colimit cone.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Quasicategories (Represents)
open HigherAlgebra.Limits (HasColimitAt)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.PointwiseKanExtension
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {J : Type} [SmallCategory J] {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty J}
  {I : Type} {x : I → J} {d : J} {a : ∀ i, x i ⟶ d}

/-- Every arrow to `d` from an object with the property `P` factors through exactly one of the
arrows `a i : x i ⟶ d`, and in exactly one way. The objects `x i` have the property `P`. -/
structure IsUniversalFamily (P : ObjectProperty J) (a : ∀ i, x i ⟶ d) : Prop where
  /-- The objects `x i` have the property `P`. -/
  property (i : I) : P (x i)
  /-- The factorization. -/
  exists_fac {y : J} (hy : P y) (f : y ⟶ d) : ∃ (i : I) (g : y ⟶ x i), g ≫ a i = f
  /-- The factorization is unique. -/
  unique {y : J} (hy : P y) {i i' : I} (g : y ⟶ x i) (g' : y ⟶ x i') (h : g ≫ a i = g' ≫ a i') :
    ∃ e : i = i', g ≫ eqToHom (congrArg x e) = g'

/-! ### The cone on a discrete category -/

section Cone

variable (I) in
/-- The discrete category on `I` with a terminal object. -/
private abbrev Cone : Type := WithTerminal (Discrete I)

private abbrev leg (i : I) : (.of (Discrete.mk i) : Cone I) ⟶ .star := WithTerminal.homFrom
    (Discrete.mk i)

variable (I) in
/-- The objects different from the cone point. -/
private abbrev isBase : ObjectProperty (Cone I) := fun z ↦ z ≠ .star

private theorem subsingleton_hom (z z' : Cone I) : Subsingleton (z ⟶ z') := by
  cases z <;> cases z'
  exacts [inferInstanceAs (Subsingleton (Discrete.mk _ ⟶ _)),
    inferInstanceAs (Subsingleton PUnit), inferInstanceAs (Subsingleton PEmpty),
    inferInstanceAs (Subsingleton PUnit)]

private theorem small_ext {z z' : AsSmall.{u} (Cone I)} (f g : z ⟶ z') : f = g :=
  ULift.ext ((subsingleton_hom _ _).elim f.down g.down)

variable (I) in
/-- The arrows to the cone point. -/
private abbrev legs : Discrete (ULift.{u} I) ⥤
    CostructuredArrow (smallFunctor.{u} (WithTerminal.incl (C := Discrete I)))
      (AsSmall.up.obj .star) :=
  Discrete.functor fun i ↦ CostructuredArrow.mk
    (S := smallFunctor.{u} (WithTerminal.incl (C := Discrete I)))
    (Y := AsSmall.up.obj (.mk i.down)) (AsSmall.up.map (leg i.down))

private theorem hasInitialFactorizations_legs :
    HasInitialFactorizations (smallProperty (isBase I)) (legs.{u} I) := by
  rintro ⟨z⟩ hz f
  cases z with
  | star => exact absurd rfl hz
  | of i =>
    refine ⟨⟨⟨i.as⟩⟩, 𝟙 _, small_ext _ _, fun ⟨⟨i'⟩⟩ g _ ↦ ?_⟩
    obtain rfl : i.as = i' := Discrete.eq_of_hom (show i ⟶ ⟨i'⟩ from g.down)
    exact ⟨𝟙 _, small_ext _ _, fun k _ ↦ Subsingleton.elim _ _⟩

private theorem edge_eq_of_obj {E : Type u} [SmallCategory E] {x y : E} (h : ∀ f g : x ⟶ y, f = g)
    (c : ComposableArrows E 1) (h₀ : c.obj 0 = x) (h₁ : c.obj 1 = y) (f : x ⟶ y) :
    c = ComposableArrows.mk₁ f := by
  obtain ⟨x', y', g, rfl⟩ := ComposableArrows.mk₁_surjective c
  obtain rfl : x' = x := h₀
  obtain rfl : y' = y := h₁
  exact congrArg _ (h _ _)

omit [C.Quasicategory] in
/-- The legs of the cone on the discrete category are the arrows to the cone point. -/
private theorem edge_legs (G : smallNerve.{u} (Cone I) ⟶ C) (i : ULift.{u} I) :
    (colimitConeLeg (costructuredCone (legs.{u} I) ≫ G) (discreteVertex i)).edge =
      ((nerve.edgeMk (AsSmall.up.map (leg i.down))).map G).edge := by
  let e := colimitConeLeg (costructuredCone (legs.{u} I)) (discreteVertex i)
  have h : e.edge = (nerve.edgeMk (AsSmall.up.map (leg i.down))).edge := by
    refine edge_eq_of_obj small_ext _ ?_ ?_ _
    · refine (congrArg (fun z ↦ z.obj 0) e.src_eq).trans ?_
      exact congrArg (fun g : _ ⟶ smallNerve.{u} (Cone I) ↦ (g.app _ (discreteVertex i)).obj 0)
        (inl_costructuredCone (legs.{u} I))
    · refine (congrArg (fun z ↦ z.obj 0) e.tgt_eq).trans ?_
      exact congrArg (fun g : _ ⟶ smallNerve.{u} (Cone I) ↦ (SSet.yonedaEquiv g).obj 0)
        (inr_costructuredCone (legs.{u} I))
  refine Eq.trans ?_ (congrArg (G.app (op ⦋1⦌)) h)
  rw [colimitConeLeg_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

end Cone

/-! ### The restriction to the cone -/

/-- The family `a` as a functor on the cone on the discrete category. -/
private abbrev coneFunctor (a : ∀ i, x i ⟶ d) : Cone I ⥤ J :=
  WithTerminal.lift (Discrete.functor x) (fun i ↦ a i.as) fun i i' f ↦ by
    obtain ⟨i⟩ := i
    obtain ⟨i'⟩ := i'
    obtain rfl : i = i' := Discrete.eq_of_hom f
    exact (congrArg (· ≫ a i) ((Discrete.functor x).map_id _)).trans (Category.id_comp _)

private theorem isLeftKanAt_coneFunctor_iff (ha : IsUniversalFamily P a)
    (F : smallNerve.{u} J ⟶ C) :
    IsLeftKanAt (isBase I) (smallNerveMap (coneFunctor a) ≫ F) .star ↔ IsLeftKanAt P F d := by
  refine isLeftKanAt_comp_iff (r := coneFunctor a) (P := P) (e := .star) (fun z hz ↦ ?_)
    (fun y hy f ↦ ?_) F
  · cases z with
    | star => exact absurd rfl hz
    | of i => exact ha.property i.as
  · obtain ⟨i, g, hg⟩ := ha.exists_fac hy f
    refine ⟨.of ⟨i⟩, by simp, g, leg i, hg, fun z' hz' g' k' h' ↦ ?_⟩
    cases z' with
    | star => exact absurd rfl hz'
    | of i' =>
      obtain ⟨i'⟩ := i'
      obtain ⟨e, h⟩ := ha.unique hy g g' (hg.trans h'.symm)
      obtain rfl : i = i' := e
      exact ⟨𝟙 _, ⟨(congrArg (g ≫ ·) ((coneFunctor a).map_id _)).trans h,
        (subsingleton_hom _ _).elim _ _⟩,
        fun _ _ ↦ (subsingleton_hom _ _).elim _ _⟩

private theorem isColimit_of_edges {K : Type u}
    {q : simplicialJoin (nerve (Discrete K)) (Δ[0] : SSet.{u}) ⟶ C} (hq : IsColimitDiagram q)
    {x : K → C _⦋0⦌} {y : C _⦋0⦌}
    (hx : ∀ i, (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i) = x i)
    (hy : colimitConeApex q = y) (l : ∀ i, Edge (x i) y)
    (hl : ∀ i, (l i).edge = (colimitConeLeg q (discreteVertex i)).edge) :
    Nonempty (IsColimit (Cofan.mk (f := fun i ↦ mk (x i)) (mk y) fun i ↦ homMk (l i))) := by
  obtain rfl := funext hx
  subst hy
  obtain rfl : l = fun i ↦ colimitConeLeg q (discreteVertex i) := funext fun i ↦ Edge.ext (hl i)
  exact IsCoproductDiagram.nonempty_isColimit_cofan hq

/-- Let `a i : x i ⟶ d` be a universal family of arrows from objects with the property `P`. If `F`
is a left Kan extension from `P` at `d`, then `F d` is the coproduct of the objects `F (x i)` in the
homotopy category, and the injections are the values of `F` at the arrows `a i`. -/
theorem IsLeftKanAt.nonempty_isColimit_cofan [Nonempty I] {F : smallNerve.{u} J ⟶ C}
    (hF : IsLeftKanAt P F d) (ha : IsUniversalFamily P a) {X : I → C _⦋0⦌} {Y : C _⦋0⦌}
    (l : ∀ i, mk (X i) ⟶ mk Y) (hl : ∀ i, IsValue F (a i) (l i)) :
    Nonempty (IsColimit (Cofan.mk (mk Y) l)) := by
  let G := smallNerveMap (coneFunctor a) ≫ F
  have hc : IsColimitDiagram (costructuredCone (legs.{u} I) ≫ G) :=
    (isColimitDiagram_inducedCommaCone_iff (P := smallProperty (isBase I))
      (j := smallFunctor.{u} (WithTerminal.incl (C := Discrete I)))
      (fun z ↦ (nofun : WithTerminal.of (AsSmall.down.obj z) ≠ .star))
      hasInitialFactorizations_legs G).1 ((isLeftKanAt_coneFunctor_iff ha F).2 hF)
  have hX : (fun i ↦ F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (x i)))) = X :=
    funext fun i ↦ (hl i).ends_eq.1
  have hY : F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj d)) = Y :=
    (hl (Classical.arbitrary I)).ends_eq.2
  subst hX hY
  let e (i : ULift.{u} I) := (nerve.edgeMk (AsSmall.up.map (a i.down))).map F
  have he (i : ULift.{u} I) : (e i).edge =
      (colimitConeLeg (costructuredCone (legs.{u} I) ≫ G) (discreteVertex i)).edge := by
    refine Eq.trans ?_ (edge_legs G i).symm
    exact congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain rfl : l = fun i ↦ homMk (e ⟨i⟩) := funext fun i ↦ (hl i).unique
    ⟨e ⟨i⟩, SSet.yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)), rfl⟩
  obtain ⟨h⟩ := isColimit_of_edges hc
    (fun i ↦ (colimitConeLeg _ _).src_eq.symm.trans
      ((congrArg (C.δ 1) (he i)).symm.trans (e i).src_eq))
    ((colimitConeLeg _ (discreteVertex ⟨Classical.arbitrary I⟩)).tgt_eq.symm.trans
      ((congrArg (C.δ 0) (he _)).symm.trans (e _).tgt_eq)) e he
  exact ⟨Cofan.IsColimit.mk _ (fun t ↦ Cofan.IsColimit.desc h fun i ↦ t.inj i.down)
    (fun t i ↦ Cofan.IsColimit.fac h _ ⟨i⟩) fun t m hm ↦ Cofan.IsColimit.hom_ext h _ _ fun i ↦
      (hm i.down).trans
        (Cofan.IsColimit.fac h (fun i : ULift.{u} I ↦ t.inj i.down) i).symm⟩

/-! ### Existence -/

omit [C.Quasicategory] in
/-- Let `C` have finite colimits, and let `a i : b (x i) ⟶ d` be a finite universal family of
arrows. Then the colimit exists which gives the value at `d` of a left Kan extension along `b`. -/
theorem IsUniversalFamily.hasColimitAt {E : Type} [SmallCategory E] [Finite I] {b : E ⥤ J}
    {x : I → E} {a : ∀ i, b.obj (x i) ⟶ d} (ha : IsUniversalFamily P a)
    (hC : AdmitsFiniteColimits C) (F : smallNerve.{u} E ⟶ C) :
    HasColimitAt (smallFunctor.{u} b) (AsSmall.up.obj d) (smallProperty P) F := by
  let L : Discrete (ULift.{u} I) ⥤ CostructuredArrow (smallFunctor.{u} b) (AsSmall.up.obj d) :=
    Discrete.functor fun i ↦ CostructuredArrow.mk (S := smallFunctor.{u} b)
      (Y := AsSmall.up.obj (x i.down)) (AsSmall.up.map (a i.down))
  refine ⟨_, _, L, ?_, hC _ _⟩
  rintro ⟨y⟩ hy ⟨f⟩
  obtain ⟨i, g, hg⟩ := ha.exists_fac hy f
  refine ⟨⟨⟨i⟩⟩, ⟨g⟩, ULift.ext hg, ?_⟩
  rintro ⟨⟨i'⟩⟩ ⟨g'⟩ hg'
  obtain ⟨e, h⟩ := ha.unique hy g g' (hg.trans (congrArg ULift.down hg').symm)
  obtain rfl : i = i' := e
  refine ⟨𝟙 _, ULift.ext ?_, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact (congrArg (g ≫ ·) (b.map_id _)).trans h

end HigherAlgebra.Nerve
