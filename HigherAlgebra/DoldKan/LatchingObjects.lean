module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
public import HigherAlgebra.Nerve.SmallNerve
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Nerve.KanExtensionRestriction
import HigherAlgebra.Nerve.SmallKanExtensions
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.FinitePosetAttachment
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Latching objects

Let `X` be a simplicial object of a quasicategory `C`. We consider the category of all surjections
`[n] ⟶ [m]`. Its opposite has a functor to the opposite of the simplex category, and `X` gives a
diagram on it. The `n`-th latching object of `X` is the colimit of the restriction of this diagram
to the surjections with `m < n`. It has a map to `X n`.

We describe this map by a functor `Λ` on all surjections. `IsLatchingObject X n Λ a` says that `Λ`
is a left Kan extension from the surjections with `m < n`, and that `a` is the component at the
identity of a transformation from `Λ` to the diagram of `X` which is constant on the surjections
with `m < n`. So the latching object is the value of `Λ` at the identity. It exists if `C` is stable
(`IsStable.exists_isLatchingObject`), because the surjections form a finite partially ordered set
(`SurjectionPoset`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (mk)
open SimplicialObject.Splitting (IndexSet)
open scoped Simplicial

universe u

namespace HigherAlgebra.DoldKan

/-! ### Definitions -/

/-- The property of an arrow from `[n]` in the simplex category to be surjective. -/
abbrev surjections (n : ℕ) : ObjectProperty (Under ⦋n⦌) := fun f ↦
  Function.Surjective f.hom.toOrderHom

/-- The functor that sends a surjection from `[n]` to its target. -/
abbrev surjectionTarget (n : ℕ) : (surjections n).FullSubcategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  ((surjections n).ι ⋙ Under.forget _).op

/-- The identity of `[n]` as a surjection. -/
abbrev identitySurjection (n : ℕ) : (surjections n).FullSubcategoryᵒᵖ :=
  op ⟨Under.mk (𝟙 ⦋n⦌), Function.surjective_id⟩

/-- The surjections from `[n]` to a smaller simplex. -/
abbrev properSurjections (n : ℕ) : ObjectProperty (surjections n).FullSubcategoryᵒᵖ := fun f ↦
  ((surjectionTarget n).obj f).unop.len < n

variable {C : SSet.{u}} [C.Quasicategory]

/-- The functor `Λ` on the surjections from `[n]` is a left Kan extension from the proper
surjections. The map `a` is the component at the identity of a transformation from `Λ` to the
diagram of `X` that is constant on the proper surjections. So `a` is the map from the `n`-th
latching object of `X` to `X n`. -/
@[expose] def IsLatchingObject (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) (n : ℕ)
    (Λ : smallNerve.{u} (surjections n).FullSubcategoryᵒᵖ ⟶ C) {x y : C _⦋0⦌} (a : mk x ⟶ mk y) :
    Prop :=
  IsPointwiseLeftKan (smallProperty (properSurjections n)) Λ ∧
    ∃ α : SSet.Homotopy Λ (smallNerveMap (surjectionTarget n) ≫ X),
      smallNerveMap (properSurjections n).ι ▷ Δ[1] ≫ α.h =
        fst _ _ ≫ smallNerveMap (properSurjections n).ι ≫ Λ ∧
      Represents (lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj (identitySurjection n))))
        (𝟙 _) ≫ α.h) a

/-! ### The partially ordered set of surjections -/

/-- The surjections from `[n]` as a partially ordered set. The smaller elements are the surjections
to larger simplices, so the identity is the least element. -/
abbrev SurjectionPoset (n : ℕ) : Type u := ULift.{u} (IndexSet (op ⦋n⦌))

namespace SurjectionPoset

variable {n : ℕ}

instance : Finite (SurjectionPoset.{u} n) := inferInstanceAs (Finite (ULift (IndexSet (op ⦋n⦌))))

/-- `p ≤ q` if `q` factors through `p`. -/
instance : PartialOrder (SurjectionPoset.{u} n) where
  le p q := ∃ g : p.down.1.unop ⟶ q.down.1.unop, p.down.e ≫ g = q.down.e
  le_refl p := ⟨𝟙 _, Category.comp_id _⟩
  le_trans p q r := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g ≫ h, by rw [← Category.assoc, hg, hh]⟩
  le_antisymm := by
    rintro ⟨⟨⟨a⟩, e, he⟩⟩ ⟨⟨⟨b⟩, e', he'⟩⟩ ⟨g, hg⟩ ⟨h, hh⟩
    change e ≫ g = e' at hg
    change e' ≫ h = e at hh
    have : Epi g := epi_of_epi_fac hg
    have : Epi h := epi_of_epi_fac hh
    obtain rfl : a = b := SimplexCategory.ext
      (le_antisymm (SimplexCategory.len_le_of_epi h) (SimplexCategory.len_le_of_epi g))
    obtain rfl := SimplexCategory.eq_id_of_epi g
    obtain rfl : e = e' := (Category.comp_id _).symm.trans hg
    rfl

/-- `p ≤ q` if and only if `q` factors through `p`. -/
theorem le_iff {p q : SurjectionPoset.{u} n} :
    p ≤ q ↔ ∃ g : p.down.1.unop ⟶ q.down.1.unop, p.down.e ≫ g = q.down.e := Iff.rfl

/-- The identity of `[n]` is the least element. -/
instance : OrderBot (SurjectionPoset.{u} n) where
  bot := ⟨IndexSet.id _⟩
  bot_le p := ⟨p.down.e, Category.id_comp _⟩

/-- An element is not the identity if and only if its target is smaller. -/
theorem bot_lt_iff {p : SurjectionPoset.{u} n} : ⊥ < p ↔ p.down.1.unop.len < n := by
  have h : p = ⊥ ↔ n ≤ p.down.1.unop.len :=
    ULift.ext_iff.trans (IndexSet.eqId_iff_len_le p.down)
  rw [bot_lt_iff_ne_bot, ne_eq, h, not_le]

/-- The surjection given by an element of the partially ordered set. -/
@[expose] def surjection (p : SurjectionPoset.{u} n) : (surjections n).FullSubcategory :=
  ⟨Under.mk p.down.e, SimplexCategory.epi_iff_surjective.1 p.down.2.2⟩

/-- Two maps between the same surjections are equal. -/
theorem _root_.HigherAlgebra.DoldKan.surjections_hom_ext {a b : (surjections n).FullSubcategory}
    (f g : a ⟶ b) : f = g := by
  have := SimplexCategory.epi_iff_surjective.2 a.property
  refine ObjectProperty.hom_ext _ (Under.UnderMorphism.ext ?_)
  rw [← cancel_epi a.obj.hom]
  exact (Under.w f.hom).trans (Under.w g.hom).symm

instance (a b : (surjections n).FullSubcategoryᵒᵖ) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ ↦ Quiver.Hom.unop_inj (surjections_hom_ext _ _)⟩

instance (a b : AsSmall.{u} (surjections n).FullSubcategoryᵒᵖ) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift _))

variable (n) in
/-- The functor from the opposite of the partially ordered set to the opposite of the category of
surjections. It is an isomorphism of categories. -/
@[expose] noncomputable def toSurjections :
    (SurjectionPoset.{u} n)ᵒᵖ ⥤ AsSmall.{u} (surjections n).FullSubcategoryᵒᵖ where
  obj p := AsSmall.up.obj (op p.unop.surjection)
  map f := AsSmall.up.map (Quiver.Hom.op (ObjectProperty.homMk
    (Under.homMk (leOfHom f.unop).choose (leOfHom f.unop).choose_spec)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

instance : (toSurjections.{u} n).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩

instance : (toSurjections.{u} n).Full where
  map_surjective f := ⟨Quiver.Hom.op (homOfLE ⟨f.down.unop.hom.right, Under.w f.down.unop.hom⟩),
    Subsingleton.elim _ _⟩

/-- Every surjection comes from an element of the partially ordered set. -/
theorem toSurjections_obj_surjective : Function.Surjective (toSurjections.{u} n).obj := by
  rintro ⟨⟨⟨⟨⟨⟩⟩, a, f⟩, hf⟩⟩
  exact ⟨op ⟨op a, f, SimplexCategory.epi_iff_surjective.2 hf⟩, rfl⟩

/-- An element of the partially ordered set is not the identity if and only if its image is a proper
surjection. -/
theorem objectsOf_toSurjections_obj_iff (p : (SurjectionPoset.{u} n)ᵒᵖ) :
    objectsOf (smallProperty (properSurjections n)) ((toSurjections n).obj p) ↔ ⊥ < p.unop :=
  bot_lt_iff.symm

/-- A functor on the surjections is a left Kan extension from the proper surjections if and only if
the diagram on the partially ordered set has its colimit at the identity. -/
theorem isColimitDiagram_posetCocone_iff (n : ℕ)
    (Λ : smallNerve.{u} (surjections n).FullSubcategoryᵒᵖ ⟶ C) :
    IsColimitDiagram (posetCocone (⊥ < ·) ⊥ ≫ nerveMap (toSurjections.{u} n) ≫ Λ) ↔
      IsPointwiseLeftKan (smallProperty (properSurjections n)) Λ := by
  rw [← isColimitDiagram_inducedCommaCone_iff_posetCocone]
  refine (isColimitDiagram_inducedCommaCone_comp_iff_of_full
    (fun z ↦ (objectsOf_toSurjections_obj_iff z).2) (fun y hy _ ↦ ?_) Λ).trans
      ⟨fun h ↦ (isPointwiseLeftKan_iff_forall _).2 fun x hx ↦ ?_, fun h ↦ h _⟩
  · obtain ⟨x, rfl⟩ := toSurjections_obj_surjective y
    exact ⟨x, (objectsOf_toSurjections_obj_iff x).1 hy, rfl⟩
  · obtain ⟨⟨x⟩, rfl⟩ := toSurjections_obj_surjective x
    obtain rfl : x = ⊥ := not_bot_lt_iff.1 ((objectsOf_toSurjections_obj_iff _).not.1 hx)
    exact h

/-- The colimit that gives the latching object exists in a stable quasicategory. -/
private theorem hasColimitAt (hC : IsStable C) (x : AsSmall.{u} (surjections n).FullSubcategoryᵒᵖ)
    (hx : ¬ objectsOf (smallProperty (properSurjections n)) x)
    (F : smallNerve.{u} (properSurjections n).FullSubcategory ⟶ C) :
    HasColimitAt (smallFunctor (properSurjections n).ι) x (smallProperty (properSurjections n))
      F := by
  obtain ⟨⟨x⟩, rfl⟩ := toSurjections_obj_surjective x
  obtain rfl : x = ⊥ := not_bot_lt_iff.1 ((objectsOf_toSurjections_obj_iff _).not.1 hx)
  let T := {p : SurjectionPoset.{u} n // ⊥ < p}ᵒᵈ
  let L : T ⥤ CostructuredArrow (smallFunctor (properSurjections n).ι)
      ((toSurjections n).obj (op ⊥)) :=
    { obj p := .mk (Y := AsSmall.up.obj ⟨op (OrderDual.ofDual p).1.surjection,
          bot_lt_iff.1 (OrderDual.ofDual p).2⟩)
        ((toSurjections n).map (homOfLE (bot_le (a := (OrderDual.ofDual p).1))).op)
      map {p q} f := CostructuredArrow.homMk (AsSmall.up.map (ObjectProperty.homMk
        ((toSurjections n).map (X := op (OrderDual.ofDual p).1) (Y := op (OrderDual.ofDual q).1)
          (homOfLE (leOfHom f)).op).down)) (Subsingleton.elim _ _)
      map_id _ := CostructuredArrow.hom_ext _ _
        (ULift.ext (ObjectProperty.hom_ext _
          (Subsingleton.elim (α := (_ : (surjections n).FullSubcategoryᵒᵖ) ⟶ _) _ _)))
      map_comp _ _ := CostructuredArrow.hom_ext _ _
        (ULift.ext (ObjectProperty.hom_ext _
          (Subsingleton.elim (α := (_ : (surjections n).FullSubcategoryᵒᵖ) ⟶ _) _ _))) }
  have : Finite T := inferInstanceAs (Finite {p : SurjectionPoset.{u} n // ⊥ < p})
  have := FinitePosetAttachment.nerveFin (T := T)
  obtain ⟨c, hc⟩ := hC.exists_isInfinityColimit (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ F)
  refine ⟨T, _, L, ?_, _, (simplicialUndercategoryVertexEquiv _ c).property,
    (isInfinityColimit_iff_isColimitDiagram _ c).1 hc⟩
  intro y hy f
  obtain ⟨⟨y⟩, rfl⟩ := toSurjections_obj_surjective y
  refine ⟨OrderDual.toDual ⟨y, (objectsOf_toSurjections_obj_iff _).1 hy⟩, 𝟙 _,
    Subsingleton.elim _ _, fun q g _ ↦ ?_⟩
  exact ⟨homOfLE (leOfHom ((toSurjections n).preimage (Y := op (OrderDual.ofDual q).1) g).unop),
    Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

end SurjectionPoset

/-- Latching objects exist in a stable quasicategory. -/
theorem _root_.HigherAlgebra.Stable.IsStable.exists_isLatchingObject (hC : IsStable C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) (n : ℕ) :
    ∃ (Λ : smallNerve.{u} (surjections n).FullSubcategoryᵒᵖ ⟶ C)
      (a : mk (Λ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (identitySurjection n)))) ⟶
        mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌))))),
      IsLatchingObject X n Λ a := by
  have h := isFullInclusion_ι.{u} (properSurjections n)
  obtain ⟨Λ, hΛ, hΛ'⟩ := h.exists_isPointwiseLeftKan
    (smallNerveMap (properSurjections n).ι ≫ smallNerveMap (surjectionTarget n) ≫ X)
    fun d hd ↦ SurjectionPoset.hasColimitAt hC d hd _
  obtain ⟨α, hα⟩ := h.exists_homotopy (G := smallNerveMap (surjectionTarget n) ≫ X) hΛ'
    (simplicialHomotopyOfCylinder (fst _ _ ≫ smallNerveMap (properSurjections n).ι ≫ Λ) (by
      rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]) (by
      rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, ← hΛ]))
  exact ⟨Λ, _, hΛ', α, hα, represents_homotopyCategoryFunctorMap α _⟩

end HigherAlgebra.DoldKan
