module

public import HigherAlgebra.Quasicategory.RelativeLimitReflection
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
-- `natTransCylinderFunctor` is not exposed, and no lemma describes its value on a general arrow.
-- The proofs of the two lemmas on cylinders unfold it.
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Reflections that are the identity on a full subcategory

A strict reflection onto the image of a functor `i : D ⥤ C` consists of a universal morphism
`x ⟶ i.obj (obj x)` for each object `x` of `C`. For an object of the image it is the identity. If
universal morphisms exist and `i` is fully faithful and injective on objects, then a strict
reflection exists. Its nerve is a homotopy from the identity of `nerve C` to a retraction onto
`nerve D` that is constant on `nerve D`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory (ReflectionHomotopy)
open HigherToposTheory (nerveEdge nerveNatTransCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

noncomputable section

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- A universal morphism from each object of `C` to the image of `i : D ⥤ C`, which is the identity
for the objects of the image. -/
structure StrictReflection (i : D ⥤ C) where
  /-- The reflection of an object. -/
  obj : C → D
  /-- The universal morphism. -/
  unit (x : C) : x ⟶ i.obj (obj x)
  /-- Composition with the universal morphism is a bijection. -/
  bijective (x : C) (z : D) : Function.Bijective fun g : obj x ⟶ z ↦ unit x ≫ i.map g
  /-- The reflection of an object of the image is this object. -/
  obj_obj (d : D) : obj (i.obj d) = d
  /-- The universal morphism of an object of the image is the identity. -/
  unit_obj (d : D) : unit (i.obj d) = eqToHom (congrArg i.obj (obj_obj d).symm)

/-- A strict reflection exists if every object has a universal morphism to the image. All its
morphisms can be taken in a class `Q` of universal morphisms that contains the identities. -/
theorem exists_strictReflection (i : D ⥤ C) [i.Full] [i.Faithful]
    (hi : Function.Injective i.obj) (Q : ∀ {x : C} {z : D}, (x ⟶ i.obj z) → Prop)
    (h : ∀ x : C, ∃ (z : D) (u : x ⟶ i.obj z), Q u) (hid : ∀ d : D, Q (𝟙 (i.obj d)))
    (hQ : ∀ {x : C} {z : D} (u : x ⟶ i.obj z), Q u →
      ∀ y, Function.Bijective fun g : z ⟶ y ↦ u ≫ i.map g) :
    ∃ R : StrictReflection i, ∀ x, Q (R.unit x) := by
  classical
  have h' (x : C) : ∃ (z : D) (u : x ⟶ i.obj z), Q u ∧
      ∀ (d : D) (e : i.obj d = x), ∃ e' : z = d, u = eqToHom (e.symm.trans (congrArg i.obj e'.symm))
      := by
    by_cases hx : ∃ d, i.obj d = x
    · obtain ⟨d, rfl⟩ := hx
      refine ⟨d, 𝟙 _, hid d, fun d' e ↦ ⟨(hi e).symm, ?_⟩⟩
      obtain rfl := hi e
      rfl
    · obtain ⟨z, u, hu⟩ := h x
      exact ⟨z, u, hu, fun d e ↦ (hx ⟨d, e⟩).elim⟩
  choose z u hu hz using h'
  exact ⟨⟨z, u, fun x y ↦ hQ _ (hu x) y, fun d ↦ (hz _ d rfl).1, fun d ↦ (hz _ d rfl).2⟩, hu⟩

/-- The cylinder of a natural transformation is natural in the source. -/
theorem nerveMap_whiskerRight_nerveNatTransCylinder {E : Type u} [Category.{u} E] (i : D ⥤ C)
    {F G : C ⥤ E} (α : F ⟶ G) :
    nerveMap i ▷ Δ[1] ≫ nerveNatTransCylinder α =
      nerveNatTransCylinder (Functor.whiskerLeft i α) := by
  rw [HigherToposTheory.nerveNatTransCylinder_eq, HigherToposTheory.nerveNatTransCylinder_eq]
  have h : i.prod (𝟭 _) ⋙ HigherToposTheory.natTransCylinderFunctor α =
      HigherToposTheory.natTransCylinderFunctor (Functor.whiskerLeft i α) :=
    CategoryTheory.Functor.ext (fun ⟨_, ⟨j⟩⟩ ↦ by fin_cases j <;> rfl) fun ⟨_, ⟨j⟩⟩ ⟨_, ⟨k⟩⟩
        ⟨g, l⟩ ↦ by
      have hl : j ≤ k := l.down.down
      have h {x y : E} (t : x ⟶ y) : t = 𝟙 x ≫ t ≫ 𝟙 y := by simp
      fin_cases j <;> fin_cases k
      · exact h _
      · exact h _
      · exact absurd hl (by decide)
      · exact h _
  rw [← h]
  rfl

/-- The cylinder of an equality of functors is constant. -/
theorem nerveNatTransCylinder_eqToHom {F G : C ⥤ D} (h : F = G) :
    nerveNatTransCylinder (eqToHom h) = fst _ _ ≫ nerveMap F := by
  subst h
  rw [HigherToposTheory.nerveNatTransCylinder_eq]
  have h : HigherToposTheory.natTransCylinderFunctor (𝟙 F) = CategoryTheory.Prod.fst _ _ ⋙ F :=
    CategoryTheory.Functor.ext (fun ⟨_, ⟨j⟩⟩ ↦ by fin_cases j <;> rfl) fun ⟨_, ⟨j⟩⟩ ⟨_, ⟨k⟩⟩
        ⟨g, l⟩ ↦ by
      have hl : j ≤ k := l.down.down
      have h {x y : D} (t : x ⟶ y) : t ≫ 𝟙 y = 𝟙 x ≫ t ≫ 𝟙 y := (Category.id_comp _).symm
      fin_cases j <;> fin_cases k
      · exact h _
      · exact h _
      · exact absurd hl (by decide)
      · exact h _
  rw [eqToHom_refl, h]
  rfl

namespace StrictReflection

variable {i : D ⥤ C} (R : StrictReflection i)

/-- The morphism between reflections given by the universal property. -/
def lift {x : C} {z : D} (f : x ⟶ i.obj z) : R.obj x ⟶ z :=
  ((R.bijective x z).2 f).choose

/-- The morphism given by the universal property factors `f`. -/
@[reassoc (attr := simp)]
theorem unit_lift {x : C} {z : D} (f : x ⟶ i.obj z) : R.unit x ≫ i.map (R.lift f) = f :=
  ((R.bijective x z).2 f).choose_spec

/-- Morphisms from a reflection are equal if their composites with the universal morphism are. -/
theorem hom_ext {x : C} {z : D} {f g : R.obj x ⟶ z}
    (h : R.unit x ≫ i.map f = R.unit x ≫ i.map g) : f = g :=
  (R.bijective x z).1 h

/-- The reflection as a functor. -/
def functor : C ⥤ D where
  obj := R.obj
  map f := R.lift (f ≫ R.unit _)
  map_id x := R.hom_ext (by simp)
  map_comp f g := R.hom_ext (by simp)

/-- The universal morphisms are natural. -/
def unitNatTrans : 𝟭 C ⟶ R.functor ⋙ i where
  app := R.unit
  naturality _ _ _ := (R.unit_lift _).symm

/-- The universal morphisms of objects in the subcategory are identities. -/
theorem whiskerLeft_unitNatTrans :
    ∃ h : i ⋙ 𝟭 C = i ⋙ R.functor ⋙ i, Functor.whiskerLeft i R.unitNatTrans = eqToHom h := by
  have h : i ⋙ 𝟭 C = i ⋙ R.functor ⋙ i := by
    refine CategoryTheory.Functor.ext (fun d ↦ congrArg i.obj (R.obj_obj d).symm) fun d e f ↦ ?_
    have := R.unitNatTrans.naturality (i.map f)
    change i.map f ≫ R.unit _ = R.unit _ ≫ _ at this
    rw [R.unit_obj, R.unit_obj] at this
    rw [← Category.assoc]
    exact (comp_eqToHom_iff _ _ _).1 this
  refine ⟨h, ?_⟩
  ext d
  rw [eqToHom_app]
  exact R.unit_obj d

/-- The homotopy on nerves given by a strict reflection. -/
def reflectionHomotopy : ReflectionHomotopy (nerveMap i) where
  retraction := nerveMap R.functor
  homotopy := nerveNatTransCylinder R.unitNatTrans
  ι₀_homotopy := HigherToposTheory.ι₀_nerveNatTransCylinder _
  ι₁_homotopy := HigherToposTheory.ι₁_nerveNatTransCylinder _
  whiskerRight_homotopy := by
    obtain ⟨h, h'⟩ := R.whiskerLeft_unitNatTrans
    rw [nerveMap_whiskerRight_nerveNatTransCylinder, h', nerveNatTransCylinder_eqToHom]
    rfl

end StrictReflection

end

end HigherAlgebra.Nerve
