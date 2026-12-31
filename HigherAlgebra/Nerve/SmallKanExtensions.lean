module

public import HigherAlgebra.Nerve.SmallNerve
import HigherAlgebra.Nerve.KanExtensionRestriction

/-!
# The condition for a left Kan extension at one object

Let `J` be a small category in the lowest universe, and let `P` be a property of its objects. We say
that a functor `F` on the nerve of `J` is a left Kan extension from `P` at the object `d`
(`IsLeftKanAt`) if the value at `d` is the colimit over the arrows from the objects with the
property `P` to `d`. We show how this condition changes if `P` or the index category is replaced.
-/

public section

open CategoryTheory Limits HigherToposTheory SSet
open HigherAlgebra.Limits
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {E J : Type} [SmallCategory E] [SmallCategory J] {C : SSet.{u}} [C.Quasicategory]

/-- The full subcategory given by a property is an inclusion of a full subcategory. -/
theorem isFullInclusion_ι (P : ObjectProperty J) :
    IsFullInclusion (smallFunctor.{u} P.ι) (smallProperty P) :=
  isFullInclusion_smallFunctor (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h)
    fun d ↦ ⟨fun hd ↦ ⟨⟨d, hd⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

/-- The value of `F` at `d` is the colimit of the values of `F` over the arrows to `d` from objects
with the property `P`. -/
abbrev IsLeftKanAt (P : ObjectProperty J) (F : smallNerve.{u} J ⟶ C) (d : J) : Prop :=
  IsColimitDiagram (inducedCommaCone (smallProperty P) F
    (nerveVertex (AsSmall.up.obj d : AsSmall.{u} J)))

/-- A functor is a left Kan extension if and only if it is a left Kan extension at every object. -/
theorem isPointwiseLeftKan_iff_isLeftKanAt {P : ObjectProperty J} {F : smallNerve.{u} J ⟶ C} :
    IsPointwiseLeftKan (smallProperty P) F ↔ ∀ d, IsLeftKanAt P F d :=
  ⟨fun h _ ↦ h _, fun h ↦ (isPointwiseLeftKan_iff_forall _).2 fun d _ ↦ h (ULift.down d)⟩

/-- The condition is only a restriction at the objects without the property `P`. -/
theorem isPointwiseLeftKan_iff_isLeftKanAt_of_not {P : ObjectProperty J}
    {F : smallNerve.{u} J ⟶ C} :
    IsPointwiseLeftKan (smallProperty P) F ↔ ∀ d, ¬ P d → IsLeftKanAt P F d :=
  ⟨fun h _ _ ↦ h _, fun h ↦ (isPointwiseLeftKan_iff_forall _).2 fun d hd ↦ h (ULift.down d) hd⟩

/-- Let `P₀` be stronger than `P₁`, and let `F` be a left Kan extension from `P₀` at all objects
with the property `P₁`. Then `F` is a left Kan extension from `P₁` if and only if it is a left Kan
extension from `P₀`. -/
theorem isPointwiseLeftKan_smallProperty_iff_of_le {P₀ P₁ : ObjectProperty J} (h : P₀ ≤ P₁)
    {F : smallNerve.{u} J ⟶ C} (hF : ∀ d, P₁ d → IsLeftKanAt P₀ F d) :
    IsPointwiseLeftKan (smallProperty P₁) F ↔ IsPointwiseLeftKan (smallProperty P₀) F :=
  isPointwiseLeftKan_iff_of_le (fun _ hx ↦ h _ hx) F fun d hd ↦ hF (ULift.down d) hd

/-- Let `r` be a functor such that every arrow `y ⟶ r e` from an object with the property `P` has an
initial factorization through an object `r z`, where `z` has the property `P'`. Then the condition
for `F` at `r e` is the condition for the composite of `r` and `F` at `e`. -/
theorem isLeftKanAt_comp_iff {r : E ⥤ J} {P' : ObjectProperty E} {P : ObjectProperty J} {e : E}
    (hP : ∀ z, P' z → P (r.obj z))
    (h : ∀ y, P y → ∀ f : y ⟶ r.obj e, ∃ (z : E) (_ : P' z) (g : y ⟶ r.obj z) (k : z ⟶ e),
      g ≫ r.map k = f ∧ ∀ (z' : E) (_ : P' z') (g' : y ⟶ r.obj z') (k' : z' ⟶ e),
        g' ≫ r.map k' = f → ∃! l : z ⟶ z', g ≫ r.map l = g' ∧ l ≫ k' = k)
    (F : smallNerve.{u} J ⟶ C) :
    IsLeftKanAt P' (smallNerveMap r ≫ F) e ↔ IsLeftKanAt P F (r.obj e) := by
  refine isColimitDiagram_inducedCommaCone_comp_iff (r := smallFunctor.{u} r)
    (fun z hz ↦ hP _ hz) (fun y hy f ↦ ?_) F
  obtain ⟨z, hz, g, k, hgk, hu⟩ := h (ULift.down y) hy (ULift.down f)
  refine ⟨AsSmall.up.obj z, hz, AsSmall.up.map g, AsSmall.up.map k, ULift.ext hgk,
    fun z' hz' g' k' h' ↦ ?_⟩
  obtain ⟨l, ⟨h₁, h₂⟩, hl⟩ := hu (ULift.down z') hz' (ULift.down g') (ULift.down k')
    (congrArg ULift.down h')
  exact ⟨AsSmall.up.map l, ⟨ULift.ext h₁, ULift.ext h₂⟩, fun m hm ↦
    ULift.ext (hl _ ⟨congrArg ULift.down hm.1, congrArg ULift.down hm.2⟩)⟩

/-- The condition for a left Kan extension does not change under restriction to a full subcategory
which contains all objects with the property `P` that have an arrow to the given object. -/
theorem isLeftKanAt_comp_iff_of_full {r : E ⥤ J} [r.Full] [r.Faithful] {P' : ObjectProperty E}
    {P : ObjectProperty J} {e : E} (hP : ∀ z, P' z → P (r.obj z))
    (h : ∀ y, P y → (y ⟶ r.obj e) → ∃ z, P' z ∧ r.obj z = y) (F : smallNerve.{u} J ⟶ C) :
    IsLeftKanAt P' (smallNerveMap r ≫ F) e ↔ IsLeftKanAt P F (r.obj e) := by
  refine isLeftKanAt_comp_iff hP (fun y hy f ↦ ?_) F
  obtain ⟨z, hz, rfl⟩ := h y hy f
  refine ⟨z, hz, 𝟙 _, r.preimage f, by simp, fun z' _ g' k' h' ↦ ⟨r.preimage g', ?_, ?_⟩⟩
  · exact ⟨by simp, r.map_injective (by simp [h'])⟩
  · exact fun l hl ↦ r.map_injective (by simpa using hl.1)

/-- Every functor satisfies the condition at the objects with the property `P`. -/
theorem isLeftKanAt_of_property {P : ObjectProperty J} (F : smallNerve.{u} J ⟶ C) {d : J}
    (hd : P d) : IsLeftKanAt P F d :=
  (isLeftKanAt_comp_iff_of_full (r := P.ι) (P' := fun _ ↦ True) (e := ⟨d, hd⟩)
    (fun z _ ↦ z.property) (fun y hy _ ↦ ⟨⟨y, hy⟩, trivial, rfl⟩) F).1
      (isPointwiseLeftKan_iff_isLeftKanAt.1
        (isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 fun _ h ↦ absurd trivial h) _)

end HigherAlgebra.Nerve
