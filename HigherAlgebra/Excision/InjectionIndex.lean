module

public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Data.Set.Card
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter4.CofinalUndercategories

/-!
# The indexing category for the pointed cone in HA 6.1.1.18

For a finite set S, a finite set of size at most k injected into S is determined,
up to unique isomorphism over S, by its image. The inverse comparison sends a
subset to its actual subtype inclusion. For k = 1 this identifies the pointwise
left Kan extension index in HA 6.1.1.18 (ii). We keep the map into S throughout.
-/

@[expose] public section

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Excision.InjectionIndex

/-- Finite types with injections, using the faithful inclusion into types. -/
abbrev InjFin := WideSubcategory
  ((MorphismProperty.monomorphisms (Type u)).inverseImage FintypeCat.incl)

/-- Regard a finite type as an object of the injection category. -/
abbrev of (α : Type u) [Finite α] : InjFin.{u} := ⟨FintypeCat.of α⟩

/-- The full subcategory used for truncating the size of a source. -/
def bounded (k : ℕ) : ObjectProperty InjFin.{u} := fun X ↦ ENat.card X.obj ≤ k

/-- The comma category of injections of size at most k into S. -/
abbrev Index (k : ℕ) (S : InjFin.{u}) := CostructuredArrow (bounded k).ι S

/-- The small subsets of S ordered by inclusion. -/
abbrev Subsets (k : ℕ) (S : InjFin.{u}) := {A : Set S.obj // A.encard ≤ k}

variable {k : ℕ} {S : InjFin.{u}}

def homOfInj {X Y : InjFin.{u}} (f : X.obj → Y.obj) (hf : Function.Injective f) :
    X ⟶ Y :=
  ⟨FintypeCat.homMk f, (mono_iff_injective (FintypeCat.incl.map
    (FintypeCat.homMk (X := X.obj) (Y := Y.obj) f))).2 hf⟩

/-- The map into S carried by an object of the comma category. -/
def arrow (i : Index k S) : i.left.obj.obj → S.obj := i.hom.hom

theorem arrow_injective (i : Index k S) : Function.Injective (arrow i) :=
  (mono_iff_injective (FintypeCat.incl.map i.hom.hom)).1 i.hom.property

theorem triangle {i j : Index k S} (h : i ⟶ j) (x : i.left.obj.obj) :
    arrow j (h.left.hom.hom x) = arrow i x :=
  congrArg (fun m : i.left.obj ⟶ S ↦ m.hom x) (CostructuredArrow.w h)

/-- Over a fixed S, a morphism of injections is unique if it exists. -/
theorem hom_unique {i j : Index k S} (h h' : i ⟶ j) : h = h' := by
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  apply WideSubcategory.hom_ext
  exact FintypeCat.hom_ext _ _ fun x ↦
    arrow_injective j ((triangle h x).trans (triangle h' x).symm)

def image (i : Index k S) : Subsets k S :=
  ⟨Set.range (arrow i), by
    rw [(arrow_injective i).encard_range]
    exact i.left.property⟩

theorem image_le {i j : Index k S} (h : i ⟶ j) : image i ≤ image j := by
  rintro _ ⟨x, rfl⟩
  exact ⟨h.left.hom.hom x, triangle h x⟩

/-- An inclusion of images gives a factorization over S. -/
noncomputable def lift {i j : Index k S} (h : image i ≤ image j) : i ⟶ j := by
  let e := Equiv.ofInjective (arrow j) (arrow_injective j)
  let f : i.left.obj.obj → j.left.obj.obj := fun x ↦
    e.symm ⟨arrow i x, h (show arrow i x ∈ (image i).val from ⟨x, rfl⟩)⟩
  have hf (x) : arrow j (f x) = arrow i x :=
    Equiv.apply_ofInjective_symm (arrow_injective j) _
  have hinj : Function.Injective f := fun x y he ↦
    arrow_injective i ((hf x).symm.trans ((congrArg (arrow j) he).trans (hf y)))
  refine CostructuredArrow.homMk
    (ObjectProperty.homMk (homOfInj (X := i.left.obj) (Y := j.left.obj) f hinj)) ?_
  apply WideSubcategory.hom_ext
  exact FintypeCat.hom_ext _ _ hf

theorem nonempty_hom_iff (i j : Index k S) :
    Nonempty (i ⟶ j) ↔ image i ≤ image j :=
  ⟨fun ⟨h⟩ ↦ image_le h, fun h ↦ ⟨lift h⟩⟩

/-- The inverse comparison uses actual inclusions, even when A is empty. -/
def inclusion (A : Subsets k S) : Index k S := by
  let X : (bounded k).FullSubcategory := ⟨of A.val, A.property⟩
  exact CostructuredArrow.mk (S := (bounded k).ι) (T := S) (Y := X)
    (homOfInj (X := of A.val) (Y := S) Subtype.val Subtype.val_injective)

theorem image_inclusion (A : Subsets k S) : image (inclusion A) = A :=
  Subtype.ext (Subtype.range_val (s := A.val))

def toSubsets (k : ℕ) (S : InjFin.{u}) : Index k S ⥤ Subsets k S where
  obj := image
  map h := homOfLE (image_le h)

/-- The functor on subsets acts on elements by their canonical inclusions. -/
def fromSubsets (k : ℕ) (S : InjFin.{u}) : Subsets k S ⥤ Index k S where
  obj := inclusion
  map {A B} h := CostructuredArrow.homMk
    (ObjectProperty.homMk (homOfInj (X := of A.val) (Y := of B.val)
      (Set.inclusion (leOfHom h)) (Set.inclusion_injective _))) (by
        apply WideSubcategory.hom_ext
        exact FintypeCat.hom_ext _ _ fun _ ↦ rfl)
  map_id _ := hom_unique _ _
  map_comp _ _ := hom_unique _ _

/-- Replacing an injection by its image gives an isomorphism over S. -/
noncomputable def imageIso (i : Index k S) : i ≅ inclusion (image i) where
  hom := lift (image_inclusion (image i)).symm.le
  inv := lift (image_inclusion (image i)).le
  hom_inv_id := hom_unique _ _
  inv_hom_id := hom_unique _ _

/-- The indexing equivalence for a cardinality bound k. -/
noncomputable def equivalence (k : ℕ) (S : InjFin.{u}) : Index k S ≌ Subsets k S where
  functor := toSubsets k S
  inverse := fromSubsets k S
  unitIso := NatIso.ofComponents (fun i ↦ imageIso i) (fun _ ↦ hom_unique _ _)
  counitIso := NatIso.ofComponents (fun A ↦ eqToIso (image_inclusion A))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The cone-point index in HA 6.1.1.18 consists of the empty set and singletons. -/
theorem image_empty_or_singleton (i : Index 1 S) :
    (image i).val = ∅ ∨ ∃ s : S.obj, (image i).val = {s} := by
  apply Set.encard_le_one_iff_eq.mp
  simpa using (image i).property

/-- Changing S by an injection acts on subsets by direct image. -/
def directImage (k : ℕ) {S' : InjFin.{u}} (a : S ⟶ S') :
    Subsets k S ⥤ Subsets k S' where
  obj A := ⟨(a.hom : S.obj → S'.obj) '' A.val, by
    have ha : Function.Injective (a.hom : S.obj → S'.obj) :=
      (mono_iff_injective (FintypeCat.incl.map a.hom)).1 a.property
    rw [ha.encard_image]
    exact A.property⟩
  map h := homOfLE (Set.image_mono (leOfHom h))

/-- The image comparison commutes with postcomposition, including on morphisms. -/
theorem toSubsets_natural (k : ℕ) {S' : InjFin.{u}} (a : S ⟶ S') :
    CostructuredArrow.map a ⋙ toSubsets k S' = toSubsets k S ⋙ directImage k a := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply Subtype.ext
  change Set.range ((a.hom : S.obj → S'.obj) ∘ arrow i) =
    (a.hom : S.obj → S'.obj) '' Set.range (arrow i)
  exact Set.range_comp _ _

/-- Use a common universe for the two nerves and their target. -/
noncomputable def smallEquivalence (k : ℕ) (S : InjFin.{u}) :
    AsSmall.{u+1} (Index k S) ≌ AsSmall.{u+1} (Subsets k S) :=
  AsSmall.equiv.symm.trans ((equivalence k S).trans AsSmall.equiv)

/-- The nerve of the actual subset inclusion is cofinal. -/
theorem cofinal_subsets (k : ℕ) (S : InjFin.{u}) :
    IsCofinal (nerveMap (smallEquivalence k S).inverse) :=
  (isCofinal_nerveMap_iff _).2 fun i ↦
    isWeaklyContractible_nerve_of_isInitial
      (mkInitialOfLeftAdjoint _ (smallEquivalence k S).toAdjunction i)

/-- Test a specified colimit cocone on subsets without changing the apex. -/
theorem colimit_iff_subsets (k : ℕ) (S : InjFin.{u})
    {C : SSet.{u+1}} [C.Quasicategory]
    (c : simplicialJoin (nerve (AsSmall.{u+1} (Index k S))) (Δ[0] : SSet.{u+1}) ⟶ C) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map
        (nerveMap (smallEquivalence k S).inverse ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ c) :=
  isColimitDiagram_restrict_iff (cofinal_subsets k S) c

end HigherAlgebra.Excision.InjectionIndex
