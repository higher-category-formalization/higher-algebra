module

public import HigherAlgebra.FilteredObjects.SkeletonColimits
public import HigherAlgebra.Nerve.SmallNerveProducts
public import HigherAlgebra.Pointed.SuspensionGrid
public import HigherAlgebra.SimplexCategory.Faces
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Nerve.KanExtensionRestriction
-- The proof that a grid is a colimit at its diagonal vertices is not public.
import all HigherAlgebra.Pointed.SuspensionGridColimit

/-!
# The positions of the faces of a simplex

A face of the `n`-simplex is a monomorphism `[k] → [n]` in the augmented simplex category, and
`[-1] → [n]` is the empty face. We write `Faces n` for the opposite of the category of faces. A
face is determined by its set of vertices, and there is a map `f ⟶ g` in `Faces n` exactly when all
vertices of `g` are vertices of `f` (`Faces.vertices_injective` and `Faces.nonempty_hom_iff`).

The functor `Faces.position` sends a face to the pair `(i, j)`, where `i` is the least vertex of the
face and `j` is the greatest vertex that is not in the face. The whole simplex goes to `(0, 0)`, the
empty face goes to `(n, n)`, and the other faces go to pairs with `i ≠ j`.

We give two sources of diagrams on `Faces n` that are left Kan extensions of their restriction to
the nonempty faces, so that the value at the empty face is the colimit of the other values.

* Functors on the ordinals `[k]` with `-1 ≤ k ≤ n` that are left Kan extensions from the ordinals
  with `0 ≤ k`, restricted along the source of a face (`Faces.isPointwiseLeftKan_source`).
* Diagrams on the pairs `(i, j)` for which the squares on the vertices `k, k + 1` in both directions
  are pushouts, restricted along the position of a face (`Faces.isPointwiseLeftKan_position`).

Such a diagram on pairs is itself a left Kan extension of its restriction to the pairs with `i ≠ j`
or `i = 0` (`isPointwiseLeftKan_isInitialPair`).

These are the statements of `HigherAlgebra.SimplexCategory.KanExtensionOnFaces` and
`HigherAlgebra.Pointed.SuspensionGridColimit` for this category of faces, which is isomorphic to the
category of injective maps to `[n]` with an initial object added.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.FilteredObjects HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.SimplicialSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplexCategory

/-! ### Faces -/

/-- The property that a map `[k] → [n]` in the augmented simplex category is a face. -/
abbrev IsFace (n : ℕ) :
    ObjectProperty (Over (AugmentedSimplexCategory.inclusion.obj ⦋n⦌)) := fun f ↦
  Mono f.hom ∧ augmentedSimplexDegree f.left ≤ n

/-- The opposite of the category of faces of the `n`-simplex, including the empty face. -/
abbrev Faces (n : ℕ) : Type := (IsFace n).FullSubcategoryᵒᵖ

namespace Faces

variable {n : ℕ}

/-- The functor that sends a face `[k] → [n]` to its source `[k]`. -/
abbrev source (n : ℕ) : Faces n ⥤ (ordinalsLE n).FullSubcategory :=
  (ordinalsLE n).lift ((IsFace n).ι ⋙ Over.forget _).op fun f ↦ f.unop.property.2

/-- The nonempty faces. -/
abbrev IsNonempty (n : ℕ) : ObjectProperty (Faces n) := fun f ↦
  0 ≤ augmentedSimplexDegree f.unop.obj.left

/-- The set of vertices of a face. -/
@[expose] noncomputable def vertices (f : Faces n) : Finset (Fin (n + 1)) :=
  open Classical in
  {i | ∃ v : AugmentedSimplexCategory.inclusion.obj ⦋0⦌ ⟶ f.unop.obj.left, v ≫ f.unop.obj.hom =
    AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)}

/-- A vertex of a face is given by a map from `[0]` to its source. -/
theorem mem_vertices {f : Faces n} {i : Fin (n + 1)} : i ∈ vertices f ↔
    ∃ v : AugmentedSimplexCategory.inclusion.obj ⦋0⦌ ⟶ f.unop.obj.left, v ≫ f.unop.obj.hom =
      AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- A map to a second face shows that its vertices are vertices of the first face. -/
theorem vertices_subset {f g : Faces n} (r : f ⟶ g) : vertices g ⊆ vertices f := fun i hi ↦ by
  obtain ⟨v, hv⟩ := mem_vertices.1 hi
  exact mem_vertices.2 ⟨v ≫ r.unop.hom.left, by rw [Category.assoc, Over.w, hv]⟩

/-- There is at most one map between two faces. -/
instance : Quiver.IsThin (Faces n) := fun f g ↦ ⟨fun r r' ↦ Quiver.Hom.unop_inj
  (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
    have := f.unop.property.1
    rw [← cancel_mono f.unop.obj.hom, Over.w, Over.w])))⟩

/-! ### Comparison with injective maps -/

/-- A face in the sense of `Face` as a map to `[n]` in the augmented simplex category. -/
private noncomputable def ofFace (n : ℕ) : Face n ⥤ (IsFace n).FullSubcategory where
  obj x := ⟨Over.mk (Y := (Face.source n).obj x)
    ((Face.source n).map (Face.nonempty_hom_whole x).some), Face.mono_source_map _, by
      cases x with
      | star => exact (by lia : (-1 : ℤ) ≤ n)
      | of f => exact Int.ofNat_le.2 f.obj.left.property⟩
  map h := ObjectProperty.homMk (Over.homMk ((Face.source n).map h)
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))))
  map_id _ := Quiver.Hom.op_inj (Subsingleton.elim (α := (op _ : Faces n) ⟶ op _) _ _)
  map_comp _ _ := Quiver.Hom.op_inj (Subsingleton.elim (α := (op _ : Faces n) ⟶ op _) _ _)

private theorem ofFace_hom (f : (isInjective n).FullSubcategory) :
    ((ofFace n).obj (.of f)).obj.hom =
      AugmentedSimplexCategory.inclusion.map f.obj.hom.hom :=
  congrArg AugmentedSimplexCategory.inclusion.map (congrArg (fun q ↦ q.hom)
    ((Over.w (WithInitial.down (Face.nonempty_hom_whole (.of f)).some).hom).symm.trans
      (Category.comp_id _)).symm)

private theorem vertices_ofFace (x : Face n) :
    vertices (op ((ofFace n).obj x)) = Face.vertices x := by
  ext i
  rw [mem_vertices]
  cases x with
  | star => exact iff_of_false (fun h ↦ by
      obtain ⟨v, -⟩ := h
      exact (WithInitial.false_of_to_star v).elim) (Finset.notMem_empty _)
  | of f =>
    rw [Face.mem_vertices_of, ofFace_hom]
    constructor
    · rintro ⟨v, hv⟩
      have e : WithInitial.down v ≫ f.obj.hom.hom = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        AugmentedSimplexCategory.inclusion.map_injective hv
      exact ⟨(WithInitial.down v).toOrderHom 0, congrArg (fun z ↦ z.toOrderHom 0) e⟩
    · rintro ⟨t, rfl⟩
      refine ⟨AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ _ t),
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)⟩
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

private theorem exists_ofFace_eq (f : Faces n) : ∃ x, op ((ofFace n).obj x) = f := by
  obtain ⟨⟨⟨a, ⟨⟨⟩⟩, h⟩, hm, hd⟩⟩ := f
  cases a with
  | star => exact ⟨.star, congrArg op (ObjectProperty.FullSubcategory.ext (congrArg Over.mk
      (WithInitial.starInitial.hom_ext _ _)))⟩
  | of a =>
    have hi : Mono (WithInitial.down h) := ⟨fun v w e ↦
      AugmentedSimplexCategory.inclusion.map_injective ((cancel_mono h).1 e)⟩
    let x : (isInjective n).FullSubcategory :=
      ⟨Over.mk (Y := (⟨a, Int.ofNat_le.1 hd⟩ : SimplexCategory.Truncated n))
        (ObjectProperty.homMk (WithInitial.down h)), SimplexCategory.mono_iff_injective.1 hi⟩
    exact ⟨.of x, congrArg op (ObjectProperty.FullSubcategory.ext
      (congrArg Over.mk (ofFace_hom x)))⟩

/-! ### Faces and their vertices -/

/-- A face is determined by its vertices. -/
theorem vertices_injective : Function.Injective (vertices (n := n)) := fun f g h ↦ by
  obtain ⟨x, rfl⟩ := exists_ofFace_eq f
  obtain ⟨y, rfl⟩ := exists_ofFace_eq g
  rw [vertices_ofFace, vertices_ofFace] at h
  rw [Face.vertices_injective h]

/-- Every set of vertices is the set of vertices of a face. -/
theorem vertices_surjective : Function.Surjective (vertices (n := n)) := fun S ↦ by
  obtain ⟨x, rfl⟩ := Face.vertices_surjective S
  exact ⟨_, vertices_ofFace x⟩

/-- There is a map between two faces if and only if the vertices of the second are vertices of the
first. -/
theorem nonempty_hom_iff {f g : Faces n} : Nonempty (f ⟶ g) ↔ vertices g ⊆ vertices f := by
  refine ⟨fun ⟨r⟩ ↦ vertices_subset r, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := exists_ofFace_eq f
  obtain ⟨y, rfl⟩ := exists_ofFace_eq g
  rw [vertices_ofFace, vertices_ofFace] at h
  obtain ⟨r⟩ := (Face.nonempty_hom_iff _ _).2 h
  exact ⟨((ofFace n).map r).op⟩

/-- The number of vertices of a face `[k] → [n]` is `k + 1`. -/
theorem card_vertices (f : Faces n) :
    ((vertices f).card : ℤ) = augmentedSimplexDegree f.unop.obj.left + 1 := by
  obtain ⟨x, rfl⟩ := exists_ofFace_eq f
  rw [vertices_ofFace]
  cases x with
  | star => rfl
  | of f =>
    have h : (Face.vertices (.of f)).card = f.obj.left.obj.len + 1 := by
      rw [Face.vertices, Finset.card_image_of_injective _ f.property, Finset.card_fin]
    rw [h, Nat.cast_add, Nat.cast_one]
    rfl

/-- A face is nonempty if and only if it has a vertex. -/
theorem isNonempty_iff {f : Faces n} : IsNonempty n f ↔ (vertices f).Nonempty := by
  have h := card_vertices f
  rw [← Finset.card_pos]
  change 0 ≤ augmentedSimplexDegree f.unop.obj.left ↔ _
  lia

/-- The whole simplex as a face. -/
abbrev whole (n : ℕ) : Faces n :=
  op ⟨Over.mk (𝟙 (AugmentedSimplexCategory.inclusion.obj ⦋n⦌)), inferInstanceAs (Mono (𝟙 _)),
    le_rfl⟩

/-- The empty face. -/
abbrev empty (n : ℕ) : Faces n :=
  op ⟨Over.mk (WithInitial.starInitial.to (AugmentedSimplexCategory.inclusion.obj ⦋n⦌)),
    ⟨fun {W} v w _ ↦ match W, v, w with
      | .star, _, _ => WithInitial.starInitial.hom_ext _ _
      | .of _, v, _ => (WithInitial.false_of_to_star v).elim⟩,
    (by lia : (-1 : ℤ) ≤ n)⟩

/-- All vertices are vertices of the whole simplex. -/
@[simp]
theorem vertices_whole : vertices (whole n) = Finset.univ :=
  Finset.eq_univ_of_forall fun i ↦ mem_vertices.2
    ⟨AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i), Category.comp_id _⟩

/-- The empty face has no vertices. -/
@[simp]
theorem vertices_empty : vertices (empty n) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hi ↦ by
    obtain ⟨v, -⟩ := mem_vertices.1 hi
    exact (WithInitial.false_of_to_star v).elim

/-! ### Positions -/

/-- The position of a face is the pair `(i, j)`, where `i` is the least vertex of the face and `j`
is the greatest vertex that is not in the face. For the empty face `i` is `n`, and for the whole
simplex `j` is `0`. -/
@[expose] noncomputable def position (n : ℕ) : Faces n ⥤ Fin (n + 1) × Fin (n + 1) where
  obj f := ((vertices f).inf id, (vertices f)ᶜ.sup id)
  map r := (homOfLE (Finset.inf_mono (vertices_subset r)),
    homOfLE (Finset.sup_mono (Finset.compl_subset_compl.2 (vertices_subset r))))
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The position of the whole simplex is `(0, 0)`. -/
theorem position_whole : (position n).obj (whole n) = (0, 0) := by
  refine Prod.ext ?_ ?_
  · change (vertices (whole n)).inf id = 0
    rw [vertices_whole]
    exact le_antisymm (Finset.inf_le (Finset.mem_univ 0)) (Fin.zero_le _)
  · change (vertices (whole n))ᶜ.sup id = 0
    rw [vertices_whole, Finset.compl_univ, Finset.sup_empty, bot_eq_zero]

/-- The position of the empty face is `(n, n)`. -/
theorem position_empty : (position n).obj (empty n) = (Fin.last n, Fin.last n) := by
  refine Prod.ext ?_ ?_
  · change (vertices (empty n)).inf id = Fin.last n
    rw [vertices_empty, Finset.inf_empty, Fin.top_eq_last]
  · change (vertices (empty n))ᶜ.sup id = Fin.last n
    rw [vertices_empty, Finset.compl_empty]
    exact le_antisymm (Fin.le_last _) (Finset.le_sup (f := id) (Finset.mem_univ (Fin.last n)))

/-- The position of a proper nonempty face is not on the diagonal. -/
theorem inf_ne_sup_compl {S : Finset (Fin (n + 1))} (h : S.Nonempty) (h' : S ≠ Finset.univ) :
    S.inf id ≠ Sᶜ.sup id := by
  obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_inf S h id
  obtain ⟨b, hb, e'⟩ := Finset.exists_mem_eq_sup Sᶜ
    (Finset.nonempty_iff_ne_empty.2 fun e ↦ h' ((Finset.compl_eq_empty_iff _).1 e)) id
  rw [e, e']
  rintro (rfl : a = b)
  exact Finset.mem_compl.1 hb ha

/-! ### Left Kan extensions from the nonempty faces -/

/-- The functor `ofFace` on nerves. -/
private noncomputable def ofFaceOp (n : ℕ) : (AsSmall.{u} (Face n))ᵒᵖ ⥤ AsSmall.{u} (Faces n) where
  obj x := ⟨op ((ofFace n).obj (ULift.down x.unop))⟩
  map h := ⟨((ofFace n).map h.unop.down).op⟩
  map_id _ := ULift.ext (Subsingleton.elim (α := (_ : Faces n) ⟶ _) _ _)
  map_comp _ _ := ULift.ext (Subsingleton.elim (α := (_ : Faces n) ⟶ _) _ _)

private instance : (ofFaceOp.{u} n).Full := ⟨fun {x y} h ↦ by
  have h' := nonempty_hom_iff.1 ⟨ULift.down h⟩
  refine ⟨Quiver.Hom.op ⟨((Face.nonempty_hom_iff _ _).2 ?_).some⟩,
    ULift.ext (Subsingleton.elim _ _)⟩
  exact (vertices_ofFace _).symm.trans_subset (h'.trans_eq (vertices_ofFace _))⟩

private instance : (ofFaceOp.{u} n).Faithful := ⟨fun _ ↦
  Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩

private theorem ofFaceOp_bijective : Function.Bijective (ofFaceOp.{u} n).obj := by
  refine ⟨fun x y h ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · refine Opposite.unop_injective (ULift.ext (Face.vertices_injective ?_))
    exact (vertices_ofFace _).symm.trans ((congrArg (fun f : AsSmall.{u} (Faces n) ↦
      vertices (ULift.down f)) h).trans (vertices_ofFace _))
  · obtain ⟨x, rfl⟩ := exists_ofFace_eq f
    exact ⟨op ⟨x⟩, rfl⟩

private theorem ofFace_empty : op ((ofFace n).obj .star) = empty n :=
  vertices_injective ((vertices_ofFace _).trans vertices_empty.symm)

/-- The nonempty faces as injective maps. -/
private noncomputable abbrev ofInjective (n : ℕ) :
    (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ ⥤ AsSmall.{u} (Faces n) :=
  (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up).op ⋙ ofFaceOp n

private theorem exists_iso (n : ℕ) :
    ∃ e : simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) Δ[0] ≅
        smallNerve.{u} (Faces n),
      simplicialJoinInl _ _ ≫ e.hom = nerveMap (ofInjective n) ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex (AsSmall.up.obj (empty n))) := by
  have : (ofInjective.{u} n).Full := ⟨fun h ↦
    ⟨Quiver.Hom.op ⟨WithInitial.down ((ofFaceOp n).preimage h).unop.down⟩,
      ULift.ext (Subsingleton.elim _ _)⟩⟩
  have : (ofInjective.{u} n).Faithful := ⟨fun _ ↦
    Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩
  refine exists_rightConeIso_nerve (ofInjective n) (fun x y h ↦ ?_) _ (fun d ↦ ?_) (fun d ↦ ?_)
    fun d h ↦ ?_
  · exact Opposite.unop_injective (ULift.ext (WithInitial.of.inj
      (congrArg (fun x ↦ ULift.down (unop x)) (ofFaceOp_bijective.1 h))))
  · obtain ⟨d⟩ := d
    obtain ⟨x, rfl⟩ := exists_ofFace_eq d
    have h₁ (f : (isInjective n).FullSubcategory) : op ((ofFace n).obj (.of f)) ≠ empty n := by
      intro h
      have h' := ((vertices_ofFace _).symm.trans (congrArg vertices h)).trans vertices_empty
      exact Finset.notMem_empty _ (h' ▸ Face.mem_vertices_of.2 ⟨0, rfl⟩)
    cases x with
    | star => exact iff_of_false (fun h ↦ h (ULift.ext ofFace_empty)) (by
        rintro ⟨a, ha⟩
        exact h₁ _ ((congrArg ULift.down ha).trans ofFace_empty))
    | of f => exact iff_of_true (fun h ↦ h₁ f (congrArg ULift.down h)) ⟨op ⟨f⟩, rfl⟩
  · obtain ⟨r⟩ := (nonempty_hom_iff (f := ULift.down d) (g := empty n)).2
      (by rw [vertices_empty]; exact Finset.empty_subset _)
    exact ⟨⟨⟨⟨r⟩⟩, fun _ ↦ ULift.ext (Subsingleton.elim _ _)⟩⟩
  · refine ULift.ext (vertices_injective ?_)
    have h' := nonempty_hom_iff.1 ⟨ULift.down h⟩
    exact (Finset.subset_empty.1 (h'.trans_eq vertices_empty)).trans vertices_empty.symm

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isPointwiseLeftKan_iff (F : smallNerve.{u} (Faces n) ⟶ C)
    {e : simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) Δ[0] ≅
        smallNerve.{u} (Faces n)}
    (he : simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex (AsSmall.up.obj (empty n)))) :
    IsPointwiseLeftKan (smallProperty (IsNonempty n)) F ↔ IsColimitDiagram (e.hom ≫ F) := by
  refine (isPointwiseLeftKan_iff_isColimitConeAt ⟨_, e, he⟩ (fun x ↦ ?_) F).trans
    (isColimitConeAt_iff he F)
  obtain ⟨⟨f⟩, rfl⟩ := nerveVertex_surjective x
  rw [Ne, SSet.yonedaEquiv_const]
  refine isNonempty_iff.trans (Finset.nonempty_iff_ne_empty.trans (not_congr ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩))
  · exact congrArg (fun f ↦ nerveVertex (AsSmall.up.obj f))
      (vertices_injective (h.trans vertices_empty.symm))
  · exact (congrArg (fun q : ComposableArrows (AsSmall.{u} (Faces n)) 0 ↦
      vertices (ULift.down (q.obj 0))) h).trans vertices_empty

/-- The two descriptions of the category of the ordinals `[k]` with `-1 ≤ k ≤ n`. -/
private def toOrdinalsLE (n : ℕ) :
    AugmentedTruncatedOp.{u} n ⥤ AsSmall.{u} (ordinalsLE n).FullSubcategory where
  obj x := ⟨⟨op (ULift.down x.unop).obj, (ULift.down x.unop).property⟩⟩
  map h := ⟨ObjectProperty.homMk h.unop.down.hom.op⟩

private instance : (toOrdinalsLE.{u} n).Full :=
  ⟨fun h ↦ ⟨Quiver.Hom.op ⟨ObjectProperty.homMk h.down.hom.unop⟩, rfl⟩⟩

private instance : (toOrdinalsLE.{u} n).Faithful := ⟨fun h ↦ Quiver.Hom.unop_inj (ULift.ext
  (ObjectProperty.hom_ext _ (Quiver.Hom.op_inj (congrArg (fun q ↦ (ULift.down q).hom) h))))⟩

private theorem isPointwiseLeftKan_toOrdinalsLE
    {F : smallNerve.{u} (ordinalsLE n).FullSubcategory ⟶ C}
    (hF : IsPointwiseLeftKan
      (smallProperty fun a : (ordinalsLE n).FullSubcategory ↦ nonemptyOrdinals a.obj) F) :
    IsPointwiseLeftKan (fun x ↦ 0 ≤ truncatedDegree x) (nerveMap (toOrdinalsLE n) ≫ F) := fun x ↦ by
  obtain ⟨x, rfl⟩ := nerveVertex_surjective x
  refine (isColimitDiagram_inducedCommaCone_comp_iff_of_full (r := toOrdinalsLE n) (e := x)
    (P := smallProperty fun a : (ordinalsLE n).FullSubcategory ↦ nonemptyOrdinals a.obj)
    (P' := fun x ↦ 0 ≤ truncatedDegree x) (fun _ h ↦ h) (fun y hy _ ↦ ?_) F).2 (hF _)
  exact ⟨op ⟨⟨(ULift.down y).obj.unop, (ULift.down y).property⟩⟩, hy, rfl⟩

/-- Let `F` be a functor on the ordinals `[k]` with `k ≤ n` which is a left Kan extension of its
restriction to the ordinals with `0 ≤ k`. Then the diagram `F` on the faces of the `n`-simplex is a
left Kan extension of its restriction to the nonempty faces. -/
theorem isPointwiseLeftKan_source {F : smallNerve.{u} (ordinalsLE n).FullSubcategory ⟶ C}
    (hF : IsPointwiseLeftKan
      (smallProperty fun a : (ordinalsLE n).FullSubcategory ↦ nonemptyOrdinals a.obj) F) :
    IsPointwiseLeftKan (smallProperty (IsNonempty n)) (smallNerveMap (source n) ≫ F) := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso.{u} n
  have := isIso_nerveMap (ofFaceOp.{u} n) ofFaceOp_bijective
  have h : (asIso (nerveMap (ofFaceOp.{u} n))).hom ≫ smallNerveMap (source n) ≫ F =
      nerveMap (faceSource n) ≫ nerveMap (toOrdinalsLE n) ≫ F := by
    rw [asIso_hom, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    change nerveMap (ofFaceOp n ⋙ smallFunctor (source n)) =
      nerveMap (faceSource n ⋙ toOrdinalsLE n)
    refine congrArg nerveMap ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hv : (SSet.const (nerveVertex (op ⟨Face.empty n⟩)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      (asIso (nerveMap (ofFaceOp.{u} n))).hom =
        SSet.const (nerveVertex (AsSmall.up.obj (empty n))) := by
    rw [asIso_hom, SSet.const_comp]
    exact congrArg _ (ComposableArrows.ext₀ (congrArg AsSmall.up.obj ofFace_empty))
  rw [isPointwiseLeftKan_iff _ h₂, ← isColimitConeAt_iff h₂, ← isColimitConeAt_iso_comp_iff _ hv, h]
  exact (isPointwiseLeftKan_iff_isColimitConeAt_faces _).1 (isPointwiseLeftKan_toOrdinalsLE hF)

/-- The vertices of the product `Δ[n] ⊗ Δ[n]` are the pairs of vertices. -/
theorem _root_.HigherAlgebra.Pointed.gridIso_inv_app (p : Fin (n + 1) × Fin (n + 1)) :
    (Nerve.gridIso.{u} n).inv.app _ (nerveVertex (AsSmall.up.obj p)) = gridVertex p.1 p.2 :=
  Prod.ext (stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl).symm)
    (stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl).symm)

/-- Let `H` be a diagram on pairs `(i, j)` for which the squares on the vertices `k, k + 1` in both
directions are pushouts. Then the diagram `f ↦ H (position f)` on the faces is a left Kan extension
of its restriction to the nonempty faces. -/
theorem isPointwiseLeftKan_position {H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C}
    (hH : ∀ k : Fin n,
      IsPushoutSquare (squareIso.hom ≫ smallNerveMap ((step k).prod (step k)) ≫ H)) :
    IsPointwiseLeftKan (smallProperty (IsNonempty n)) (smallNerveMap (position n) ≫ H) := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso.{u} n
  have hψ : IsFaceMap (e.hom ≫ smallNerveMap (position n) ≫ (Nerve.gridIso n).inv) := by
    constructor
    · intro f
      have h : simplicialJoinInl _ _ ≫ e.hom ≫ smallNerveMap (position n) ≫ (Nerve.gridIso n).inv =
          nerveMap (ofInjective n) ≫ smallNerveMap (position n) ≫ (Nerve.gridIso n).inv := by
        rw [← Category.assoc, h₁]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
      have h' := vertices_ofFace (.of f)
      have h₀ : (vertices (op ((ofFace n).obj (.of f)))).inf id = f.obj.hom.hom.toOrderHom 0 := by
        rw [h']
        refine le_antisymm (Finset.inf_le (Face.mem_vertices_of.2 ⟨0, rfl⟩))
          (Finset.le_inf fun i hi ↦ ?_)
        obtain ⟨t, rfl⟩ := Face.mem_vertices_of.1 hi
        exact f.obj.hom.hom.toOrderHom.monotone (Fin.zero_le t)
      refine Eq.trans ?_ (congrArg₂ gridVertex h₀ (congrArg (fun S ↦ Sᶜ.sup id) h'))
      refine Eq.trans ?_ (gridIso_inv_app ((position n).obj (op ((ofFace n).obj (.of f)))))
      exact congrArg ((Nerve.gridIso n).inv.app _) (ComposableArrows.ext₀ rfl)
    · have h : simplicialJoinInr _ _ ≫ e.hom ≫ smallNerveMap (position n) ≫
          (Nerve.gridIso n).inv =
          SSet.const (nerveVertex (AsSmall.up.obj (empty n))) ≫ smallNerveMap (position n) ≫
            (Nerve.gridIso n).inv := by
        rw [← Category.assoc, h₂]
      rw [← SSet.yonedaEquiv_comp, h, SSet.const_comp, SSet.yonedaEquiv_const]
      refine Eq.trans ?_ (congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ gridVertex p.1 p.2)
        position_empty)
      refine Eq.trans ?_ (gridIso_inv_app ((position n).obj (empty n)))
      exact congrArg ((Nerve.gridIso n).inv.app _) (ComposableArrows.ext₀ rfl)
  have h := hψ.isColimitDiagram_comp (H := (Nerve.gridIso n).hom ≫ H) fun k ↦ by
    rw [gridSquare, ← Category.assoc, map_mkOfSucc_gridIso, Category.assoc]
    exact hH k
  rw [isPointwiseLeftKan_iff _ h₂]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

end Faces

/-! ### Left Kan extensions on the grid -/

variable {n : ℕ}

/-- The pairs `(i, j)` with `i ≠ j` or `i = 0`. -/
abbrev IsInitialPair (n : ℕ) : ObjectProperty (Fin (n + 1) × Fin (n + 1)) :=
  fun p ↦ p.1 ≠ p.2 ∨ p.1 = 0

private def toVertex (n : ℕ) : AsSmall.{u} (Fin (n + 1) × Fin (n + 1)) ⥤ (Vertex.{u} n)ᵒᵖ where
  obj p := op (OrderDual.toDual ⟨ULift.down p⟩)
  map h := Quiver.Hom.op (homOfLE ⟨leOfHom (ULift.down h).1, leOfHom (ULift.down h).2⟩)

private instance : (toVertex.{u} n).Full := ⟨fun h ↦
  ⟨⟨(homOfLE (leOfHom h.unop).1, homOfLE (leOfHom h.unop).2)⟩, Subsingleton.elim _ _⟩⟩

private instance : (toVertex.{u} n).Faithful := ⟨fun _ ↦
  ULift.ext (_root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

private theorem nerveMap_toVertex_gridIso :
    nerveMap (toVertex.{u} n) ≫ (Pointed.gridIso n).hom = (Nerve.gridIso n).inv := by
  refine hom_ext_vertices fun x ↦ ?_
  obtain ⟨⟨p⟩, rfl⟩ := nerveVertex_surjective x
  refine Eq.trans ?_ (Pointed.gridIso_inv_app p).symm
  refine Eq.trans ?_ (gridIso_hom_app p.1 p.2)
  exact congrArg ((Pointed.gridIso n).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- Let `H` be a diagram on pairs `(i, j)` for which the squares on the vertices `k, k + 1` in both
directions are pushouts. Then `H` is a left Kan extension of its restriction to the pairs with
`i ≠ j` or `i = 0`. -/
theorem isPointwiseLeftKan_isInitialPair {C : SSet.{u}} [C.Quasicategory]
    {H : smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) ⟶ C}
    (hH : ∀ k : Fin n,
      IsPushoutSquare (squareIso.hom ≫ smallNerveMap ((step k).prod (step k)) ≫ H)) :
    IsPointwiseLeftKan (smallProperty (IsInitialPair n)) H := by
  let F : nerve (Vertex.{u} n)ᵒᵖ ⟶ C := (Pointed.gridIso n).hom ≫ (Nerve.gridIso n).hom ≫ H
  have hF : nerveMap (toVertex n) ≫ F = H := by
    rw [← Category.assoc, nerveMap_toVertex_gridIso, Iso.inv_hom_id_assoc]
  have h : IsPointwiseLeftKan (posetObjProp IsInitialVertex) F := by
    refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun a ha ↦ ?_
    obtain ⟨h₁, h₂⟩ := not_or.1 ha
    have h : a = Pointed.mk (fst a) (fst a) :=
      congrArg OrderDual.toDual (ULift.ext (_root_.Prod.ext rfl (not_not.1 h₁).symm))
    rw [h]
    refine isColimitDiagram_diagonal (fun k ↦ ?_) _
    rw [gridSquare, ← Category.assoc, map_mkOfSucc_gridIso, Category.assoc]
    exact hH k
  intro x
  obtain ⟨x, rfl⟩ := nerveVertex_surjective x
  rw [← hF]
  refine (isColimitDiagram_inducedCommaCone_comp_iff_of_full (r := toVertex n) (e := x)
    (P := posetObjProp IsInitialVertex) (P' := smallProperty (IsInitialPair n)) (fun _ h ↦ h)
    (fun y hy _ ↦ ⟨⟨(OrderDual.ofDual y.unop).down⟩, hy, rfl⟩) F).2 (h _)

end HigherAlgebra.SimplexCategory
