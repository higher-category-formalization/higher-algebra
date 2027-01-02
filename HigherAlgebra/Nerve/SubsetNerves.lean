module

public import HigherAlgebra.Quasicategories.RelativeLinks
public import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Nerves of subsets of a partially ordered set

For subsets `S ⊆ S'` of a partially ordered set `P` the nerve of `S` is a full subcategory of the
nerve of `S'`. Maps to a nerve are determined by their values on vertices, and two maps to the nerve
of `P` extend to the join if the values of the first map are below the values of the second map.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory HigherAlgebra.Quasicategory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Nerve

noncomputable section

variable {P : Type u} [PartialOrder P] {S S' S'' : Set P} {T X Y : SSet.{u}}

/-- Maps to the nerve of a partially ordered set are equal if they have the same values. -/
theorem hom_ext_of_posetNerveEval {f g : T ⟶ nerve P}
    (h : ∀ v, posetNerveEval f v = posetNerveEval g v) : f = g :=
  nerve_poset_hom_ext fun v ↦ nerveEquiv.injective (h v)

/-- The value of a composite map at an object. -/
@[simp]
theorem posetNerveEval_comp (a : X ⟶ T) (f : T ⟶ nerve P) (v : X _⦋0⦌) :
    posetNerveEval (a ≫ f) v = posetNerveEval f (a.app _ v) := by rfl

/-- The value of the identity at an object. -/
@[simp]
theorem posetNerveEval_id (v : (nerve P) _⦋0⦌) : posetNerveEval (𝟙 _) v = v.obj 0 := by rfl

/-- The constant map at an element of a partially ordered set. -/
def constant (T : SSet.{u}) (p : P) : T ⟶ nerve P :=
  SSet.const (nerveEquiv.symm p)

/-- The value of a constant map. -/
@[simp]
theorem posetNerveEval_constant (p : P) (v : T _⦋0⦌) : posetNerveEval (constant T p) v = p := by
  have h {Y : SSet.{u}} (y : Y _⦋0⦌) : (SSet.const y : T ⟶ Y).app (op ⦋0⦌) v = y := by
    rw [SSet.const_app]
    simp
  exact congrArg (fun t : (nerve P) _⦋0⦌ ↦ t.obj 0) (h (nerveEquiv.symm p))

/-- A constant map to the nerve of a partially ordered set is the constant map at an element. -/
theorem const_eq_constant (x : (nerve P) _⦋0⦌) :
    (SSet.const x : T ⟶ nerve P) = constant T (x.obj 0) := by
  have e : nerveEquiv.symm (x.obj 0) = x := nerveEquiv.symm_apply_apply x
  rw [constant, e]

/-- A map from a point to the nerve of a partially ordered set is constant. -/
theorem yonedaEquiv_symm_eq_constant (x : (nerve P) _⦋0⦌) :
    yonedaEquiv.symm x = constant (Δ[0] : SSet.{u}) (x.obj 0) := by
  refine yonedaEquiv.injective ?_
  have e : nerveEquiv.symm (x.obj 0) = x := nerveEquiv.symm_apply_apply x
  rw [Equiv.apply_symm_apply, constant, e, SSet.yonedaEquiv_const]

/-- The values of a map from a join on the first factor are below the values on the second
factor. -/
theorem posetNerveEval_le_of_join (f : simplicialJoin X Y ⟶ nerve P) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    posetNerveEval (simplicialJoinInl X Y ≫ f) x ≤ posetNerveEval (simplicialJoinInr X Y ≫ f) y :=
  (nervePosetJoinHomEquiv X Y P f).2 x y

/-- Maps whose values are comparable extend to the join. -/
theorem exists_join_hom (f : X ⟶ nerve P) (g : Y ⟶ nerve P)
    (h : ∀ x y, posetNerveEval f x ≤ posetNerveEval g y) :
    ∃ v : simplicialJoin X Y ⟶ nerve P, simplicialJoinInl X Y ≫ v = f ∧
      simplicialJoinInr X Y ≫ v = g :=
  ⟨(nervePosetJoinHomEquiv X Y P).symm ⟨(f, g), h⟩, nervePosetJoinHomEquiv_symm_inl _,
    nervePosetJoinHomEquiv_symm_inr _⟩

/-- The inclusion of the nerve of a subset in the nerve of a larger subset. -/
def subsetMap (h : S ⊆ S') : nerve S ⟶ nerve S' :=
  nerveMap (Monotone.functor (f := Set.inclusion h) fun _ _ hab ↦ hab)

/-- The inclusion of the nerve of a subset in the nerve of the whole set. -/
def subsetInclusion (S : Set P) : nerve S ⟶ nerve P :=
  nerveMap (Monotone.functor (f := Subtype.val) fun _ _ hab ↦ hab)

/-- The inclusion of the nerve of a subset does not change values. -/
theorem posetNerveEval_subsetInclusion (f : T ⟶ nerve S) (v : T _⦋0⦌) :
    posetNerveEval (f ≫ subsetInclusion S) v = (posetNerveEval f v).1 := by rfl

/-- The map between the nerves of two subsets does not change values. -/
theorem posetNerveEval_subsetMap (h : S ⊆ S') (f : T ⟶ nerve S) (v : T _⦋0⦌) :
    posetNerveEval (f ≫ subsetMap h) v = Set.inclusion h (posetNerveEval f v) := by rfl

/-- The map between the nerves of two subsets on objects. -/
theorem subsetMap_app_obj (h : S ⊆ S') (x : (nerve S) _⦋0⦌) :
    ((subsetMap h).app _ x).obj 0 = Set.inclusion h (x.obj 0) := by
  rfl

/-- The maps between nerves of subsets are compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem subsetMap_inclusion (h : S ⊆ S') :
    subsetMap h ≫ subsetInclusion S' = subsetInclusion S := by
  rfl

/-- The maps between nerves of subsets are compatible with composition. -/
@[reassoc (attr := simp)]
theorem subsetMap_comp (h : S ⊆ S') (h' : S' ⊆ S'') :
    subsetMap h ≫ subsetMap h' = subsetMap (h.trans h') := by
  rfl

/-- The inclusion of the nerve of a subset is a monomorphism. -/
instance mono_subsetInclusion (S : Set P) : Mono (subsetInclusion S) :=
  ⟨fun _ _ e ↦ hom_ext_of_posetNerveEval fun v ↦ Subtype.ext
    (congrArg (fun t : _ ⟶ nerve P ↦ posetNerveEval t v) e)⟩

/-- The map between the nerves of two subsets is a monomorphism. -/
instance mono_subsetMap (h : S ⊆ S') : Mono (subsetMap h) :=
  mono_of_mono_fac (subsetMap_inclusion h)

/-- The restriction of a constant map to a larger subset is constant. -/
@[reassoc (attr := simp)]
theorem constant_subsetMap (h : S ⊆ S') (p : S) :
    constant T p ≫ subsetMap h = constant T (Set.inclusion h p) :=
  hom_ext_of_posetNerveEval fun v ↦ by rw [posetNerveEval_subsetMap, posetNerveEval_constant,
    posetNerveEval_constant]

/-- An object belongs to the nerve of a subset if and only if its value belongs to the subset. -/
theorem mem_range_subsetMap_iff (h : S ⊆ S') (f : T ⟶ nerve S') (v : T _⦋0⦌) :
    f.app _ v ∈ Set.range ((subsetMap h).app (op ⦋0⦌)) ↔ (posetNerveEval f v).1 ∈ S := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hv ↦ ⟨nerveEquiv.symm ⟨_, hv⟩, nerveEquiv.injective rfl⟩⟩
  have e : posetNerveEval f v = Set.inclusion h (x.obj 0) :=
    congrArg (fun t : (nerve S') _⦋0⦌ ↦ t.obj 0) hx.symm
  rw [e]
  exact (x.obj 0).2

/-- A map to the nerve of `P` with values in `S` is a map to the nerve of `S`. -/
theorem exists_lift_subsetInclusion (f : T ⟶ nerve P) (h : ∀ v, posetNerveEval f v ∈ S) :
    ∃ f', f' ≫ subsetInclusion S = f := by
  let E := nervePosetHomEquiv T S
  let f' := E.symm ⟨fun v ↦ ⟨posetNerveEval f v, h v⟩, fun e ↦ (nervePosetHomEquiv T P f).2 e⟩
  refine ⟨f', hom_ext_of_posetNerveEval fun v ↦ ?_⟩
  have h' : (E f').1 v = ⟨posetNerveEval f v, h v⟩ := by rw [Equiv.apply_symm_apply]
  exact (posetNerveEval_subsetInclusion f' v).trans (congrArg Subtype.val h')

/-- The nerve of a subset is a full subcategory of the nerve of a larger subset. -/
theorem isFullOnVertices_subsetMap (h : S ⊆ S') : IsFullOnVertices (subsetMap h) := by
  refine isFullOnVertices_of_exists_lift fun n s hs ↦ ?_
  obtain ⟨t, ht⟩ := exists_lift_subsetInclusion (S := S) (s ≫ subsetInclusion S') fun v ↦
    (mem_range_subsetMap_iff h s v).1 (hs v)
  exact ⟨t, by rw [← cancel_mono (subsetInclusion S'), Category.assoc, subsetMap_inclusion, ht]⟩

end

end HigherAlgebra.Nerve
