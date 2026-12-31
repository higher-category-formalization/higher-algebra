module

public import HigherAlgebra.Nerve.ArrowValues
public import HigherAlgebra.Nerve.FacePositions
public import HigherAlgebra.Pointed.SuspensionGridMaps
import HigherAlgebra.Limits.TransformationsOnSieves
import HigherAlgebra.Nerve.OneDimensionalDiagrams
import HigherAlgebra.Stable.ColimitsOfCofiberDiagrams

/-!
# Suspension grids and the last face of a simplex

Let `H` be a suspension grid on the pairs `(i, j)` with `0 ≤ i, j ≤ n + 1`. The restriction of `H`
along the positions of the faces of the `(n + 1)`-simplex is a suspension cube, and so is its
restriction along the positions of the faces of the `n`-simplex. We construct one diagram that
contains both cubes and the square of `H` on the vertices `n, n + 1`.

An object of the index category `BoundaryIndex n` is a pair of a face `f` of the `(n + 1)`-simplex
and a corner `(i, e)` of a square, where the last vertex is not a vertex of `f` if `i = 0`. So the
corner `(0, 0)` has the faces of the `n`-simplex (`lowerFaces`), the corner `(1, 1)` has all faces
(`upperFaces`), and the empty face has all four corners (`emptySquare`).

The functor `boundaryPosition` extends the positions of the faces to `BoundaryIndex n`. The diagram
`H ∘ boundaryPosition` is a left Kan extension of its restriction to the nonempty faces
(`isPointwiseLeftKan_boundaryPosition`), and most of its values at the nonempty faces are zero. So a
transformation from it to a diagram `W` can be constructed from one morphism, if `W` has enough zero
objects (`IsSectionGrid.exists_homotopy_boundaryPosition`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherAlgebra.SimplexCategory
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplexCategory.Faces

variable {n : ℕ}

/-! ### The faces without the last vertex -/

private theorem mono_inclusion_map {a b : SimplexCategory} (f : a ⟶ b) [Mono f] :
    Mono (AugmentedSimplexCategory.inclusion.map f) := ⟨fun {c} g h e ↦ by
  cases c with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of c => exact congrArg AugmentedSimplexCategory.inclusion.map ((cancel_mono f).1
      (AugmentedSimplexCategory.inclusion.map_injective e : WithInitial.down g ≫ f = _))⟩

private theorem mono_comp_δ {a : AugmentedSimplexCategory}
    (f : a ⟶ AugmentedSimplexCategory.inclusion.obj ⦋n⦌) [Mono f] (j : Fin (n + 2)) :
    Mono (f ≫ AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j)) :=
  have := mono_inclusion_map (SimplexCategory.δ j)
  mono_comp _ _

/-- The face of the `(n + 1)`-simplex without the vertex `j`. -/
abbrev coface (j : Fin (n + 2)) : Faces (n + 1) :=
  op ⟨Over.mk (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j)),
    by exact mono_inclusion_map (SimplexCategory.δ j), Int.ofNat_le.2 n.le_succ⟩

private theorem const_comp_δ (i : Fin (n + 1)) (j : Fin (n + 2)) :
    AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j) =
      AugmentedSimplexCategory.inclusion.map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (j.succAbove i)) :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

/-- The vertices of `coface j` are the vertices different from `j`. -/
theorem mem_vertices_coface {i j : Fin (n + 2)} : i ∈ vertices (coface j) ↔ i ≠ j := by
  rw [mem_vertices]
  constructor
  · rintro ⟨v, hv⟩ rfl
    have h : WithInitial.down v ≫ SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i :=
      AugmentedSimplexCategory.inclusion.map_injective hv
    exact Fin.succAbove_ne i ((WithInitial.down v).toOrderHom 0)
      (congrArg (fun z ↦ z.toOrderHom 0) h)
  · intro h
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
    exact ⟨_, const_comp_δ i j⟩

/-- A face of the `n`-simplex as a face of the `(n + 1)`-simplex without the last vertex. -/
abbrev withoutLast (n : ℕ) : Faces n ⥤ Faces (n + 1) where
  obj f := op ⟨Over.mk (f.unop.obj.hom ≫
      AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (Fin.last (n + 1)))),
    by
      have := f.unop.property.1
      exact mono_comp_δ _ _, f.unop.property.2.trans (Int.ofNat_le.2 n.le_succ)⟩
  map r := Quiver.Hom.op (ObjectProperty.homMk (Over.homMk r.unop.hom.left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w r.unop.hom)))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The vertices of a face of the `n`-simplex as a face of the `(n + 1)`-simplex. -/
theorem vertices_withoutLast (f : Faces n) :
    vertices ((withoutLast n).obj f) = (vertices f).map Fin.castSuccEmb := by
  have := mono_inclusion_map (SimplexCategory.δ (Fin.last (n + 1)))
  ext i
  rw [mem_vertices, Finset.mem_map]
  constructor
  · rintro ⟨v, hv⟩
    let t : ⦋0⦌ ⟶ ⦋n⦌ := WithInitial.down (v ≫ f.unop.obj.hom)
    have h : t ≫ SimplexCategory.δ (Fin.last (n + 1)) = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i :=
      AugmentedSimplexCategory.inclusion.map_injective
        ((CategoryTheory.Functor.map_comp _ _ _).trans ((Category.assoc _ _ _).trans hv))
    have hi : (Fin.last (n + 1)).succAbove (t.toOrderHom 0) = i :=
      congrArg (fun z ↦ z.toOrderHom 0) h
    refine ⟨t.toOrderHom 0, mem_vertices.2 ⟨v, ?_⟩, (Fin.succAbove_last_apply _).symm.trans hi⟩
    rw [← cancel_mono (AugmentedSimplexCategory.inclusion.map
      (SimplexCategory.δ (Fin.last (n + 1)))), const_comp_δ, hi]
    exact (Category.assoc _ _ _).trans hv
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨v, hv⟩ := mem_vertices.1 hi
    refine ⟨v, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans
      ((const_comp_δ _ _).trans ?_))⟩
    rw [Fin.succAbove_last_apply]
    rfl

private theorem last_notMem (f : Faces n) :
    Fin.last (n + 1) ∉ vertices ((withoutLast n).obj f) := by
  rw [vertices_withoutLast, Finset.mem_map]
  rintro ⟨i, -, hi⟩
  exact (Fin.castSucc_lt_last i).ne hi

/-- A face without the last vertex is a face of the `n`-simplex. -/
theorem exists_withoutLast_eq {f : Faces (n + 1)} (h : Fin.last (n + 1) ∉ vertices f) :
    ∃ g, (withoutLast n).obj g = f := by
  obtain ⟨g, hg⟩ := vertices_surjective ((vertices f).preimage Fin.castSucc
    (Fin.castSucc_injective _).injOn)
  refine ⟨g, vertices_injective ?_⟩
  rw [vertices_withoutLast, hg]
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_preimage.1 hi
  · intro hi
    have hi' : i ≠ Fin.last _ := fun e ↦ h (e ▸ hi)
    exact ⟨i.castPred hi', Finset.mem_preimage.2 (by rwa [Fin.castSucc_castPred]),
      Fin.castSucc_castPred _ _⟩

/-- The empty face of the `n`-simplex is the empty face of the `(n + 1)`-simplex. -/
theorem withoutLast_empty : (withoutLast n).obj (empty n) = empty (n + 1) :=
  vertices_injective (by rw [vertices_withoutLast, vertices_empty, vertices_empty]; rfl)

private theorem eq_empty {f : Faces n} (h : ¬ IsNonempty n f) : f = empty n :=
  vertices_injective ((Finset.not_nonempty_iff_eq_empty.1 fun h' ↦ h (isNonempty_iff.2 h')).trans
    vertices_empty.symm)

/-! ### The index category -/

/-- The property of a pair of a face `f` and a corner `(i, e)` that the last vertex is not in `f`
if `i = 0`. -/
abbrev IsBoundaryIndex (n : ℕ) : ObjectProperty (Faces (n + 1) × (Fin 2 × Fin 2)) := fun x ↦
  x.2.1 = 0 → Fin.last (n + 1) ∉ vertices x.1

/-- The pairs of a face `f` of the `(n + 1)`-simplex and a corner `(i, e)` such that the last vertex
is not in `f` if `i = 0`. -/
abbrev BoundaryIndex (n : ℕ) : Type := (IsBoundaryIndex n).FullSubcategory

instance : Quiver.IsThin (BoundaryIndex n) := fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _
  (_root_.Prod.ext (Subsingleton.elim _ _)
    (_root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩

/-- The faces of the `n`-simplex at the corner `(0, e)`. -/
abbrev lowerFaces (n : ℕ) (e : Fin 2) : Faces n ⥤ BoundaryIndex n :=
  (IsBoundaryIndex n).lift (Functor.prod' (withoutLast n) ((Functor.const _).obj (0, e)))
    fun f _ ↦ by exact last_notMem f

/-- The faces of the `(n + 1)`-simplex at the corner `(1, e)`. -/
abbrev upperFaces (n : ℕ) (e : Fin 2) : Faces (n + 1) ⥤ BoundaryIndex n :=
  (IsBoundaryIndex n).lift (Functor.prod' (𝟭 _) ((Functor.const _).obj (1, e)))
    fun _ h ↦ (one_ne_zero (α := Fin 2) h).elim

/-- The four corners at the empty face. -/
abbrev emptySquare (n : ℕ) : Fin 2 × Fin 2 ⥤ BoundaryIndex n :=
  (IsBoundaryIndex n).lift (Functor.prod' ((Functor.const _).obj (empty (n + 1))) (𝟭 _))
    fun _ _ ↦ by simp

private theorem nonempty_hom {x y : BoundaryIndex n} (h : vertices y.obj.1 ⊆ vertices x.obj.1)
    (h₁ : x.obj.2.1 ≤ y.obj.2.1) (h₂ : x.obj.2.2 ≤ y.obj.2.2) : Nonempty (x ⟶ y) :=
  ⟨ObjectProperty.homMk ((nonempty_hom_iff.2 h).some, (homOfLE h₁, homOfLE h₂))⟩

private theorem le_of_hom {x y : BoundaryIndex n} (r : x ⟶ y) :
    vertices y.obj.1 ⊆ vertices x.obj.1 ∧ x.obj.2.1 ≤ y.obj.2.1 ∧ x.obj.2.2 ≤ y.obj.2.2 :=
  ⟨vertices_subset r.hom.1, leOfHom r.hom.2.1, leOfHom r.hom.2.2⟩

private theorem ext_index {x y : BoundaryIndex n} (h : vertices x.obj.1 = vertices y.obj.1)
    (h₁ : x.obj.2.1 = y.obj.2.1) (h₂ : x.obj.2.2 = y.obj.2.2) : x = y :=
  ObjectProperty.FullSubcategory.ext
    (_root_.Prod.ext (vertices_injective h) (_root_.Prod.ext h₁ h₂))

/-! ### Positions -/

/-- The set `S` with the element `a` added if `e = 0`. -/
abbrev insertIfZero (a : Fin (n + 2)) (e : Fin 2) (S : Finset (Fin (n + 2))) :
    Finset (Fin (n + 2)) := if e = 0 then insert a S else S

private theorem insertIfZero_subset {a : Fin (n + 2)} {e e' : Fin 2} (h : e ≤ e')
    {S S' : Finset (Fin (n + 2))} (hS : S' ⊆ S) : insertIfZero a e' S' ⊆ insertIfZero a e S := by
  unfold insertIfZero
  split_ifs with h₁ h₂ h₂
  · exact Finset.insert_subset_insert _ hS
  · omega
  · exact hS.trans (Finset.subset_insert _ _)
  · exact hS

/-- The position of an index `(f, (i, e))` is the pair of the least vertex of `f` and the greatest
vertex that is not in `f`. Here we add the vertex `n` to `f` in the first component if `i = 0`, and
we add the last vertex to `f` in the second component if `e = 0`. -/
@[expose] noncomputable def boundaryPosition (n : ℕ) :
    BoundaryIndex n ⥤ Fin (n + 2) × Fin (n + 2) where
  obj x := ((insertIfZero (Fin.last n).castSucc x.obj.2.1 (vertices x.obj.1)).inf id,
    (insertIfZero (Fin.last (n + 1)) x.obj.2.2 (vertices x.obj.1))ᶜ.sup id)
  map r := (homOfLE (Finset.inf_mono (by
      exact insertIfZero_subset (leOfHom r.hom.2.1) (vertices_subset r.hom.1))),
    homOfLE (Finset.sup_mono (Finset.compl_subset_compl.2 (by
      exact insertIfZero_subset (leOfHom r.hom.2.2) (vertices_subset r.hom.1)))))
  map_id _ := _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private theorem functor_ext {E : Type} [SmallCategory E] {G G' : E ⥤ Fin (n + 1) × Fin (n + 1)}
    (h : ∀ x, G.obj x = G'.obj x) : G = G' :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦
    _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- On the faces at the corner `(1, 1)` we get the position of the face. -/
theorem upperFaces_comp_boundaryPosition :
    upperFaces n 1 ⋙ boundaryPosition n = position (n + 1) :=
  functor_ext fun _ ↦ rfl

/-- On the faces at the corner `(0, 0)` we get the position of the face in the `n`-simplex. -/
theorem lowerFaces_comp_boundaryPosition : lowerFaces n 0 ⋙ boundaryPosition n =
    position n ⋙ (Fin.castSuccFunctor (n + 1)).prod (Fin.castSuccFunctor (n + 1)) := by
  refine functor_ext fun f ↦ _root_.Prod.ext ?_ ?_
  · change (insert (Fin.last n).castSucc (vertices ((withoutLast n).obj f))).inf id =
      ((vertices f).inf id).castSucc
    rw [vertices_withoutLast]
    refine le_antisymm ?_ (Finset.le_inf fun b hb ↦ ?_)
    · by_cases h : (vertices f).Nonempty
      · obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_inf _ h id
        rw [e]
        exact Finset.inf_le (f := id)
          (Finset.mem_insert_of_mem (Finset.mem_map_of_mem Fin.castSuccEmb ha))
      · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.inf_empty, Fin.top_eq_last]
        exact Finset.inf_le (f := id) (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
      · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
        exact Fin.castSucc_le_castSucc_iff.2 (Finset.inf_le (f := id) hb')
  · change (insert (Fin.last (n + 1)) (vertices ((withoutLast n).obj f)))ᶜ.sup id =
      ((vertices f)ᶜ.sup id).castSucc
    rw [vertices_withoutLast]
    refine le_antisymm (Finset.sup_le fun b hb ↦ ?_) ?_
    · obtain ⟨h₁, h₂⟩ := not_or.1 (Finset.mem_insert.not.1 (Finset.mem_compl.1 hb))
      obtain ⟨b, rfl⟩ : ∃ b', Fin.castSucc b' = b := ⟨b.castPred h₁, Fin.castSucc_castPred _ _⟩
      exact Fin.castSucc_le_castSucc_iff.2 (Finset.le_sup (f := id) (Finset.mem_compl.2 fun h ↦
        h₂ (Finset.mem_map_of_mem Fin.castSuccEmb h)))
    · by_cases h : (vertices f)ᶜ.Nonempty
      · obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup _ h id
        rw [e]
        refine Finset.le_sup (f := id) (Finset.mem_compl.2 fun h ↦ ?_)
        rcases Finset.mem_insert.1 h with h | h
        · exact (Fin.castSucc_lt_last a).ne h
        · obtain ⟨b, hb, e⟩ := Finset.mem_map.1 h
          exact Finset.mem_compl.1 ha ((Fin.castSucc_injective _ e : b = a) ▸ hb)
      · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sup_empty]
        exact Fin.zero_le _

private theorem castSucc_last_mem : (Fin.last n).castSucc ∈ ({Fin.last (n + 1)} : Finset _)ᶜ :=
  Finset.mem_compl.2 fun h ↦ (Fin.castSucc_lt_last _).ne (Finset.mem_singleton.1 h)

/-- On the four corners at the empty face we get the last step of the grid. -/
theorem emptySquare_comp_boundaryPosition : emptySquare n ⋙ boundaryPosition n =
    (step (Fin.last n)).prod (step (Fin.last n)) := by
  refine functor_ext fun p ↦ ?_
  have h₀ : (insert (Fin.last n).castSucc (vertices (empty (n + 1)))).inf id =
      (Fin.last n).castSucc := by simp
  have h₁ : (vertices (empty (n + 1))).inf id = Fin.last (n + 1) := by simp [Fin.top_eq_last]
  have h₂ : (insert (Fin.last (n + 1)) (vertices (empty (n + 1))))ᶜ.sup id =
      (Fin.last n).castSucc := by
    rw [vertices_empty, insert_empty_eq]
    refine le_antisymm (Finset.sup_le fun b hb ↦ ?_) (Finset.le_sup (f := id) castSucc_last_mem)
    exact Fin.le_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last _)
      fun h ↦ Finset.mem_compl.1 hb (Finset.mem_singleton.2 h))
  have h₃ : (vertices (empty (n + 1)))ᶜ.sup id = Fin.last (n + 1) := by
    rw [vertices_empty, Finset.compl_empty]
    exact le_antisymm (Fin.le_last _) (Finset.le_sup (f := id) (Finset.mem_univ _))
  obtain ⟨p, q⟩ := p
  fin_cases p <;> fin_cases q
  exacts [_root_.Prod.ext h₀ h₂, _root_.Prod.ext h₀ h₃, _root_.Prod.ext h₁ h₂,
    _root_.Prod.ext h₁ h₃]

end HigherAlgebra.SimplexCategory.Faces

namespace HigherAlgebra.Pointed

open HigherAlgebra.SimplexCategory.Faces

variable {n : ℕ} {C : SSet.{u}} [C.Quasicategory]

/-! ### The left Kan extension condition -/

section Kan

variable {E J : Type} [SmallCategory E] [SmallCategory J] [Quiver.IsThin E] [Quiver.IsThin J]

private theorem isLeftKanAt_comp_iff_of_isThin {r : E ⥤ J} {P' : ObjectProperty E}
    {P : ObjectProperty J} {e : E} (hP : ∀ z, P' z → P (r.obj z))
    (h : ∀ y, P y → (y ⟶ r.obj e) → ∃ z, P' z ∧ Nonempty (y ⟶ r.obj z) ∧ Nonempty (z ⟶ e) ∧
      ∀ z', P' z' → (y ⟶ r.obj z') → (z' ⟶ e) → Nonempty (z ⟶ z')) (F : smallNerve.{u} J ⟶ C) :
    IsLeftKanAt P' (smallNerveMap r ≫ F) e ↔ IsLeftKanAt P F (r.obj e) :=
  isLeftKanAt_comp_iff hP (fun y hy f ↦ by
    obtain ⟨z, hz, ⟨g⟩, ⟨k⟩, hu⟩ := h y hy f
    refine ⟨z, hz, g, k, Subsingleton.elim _ _, fun z' hz' g' k' _ ↦ ?_⟩
    obtain ⟨l⟩ := hu z' hz' g' k'
    exact ⟨l, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩) F

/-- If the objects of `P` over `d` have a final object `t`, then the left Kan extension condition at
`d` holds if and only if `F t ⟶ F d` is an isomorphism. -/
private theorem isLeftKanAt_iff_isIso {P : ObjectProperty J} {F : smallNerve.{u} J ⟶ C} {t d : J}
    (ht : P t) (k : t ⟶ d) (h : ∀ y, P y → (y ⟶ d) → Nonempty (y ⟶ t)) :
    IsLeftKanAt P F d ↔ IsIso (smallHom F k) :=
  let X : CostructuredArrow P.ι d := .mk (Y := (⟨t, ht⟩ : P.FullSubcategory)) k
  isColimitDiagram_inducedCommaCone_iff_isIso (isFullInclusion_ι P).property
    (CostructuredArrow.mk (S := smallFunctor P.ι) (Y := AsSmall.up.obj X.left)
      (AsSmall.up.map X.hom))
    (existsUnique_smallFunctor X fun x hx f ↦ by
      obtain ⟨g⟩ := h x hx f
      exact ⟨g, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩) F

end Kan

/-- The indices with a nonempty face. -/
abbrev IsNonemptyIndex (n : ℕ) : ObjectProperty (BoundaryIndex n) := fun x ↦
  IsNonempty (n + 1) x.obj.1

private theorem isLeftKanAt_upperFaces_iff (V : smallNerve.{u} (BoundaryIndex n) ⟶ C) (e : Fin 2)
    (f : Faces (n + 1)) : IsLeftKanAt (IsNonempty (n + 1)) (smallNerveMap (upperFaces n e) ≫ V) f ↔
      IsLeftKanAt (IsNonemptyIndex n) V ((upperFaces n e).obj f) :=
  isLeftKanAt_comp_iff_of_isThin (r := upperFaces n e) (P' := IsNonempty (n + 1))
    (P := IsNonemptyIndex n) (fun _ h ↦ h) (fun y hy r ↦ by
    obtain ⟨h, -, h₂⟩ := le_of_hom r
    exact ⟨y.obj.1, hy, nonempty_hom subset_rfl (Fin.le_last _) h₂, nonempty_hom_iff.2 h,
      fun z _ g _ ↦ nonempty_hom_iff.2 (le_of_hom g).1⟩) V

private theorem isNonempty_withoutLast {f : Faces n} :
    IsNonempty (n + 1) ((withoutLast n).obj f) ↔ IsNonempty n f := Iff.rfl

private theorem isLeftKanAt_lowerFaces_iff (V : smallNerve.{u} (BoundaryIndex n) ⟶ C) (e : Fin 2)
    (f : Faces n) : IsLeftKanAt (IsNonempty n) (smallNerveMap (lowerFaces n e) ≫ V) f ↔
      IsLeftKanAt (IsNonemptyIndex n) V ((lowerFaces n e).obj f) :=
  isLeftKanAt_comp_iff_of_isThin (r := lowerFaces n e) (P' := IsNonempty n)
    (P := IsNonemptyIndex n) (fun _ h ↦ h) (fun y hy r ↦ by
    obtain ⟨h, h₁, h₂⟩ := le_of_hom r
    have h₃ : y.obj.2.1 = 0 := le_antisymm h₁ (Fin.zero_le _)
    obtain ⟨z, hz⟩ := exists_withoutLast_eq (y.property h₃)
    have key {z z' : Faces n} (h : vertices ((withoutLast n).obj z') ⊆
        vertices ((withoutLast n).obj z)) : Nonempty (z ⟶ z') := by
      rw [vertices_withoutLast, vertices_withoutLast, Finset.map_subset_map] at h
      exact nonempty_hom_iff.2 h
    rw [← hz] at h
    refine ⟨z, isNonempty_withoutLast.1 (hz.symm ▸ hy),
      nonempty_hom (hz.symm ▸ subset_rfl) h₁ h₂, key h, fun z' _ g _ ↦ key ?_⟩
    rw [hz]
    exact (le_of_hom g).1) V

variable {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  {H : smallNerve.{u} (Fin (n + 2) × Fin (n + 2)) ⟶ C}

omit [C.Quasicategory] in
/-- The restriction of a grid to the pairs `(i, j)` with `0 ≤ i, j ≤ n`. -/
theorem IsSectionGrid.castSucc (hH : IsSectionGrid s H) :
    IsSectionGrid s
      (smallNerveMap ((Fin.castSuccFunctor (n + 1)).prod (Fin.castSuccFunctor (n + 1))) ≫ H) where
  isZero i j h := (congrArg (IsZero C) (app_smallNerveMap_comp _ H rfl)).mpr
    (hH.isZero _ _ fun e ↦ h (Fin.castSucc_injective _ e))
  square_eq k := by
    have e : (step k).prod (step k) ⋙
        (Fin.castSuccFunctor (n + 1)).prod (Fin.castSuccFunctor (n + 1)) =
        (step k.castSucc).prod (step k.castSucc) :=
      functor_ext fun p ↦ by
        obtain ⟨p, q⟩ := p
        fin_cases p <;> fin_cases q <;> rfl
    rw [app_smallNerveMap_comp _ H rfl]
    refine Eq.trans ?_ (hH.square_eq k.castSucc)
    rw [← e]
    rfl

private theorem isIso_of_eq {p q : Fin (n + 1) × Fin (n + 1)} (h : p = q) (r : p ⟶ q) :
    IsIso r := by
  subst h
  exact ⟨r, _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _),
    _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private theorem inf_insert_last (S : Finset (Fin (n + 2))) :
    (insert (Fin.last (n + 1)) S).inf id = S.inf id := by
  rw [Finset.inf_insert]
  exact inf_eq_right.2 (Fin.le_last _)

/-- The position of an index `(f, (1, e))` is `(0, 0)` if `f` contains all vertices, or if `e = 0`
and `f` contains all vertices but the last. -/
theorem boundaryPosition_eq_zero {f : Faces (n + 1)} {i e : Fin 2}
    (h : IsBoundaryIndex n (f, (i, e))) (hi : i = 1)
    (hf : insertIfZero (Fin.last (n + 1)) e (vertices f) = Finset.univ) :
    (boundaryPosition n).obj ⟨(f, (i, e)), h⟩ = (0, 0) := by
  subst hi
  refine _root_.Prod.ext ?_ ?_
  · change (vertices f).inf id = 0
    have h₁ : (insert (Fin.last (n + 1)) (vertices f)).inf id = 0 := by
      have h₂ : insert (Fin.last (n + 1)) (vertices f) = Finset.univ := by
        unfold insertIfZero at hf
        split_ifs at hf
        exacts [hf, by rw [hf]; simp]
      rw [h₂]
      exact le_antisymm (Finset.inf_le (f := id) (Finset.mem_univ 0)) (Fin.zero_le _)
    rwa [inf_insert_last] at h₁
  · change (insertIfZero (Fin.last (n + 1)) e (vertices f))ᶜ.sup id = 0
    rw [hf, Finset.compl_univ, Finset.sup_empty, bot_eq_zero]

/-- The diagram given by a grid is a left Kan extension of its restriction to the nonempty faces. -/
theorem IsSectionGrid.isPointwiseLeftKan_boundaryPosition (hs : IsSuspensionSection s)
    (hH : IsSectionGrid s H) : IsPointwiseLeftKan (smallProperty (IsNonemptyIndex n))
      (smallNerveMap (boundaryPosition n) ≫ H) := by
  refine isPointwiseLeftKan_iff_isLeftKanAt_of_not.2 fun d hd ↦ ?_
  obtain ⟨⟨f, ⟨i, e⟩⟩, h⟩ := d
  obtain rfl : f = empty (n + 1) := eq_empty hd
  have hi : i = 0 ∨ i = 1 := by omega
  have he : e = 0 ∨ e = 1 := by omega
  rcases hi with rfl | rfl
  · have h₁ : (⟨(empty (n + 1), (0, e)), h⟩ : BoundaryIndex n) = (lowerFaces n e).obj (empty n) :=
      ObjectProperty.FullSubcategory.ext (_root_.Prod.ext withoutLast_empty.symm rfl)
    rw [h₁, ← isLeftKanAt_lowerFaces_iff]
    rcases he with rfl | rfl
    · have h₂ : smallNerveMap (lowerFaces n 0) ≫ smallNerveMap (boundaryPosition n) ≫ H =
          smallNerveMap (position n) ≫
            smallNerveMap
              ((Fin.castSuccFunctor (n + 1)).prod (Fin.castSuccFunctor (n + 1))) ≫ H :=
        congrArg (fun r ↦ smallNerveMap r ≫ H) lowerFaces_comp_boundaryPosition
      rw [h₂]
      exact isPointwiseLeftKan_iff_isLeftKanAt.1
        (Faces.isPointwiseLeftKan_position (hH.castSucc.isPushoutSquare hs)) _
    · refine isLeftKanAt_of_isZero fun f ↦ ?_
      refine (congrArg (IsZero C) (app_smallNerveMap_comp (lowerFaces n 1 ⋙ boundaryPosition n) H
        rfl)).mpr (hH.isZero _ _ (ne_of_lt ?_))
      refine (Finset.inf_le (f := id) (Finset.mem_insert_self _ _)).trans_lt
        ((Fin.castSucc_lt_last _).trans_le ?_)
      exact Finset.le_sup (f := id) (Finset.mem_compl.2 (last_notMem f))
  · have h₁ : (⟨(empty (n + 1), (1, e)), h⟩ : BoundaryIndex n) =
      (upperFaces n e).obj (empty (n + 1)) := rfl
    rw [h₁, ← isLeftKanAt_upperFaces_iff]
    rcases he with rfl | rfl
    · -- The value at a face does not change if we add the last vertex.
      let P : ObjectProperty (Faces (n + 1)) := fun f ↦ Fin.last (n + 1) ∈ vertices f
      have h₂ (f : Faces (n + 1)) : IsLeftKanAt P (smallNerveMap (upperFaces n 0) ≫
          smallNerveMap (boundaryPosition n) ≫ H) f := by
        obtain ⟨t, ht⟩ := vertices_surjective (insert (Fin.last (n + 1)) (vertices f))
        obtain ⟨k⟩ : Nonempty (t ⟶ f) :=
          nonempty_hom_iff.2 (ht ▸ Finset.subset_insert _ _)
        refine (isLeftKanAt_iff_isIso (t := t) (show Fin.last (n + 1) ∈ vertices t from
          ht ▸ Finset.mem_insert_self _ _) k
          fun y hy r ↦ nonempty_hom_iff.2 ?_).2 ?_
        · rw [ht]
          exact Finset.insert_subset hy (vertices_subset r)
        · refine (isIso_smallHom_smallNerveMap_comp_iff (upperFaces n 0 ⋙ boundaryPosition n) H
            k).2 ?_
          have := isIso_of_eq (_root_.Prod.ext ?_ ?_) ((upperFaces n 0 ⋙ boundaryPosition n).map k)
          · exact isIso_smallHom _ _
          · change (vertices t).inf id = (vertices f).inf id
            rw [ht, inf_insert_last]
          · change (insert _ (vertices t))ᶜ.sup id = (insert _ (vertices f))ᶜ.sup id
            rw [ht, Finset.insert_idem]
      refine isPointwiseLeftKan_iff_isLeftKanAt.1
        ((isPointwiseLeftKan_smallProperty_iff_of_le (P₀ := P)
          (fun f hf ↦ isNonempty_iff.2 ⟨_, hf⟩) fun f _ ↦ h₂ f).2
            (isPointwiseLeftKan_iff_isLeftKanAt.2 h₂)) _
    · have h₂ : smallNerveMap (upperFaces n 1) ≫ smallNerveMap (boundaryPosition n) ≫ H =
          smallNerveMap (position (n + 1)) ≫ H :=
        congrArg (fun r ↦ smallNerveMap r ≫ H) upperFaces_comp_boundaryPosition
      rw [h₂]
      exact isPointwiseLeftKan_iff_isLeftKanAt.1
        (Faces.isPointwiseLeftKan_position (hH.isPushoutSquare hs)) _

/-! ### Transformations out of the diagram -/

/-- The indices `(f, (i, e))` such that the face `f` has at least `n + 1 + e` vertices. At the other
nonempty faces the diagram given by a grid is zero. -/
abbrev IsLargeIndex (n : ℕ) : ObjectProperty (BoundaryIndex n) := fun x ↦
  n + 1 + x.obj.2.2.val ≤ (vertices x.obj.1).card

omit [C.Quasicategory] in
/-- A nonempty face that is not large has a position outside the diagonal. -/
private theorem isZero_of_not_isLargeIndex (hH : IsSectionGrid s H) {x : BoundaryIndex n}
    (hx : IsNonemptyIndex n x) (hx' : ¬ IsLargeIndex n x) :
    IsZero C ((smallNerveMap (boundaryPosition n) ≫ H).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj x))) := by
  refine (congrArg (IsZero C) (app_smallNerveMap_comp _ H rfl)).mpr (hH.isZero _ _ ?_)
  obtain ⟨⟨f, ⟨i, e⟩⟩, h⟩ := x
  change ¬ n + 1 + e.val ≤ (vertices f).card at hx'
  have hf : (vertices f).Nonempty := isNonempty_iff.1 hx
  have h₁ : (insertIfZero (Fin.last n).castSucc i (vertices f)).inf id =
      (insertIfZero (Fin.last (n + 1)) e (vertices f)).inf id := by
    refine Eq.trans (b := (vertices f).inf id) ?_ ?_
    · unfold insertIfZero
      split_ifs with hi
      · rw [Finset.inf_insert]
        obtain ⟨a, ha⟩ := hf
        refine inf_eq_right.2 ((Finset.inf_le (f := id) ha).trans (Fin.le_castSucc_iff.2 ?_))
        exact lt_of_le_of_ne (Fin.le_last _) fun e ↦ h hi ((show a = Fin.last (n + 1) from e) ▸ ha)
      · rfl
    · unfold insertIfZero
      split_ifs
      · exact (inf_insert_last _).symm
      · rfl
  refine fun h₂ ↦ inf_ne_sup_compl (S := insertIfZero (Fin.last (n + 1)) e (vertices f)) ?_ ?_
    (h₁.symm.trans h₂)
  · unfold insertIfZero
    split_ifs
    exacts [Finset.insert_nonempty _ _, hf]
  · intro h₃
    have h₄ := congrArg Finset.card h₃
    rw [Finset.card_fin] at h₄
    unfold insertIfZero at h₄
    split_ifs at h₄ with h₅
    · subst h₅
      have := Finset.card_insert_le (Fin.last (n + 1)) (vertices f)
      exact hx' (by change n + 1 + 0 ≤ _; lia)
    · exact hx' (by omega)

/-- In a category with at most one map between two objects, suppose that one of two composable maps
is always an identity, and that all objects but `b` have a map from `t`. Then a natural
transformation can be constructed from its component at `t`. -/
private theorem exists_natTrans {T E : Type*} [Category* T] [Category* E] [HasZeroMorphisms E]
    [Quiver.IsThin T] {A B : T ⥤ E} {t b m : T}
    (hT : ∀ {x y z : T}, (x ⟶ y) → (y ⟶ z) → x = y ∨ y = z)
    (ht : ∀ x, x ≠ b → Nonempty (t ⟶ x)) (hb : ∀ y, (b ⟶ y) → y = b ∨ y = m)
    (r : b ⟶ m) (hr : IsIso (B.map r)) (σ : A.obj t ⟶ B.obj t)
    (hσ : ∀ x (u : t ⟶ x), IsIso (A.map u) ∨ σ ≫ B.map u = 0) :
    ∃ c : A ⟶ B, c.app t = σ := by
  have h₁ (x : T) (h : Nonempty (t ⟶ x)) :
      ∃ c : A.obj x ⟶ B.obj x, ∀ u : t ⟶ x, A.map u ≫ c = σ ≫ B.map u := by
    obtain ⟨u⟩ := h
    suffices ∃ c, A.map u ≫ c = σ ≫ B.map u from
      this.imp fun c hc v ↦ Subsingleton.elim u v ▸ hc
    rcases hσ x u with h | h
    · exact ⟨inv (A.map u) ≫ σ ≫ B.map u, by simp⟩
    · exact ⟨0, by rw [h, comp_zero]⟩
  choose c₁ hc₁ using h₁
  classical
  have h₂ (x : T) : ∃ c : A.obj x ⟶ B.obj x, (∀ h, c = c₁ x h) ∧
      (∀ (_ : ¬ Nonempty (t ⟶ x)) (v : x ⟶ m) (h : Nonempty (t ⟶ m)),
        A.map v ≫ c₁ m h = c ≫ B.map v) := by
    by_cases h : Nonempty (t ⟶ x)
    · exact ⟨c₁ x h, fun _ ↦ rfl, fun h' ↦ absurd h h'⟩
    · obtain rfl : x = b := not_not.1 fun h' ↦ h (ht x h')
      by_cases hm : Nonempty (t ⟶ m)
      · refine ⟨A.map r ≫ c₁ m hm ≫ inv (B.map r), fun h' ↦ absurd h' h, fun _ v _ ↦ ?_⟩
        rw [Subsingleton.elim v r]
        simp
      · exact ⟨0, fun h' ↦ absurd h' h, fun _ _ h' ↦ absurd h' hm⟩
  choose c hc hc' using h₂
  have hct : c t = σ := by
    have h := hc₁ t ⟨𝟙 t⟩ (𝟙 t)
    rw [hc t ⟨𝟙 t⟩]
    simpa using h
  refine ⟨⟨c, fun x y f ↦ ?_⟩, hct⟩
  by_cases hxy : x = y
  · subst hxy
    rw [Subsingleton.elim f (𝟙 x)]
    simp
  by_cases hx : Nonempty (t ⟶ x)
  · obtain ⟨u⟩ := hx
    obtain rfl := (hT u f).resolve_right hxy
    rw [hct, hc y ⟨f⟩]
    exact hc₁ y ⟨f⟩ f
  · obtain rfl : x = b := not_not.1 fun h' ↦ hx (ht x h')
    obtain rfl := (hb y f).resolve_left (Ne.symm hxy)
    by_cases hy : Nonempty (t ⟶ y)
    · rw [hc y hy]
      exact hc' x hx f hy
    · exact absurd (not_not.1 fun h' ↦ hy (ht y h')).symm hxy

private theorem add_lt_add {x y : BoundaryIndex n} (r : x ⟶ y) (h : x ≠ y) :
    x.obj.2.1.val + x.obj.2.2.val + (vertices y.obj.1).card <
      y.obj.2.1.val + y.obj.2.2.val + (vertices x.obj.1).card := by
  obtain ⟨h₀, h₁, h₂⟩ := le_of_hom r
  by_contra h'
  have h₃ := Finset.card_le_card h₀
  have h₁' : x.obj.2.1.val ≤ y.obj.2.1.val := h₁
  have h₂' : x.obj.2.2.val ≤ y.obj.2.2.val := h₂
  exact h (ext_index (Finset.eq_of_subset_of_card_le h₀ (by lia)).symm (Fin.ext (by lia))
    (Fin.ext (by lia)))

private theorem card_le (x : BoundaryIndex n) :
    (vertices x.obj.1).card ≤ n + 1 + x.obj.2.1.val := by
  by_cases h : x.obj.2.1 = 0
  · obtain ⟨f, hf⟩ := exists_withoutLast_eq (x.property h)
    rw [← hf, vertices_withoutLast, Finset.card_map]
    exact (Finset.card_le_univ _).trans (by simp)
  · have h₁ : x.obj.2.1.val = 1 := by omega
    rw [h₁]
    exact (Finset.card_le_univ _).trans (by simp)

/-- One of two composable maps between large indices is an identity. -/
private theorem eq_or_eq {x y z : BoundaryIndex n} (hz : IsLargeIndex n z) (r : x ⟶ y)
    (r' : y ⟶ z) : x = y ∨ y = z := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  have h₃ := add_lt_add r h₁
  have h₄ := add_lt_add r' h₂
  have h₅ := card_le x
  change n + 1 + z.obj.2.2.val ≤ _ at hz
  omega

/-- The map from the whole simplex to the face without the vertex `j`. -/
abbrev toCoface (j : Fin (n + 2)) : whole (n + 1) ⟶ coface j :=
  Quiver.Hom.op (ObjectProperty.homMk (Over.homMk
    (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j)) (Category.comp_id _)))

/-- The map from the corner `(0, 0)` to the corner `(1, 0)` at a face of the `n`-simplex. -/
abbrev lowerToUpper (f : Faces n) :
    (lowerFaces n 0).obj f ⟶ (upperFaces n 0).obj ((withoutLast n).obj f) :=
  ObjectProperty.homMk (𝟙 _, (homOfLE (Fin.zero_le _), 𝟙 _))

private theorem card_withoutLast_whole :
    (vertices ((withoutLast n).obj (whole n))).card = n + 1 := by
  rw [vertices_withoutLast, Finset.card_map, vertices_whole, Finset.card_fin]

/-- A large index at a corner `(0, e)` is the largest face of the `n`-simplex at `(0, 0)`. -/
private theorem eq_lowerFaces_whole {x : BoundaryIndex n} (hx : IsLargeIndex n x)
    (h : x.obj.2.1 = 0) : x = (lowerFaces n 0).obj (whole n) := by
  have h₁ := card_le x
  change n + 1 + x.obj.2.2.val ≤ _ at hx
  rw [h] at h₁
  change _ ≤ n + 1 + 0 at h₁
  obtain ⟨f, hf⟩ := exists_withoutLast_eq (x.property h)
  refine ext_index ?_ h (Fin.ext (by change _ = 0; lia))
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [← hf]
    exact vertices_subset ((withoutLast n).map (nonempty_hom_iff.2 (by simp)).some)
  · exact card_withoutLast_whole.trans_le (by lia)

private instance {J : Type} [SmallCategory J] [Quiver.IsThin J] : Quiver.IsThin (AsSmall.{u} J) :=
  fun _ _ ↦ ⟨fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩

private instance {J : Type} [SmallCategory J] [Quiver.IsThin J] (P : ObjectProperty J) :
    Quiver.IsThin P.FullSubcategory :=
  fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- Let `W` be a diagram on `BoundaryIndex n` that is zero at the nonempty faces that are not large.
Let `σ` be a morphism from `H (0, 0)` to the value of `W` at the whole simplex and the corner
`(1, 0)`, and suppose that `σ` goes to zero at the face without the vertex `j`, if `j` is not the
last vertex. Then there is a transformation from the diagram given by `H` to `W` with the component
`σ`. -/
theorem IsSectionGrid.exists_homotopy_boundaryPosition [HasZeroMorphisms C.HomotopyCategory]
    (hs : IsSuspensionSection s) (hH : IsSectionGrid s H) {W : smallNerve.{u} (BoundaryIndex n) ⟶ C}
    (hW : ∀ x, IsNonemptyIndex n x → ¬ IsLargeIndex n x →
      IsZero C (W.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))))
    (hW' : IsIso (smallHom W (lowerToUpper (whole n)))) {x y : C _⦋0⦌}
    (hx : H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (0, 0))) = x)
    (hy : W.app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj ((upperFaces n 0).obj (whole (n + 1))))) = y)
    (σ : mk x ⟶ mk y) (hσ : ∀ j, j ≠ Fin.last (n + 1) → ∀ {y' : C _⦋0⦌} (f : mk y ⟶ mk y'),
      IsValue W ((upperFaces n 0).map (toCoface j)) f → σ ≫ f = 0) :
    ∃ α : SSet.Homotopy (smallNerveMap (boundaryPosition n) ≫ H) W,
      IsComponent α (AsSmall.up.obj ((upperFaces n 0).obj (whole (n + 1)))) σ := by
  let V := smallNerveMap (boundaryPosition n) ≫ H
  let Q : ObjectProperty (IsNonemptyIndex n).FullSubcategory := fun x ↦ IsLargeIndex n x.obj
  let Φ : Q.FullSubcategory ⥤ BoundaryIndex n := Q.ι ⋙ (IsNonemptyIndex n).ι
  have hw : n + 1 + 0 ≤ (vertices (whole (n + 1))).card := by simp
  let t : Q.FullSubcategory := ⟨⟨(upperFaces n 0).obj (whole (n + 1)), Int.natCast_nonneg _⟩, hw⟩
  let b : Q.FullSubcategory := ⟨⟨(lowerFaces n 0).obj (whole n), Int.natCast_nonneg n⟩,
    card_withoutLast_whole.ge⟩
  let m : Q.FullSubcategory := ⟨⟨(upperFaces n 0).obj ((withoutLast n).obj (whole n)),
    Int.natCast_nonneg n⟩, card_withoutLast_whole.ge⟩
  have hext {a a' : Q.FullSubcategory} (h : a.obj.obj = a'.obj.obj) : a = a' :=
    ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext h)
  let hom {a a' : Q.FullSubcategory} (r : a.obj.obj ⟶ a'.obj.obj) : a ⟶ a' :=
    ObjectProperty.homMk (ObjectProperty.homMk r)
  have ht : (boundaryPosition n).obj (Φ.obj t) = (0, 0) :=
    boundaryPosition_eq_zero _ rfl (by simp [insertIfZero])
  obtain rfl := (app_smallNerveMap_comp (Φ ⋙ boundaryPosition n) H ht).trans hx
  have hy' := (app_smallNerveMap_comp Φ W (a := t) rfl).symm
  obtain rfl := hy'.symm.trans hy
  have hT {x y z : AsSmall.{u} Q.FullSubcategory} (r : x ⟶ y) (r' : y ⟶ z) : x = y ∨ y = z :=
    (eq_or_eq (ULift.down z).property (ULift.down r).hom.hom (ULift.down r').hom.hom).imp
      (fun h ↦ ULift.ext (hext h)) fun h ↦ ULift.ext (hext h)
  -- The natural transformation on the large indices.
  obtain ⟨c, hc⟩ := exists_natTrans (T := AsSmall.{u} Q.FullSubcategory)
    (A := homotopyCategoryFunctor (smallNerveMap Φ ≫ V))
    (B := homotopyCategoryFunctor (smallNerveMap Φ ≫ W))
    (t := AsSmall.up.obj t) (b := AsSmall.up.obj b) (m := AsSmall.up.obj m)
    hT (fun x hx ↦ by
      by_cases h : (ULift.down x).obj.obj.obj.2.1 = 0
      · exact absurd (ULift.ext (hext (eq_lowerFaces_whole (ULift.down x).property h))) hx
      · obtain ⟨r⟩ := nonempty_hom (x := Φ.obj t) (y := (ULift.down x).obj.obj)
          (by change _ ⊆ vertices (whole (n + 1)); simp) (by change 1 ≤ _; omega) (Fin.zero_le _)
        exact ⟨⟨hom r⟩⟩)
    (fun y r ↦ by
      by_cases h : (ULift.down y).obj.obj.obj.2.1 = 0
      · exact .inl (ULift.ext (hext (eq_lowerFaces_whole (ULift.down y).property h)))
      · refine .inr (ULift.ext (hext ?_))
        have h₁ := le_of_hom (ULift.down r).hom.hom
        have h₂ : n + 1 + (ULift.down y).obj.obj.obj.2.2.val ≤ _ := (ULift.down y).property
        have h₃ := Finset.card_le_card h₁.1
        have h₄ : _ = n + 1 := card_withoutLast_whole (n := n)
        have h₅ := h₂.trans (h₃.trans h₄.le)
        refine ext_index (Finset.eq_of_subset_of_card_le h₁.1 ?_) (by change _ = 1; omega)
          (Fin.ext (by change _ = 0; lia))
        exact h₄.le.trans ((Nat.le_add_right _ _).trans h₂))
    (AsSmall.up.map (hom (lowerToUpper (whole n))))
    ((isIso_smallHom_smallNerveMap_comp_iff Φ W _).2 hW') σ fun x u ↦ by
      obtain ⟨u⟩ := u
      have hu : 1 ≤ (ULift.down x).obj.obj.obj.2.1 := (le_of_hom u.hom.hom).2.1
      by_cases h : insertIfZero (Fin.last (n + 1)) (ULift.down x).obj.obj.obj.2.2
        (vertices (ULift.down x).obj.obj.obj.1) = Finset.univ
      · refine .inl ((isIso_smallHom_smallNerveMap_comp_iff (Φ ⋙ boundaryPosition n) H u).2 ?_)
        have := isIso_of_eq (ht.trans (boundaryPosition_eq_zero (ULift.down x).obj.obj.property
          (le_antisymm (Fin.le_last _) hu) h).symm) ((Φ ⋙ boundaryPosition n).map u)
        exact @isIso_smallHom _ _ _ _ H _ _ _ this
      · right
        obtain ⟨j, hj⟩ : ∃ j, j ∉ insertIfZero (Fin.last (n + 1)) (ULift.down x).obj.obj.obj.2.2
          (vertices (ULift.down x).obj.obj.obj.1) := by
          simpa [Finset.eq_univ_iff_forall] using h
        have hx' : n + 1 + (ULift.down x).obj.obj.obj.2.2.val ≤
          (vertices (ULift.down x).obj.obj.obj.1).card := (ULift.down x).property
        unfold insertIfZero at h hj
        split_ifs at h hj with he
        · obtain ⟨hj₁, hj₂⟩ := not_or.1 (Finset.mem_insert.not.1 hj)
          -- The map factors through the face without the vertex `j`.
          obtain ⟨v⟩ := nonempty_hom (x := (upperFaces n 0).obj (coface j))
            (y := (ULift.down x).obj.obj) (fun i hi ↦ mem_vertices_coface.2 fun e ↦ hj₂ (e ▸ hi)) hu
            (Fin.zero_le _)
          obtain ⟨f, hf⟩ := exists_isValue W ((upperFaces n 0).map (toCoface j)) hy' rfl
          obtain ⟨g, hg⟩ := exists_isValue W v rfl rfl
          have h₁ := (isValue_comp_iff Φ W u _).1 (isValue_smallHom (smallNerveMap Φ ≫ W) u)
          have h₂ := h₁.unique (Subsingleton.elim ((upperFaces n 0).map (toCoface j) ≫ v)
            (Φ.map u) ▸ hf.comp hg)
          refine (congrArg (σ ≫ ·) h₂).trans ?_
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ g) (hσ j hj₁ f hf)).trans zero_comp)
        · refine absurd (Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)) h
          rw [Fintype.card_fin]
          omega
  -- The transformation on the large indices, and its extension.
  have := hasDimensionLE_one_nerve hT
  obtain ⟨H₀, hH₀⟩ := exists_homotopyCategoryFunctorMap_eq c
  have hσ₀ : IsComponent H₀ (AsSmall.up.obj t) σ := by
    have h := isComponent_app H₀ (AsSmall.up.obj t)
    rwa [hH₀, hc] at h
  obtain ⟨α, hα⟩ := (isFullInclusion_ι (IsNonemptyIndex n)).exists_homotopy_of_isFinal
    (hH.isPointwiseLeftKan_boundaryPosition hs) (isFullInclusion_ι Q)
    (fun {a a'} r h ↦ by
      obtain ⟨h₁, -, h₂⟩ := le_of_hom (ULift.down r).hom
      have h₃ : (ULift.down a).obj.obj.2.2.val ≤ (ULift.down a').obj.obj.2.2.val := h₂
      have h₄ : n + 1 + (ULift.down a').obj.obj.2.2.val ≤ _ := h
      exact (Nat.add_le_add_left h₃ _).trans (h₄.trans (Finset.card_le_card h₁)))
    (fun a ha ↦ (hW _ (ULift.down a).property ha).2) H₀
  refine ⟨α, (isComponent_homotopyPrecomp_iff (smallFunctor Φ) α (AsSmall.up.obj t) σ).1 ?_⟩
  exact (congrArg (fun k ↦ Represents (CartesianMonoidalCategory.lift _ (𝟙 _) ≫ k) σ) hα).mpr hσ₀

end HigherAlgebra.Pointed
