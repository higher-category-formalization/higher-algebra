module

public import HigherAlgebra.SimplexCategory.InjectiveSimplices
public import HigherAlgebra.SimplicialSet.Cube
public import HigherToposTheory.Chapter6.GroupoidObjects
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter1.CoherentSimplexHomSpaces

/-!
# The cube of faces of a simplex

A nonempty face of the `n`-simplex is an injective map `[k] → [n]`. We add the empty face as an
initial object and obtain the category `Face n`. A face is determined by its set of vertices, and
there is a map between two faces exactly when the vertices of the first are vertices of the second.
So the opposite of `Face n` is the partially ordered set of functions `Fin (n + 1) → Fin 2`, and
its nerve is the cube of dimension `n + 1` (`exists_iso_cube`). The empty face is the last vertex of
the cube, and the whole simplex is the first vertex.

Every map to `[n]` in the augmented simplex category has an image, which is a face. It is the
smallest face through which the map factors (`exists_image`).
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.SimplicialSet
open HigherToposTheory.CoherentSimplexHomSpaces (nerveCubeIso nerveCubeProj)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplexCategory

/-- The faces of the `n`-simplex: the injective maps `[k] → [n]`, and the empty face. -/
abbrev Face (n : ℕ) : Type := WithInitial (isInjective n).FullSubcategory

namespace Face

variable {n : ℕ}

/-- The empty face. -/
abbrev empty (n : ℕ) : Face n := WithInitial.star

/-- The face that is the whole simplex. -/
abbrev whole (n : ℕ) : Face n :=
  WithInitial.of ⟨Over.mk (𝟙 (⟨⦋n⦌, le_rfl⟩ : SimplexCategory.Truncated n)), Function.injective_id⟩

/-- The set of vertices of a face. -/
@[expose] def vertices (x : Face n) : Finset (Fin (n + 1)) :=
  match x with
  | .star => ∅
  | .of f => Finset.univ.image f.obj.hom.hom.toOrderHom

/-- The vertices of an injective map are its values. -/
theorem mem_vertices_of {f : (isInjective n).FullSubcategory} {i : Fin (n + 1)} :
    i ∈ vertices (.of f) ↔ ∃ t, f.obj.hom.hom.toOrderHom t = i := by
  simp [vertices]

private theorem hom_apply {f g : (isInjective n).FullSubcategory} (h : f ⟶ g)
    (t : Fin (f.obj.left.obj.len + 1)) :
    g.obj.hom.hom.toOrderHom (h.hom.left.hom.toOrderHom t) = f.obj.hom.hom.toOrderHom t :=
  DFunLike.congr_fun (congrArg (fun q ↦ q.hom.toOrderHom) (Over.w h.hom)) t

/-- There is at most one map between two injective maps to `[n]`. -/
instance isThin_injective : Quiver.IsThin (isInjective n).FullSubcategory := fun f g ↦
  ⟨fun h h' ↦ by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
    exact g.property ((hom_apply h t).trans (hom_apply h' t).symm)⟩

/-- There is at most one map between two faces. -/
instance : Quiver.IsThin (Face n) := fun x y ↦ ⟨fun h h' ↦ by
  cases x with
  | star => exact (WithInitial.starInitial).hom_ext h h'
  | of f =>
    cases y with
    | star => exact h.elim
    | of g => exact (isThin_injective f g).elim h h'⟩

/-- There is a map between two faces if and only if the vertices of the first are vertices of the
second. -/
theorem nonempty_hom_iff (x y : Face n) :
    Nonempty (x ⟶ y) ↔ vertices x ⊆ vertices y := by
  cases x with
  | star => exact iff_of_true ⟨WithInitial.starInitial.to y⟩ (Finset.empty_subset _)
  | of f =>
    cases y with
    | star =>
      refine iff_of_false (fun ⟨h⟩ ↦ h.elim) fun h ↦ ?_
      exact absurd (h (mem_vertices_of.2 ⟨0, rfl⟩)) (Finset.notMem_empty _)
    | of g =>
      constructor
      · rintro ⟨h⟩ i hi
        obtain ⟨t, rfl⟩ := mem_vertices_of.1 hi
        exact mem_vertices_of.2 ⟨_, hom_apply (WithInitial.down h) t⟩
      · intro h
        choose k hk using fun t ↦ mem_vertices_of.1 (h (mem_vertices_of.2 ⟨t, rfl⟩))
        have hg := g.obj.hom.hom.toOrderHom.monotone.strictMono_of_injective g.property
        refine ⟨WithInitial.incl.map (ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk
          (SimplexCategory.mkHom ⟨k, fun a b hab ↦ ?_⟩)) ?_))⟩
        · rw [← hg.le_iff_le, hk, hk]
          exact f.obj.hom.hom.toOrderHom.monotone hab
        · apply ObjectProperty.hom_ext
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hk))

/-- A face is determined by its vertices. -/
theorem vertices_injective : Function.Injective (vertices (n := n)) := by
  intro x y h
  cases x with
  | star =>
    cases y with
    | star => rfl
    | of g => exact absurd (h.ge (mem_vertices_of.2 ⟨0, rfl⟩)) (Finset.notMem_empty _)
  | of f =>
    cases y with
    | star => exact absurd (h.le (mem_vertices_of.2 ⟨0, rfl⟩)) (Finset.notMem_empty _)
    | of g =>
      obtain ⟨⟨⟨⟨k⟩, hk⟩, ⟨⟩, f⟩, hf⟩ := f
      obtain ⟨⟨⟨⟨l⟩, hl⟩, ⟨⟩, g⟩, hg⟩ := g
      have hcard (m : ℕ) (e : Fin (m + 1) → Fin (n + 1)) (he : Function.Injective e) :
          (Finset.univ.image e).card = m + 1 := by
        rw [Finset.card_image_of_injective _ he, Finset.card_fin]
      obtain rfl : k = l := Nat.succ_injective
        ((hcard k _ hf).symm.trans ((congrArg Finset.card h).trans (hcard l _ hg)))
      have hf' := f.hom.toOrderHom.monotone.strictMono_of_injective hf
      have hg' := g.hom.toOrderHom.monotone.strictMono_of_injective hg
      have e : f.hom.toOrderHom = g.hom.toOrderHom := by
        apply OrderHom.ext
        exact (Finset.orderEmbOfFin_unique (hcard k _ hf) (fun t ↦ Finset.mem_image_of_mem _
          (Finset.mem_univ t)) hf').trans (Finset.orderEmbOfFin_unique (hcard k _ hf) (fun t ↦
            h.ge (Finset.mem_image_of_mem _ (Finset.mem_univ t))) hg').symm
      obtain rfl : f = g := ObjectProperty.hom_ext _ (SimplexCategory.Hom.ext _ _ e)
      rfl

/-- Every set of vertices is the set of vertices of a face. -/
theorem vertices_surjective : Function.Surjective (vertices (n := n)) := by
  intro S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨.star, rfl⟩
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
    have hkn : k ≤ n := by simpa [hk] using S.card_le_univ
    refine ⟨.of ⟨Over.mk (Y := (⟨⦋k⦌, hkn⟩ : SimplexCategory.Truncated n)) (ObjectProperty.homMk
      (SimplexCategory.mkHom (S.orderEmbOfFin hk).toOrderHom)), (S.orderEmbOfFin hk).injective⟩, ?_⟩
    ext i
    rw [mem_vertices_of]
    change (∃ t, S.orderEmbOfFin hk t = i) ↔ _
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    rfl

/-- The coordinate of a face at `i` is `0` if `i` is a vertex of the face and `1` otherwise. -/
private def coordinates (n : ℕ) :
    (AsSmall.{u} (Face n))ᵒᵖ ⥤ ULift.{u} (Fin (n + 1) → Fin 2) where
  obj x := ⟨fun i ↦ if i ∈ vertices (ULift.down x.unop) then 0 else 1⟩
  map {x y} h := homOfLE fun i ↦ by
    have hi (hy : i ∈ vertices (ULift.down y.unop)) := (nonempty_hom_iff _ _).1 ⟨h.unop.down⟩ hy
    dsimp only
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, Fin.zero_le _, absurd (hi h₂) h₁, le_rfl]

private theorem coordinates_eq_zero_iff {x : (AsSmall.{u} (Face n))ᵒᵖ} {i : Fin (n + 1)} :
    ((coordinates n).obj x).down i = 0 ↔ i ∈ vertices (ULift.down x.unop) := by
  simp [coordinates]

private instance : (coordinates.{u} n).Faithful := ⟨fun _ ↦
  Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩

private instance : (coordinates.{u} n).Full := ⟨fun {x y} h ↦ by
  obtain ⟨g⟩ := (nonempty_hom_iff (ULift.down y.unop) (ULift.down x.unop)).2 fun i hi ↦
    coordinates_eq_zero_iff.1 (Fin.le_zero_iff.1
      ((leOfHom h i).trans (coordinates_eq_zero_iff.2 hi).le))
  exact ⟨Quiver.Hom.op ⟨g⟩, Subsingleton.elim _ _⟩⟩

private theorem bijective_coordinates : Function.Bijective (coordinates.{u} n).obj := by
  constructor
  · intro x y h
    apply Opposite.unop_injective
    apply ULift.ext
    apply vertices_injective
    ext i
    rw [← coordinates_eq_zero_iff, ← coordinates_eq_zero_iff, h]
  · intro c
    obtain ⟨x, hx⟩ := vertices_surjective (Finset.univ.filter fun i ↦ c.down i = 0)
    refine ⟨op ⟨x⟩, ULift.ext (funext fun i ↦ ?_)⟩
    have h : ((coordinates n).obj (op ⟨x⟩)).down i = 0 ↔ c.down i = 0 := by
      rw [coordinates_eq_zero_iff, hx, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ i)
    generalize ((coordinates n).obj (op ⟨x⟩)).down i = a at h ⊢
    generalize c.down i = b at h ⊢
    revert a b
    decide

private theorem const_nerveCubeIso (i : Fin 2) (c : ULift.{u} (Fin (n + 1) → Fin 2))
    (hc : ∀ t, c.down t = i) :
    (SSet.const (nerveVertex c) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (nerveCubeIso (n + 1)).hom =
      cubeVertex (n + 1) i := by
  apply Limits.Pi.hom_ext
  intro t
  have h : (nerveCubeIso.{u} (n + 1)).hom ≫ Limits.Pi.π _ t = nerveCubeProj (n + 1) t :=
    Limits.limit.lift_π _ _
  have h' : cubeVertex.{u} (n + 1) i ≫ Limits.Pi.π _ t =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := Limits.limit.lift_π _ _
  rw [Category.assoc, h, h', SSet.const_comp]
  refine congrArg _ (stdSimplex.ext _ _ fun _ ↦ ?_)
  exact hc t

/-- The nerve of the opposite of the category of faces is a cube. Its last vertex is the empty face,
and its first vertex is the whole simplex. -/
theorem exists_iso_cube (n : ℕ) : ∃ e : nerve (AsSmall.{u} (Face n))ᵒᵖ ≅ cube (n + 1),
    SSet.const (nerveVertex (op ⟨empty n⟩)) ≫ e.hom = cubeVertex (n + 1) 1 ∧
      SSet.const (nerveVertex (op ⟨whole n⟩)) ≫ e.hom = cubeVertex (n + 1) 0 := by
  have := isIso_nerveMap (coordinates.{u} n) bijective_coordinates
  refine ⟨asIso (nerveMap (coordinates.{u} n)) ≪≫ nerveCubeIso (n + 1), ?_, ?_⟩
  all_goals
    rw [Iso.trans_hom, asIso_hom, ← Category.assoc, SSet.const_comp]
    refine Eq.trans (congrArg (fun y ↦ SSet.const y ≫ _) (ComposableArrows.ext₀ rfl))
      (const_nerveCubeIso _ ((coordinates n).obj _) fun t ↦ ?_)
  · rfl
  · exact coordinates_eq_zero_iff.2 (mem_vertices_of.2 ⟨t, rfl⟩)

/-! ### The whole simplex -/

/-- Every face is contained in the whole simplex. -/
theorem nonempty_hom_whole (x : Face n) : Nonempty (x ⟶ whole n) :=
  (nonempty_hom_iff _ _).2 fun i _ ↦ mem_vertices_of.2 ⟨i, rfl⟩

/-- Only the whole simplex contains the whole simplex. -/
theorem eq_whole_of_hom {x : Face n} (h : whole n ⟶ x) : x = whole n :=
  vertices_injective (Finset.Subset.antisymm (fun i _ ↦ mem_vertices_of.2 ⟨i, rfl⟩)
    ((nonempty_hom_iff _ _).1 ⟨h⟩))

/-! ### Faces and maps in the augmented simplex category -/

/-- The functor that sends a face `[k] → [n]` to its source `[k]`, and the empty face to the empty
ordinal. -/
@[expose] def source (n : ℕ) : Face n ⥤ AugmentedSimplexCategory :=
  WithInitial.map ((isInjective n).ι ⋙ Over.forget _ ⋙ ObjectProperty.ι _)

/-- A face of degree `n` is the whole simplex. -/
theorem eq_whole_of_le_degree {x : Face n}
    (h : (n : ℤ) ≤ augmentedSimplexDegree ((source n).obj x)) : x = whole n := by
  cases x with
  | star => exact absurd (show (n : ℤ) ≤ -1 from h) (by omega)
  | of f =>
    have h : n ≤ f.obj.left.obj.len := Int.ofNat_le.1 h
    have hc : (vertices (.of f)).card = f.obj.left.obj.len + 1 := by
      rw [vertices, Finset.card_image_of_injective _ f.property, Finset.card_fin]
    refine vertices_injective ((Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) ?_)).trans
        (Finset.eq_univ_of_forall fun i ↦ mem_vertices_of.2 ⟨i, rfl⟩).symm)
    rw [hc, Fintype.card_fin]
    omega

/-- The sources of maps between faces are monomorphisms. -/
instance mono_source_map {x y : Face n} (h : x ⟶ y) : Mono ((source n).map h) := ⟨by
  intro a g g' e
  cases a with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of a =>
    cases x with
    | star => exact (g : PEmpty).elim
    | of x =>
      cases y with
      | star => exact h.elim
      | of y =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ x.property ?_))
        have e : WithInitial.down g ≫ ((WithInitial.down h).hom.left.hom) =
          WithInitial.down g' ≫ ((WithInitial.down h).hom.left.hom) := e
        have e := DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom e) t
        have h (s) := hom_apply (WithInitial.down h) s
        exact (h _).symm.trans ((congrArg _ e).trans (h _))⟩

/-- Every map to `[n]` in the augmented simplex category factors through a smallest face, its image.
-/
theorem exists_image {a : AugmentedSimplexCategory} (f : a ⟶ (source n).obj (whole n)) :
    ∃ (x : Face n) (g : a ⟶ (source n).obj x),
      augmentedSimplexDegree ((source n).obj x) ≤ augmentedSimplexDegree a ∧
      (∀ h : x ⟶ whole n, g ≫ (source n).map h = f) ∧
      ∀ (y : Face n) (g' : a ⟶ (source n).obj y) (h : y ⟶ whole n),
        g' ≫ (source n).map h = f → Nonempty (x ⟶ y) := by
  cases a with
  | star =>
    exact ⟨empty n, 𝟙 _, le_rfl, fun _ ↦ WithInitial.starInitial.hom_ext _ _,
      fun y _ _ _ ↦ ⟨WithInitial.starInitial.to y⟩⟩
  | of a =>
    let f' : a ⟶ ⦋n⦌ := WithInitial.down f
    have hn : (Limits.image f').len ≤ n := SimplexCategory.len_le_of_mono (Limits.image.ι f')
    let x : (isInjective n).FullSubcategory :=
      ⟨Over.mk (Y := (⟨Limits.image f', hn⟩ : SimplexCategory.Truncated n))
        (ObjectProperty.homMk (Limits.image.ι f')),
        SimplexCategory.mono_iff_injective.1 (inferInstanceAs (Mono (Limits.image.ι f')))⟩
    refine ⟨.of x, WithInitial.incl.map (Limits.factorThruImage f'), ?_, fun h ↦ ?_,
      fun y g' h e ↦ ?_⟩
    · exact Int.ofNat_le.2 (SimplexCategory.len_le_of_epi (Limits.factorThruImage f'))
    · refine Eq.trans ?_ (Limits.image.fac f')
      refine congrArg (Limits.factorThruImage f' ≫ ·) ?_
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
        fun t ↦ hom_apply (WithInitial.down h) t))
    · cases y with
      | star => exact (g' : PEmpty).elim
      | of y =>
        refine (nonempty_hom_iff _ _).2 fun i hi ↦ ?_
        obtain ⟨t, rfl⟩ := mem_vertices_of.1 hi
        have hg := (SimplexCategory.epi_iff_surjective (f := Limits.factorThruImage f')).1
          inferInstance
        obtain ⟨s, rfl⟩ := hg t
        refine mem_vertices_of.2 ⟨SimplexCategory.Hom.toOrderHom (WithInitial.down g') s, ?_⟩
        have e₁ : WithInitial.down g' ≫ (WithInitial.down h).hom.left.hom = f' := e
        have e₁ := DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom e₁) s
        have e₂ := DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom
          (Limits.image.fac f')) s
        exact (hom_apply (WithInitial.down h) _).symm.trans (e₁.trans e₂.symm)

end Face

end HigherAlgebra.SimplexCategory
