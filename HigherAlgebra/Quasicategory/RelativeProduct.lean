module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.RelativelyInitial
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import HigherAlgebra.Limits.SquareCone
-- the definition of `IsCompositeTriangle` is not exposed
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Relative products

Let `p : X ⟶ S` be a map of simplicial sets. A family of edges `f j : x ⟶ y j` with common source
is a product relative to `p` if the cone over the discrete diagram of the objects `y j` is a limit
relative to `p` (`IsRelativeProduct`). For an inner fibration between quasicategories we show how
relative products behave under composition of edges.

* **Refinement** (`isRelativeProduct_iff_sigma`): if each `y j` is a relative product with edges
  `g j l`, then the edges `f j` form a relative product if and only if their composites with the
  edges `g j l` do.
* **Squares** (`isRelativeLimitDiagram_square_iff`): let a square have the vertices `x`, `y`, `y'`
  and `w`. If `y'` is a relative product with edges `y' ⟶ w` and `d a`, then the square is a limit
  relative to `p` if and only if `x` is a relative product with edges `x ⟶ y` and the composites of
  `x ⟶ y'` and `d a`.

Both proofs work in the undercategory of `x`: triangles with first vertex `x` are its edges, and
the diagrams in question are related by maps that are initial relative to `p`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory (horn22LeftConeIsoSquare simplicialJoinInl simplicialLeftCone
  simplicialJoinInr simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConePoint
  simplicialUndercategory simplicialUndercategoryHomEquiv simplicialUndercategoryHomEquiv_naturality
  simplicialUndercategoryProjection simplicialUndercategoryProjection_homEquiv
  simplicialJoinStdIso simplicialJoinStdIso_inl simplicialJoinStdIso_inr
  simplicialJoinStdIso_naturality)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions
  leftAnodyneExtensions_initialEndpoint)
open HigherToposTheory.BandedGerbeMappingSpaces (const_yonedaEquiv_eq)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}}

/-- The edges `f j` exhibit `x` as a product relative to `p`: there is a cone over a discrete
diagram with cone point `x` and with these edges, and it is a limit relative to `p`. In particular,
all edges `f j` start at `x`. The cone is unique, see `isRelativeProduct_iff`. -/
def IsRelativeProduct (p : X ⟶ S) {J : Type u} (x : X _⦋0⦌) (f : J → ((Δ[1] : SSet.{u}) ⟶ X)) :
    Prop :=
  ∃ c : simplicialLeftCone (nerve (Discrete J)) ⟶ X,
    simplicialLeftConePoint.app _ ≫ c = SSet.const x ∧ (∀ j, discreteConeLeg j ≫ c = f j) ∧
      IsRelativeLimitDiagram p c

/-! ### Cones and maps to an undercategory -/

section Under

variable {x : X _⦋0⦌} {T T' : SSet.{u}}

/-- The cone with cone point `x` that corresponds to a map to the undercategory of `x`. -/
private noncomputable abbrev coneOf (F : T ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) : simplicialLeftCone T ⟶ X :=
  (simplicialUndercategoryHomEquiv _ T F).val

private theorem map_coneOf (i : T' ⟶ T) (F : T ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialLeftConeFunctor.map i ≫ coneOf F = coneOf (i ≫ F) :=
  (simplicialUndercategoryHomEquiv_naturality _ i F).symm

private theorem point_coneOf (F : T ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialLeftConePoint.app T ≫ coneOf F = SSet.const x :=
  (simplicialUndercategoryHomEquiv _ T F).property

private theorem diagram_coneOf (F : T ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    simplicialLeftConeDiagram.app T ≫ coneOf F = F ≫ simplicialUndercategoryProjection _ :=
  (simplicialUndercategoryProjection_homEquiv _ F).symm

private theorem exists_coneOf (c : simplicialLeftCone T ⟶ X)
    (h : simplicialLeftConePoint.app T ≫ c = SSet.const x) :
    ∃ F : T ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X), coneOf F = c :=
  ⟨(simplicialUndercategoryHomEquiv _ T).symm ⟨c, h⟩,
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩

private theorem coneOf_injective {F G : T ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)} (h : coneOf F = coneOf G) : F = G :=
  (simplicialUndercategoryHomEquiv _ T).injective (Subtype.ext h)

/-- The simplex `Δ[0 + n + 1]` of `X` that corresponds to a simplex of the undercategory. -/
private noncomputable def simplexOf {n : ℕ} (v : Δ[n] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) : (Δ[0 + n + 1] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso 0 n).inv ≫ (simplicialUndercategoryHomEquiv _ _ v).val

private theorem simplexOf_injective {n : ℕ} {v w : Δ[n] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)} (h : simplexOf v = simplexOf w) : v = w :=
  coneOf_injective ((cancel_epi (simplicialJoinStdIso 0 n).inv).1 h)

private theorem δ_succ_simplexOf (l : Δ[1] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) (j : Fin 2) :
    stdSimplex.δ j.succ ≫ simplexOf l = simplexOf (stdSimplex.δ j ≫ l) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ j)
  have hd : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ j) =
      SimplexCategory.δ j.succ := by fin_cases j <;> decide
  rw [hd, CategoryTheory.Functor.map_id] at h
  unfold simplexOf
  rw [simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  erw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rfl

private theorem δ_zero_simplexOf (l : Δ[1] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    stdSimplex.δ 0 ≫ simplexOf l = l ≫ simplicialUndercategoryProjection _ := by
  have h : l ≫ simplicialUndercategoryProjection _ =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ simplexOf l := by
    rw [simplicialUndercategoryProjection_homEquiv, ← simplicialJoinStdIso_inr, simplexOf,
      Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) by decide]
  rfl

private theorem δ_zero_simplexOf_vertex (v : Δ[0] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :
    stdSimplex.δ 0 ≫ simplexOf v = v ≫ simplicialUndercategoryProjection _ := by
  have h : v ≫ simplicialUndercategoryProjection _ =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ simplexOf v := by
    rw [simplicialUndercategoryProjection_homEquiv, ← simplicialJoinStdIso_inr, simplexOf,
      Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
  rfl

private theorem exists_simplexOf {n : ℕ} (f : (Δ[0 + n + 1] : SSet.{u}) ⟶ X)
    (h : simplicialJoinInl Δ[0] Δ[n] ≫ (simplicialJoinStdIso 0 n).hom ≫ f = SSet.const x) :
    ∃ v : Δ[n] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      simplexOf v = f := by
  refine ⟨(simplicialUndercategoryHomEquiv _ _).symm ⟨_, h⟩, ?_⟩
  rw [simplexOf, Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _

private theorem δ_one_simplexOf (v : Δ[0] ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) : stdSimplex.δ 1 ≫ simplexOf v = SSet.const x := by
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _ = _
  rw [← h, ← simplicialJoinStdIso_inl, simplexOf, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialUndercategoryHomEquiv _ _ v).property

/-- An edge with source `x` is a vertex of the undercategory. -/
private theorem exists_vertex (f : (Δ[1] : SSet.{u}) ⟶ X) (h : stdSimplex.δ 1 ≫ f = SSet.const x) :
    ∃ v : Δ[0] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      simplexOf v = f := by
  refine exists_simplexOf (n := 0) f ?_
  rw [← Category.assoc, simplicialJoinStdIso_inl, show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
    SimplexCategory.δ (1 : Fin 2) by decide]
  exact h

/-- A triangle whose first vertex is `x` is an edge of the undercategory. -/
private theorem exists_edge {a b c : (Δ[1] : SSet.{u}) ⟶ X} (h : IsCompositeTriangle a b c)
    {v w : Δ[0] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)}
    (hv : simplexOf v = a) (hw : simplexOf w = c) :
    ∃ l : Δ[1] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      stdSimplex.δ 1 ≫ l = v ∧ stdSimplex.δ 0 ≫ l = w ∧
        l ≫ simplicialUndercategoryProjection _ = b := by
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := h
  have hx : stdSimplex.δ 1 ≫ a = SSet.const x := by
    rw [← hv]
    exact δ_one_simplexOf v
  obtain ⟨l, hl⟩ := exists_simplexOf (n := 1) (x := x) t (by
    rw [← Category.assoc, simplicialJoinStdIso_inl, show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide,
      CategoryTheory.Functor.map_comp, Category.assoc]
    exact (congrArg (stdSimplex.δ 1 ≫ ·) ht₂).trans hx)
  refine ⟨l, simplexOf_injective ?_, simplexOf_injective ?_, ?_⟩
  · rw [← δ_succ_simplexOf, hl]
    exact ht₂.trans hv.symm
  · rw [← δ_succ_simplexOf, hl]
    exact ht₁.trans hw.symm
  · rw [← δ_zero_simplexOf, hl]
    exact ht₀

end Under

/-! ### Cones over discrete diagrams -/

section Discrete

variable {J : Type u} {x : X _⦋0⦌}

private theorem exists_discreteMap (v : J → ((Δ[0] : SSet.{u}) ⟶ X)) :
    ∃ F : nerve (Discrete J) ⟶ X, ∀ j, discreteVertex j ≫ F = v j := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  exact ⟨Cofan.IsColimit.desc H v, Cofan.IsColimit.fac H v⟩

private theorem discreteMap_ext {F G : nerve (Discrete J) ⟶ X}
    (h : ∀ j, discreteVertex j ≫ F = discreteVertex j ≫ G) : F = G := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  exact Cofan.IsColimit.hom_ext H _ _ h

private theorem joinStdIso_eq :
    LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0 = simplicialJoinStdIso 0 0 := by
  apply Iso.ext
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    exact (simplicialJoinStdIso_inl 0 0).symm
  · rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    exact (simplicialJoinStdIso_inr 0 0).symm

private theorem leg_coneOf (F : nerve (Discrete J) ⟶ simplicialUndercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) (j : J) :
    discreteConeLeg j ≫ coneOf F = simplexOf (discreteVertex j ≫ F) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_coneOf _ _)).trans
    (congrArg (fun e ↦ e.inv ≫ coneOf (discreteVertex j ≫ F)) joinStdIso_eq))

/-- The edges of a relative product start at its object `x`. -/
theorem IsRelativeProduct.source {p : X ⟶ S} {f : J → ((Δ[1] : SSet.{u}) ⟶ X)}
    (h : IsRelativeProduct p x f) (j : J) : stdSimplex.δ 1 ≫ f j = SSet.const x := by
  obtain ⟨c, hc, hf, -⟩ := h
  rw [← hf, ← Category.assoc, δ_one_discreteConeLeg, hc]

/-- Edges with common source `x` form a relative product if and only if the cone with these edges is
a relative limit. -/
theorem isRelativeProduct_iff {p : X ⟶ S} {f : J → ((Δ[1] : SSet.{u}) ⟶ X)}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hf : ∀ j, discreteConeLeg j ≫ c = f j) :
    IsRelativeProduct p x f ↔ IsRelativeLimitDiagram p c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨c, hc, hf, h⟩⟩
  obtain ⟨c', hc', hf', h'⟩ := id h
  rwa [(existsUnique_discreteCone x f h.source).unique ⟨hc, hf⟩ ⟨hc', hf'⟩]

private theorem isRelativeProduct_iff_coneOf {p : X ⟶ S} {f : J → ((Δ[1] : SSet.{u}) ⟶ X)}
    {F : nerve (Discrete J) ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)}
    (hf : ∀ j, simplexOf (discreteVertex j ≫ F) = f j) :
    IsRelativeProduct p x f ↔ IsRelativeLimitDiagram p (coneOf F) :=
  isRelativeProduct_iff (point_coneOf F) fun j ↦ (leg_coneOf F j).trans (hf j)

/-- Triangles with common side `a` form a cone in the undercategory of `x`. -/
private theorem exists_underCone {a : (Δ[1] : SSet.{u}) ⟶ X} {g h : J → ((Δ[1] : SSet.{u}) ⟶ X)}
    (τ : ∀ j, IsCompositeTriangle a (g j) (h j))
    {v : Δ[0] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)}
    (hv : simplexOf v = a) :
    ∃ C : simplicialLeftCone (nerve (Discrete J)) ⟶
        simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      simplicialLeftConePoint.app (nerve (Discrete J)) ≫ C = v ∧
      (∀ j, simplexOf (discreteVertex j ≫
        simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ C) = h j) ∧
      ∀ j, discreteConeLeg j ≫ C ≫ simplicialUndercategoryProjection _ = g j := by
  have hx : stdSimplex.δ 1 ≫ a = SSet.const x := by
    rw [← hv]
    exact δ_one_simplexOf v
  have hw (j : J) : ∃ w : Δ[0] ⟶ simplicialUndercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X), simplexOf w = h j := by
    refine exists_vertex _ ?_
    obtain ⟨t, h₂, -, h₁⟩ := τ j
    rw [← h₁, ← hx, ← h₂, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm
  choose w hw using hw
  choose l h₁ h₀ hl using fun j ↦ exists_edge (τ j) hv (hw j)
  rw [← const_yonedaEquiv_eq v] at h₁
  obtain ⟨C, ⟨hC, hC'⟩, -⟩ := existsUnique_discreteCone _ l h₁
  refine ⟨C, hC.trans (const_yonedaEquiv_eq v), fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (congrArg simplexOf ?_).trans (hw j)
    rw [← h₀, ← hC', ← Category.assoc, ← Category.assoc, δ_zero_discreteConeLeg]
  · rw [← Category.assoc, hC', hl]

/-- **Refinement of relative products.** Suppose that `x` has edges `f j` to objects `y j`, and that
each `y j` is a product relative to `p` with edges `g j l`. Let `h j l` be composites of `f j` and
`g j l`. Then the edges `f j` form a relative product if and only if the edges `h j l` do. -/
theorem isRelativeProduct_iff_sigma [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    {L : J → Type u} {y : J → X _⦋0⦌} {f : J → ((Δ[1] : SSet.{u}) ⟶ X)}
    {g h : ∀ j, L j → ((Δ[1] : SSet.{u}) ⟶ X)} (hf : ∀ j, stdSimplex.δ 1 ≫ f j = SSet.const x)
    (hy : ∀ j, stdSimplex.δ 0 ≫ f j = SSet.const (y j))
    (τ : ∀ j l, IsCompositeTriangle (f j) (g j l) (h j l))
    (hg : ∀ j, IsRelativeProduct p (y j) (g j)) :
    IsRelativeProduct p x f ↔ IsRelativeProduct p x fun s : Σ j, L j ↦ h s.1 s.2 := by
  choose v hv using fun j ↦ exists_vertex (f j) (hf j)
  choose C hC₀ hC₁ hC₂ using fun j ↦ exists_underCone (τ j) (hv j)
  -- the diagram consists of the edges `g j l`
  let T : SSet.{u} := ∐ fun j ↦ simplicialLeftCone (nerve (Discrete (L j)))
  let F : T ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := Sigma.desc C
  obtain ⟨i, hi⟩ := exists_discreteMap fun j ↦ simplicialLeftConePoint.app _ ≫
    Sigma.ι (fun j ↦ simplicialLeftCone (nerve (Discrete (L j)))) j
  obtain ⟨k, hk⟩ := exists_discreteMap fun s : Σ j, L j ↦ discreteVertex s.2 ≫
    simplicialLeftConeDiagram.app (nerve (Discrete (L s.1))) ≫
      Sigma.ι (fun j ↦ simplicialLeftCone (nerve (Discrete (L j)))) s.1
  choose a ha using fun j ↦ exists_discreteMap fun l : L j ↦ discreteVertex (Sigma.mk j l)
  have hF (j : J) : Sigma.ι (fun j ↦ simplicialLeftCone (nerve (Discrete (L j)))) j ≫ F = C j :=
    Sigma.ι_comp_desc _ _
  have : Mono i := by
    refine (SplitMono.mk (Sigma.desc fun j ↦ SSet.const (SSet.yonedaEquiv (discreteVertex j)))
      (discreteMap_ext fun j ↦ ?_)).mono
    rw [← Category.assoc, hi, Category.assoc, Sigma.ι_comp_desc, Category.comp_id, SSet.comp_const]
    exact const_yonedaEquiv_eq _
  have : Mono k := by
    obtain ⟨s, hs⟩ := exists_discreteMap fun t : Σ j, L j ↦ discreteVertex t.2 ≫
      Sigma.ι (fun j ↦ nerve (Discrete (L j))) t.1
    have : Mono s := by
      refine (SplitMono.mk (Sigma.desc a) (discreteMap_ext fun t ↦ ?_)).mono
      rw [← Category.assoc, hs, Category.assoc, Sigma.ι_comp_desc, ha, Category.comp_id]
    have hm : Mono (Limits.Sigma.map fun j ↦
        simplicialLeftConeDiagram.app (nerve (Discrete (L j)))) :=
      MorphismProperty.colimMap (W := monomorphisms SSet.{u}) _ fun j ↦
        (mono_simplicialLeftConeDiagram (nerve (Discrete (L j.as))) :)
    have hks : k = s ≫ Limits.Sigma.map fun j ↦
        simplicialLeftConeDiagram.app (nerve (Discrete (L j))) := by
      refine discreteMap_ext fun t ↦ ?_
      rw [hk, ← Category.assoc (discreteVertex t) s, hs, Category.assoc, Sigma.ι_map]
    rw [hks]
    exact mono_comp _ _
  have h₁ : IsRelativelyInitial p i (simplicialLeftConeDiagram.app T ≫ coneOf F) := by
    obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
    exact .of_cofan (coproductIsCoproduct _) (fun _ _ ↦ discreteMap_ext) (fun j ↦ (hi j).symm)
      fun j ↦ isRelativelyInitial_of_leftAnodyneExtensions p
        (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point _) _
  have h₂ : IsRelativelyInitial p k (simplicialLeftConeDiagram.app T ≫ coneOf F) := by
    refine .of_cofan (coproductIsCoproduct _) (a := a)
      (k' := fun j ↦ simplicialLeftConeDiagram.app (nerve (Discrete (L j))))
      (fun _ _ h ↦ discreteMap_ext fun s ↦ ?_) (fun j ↦ discreteMap_ext fun l ↦ ?_) fun j ↦ ?_
    · rw [← ha, Category.assoc, Category.assoc, h]
    · rw [← Category.assoc _ (a j), ha, hk]
    · refine (isRelativeLimitDiagram_iff_isRelativelyInitial _ _).1
        ((isRelativeProduct_iff ?_ fun l ↦ ?_).1 (hg j))
      · rw [diagram_coneOf]
        change _ ≫ Sigma.ι _ j ≫ F ≫ _ = _
        rw [← Category.assoc _ F, hF, ← Category.assoc, hC₀, ← δ_zero_simplexOf_vertex, hv, hy]
      · rw [diagram_coneOf]
        change _ ≫ Sigma.ι _ j ≫ F ≫ _ = _
        rw [← Category.assoc _ F, hF, hC₂]
  rw [isRelativeProduct_iff_coneOf (F := i ≫ F) fun j ↦ ?_,
    isRelativeProduct_iff_coneOf (F := k ≫ F) fun s ↦ ?_, ← map_coneOf, ← map_coneOf,
    isRelativeLimitDiagram_map_iff h₁, isRelativeLimitDiagram_map_iff h₂]
  · rw [← Category.assoc, hk, Category.assoc, Category.assoc, hF, hC₁]
  · rw [← Category.assoc, hi, Category.assoc, hF, hC₀, hv]

/-- A triangle given by composition data for edges with fixed vertices. -/
theorem isCompositeTriangle_of_compStruct {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (τ : Edge.CompStruct a b c) : IsCompositeTriangle (SSet.yonedaEquiv.symm a.edge)
      (SSet.yonedaEquiv.symm b.edge) (SSet.yonedaEquiv.symm c.edge) :=
  ⟨SSet.yonedaEquiv.symm τ.simplex, τ.δ_two_yonedaEquiv_symm, τ.δ_zero_yonedaEquiv_symm,
    τ.δ_one_yonedaEquiv_symm⟩

private theorem isRelativelyInitial_of_isIso (p : X ⟶ S) [InnerFibration p] {A B : SSet.{u}}
    (k : A ⟶ B) [IsIso k] (d : B ⟶ X) : IsRelativelyInitial p k d := by
  refine isRelativelyInitial_of_leftAnodyneExtensions p ?_ d
  unfold leftAnodyneExtensions
  exact MorphismProperty.of_isIso _ _

/-- Relative products do not depend on the way in which the edges are indexed. -/
theorem isRelativeProduct_equiv [S.Quasicategory] {p : X ⟶ S} [InnerFibration p] {J' : Type u}
    (α : J' ≃ J) {f : J → ((Δ[1] : SSet.{u}) ⟶ X)} :
    IsRelativeProduct p x (fun j ↦ f (α j)) ↔ IsRelativeProduct p x f := by
  suffices h : (∀ j, stdSimplex.δ 1 ≫ f j = SSet.const x) →
      (IsRelativeProduct p x (fun j ↦ f (α j)) ↔ IsRelativeProduct p x f) from
    ⟨fun h' ↦ (h fun j ↦ by simpa using h'.source (α.symm j)).1 h', fun h' ↦ (h h'.source).2 h'⟩
  intro hf
  choose v hv using fun j ↦ exists_vertex (f j) (hf j)
  obtain ⟨F, hF⟩ := exists_discreteMap v
  obtain ⟨a, ha⟩ := exists_discreteMap fun j ↦ discreteVertex (α j)
  obtain ⟨b, hb⟩ := exists_discreteMap fun j ↦ discreteVertex (α.symm j)
  have : IsIso a := ⟨b, discreteMap_ext fun j ↦ by
      rw [← Category.assoc, ha, hb, Equiv.symm_apply_apply, Category.comp_id],
    discreteMap_ext fun j ↦ by
      rw [← Category.assoc, hb, ha, Equiv.apply_symm_apply, Category.comp_id]⟩
  rw [isRelativeProduct_iff_coneOf (F := a ≫ F) fun j ↦ ?_, isRelativeProduct_iff_coneOf (F := F)
    fun j ↦ ?_, ← map_coneOf, isRelativeLimitDiagram_map_iff (isRelativelyInitial_of_isIso p a _)]
  · rw [hF, hv]
  · rw [← Category.assoc, ha, hF, hv]

/-- A single edge with source `x` that is Cartesian relative to `p` is a relative product. -/
theorem isRelativeProduct_of_isCartesianEdge {p : X ⟶ S} [Unique J]
    {f : J → ((Δ[1] : SSet.{u}) ⟶ X)} (hx : stdSimplex.δ 1 ≫ f default = SSet.const x)
    (hf : HigherToposTheory.IsCartesianEdge p (f default)) : IsRelativeProduct p x f := by
  obtain ⟨c, ⟨hc₀, hc⟩, -⟩ := existsUnique_discreteCone x f fun j ↦ by
    rwa [Unique.eq_default j]
  refine ⟨c, hc₀, hc, ?_⟩
  have : IsIso (discreteVertex (default : J)) := by
    refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      discreteMap_ext fun j ↦ ?_⟩
    obtain rfl := Unique.eq_default j
    rw [← Category.assoc, Category.comp_id]
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  have h : IsIso (simplicialLeftConeFunctor.map (discreteVertex (default : J))) := inferInstance
  have : IsIso (discreteConeLeg (default : J)) := @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h
  rw [isRelativeLimitDiagram_iff_isRelativelyInitial]
  refine .of_isPushout (IsPushout.of_vert_isIso ⟨δ_zero_discreteConeLeg (default : J)⟩) ?_
  rw [hc]
  exact (isCartesianEdge_iff_isRelativelyInitial p _).1 hf

/-- An invertible edge is Cartesian for every inner fibration. -/
theorem isCartesianEdge_of_invStruct [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    {x y : X _⦋0⦌} {e : Edge x y} (he : Nonempty e.InvStruct) :
    HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) :=
  (HigherToposTheory.isCartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p _
      ⟨he.some.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩)

/-- Relative products do not change if each edge is composed with an invertible edge. -/
theorem isRelativeProduct_iff_of_invStruct [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    {y z : J → X _⦋0⦌} {f : ∀ j, Edge x (y j)} {k : ∀ j, Edge (y j) (z j)}
    {g : ∀ j, Edge x (z j)} (hk : ∀ j, Nonempty (k j).InvStruct)
    (τ : ∀ j, Edge.CompStruct (f j) (k j) (g j)) :
    IsRelativeProduct p x (fun j ↦ SSet.yonedaEquiv.symm (f j).edge) ↔
      IsRelativeProduct p x fun j ↦ SSet.yonedaEquiv.symm (g j).edge := by
  have h₁ {x y : X _⦋0⦌} (e : Edge x y) :
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x := by
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  rw [isRelativeProduct_iff_sigma (L := fun _ ↦ PUnit.{u + 1}) (y := y)
    (g := fun j _ ↦ SSet.yonedaEquiv.symm (k j).edge)
    (h := fun j _ ↦ SSet.yonedaEquiv.symm (g j).edge) (fun j ↦ h₁ _) (fun j ↦ ?_)
    (fun j _ ↦ isCompositeTriangle_of_compStruct (τ j)) fun j ↦
      isRelativeProduct_of_isCartesianEdge (h₁ _) (isCartesianEdge_of_invStruct p (hk j))]
  · exact isRelativeProduct_equiv (Equiv.sigmaPUnit J)
      (f := fun j ↦ SSet.yonedaEquiv.symm (g j).edge)
  · rw [(f j).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

end Discrete

/-! ### Squares -/

section Square

open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareBottomEdge squareLeftEdge
  squareRightEdge)
open HigherToposTheory (bookCospanApexInSquare bookCospanInSquare bookCospanInSquare_second
  leftConeEdge)
open Limits (leftConeEdge_horn22LeftConeIsoSquare_left leftConeEdge_horn22LeftConeIsoSquare_top
  simplicialJoinInr_horn22LeftConeIsoSquare_hom)

/-- Adding a base point: replacing one point of a discrete simplicial set by `B`. -/
private theorem exists_isPushout_option {A : Type u} {B : SSet.{u}} (b : Δ[0] ⟶ B) :
    ∃ k : nerve (Discrete (Option A)) ⟶ nerve (Discrete A) ⨿ B,
      (∀ a, discreteVertex (some a) ≫ k = discreteVertex a ≫ coprod.inl) ∧
      IsPushout (discreteVertex (none : Option A)) b k coprod.inr := by
  obtain ⟨k, hk⟩ := exists_discreteMap fun o : Option A ↦
    o.elim (b ≫ (coprod.inr : B ⟶ nerve (Discrete A) ⨿ B)) fun a ↦ discreteVertex a ≫ coprod.inl
  obtain ⟨r, hr⟩ := exists_discreteMap fun a : A ↦ discreteVertex (some a)
  refine ⟨k, fun a ↦ hk (some a), ⟨⟨hk none⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ coprod.desc (r ≫ s.inl) s.inr) (fun s ↦ discreteMap_ext fun o ↦ ?_)
    (fun s ↦ coprod.inr_desc _ _) fun s m h₁ h₂ ↦ ?_⟩⟩⟩
  · cases o with
    | none =>
      have h : b ≫ coprod.inr ≫ coprod.desc (r ≫ s.inl) s.inr = b ≫ s.inr := by
        rw [coprod.inr_desc]
      rw [← Category.assoc, hk, s.condition, ← h, ← Category.assoc]
      rfl
    | some a =>
      have h : discreteVertex a ≫ coprod.inl ≫ coprod.desc (r ≫ s.inl) s.inr =
          discreteVertex (some a) ≫ s.inl := by
        rw [coprod.inl_desc, ← Category.assoc, hr]
      rw [← Category.assoc, hk, ← h, ← Category.assoc]
      rfl
  · refine coprod.hom_ext (discreteMap_ext fun a ↦ ?_) (h₂.trans (coprod.inr_desc _ _).symm)
    rw [coprod.inl_desc, ← Category.assoc, ← Category.assoc, hr, ← h₁, ← Category.assoc]
    exact (congrArg (· ≫ m) (hk (some a)).symm :)

private theorem mono_discreteConeLeg {J : Type u} (j : J) : Mono (discreteConeLeg j) := by
  have : Mono (discreteVertex j) := stdSimplex.isTerminalObj₀.mono_from _
  have h : Mono (simplicialLeftConeFunctor.map (discreteVertex j)) :=
    HigherToposTheory.simplicialJoin_map_mono (𝟙 _) (discreteVertex j)
  exact @mono_comp _ _ _ _ _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
    inferInstance _ h

private theorem isRelativelyInitial_discreteConeLeg (p : X ⟶ S) [InnerFibration p]
    {J : Type u} (j : J) (c : simplicialLeftCone (nerve (Discrete J)) ⟶ X) :
    IsRelativelyInitial p (discreteConeLeg j) c := by
  have := mono_discreteConeLeg j
  refine IsRelativelyInitial.of_comp_left (k := stdSimplex.δ 1) ?_
    (isRelativelyInitial_of_leftAnodyneExtensions p leftAnodyneExtensions_initialEndpoint _)
  rw [δ_one_discreteConeLeg]
  exact isRelativelyInitial_of_leftAnodyneExtensions p
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point _) _

/-- **Squares and relative products.** Let `σ` be a square with vertices `x`, `y`, `y'` and `w`,
where `y'` is the lower left vertex. Suppose that `y'` is a product relative to `p` with edges
`y' ⟶ w` and `d a`. Then the square is a limit relative to `p` if and only if `x` is a product
relative to `p` with edges `x ⟶ y` and the composites of `x ⟶ y'` and `d a`. -/
theorem isRelativeLimitDiagram_square_iff [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) {A : Type u} {d g : Option A → ((Δ[1] : SSet.{u}) ⟶ X)}
    {x y' : X _⦋0⦌} (hx : stdSimplex.δ 1 ≫ squareTopEdge σ = SSet.const x)
    (hy' : stdSimplex.δ 0 ≫ squareLeftEdge σ = SSet.const y')
    (hd₀ : d none = squareBottomEdge σ) (hd : IsRelativeProduct p y' d)
    (hg₀ : g none = squareTopEdge σ)
    (hg : ∀ a, IsCompositeTriangle (squareLeftEdge σ) (d (some a)) (g (some a))) :
    IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ σ) ↔ IsRelativeProduct p x g := by
  obtain ⟨F₀, hF₀⟩ := exists_coneOf (x := x) (T := (Λ[2, 2] : SSet.{u}))
    (horn22LeftConeIsoSquare.hom ≫ σ) (by
    rw [← hx]
    refine (congrArg (· ≫ σ) bookCospanApexInSquare).trans ?_
    rw [squareTopEdge, ← Category.assoc]
    refine congrArg (· ≫ σ) ((SSet.yonedaEquiv_symm_zero _).trans ?_)
    rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
      stdSimplex.δ_one_eq_const]
    rfl)
  have hproj : F₀ ≫ simplicialUndercategoryProjection _ = bookCospanInSquare ≫ σ := by
    rw [← diagram_coneOf, hF₀, ← simplicialJoinInr_horn22LeftConeIsoSquare_hom]
    rfl
  have hleg (i : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) : simplexOf ((stdSimplex.δ 1 ≫ i) ≫ F₀) =
      leftConeEdge horn22LeftConeIsoSquare.hom (i.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫ σ := by
    have h := map_coneOf (stdSimplex.δ 1 ≫ i) F₀
    rw [hF₀] at h
    have hv : stdSimplex.δ 1 ≫ i =
        SSet.yonedaEquiv.symm (i.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    refine (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) h.symm).trans ?_
    rw [hv]
    rfl
  have hbottom : (horn₂₂.ι₁₂ ≫ F₀) ≫ simplicialUndercategoryProjection _ = d none := by
    rw [Category.assoc, hproj, hd₀, squareBottomEdge, ← Category.assoc, bookCospanInSquare_second]
    rfl
  have hleft : simplexOf (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ F₀) = squareLeftEdge σ := by
    rw [← Category.assoc, hleg, leftConeEdge_horn22LeftConeIsoSquare_left, squareLeftEdge]
  have htop : simplexOf (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂ ≫ F₀) = squareTopEdge σ := by
    rw [← Category.assoc, hleg, leftConeEdge_horn22LeftConeIsoSquare_top, squareTopEdge]
  -- the cone over the edges `d` in the undercategory of `x`
  have hsrc (a : A) : ∃ w : Δ[0] ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      simplexOf w = g (some a) := by
    refine exists_vertex _ ?_
    obtain ⟨t, h₂, -, h₁⟩ := hg a
    rw [← h₁, ← δ_one_simplexOf (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ F₀), hleft, ← h₂,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm
  choose w hw using hsrc
  choose l hl₁ hl₀ hl using fun a ↦ exists_edge (hg a) hleft (hw a)
  obtain ⟨C, ⟨hC, hC'⟩, -⟩ := existsUnique_discreteCone
    (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ ≫ F₀))
    (fun o : Option A ↦ o.elim (horn₂₂.ι₁₂ ≫ F₀) l) (by
      rintro (_ | a)
      · exact (const_yonedaEquiv_eq _).symm
      · exact (hl₁ a).trans ((const_yonedaEquiv_eq _).symm))
  -- glue the horn and this cone along the edge from `y'` to `w`
  obtain ⟨k, hk, sq₁⟩ := exists_isPushout_option (A := A) (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1])
  obtain ⟨k', hk', sq₀⟩ := exists_isPushout_option (A := A) (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1])
  let N : SSet.{u} := nerve (Discrete (Option A))
  let P : SSet.{u} := pushout k' (simplicialLeftConeDiagram.app N)
  let i₁ : nerve (Discrete A) ⨿ Δ[1] ⟶ P := pushout.inl _ _
  let i₂ : simplicialLeftCone N ⟶ P := pushout.inr _ _
  have sqP : IsPushout k' (simplicialLeftConeDiagram.app N) i₁ i₂ := .of_hasPushout _ _
  have hcond : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ coprod.inr ≫ i₁ =
      stdSimplex.δ 0 ≫ discreteConeLeg (none : Option A) ≫ i₂ := by
    rw [← Category.assoc, ← sq₀.w, Category.assoc, sqP.w, ← Category.assoc,
      ← δ_zero_discreteConeLeg, Category.assoc]
  let i₀ : (Λ[2, 2] : SSet.{u}) ⟶ P := horn₂₂.isPushout.desc (coprod.inr ≫ i₁)
    (discreteConeLeg (none : Option A) ≫ i₂) hcond
  have hi₀ : horn₂₂.ι₀₂ ≫ i₀ = coprod.inr ≫ i₁ := horn₂₂.isPushout.inl_desc _ _ _
  have hi₀' : horn₂₂.ι₁₂ ≫ i₀ = discreteConeLeg (none : Option A) ≫ i₂ :=
    horn₂₂.isPushout.inr_desc _ _ _
  have sqΛ : IsPushout (discreteConeLeg (none : Option A)) horn₂₂.ι₁₂ i₂ i₀ := by
    refine IsPushout.of_left (h₁₁ := stdSimplex.δ 0) (h₁₂ := discreteConeLeg none)
      (h₂₁ := horn₂₂.ι₀₂) (h₂₂ := i₀) (v₁₁ := stdSimplex.δ 0) (v₁₃ := i₂) ?_ hi₀'.symm
      horn₂₂.isPushout.flip
    rw [hi₀, δ_zero_discreteConeLeg]
    exact sq₀.paste_horiz sqP.flip
  let F : P ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
    sqΛ.desc C F₀ (hC' none)
  have hF₂ : i₂ ≫ F = C := sqΛ.inl_desc _ _ _
  have hF₁ : i₀ ≫ F = F₀ := sqΛ.inr_desc _ _ _
  have hdiag : simplicialLeftConeDiagram.app P ≫ coneOf F =
    F ≫ simplicialUndercategoryProjection _ := diagram_coneOf F
  have h₀ : IsRelativelyInitial p i₀ (simplicialLeftConeDiagram.app P ≫ coneOf F) :=
    .of_isPushout sqΛ (isRelativelyInitial_discreteConeLeg p _ _)
  have h₁ : IsRelativelyInitial p (k ≫ i₁) (simplicialLeftConeDiagram.app P ≫ coneOf F) := by
    refine .comp (.of_isPushout sq₁.flip
      (isRelativelyInitial_of_leftAnodyneExtensions p leftAnodyneExtensions_initialEndpoint _))
      (.of_isPushout sqP.flip ?_)
    refine (isRelativeLimitDiagram_iff_isRelativelyInitial _ _).1
      ((isRelativeProduct_iff ?_ ?_).1 hd)
    · rw [hdiag, ← Category.assoc _ F, hF₂, ← Category.assoc, hC, ← hy', ← hleft,
        δ_zero_simplexOf_vertex]
      congr 1
      exact const_yonedaEquiv_eq _
    · rintro (_ | a)
      · rw [hdiag, ← Category.assoc _ F, hF₂, ← Category.assoc, hC', ← hbottom]
        rfl
      · rw [hdiag, ← Category.assoc _ F, hF₂, ← Category.assoc, hC', ← hl]
        rfl
  have hmono {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {f' : C ⟶ D} {g' : B ⟶ D}
      (sq : IsPushout f g g' f') (hf : Mono f) : Mono f' :=
    MorphismProperty.of_isPushout (P := monomorphisms SSet.{u}) sq.flip hf
  have : Mono i₀ := hmono sqΛ (mono_discreteConeLeg _)
  have := hmono sq₁.flip (stdSimplex.isTerminalObj₀.mono_from _)
  have := hmono sqP.flip (mono_simplicialLeftConeDiagram _)
  rw [← hF₀, ← hF₁, ← map_coneOf, isRelativeLimitDiagram_map_iff h₀,
    isRelativeProduct_iff_coneOf (F := (k ≫ i₁) ≫ F) ?_, ← map_coneOf,
    isRelativeLimitDiagram_map_iff h₁]
  rintro (_ | a)
  · rw [hg₀, ← htop, ← Category.assoc, ← Category.assoc, sq₁.w, Category.assoc _ _ i₁, ← hi₀,
      ← hF₁]
    simp only [Category.assoc]
  · have h : discreteVertex (some a) ≫ k ≫ i₁ =
        discreteVertex (some a) ≫ simplicialLeftConeDiagram.app N ≫ i₂ := by
      rw [← sqP.w, ← Category.assoc, hk, ← Category.assoc, hk']
    rw [← Category.assoc, h, Category.assoc, Category.assoc, hF₂, ← hw, ← hl₀, ← Category.assoc,
      ← δ_zero_discreteConeLeg, Category.assoc, hC']
    rfl

end Square

end HigherAlgebra.Quasicategory
