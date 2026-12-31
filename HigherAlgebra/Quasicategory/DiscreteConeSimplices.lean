module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import HigherToposTheory.Chapter1.SimplicialJoin
import HigherAlgebra.SimplicialSet.JoinSimplices
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Simplices of cones over discrete diagrams and of joins

A simplex of a join `L ⋆ W` has a part in `W`, which may be empty. The simplex belongs to `L ⋆ W'`
as soon as this part belongs to `W'` (`exists_right_part`).

The left cone over the nerve of a discrete category on a type `J` is covered by its cone point and
its legs (`exists_comp_point_or_leg`). The map `discreteConeHeight J` to `Δ[1]` sends the cone point
to `0` and the vertices in `J` to `1`. It is a retraction of each leg.

The remaining statements describe simplices of `Δ[p] ⋆ Δ[1]` by their first and last vertices.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor
  simplicialLeftConePoint simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialJoinStdIso
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr)
open LeanFormalizations.Quasicategories (joinCutObject simplicialJoinDegreeEquiv
  simplicialJoin_map_mem_range_iff terminalAugmentation)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

section general

variable {L W : SSet.{u}}

private noncomputable abbrev joinBifunctor :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}

private theorem exists_right_part_aux {m : ℕ}
    (x : Δ[m] ⟶ LeanFormalizations.Quasicategories.simplicialJoin L W) :
    (∀ {W' : SSet.{u}} (i : W' ⟶ W),
        ∃ x', x' ≫ joinBifunctor.map (𝟙 L ×ₘ i) = x) ∨
      ∃ (q : ℕ) (w : Δ[q] ⟶ W), ∀ {W' : SSet.{u}} (i : W' ⟶ W), (∃ w', w' ≫ i = w) →
        ∃ x', x' ≫ joinBifunctor.map (𝟙 L ×ₘ i) = x := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨⟨c, a, w⟩, rfl⟩ := (simplicialJoinDegreeEquiv L W _).surjective x
  have key {W' : SSet.{u}} (i : W' ⟶ W)
      (h : w ∈ Set.range ((terminalAugmentation.map i).app _)) :
      ∃ x', x' ≫ joinBifunctor.map (𝟙 L ×ₘ i) =
        SSet.yonedaEquiv.symm (simplicialJoinDegreeEquiv L W _ ⟨c, a, w⟩) := by
    obtain ⟨y, hy⟩ := (simplicialJoin_map_mem_range_iff (𝟙 L) i _ c (a, w)).2
      ⟨⟨a, by rw [CategoryTheory.Functor.map_id]; rfl⟩, h⟩
    refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
    rw [SSet.yonedaEquiv_symm_comp, hy]
  generalize SSet.yonedaEquiv.symm (simplicialJoinDegreeEquiv L W _ ⟨c, a, w⟩) = x at key ⊢
  generalize (joinCutObject
    (WithInitial.of ⦋m⦌ : AugmentedSimplexCategory) c).left.2 = r at w key
  induction r using Opposite.rec with | _ r
  cases r with
  | of q =>
    refine .inr ⟨q.len, SSet.yonedaEquiv.symm w, fun i ⟨w', hw'⟩ ↦ key i ⟨SSet.yonedaEquiv w', ?_⟩⟩
    exact (congrArg SSet.yonedaEquiv hw').trans (Equiv.apply_symm_apply _ _)
  | star => exact .inl fun i ↦ key i ⟨PUnit.unit, rfl⟩

/-- A simplex of the join `L ⋆ W` has a part in `W`, which may be empty. It belongs to `L ⋆ W'` as
soon as this part belongs to `W'`. -/
theorem exists_right_part {m : ℕ} (x : Δ[m] ⟶ simplicialJoin L W) :
    (∀ {W' : SSet.{u}} (i : W' ⟶ W), ∃ x', x' ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ i) = x) ∨
      ∃ (q : ℕ) (w : Δ[q] ⟶ W), ∀ {W' : SSet.{u}} (i : W' ⟶ W), (∃ w', w' ≫ i = w) →
        ∃ x', x' ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ i) = x :=
  exists_right_part_aux x

end general

section cone

variable {J : Type u}

/-- The map from the left cone over the nerve of the discrete category on `J` to `Δ[1]` that sends
the cone point to `0` and all other vertices to `1`. -/
noncomputable def discreteConeHeight (J : Type u) :
    simplicialLeftCone (nerve (Discrete J)) ⟶ (Δ[1] : SSet.{u}) :=
  simplicialLeftConeFunctor.map (stdSimplex.isTerminalObj₀.from _) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom

/-- The map `discreteConeHeight J` is a retraction of each leg of the cone. -/
theorem discreteConeLeg_height (j : J) : discreteConeLeg j ≫ discreteConeHeight J = 𝟙 _ := by
  have h : simplicialLeftConeFunctor.map (discreteVertex j) ≫
      simplicialLeftConeFunctor.map (stdSimplex.isTerminalObj₀.from (nerve (Discrete J))) =
        𝟙 _ := by
    rw [← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext (discreteVertex j ≫ _) (𝟙 _),
      CategoryTheory.Functor.map_id]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _)))).trans (Iso.inv_hom_id _))

/-- The map `discreteConeHeight J` sends the discrete diagram to the vertex `1`. -/
theorem simplicialLeftConeDiagram_height : simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
    discreteConeHeight J = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
  have h := simplicialLeftConeDiagram.naturality
    (stdSimplex.isTerminalObj₀.from (nerve (Discrete J)))
  have h' : simplicialLeftConeDiagram.app Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
      (congrArg SSet.stdSimplex.map (by decide))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h')))

/-- The legs of the cone are monomorphisms. -/
instance mono_discreteConeLeg (j : J) : Mono (discreteConeLeg j) :=
  mono_of_mono_fac (discreteConeLeg_height j)

/-- The left cone over a discrete diagram is covered by its cone point and its legs. -/
theorem exists_comp_point_or_leg {m : ℕ} (y : Δ[m] ⟶ simplicialLeftCone (nerve (Discrete J))) :
    (∃ t, t ≫ simplicialLeftConePoint.app (nerve (Discrete J)) = y) ∨
      ∃ (j : J) (w : _), w ≫ discreteConeLeg j = y := by
  let pt := simplicialLeftConePoint.app (nerve (Discrete J))
  let U := Subcomplex.range pt ⊔ ⨆ j : J, Subcomplex.range (discreteConeLeg j)
  let v : (U : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (Subcomplex.lift pt le_sup_left)
  have hv : SSet.const v = Subcomplex.lift pt (B := U) le_sup_left := by
    exact (SSet.yonedaEquiv_symm_zero v).symm.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨c, ⟨h₁, h₂⟩, -⟩ := existsUnique_discreteCone (J := J) (X := U) v (fun j ↦
    Subcomplex.lift (discreteConeLeg j)
      ((le_iSup (fun j ↦ Subcomplex.range (discreteConeLeg j)) j).trans le_sup_right)) fun j ↦ by
        rw [hv, ← cancel_mono U.ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          δ_one_discreteConeLeg]
  have hc : c ≫ U.ι = 𝟙 _ := by
    have hpt : SSet.const (SSet.yonedaEquiv pt) = pt :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    refine (existsUnique_discreteCone (SSet.yonedaEquiv pt) (discreteConeLeg (J := J))
      fun j ↦ ?_).unique
      ⟨?_, fun j ↦ ?_⟩ ⟨?_, fun j ↦ Category.comp_id _⟩
    · rw [hpt, δ_one_discreteConeLeg]
    · rw [hpt, reassoc_of% h₁, hv, Subcomplex.lift_ι]
    · rw [reassoc_of% h₂, Subcomplex.lift_ι]
    · rw [hpt, Category.comp_id]
  have hy : SSet.yonedaEquiv y ∈ U.obj _ := by
    have := ((SSet.yonedaEquiv (y ≫ c)).2 : _ ∈ U.obj _)
    rwa [Subcomplex.yonedaEquiv_coe, Category.assoc, hc, Category.comp_id] at this
  have hr {A : SSet.{u}} (g : A ⟶ simplicialLeftCone (nerve (Discrete J)))
      (h : SSet.yonedaEquiv y ∈ (Subcomplex.range g).obj _) : ∃ t, t ≫ g = y := by
    obtain ⟨t, ht⟩ := h
    refine ⟨SSet.yonedaEquiv.symm t, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ht
  obtain h | h := hy
  · exact .inl (hr _ h)
  · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨j, h⟩ := h
    exact .inr ⟨j, hr _ h⟩

end cone

section standard

variable {p m : ℕ}

/-- The vertices of a simplex of `Δ[p] ⋆ Δ[1]`, as elements of the ordinal of dimension `p + 2`. -/
private noncomputable def joinVertex (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1])
    (k : Fin (m + 1)) : ℕ :=
  ((SSet.yonedaEquiv (z ≫ (simplicialJoinStdIso p 1).hom) k : Fin (p + 1 + 1 + 1)) : ℕ)

private theorem joinVertex_ext {z z' : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1]}
    (h : ∀ k, joinVertex z k = joinVertex z' k) : z = z' := by
  rw [← cancel_mono (simplicialJoinStdIso p 1).hom]
  exact SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun k ↦ Fin.ext (h k))

private theorem joinVertex_mono (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1]) :
    Monotone (joinVertex z) := fun _ _ h ↦ stdSimplex.monotone_apply _ h

private theorem joinVertex_lt (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1]) (k) :
    joinVertex z k < p + 3 := Fin.is_lt _

private theorem joinVertex_map {d : ℕ} (φ : ⦋d⦌ ⟶ ⦋m⦌)
    (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1])
    (k : Fin (d + 1)) : joinVertex (stdSimplex.map φ ≫ z) k = joinVertex z (φ.toOrderHom k) := by
  rw [joinVertex, Category.assoc, ← SSet.yonedaEquiv_naturality]
  rfl

private theorem joinVertex_inl (s : Δ[m] ⟶ Δ[p]) (k : Fin (m + 1)) :
    joinVertex (s ≫ simplicialJoinInl _ _) k = ((SSet.yonedaEquiv s k : Fin (p + 1)) : ℕ) := by
  rw [joinVertex, Category.assoc, simplicialJoinStdIso_inl, SSet.yonedaEquiv_comp]
  have := AugmentedSimplexCategory.inl'_eval ⦋p⦌ ⦋1⦌ (SSet.yonedaEquiv s k)
  exact (congrArg Fin.val this).trans (by simp)

private theorem joinVertex_inr (s : Δ[m] ⟶ Δ[1]) (k : Fin (m + 1)) :
    joinVertex (s ≫ simplicialJoinInr Δ[p] _) k = p + 1 + ((SSet.yonedaEquiv s k : Fin 2) : ℕ) := by
  rw [joinVertex, Category.assoc, simplicialJoinStdIso_inr, SSet.yonedaEquiv_comp]
  have := AugmentedSimplexCategory.inr'_eval ⦋p⦌ ⦋1⦌ (SSet.yonedaEquiv s k)
  exact (congrArg Fin.val this).trans (by simp)

private theorem exists_comp_inl (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1])
    (h : joinVertex z (Fin.last m) ≤ p) : ∃ s, s ≫ simplicialJoinInl _ _ = z := by
  have h' (k) : joinVertex z k < p + 1 :=
    ((joinVertex_mono z (Fin.le_last k)).trans h).trans_lt (Nat.lt_succ_self p)
  refine ⟨SSet.yonedaEquiv.symm (stdSimplex.objMk ⟨fun k ↦ ⟨joinVertex z k, h' k⟩,
    fun _ _ h ↦ joinVertex_mono z h⟩), joinVertex_ext fun k ↦ ?_⟩
  rw [joinVertex_inl, Equiv.apply_symm_apply]
  rfl

private theorem joinVertex_δ_one (k : Fin 1) :
    joinVertex ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      simplicialJoinInr Δ[p] _) k = p + 1 := by
  obtain rfl := Subsingleton.elim k 0
  exact (joinVertex_inr _ _).trans rfl

private theorem joinVertex_δ_zero (k : Fin 1) :
    joinVertex ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      simplicialJoinInr Δ[p] _) k = p + 2 := by
  obtain rfl := Subsingleton.elim k 0
  exact (joinVertex_inr _ _).trans rfl

/-- The vertex `k` of a standard simplex, as a map from the point. -/
private abbrev stdVertex (k : Fin (m + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)

/-- The last vertex of a simplex of `Δ[p] ⋆ Δ[1]` belongs to `Δ[p]`, or it is one of the two
vertices of `Δ[1]`. -/
theorem comp_join_cases (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1]) :
    (∃ s, s ≫ simplicialJoinInl _ _ = z) ∨
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫ z =
        stdSimplex.δ 1 ≫ simplicialJoinInr _ _ ∨
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫ z =
        stdSimplex.δ 0 ≫ simplicialJoinInr _ _ := by
  by_cases h : joinVertex z (Fin.last m) ≤ p
  · exact .inl (exists_comp_inl z h)
  · have h₁ := joinVertex_lt z (Fin.last m)
    refine .inr ((show joinVertex z (Fin.last m) = p + 1 ∨ joinVertex z (Fin.last m) = p + 2 by
      omega).imp (fun h₂ ↦ joinVertex_ext fun k ↦ ?_) fun h₂ ↦ joinVertex_ext fun k ↦ ?_)
    · rw [joinVertex_map, joinVertex_δ_one]
      exact h₂
    · rw [joinVertex_map, joinVertex_δ_zero]
      exact h₂

/-- A simplex of `Δ[p] ⋆ Δ[1]` whose last vertex is the vertex `0` of `Δ[1]` belongs to
`Δ[p] ⋆ {0}`. -/
theorem comp_join_map_σ_δ (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) Δ[1])
    (h : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫ z =
      stdSimplex.δ 1 ≫ simplicialJoinInr _ _) :
    z ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.σ 0 ≫ stdSimplex.δ 1)) = z := by
  have hl : joinVertex z (Fin.last m) = p + 1 := by
    have := congrArg (fun z ↦ joinVertex z 0) h
    rw [joinVertex_map, joinVertex_δ_one] at this
    exact this
  refine joinVertex_ext fun k ↦ ?_
  have h₀ : joinVertex (stdVertex k ≫ z) 0 = joinVertex z k := joinVertex_map _ _ _
  have h₁ := joinVertex_map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) (z ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.σ 0 ≫ stdSimplex.δ 1))) 0
  refine h₁.symm.trans (Eq.trans ?_ h₀)
  rw [← Category.assoc]
  obtain ⟨s, hs⟩ | hs | hs := comp_join_cases (stdVertex k ≫ z)
  · rw [← hs, Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  · have : stdVertex k ≫ z = stdSimplex.δ 1 ≫ simplicialJoinInr _ _ := by
      rw [← hs, ← Category.assoc, ← Functor.map_comp]
      congr 2
    have hσ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 =
        stdSimplex.δ 1 := by
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.σ 0) (𝟙 _),
        Category.id_comp]
    rw [this, Category.assoc, simplicialJoinInr_naturality, ← Category.assoc, hσ]
  · have := congrArg (fun z ↦ joinVertex z 0) hs
    rw [joinVertex_map, joinVertex_δ_zero] at this
    have h₃ := joinVertex_mono z (Fin.le_last k)
    have h₄ := h₀.symm.trans ((congrArg (fun k : Fin 1 ↦ joinVertex (stdVertex _ ≫ z) k)
      (Subsingleton.elim _ _)).trans this)
    omega

/-- A simplex of `Δ[p] ⋆ T` that does not belong to `∂Δ[p] ⋆ T` starts at the first vertex
of `Δ[p]`. -/
theorem first_comp_join {T : SSet.{u}} (z : Δ[m] ⟶ simplicialJoin (Δ[p] : SSet.{u}) T)
    (h : ∀ y,
      y ≫ simplicialJoinBifunctor.map ((∂Δ[p] : (Δ[p] : SSet.{u}).Subcomplex).ι ×ₘ 𝟙 T) ≠ z) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫ z =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0) ≫ simplicialJoinInl _ _ := by
  obtain ⟨r, a, ha, h₀⟩ := SimplicialSet.exists_vertex_zero_of_notMem_range
    (∂Δ[p] : (Δ[p] : SSet.{u}).Subcomplex).ι (SSet.yonedaEquiv z)
    fun y hy ↦ h (SSet.yonedaEquiv.symm y) (by
      rw [SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_eq.2 hy)
  have ha₀ : a 0 = 0 := by
    have : a ∉ (∂Δ[p] : (Δ[p] : SSet.{u}).Subcomplex).obj _ := fun h ↦ ha ⟨a, h⟩ rfl
    rw [mem_boundary_iff_notMem_range] at this
    push Not at this
    obtain ⟨i, hi⟩ := this 0
    exact le_antisymm (hi ▸ stdSimplex.monotone_apply a (Fin.zero_le i)) (Fin.zero_le _)
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality]
  refine h₀.trans ?_
  rw [SSet.yonedaEquiv_comp]
  congr 1
  refine stdSimplex.ext _ _ fun k ↦ ?_
  exact ha₀

end standard

end HigherAlgebra.Quasicategory
