module

public import HigherAlgebra.Module.LeftModuleOperad
public import HigherAlgebra.Nerve.ReflectionHomotopy
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Operad.InfinityOperad
-- Use the private strict reflection onto the associative operad. The public theorem of this module
-- only states the existence of a homotopy with operadic properties.
import all HigherAlgebra.Module.LeftModuleReflection
-- Use the private lemma that an inert operation is determined by its map of finite pointed sets.
import all HigherAlgebra.Module.LeftModuleOperad
import HigherAlgebra.Module.LeftModuleFactorization
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# The decomposition of a fiber over the left module operad

Let `x` be an object of the category of operators of the left module operad. The reflection of `x`
onto the associative operad keeps the elements of color `a`. Let `q : X ⟶ nerve LeftModuleOperators`
be a coCartesian fibration of ∞-operads. Then the fiber of `X` over `x` is the product of the fiber
over the reflection of `x` and of one copy of the fiber over `m` for each element of color `m`
(`exists_inertLegs`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Nerve HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-! ### Products of equivalences -/

section Products

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {I J : Type*} (D : I ⊕ J → C)
  [HasProduct D] [HasProduct fun i ↦ D (.inl i)] [HasProduct fun j ↦ D (.inr j)]

/-- The map from the product of two partial products to the whole product. -/
private noncomputable def sumProduct :
    (∏ᶜ fun j ↦ D (.inr j)) ⊗ (∏ᶜ fun i ↦ D (.inl i)) ⟶ ∏ᶜ D :=
  Pi.lift fun x ↦ match x with
    | .inl i => snd _ _ ≫ Pi.π (fun i ↦ D (.inl i)) i
    | .inr j => fst _ _ ≫ Pi.π (fun j ↦ D (.inr j)) j

@[reassoc]
private theorem sumProduct_inl (i : I) :
    sumProduct D ≫ Pi.π D (.inl i) = snd _ _ ≫ Pi.π (fun i ↦ D (.inl i)) i :=
  Pi.lift_comp_π _ _

@[reassoc]
private theorem sumProduct_inr (j : J) :
    sumProduct D ≫ Pi.π D (.inr j) = fst _ _ ≫ Pi.π (fun j ↦ D (.inr j)) j :=
  Pi.lift_comp_π _ _

private instance : IsIso (sumProduct D) := by
  refine ⟨lift (Pi.lift fun j ↦ Pi.π D (.inr j)) (Pi.lift fun i ↦ Pi.π D (.inl i)),
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun j ↦ ?_)
      (Pi.hom_ext _ _ fun i ↦ ?_), Pi.hom_ext _ _ fun x ↦ ?_⟩
  · simp [sumProduct_inr]
  · simp [sumProduct_inl]
  · cases x with
    | inl i => simp [sumProduct_inl]
    | inr j => simp [sumProduct_inr]

end Products

/-- Let `F` be a family of maps from `A` with values in the factors of a product. Suppose that the
first part of the family factors through a map `u : A ⟶ B` and gives an equivalence from `B` to the
product of the first factors. If the whole family is an equivalence, then `A` is equivalent to the
product of the second factors and `B`. -/
private theorem categoricalEquivalences_lift_of_sum {A B : SSet.{u}} {I J K : Type u}
    (e : K ≃ I ⊕ J) {D : I ⊕ J → SSet.{u}} {F : ∀ x, A ⟶ D x} {u : A ⟶ B}
    {w : ∀ i, B ⟶ D (.inl i)} (hF : ∀ i, F (.inl i) = u ≫ w i)
    (hw : categoricalEquivalences (Pi.lift w))
    (h : categoricalEquivalences (Pi.lift fun k ↦ F (e k))) :
    categoricalEquivalences (lift (Pi.lift fun j ↦ F (.inr j)) u) := by
  have hF' : lift (Pi.lift fun j ↦ F (.inr j)) u ≫ _ ◁ Pi.lift w ≫ sumProduct D =
      Pi.lift (fun k ↦ F (e k)) ≫ (Pi.reindex e D).hom := by
    refine Pi.hom_ext _ _ fun x ↦ ?_
    obtain ⟨k, rfl⟩ := e.surjective x
    have hr : (Pi.lift (fun k ↦ F (e k)) ≫ (Pi.reindex e D).hom) ≫ Pi.π D (e k) = F (e k) :=
      (Category.assoc _ _ _).trans ((congrArg _ (Pi.reindex_hom_π e D k)).trans
        (Pi.lift_comp_π _ _))
    rw [hr, Category.assoc, Category.assoc]
    clear hr
    generalize e k = x
    cases x with
    | inl i => rw [sumProduct_inl, whiskerLeft_snd_assoc, lift_snd_assoc, Pi.lift_comp_π, hF]
    | inr j => rw [sumProduct_inr, whiskerLeft_fst_assoc, lift_fst_assoc, Pi.lift_comp_π]
  refine categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences.comp_mem _ _ (hw.whiskerLeft _)
      (categoricalEquivalences.of_isIso (sumProduct D))) ?_
  rw [hF']
  exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)

/-! ### The reflection onto the associative operad -/

namespace LeftModuleOperators

open FinitePointed (IsInert ρ isInert_ρ comp_ρ_toFun_eq_some_iff)

/-- A strict reflection onto the associative operad. It keeps the elements of color `a`. -/
noncomputable def reflection : StrictReflection ofAssociative.{u} := exists_reflection.choose

/-- The universal morphism to the reflection is inert. -/
theorem isInert_reflection_unit (x : LeftModuleOperators.{u}) :
    IsInert (projection.map (reflection.unit x)) := (exists_reflection.choose_spec x).1

/-- The universal morphism to the reflection sends exactly the elements of color `m` to the
basepoint. -/
theorem reflection_unit_eq_none_iff (x : LeftModuleOperators.{u}) (a) :
    (projection.map (reflection.unit x)).toFun (some a) = none ↔ a ∈ x.2 :=
  (exists_reflection.choose_spec x).2 a

private theorem ρ_eq_some_iff {N : FinitePointed.{u}} {i : ULift.{u} (Fin N.arity)} {a j} :
    (ρ N i).toFun a = some j ↔ a = some i := comp_ρ_toFun_eq_some_iff (𝟙 N) i j a

private theorem exists_decomposition (x : LeftModuleOperators.{u}) :
    ∃ (e : ULift.{u} (Fin (projection.obj x).arity) ≃
        ULift.{u} (Fin (projection.obj (ofAssociative.obj (reflection.obj x))).arity) ⊕ x.2)
      (ψ : ∀ _ : ULift.{u} (Fin (projection.obj (ofAssociative.obj (reflection.obj x))).arity),
        ofAssociative.obj (reflection.obj x) ⟶ ofAssociative.obj ⟨1⟩)
      (g : x.2 → (x ⟶ moduleColor)),
      (∀ j, projection.map (ψ j) = ρ _ j) ∧
      (∀ j, projection.map (reflection.unit x ≫ ψ j) = ρ _ (e.symm (.inl j))) ∧
      (∀ i, projection.map (g i) = ρ _ (e.symm (.inr i))) ∧
      ∀ f : x ⟶ moduleColor, IsInert (projection.map f) → ∃ i, g i = f := by
  have hu := isInert_reflection_unit x
  choose a ha using fun j ↦ hu.exists_toFun_eq j
  let e : ULift.{u} (Fin (projection.obj (ofAssociative.obj (reflection.obj x))).arity) ⊕ x.2 →
    ULift.{u} (Fin (projection.obj x).arity) := Sum.elim a Subtype.val
  have hax (j) : a j ∉ x.2 := fun h ↦
    Option.some_ne_none j ((ha j).symm.trans ((reflection_unit_eq_none_iff x _).2 h))
  have he : Function.Bijective e := by
    refine ⟨?_, fun k ↦ ?_⟩
    · rintro (j | ⟨i, hi⟩) (j' | ⟨i', hi'⟩) (h : _ = _)
      · have h : a j = a j' := h
        exact congrArg _ (Option.some.inj ((ha j).symm.trans (h ▸ ha j')))
      · have h : a j = i' := h
        exact (hax j (h ▸ hi')).elim
      · have h : i = a j' := h
        exact (hax j' (h ▸ hi)).elim
      · exact congrArg _ (Subtype.ext h)
    · by_cases hk : k ∈ x.2
      · exact ⟨.inr ⟨k, hk⟩, rfl⟩
      · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
          (mt (reflection_unit_eq_none_iff x k).1 hk)
        exact ⟨.inl j, hu.eq_of_toFun_eq (ha j) hj⟩
  have hg (i : x.2) : ∃ g : x ⟶ moduleColor, projection.map g = ρ _ i.1 := by
    obtain ⟨g, hg, -⟩ := exists_map_eq_of_isInert (Y := moduleColor) (ρ _ i.1) (isInert_ρ _ _)
      fun k j h ↦ by
        obtain rfl := Option.some.inj (ρ_eq_some_iff.1 h)
        exact iff_of_true i.2 trivial
    exact ⟨g, hg⟩
  have hψ (j) : ∃ ψ : ofAssociative.obj (reflection.obj x) ⟶ ofAssociative.obj ⟨1⟩,
      projection.map ψ = ρ _ j := by
    obtain ⟨ψ, hψ, -⟩ := exists_map_eq_of_isInert (Y := ofAssociative.obj ⟨1⟩) (ρ _ j)
      (isInert_ρ _ _) fun _ _ _ ↦ Iff.rfl
    exact ⟨ψ, hψ⟩
  choose g hg using hg
  choose ψ hψ using hψ
  refine ⟨(Equiv.ofBijective e he).symm, ψ, g, hψ, fun j ↦ ?_, hg, fun f hf ↦ ?_⟩
  rotate_left
  · obtain ⟨i, hi, hfi, -⟩ := exists_mem_fiber f
    have h : projection.map f = ρ _ i := by
      refine FinitePointed.hom_ext fun a ↦ Option.ext fun j ↦ Iff.trans ?_ ρ_eq_some_iff.symm
      obtain rfl : j = point := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
      exact ⟨fun ha ↦ (hf point).unique ha hfi, fun ha ↦ ha ▸ hfi⟩
    exact ⟨⟨i, hi⟩, toAssociative_injective (eq_of_isInert hf ((hg _).trans h.symm) rfl)⟩
  rw [Functor.map_comp, hψ]
  refine FinitePointed.hom_ext fun k ↦ Option.ext fun i ↦ ?_
  cases k with
  | none => exact iff_of_eq (congrArg (· = some i)
      ((Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm))
  | some k =>
    refine (comp_ρ_toFun_eq_some_iff _ j i (some k)).trans
      (Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ρ_eq_some_iff.symm)
    · exact congrArg some (hu.eq_of_toFun_eq h (ha j))
    · obtain rfl : k = a j := Option.some.inj h
      exact ha j

/-- If a morphism from `x` is inert, then the induced morphism from the reflection is inert. -/
theorem isInert_of_reflection_unit_comp {x : LeftModuleOperators.{u}}
    {z : FiberOrderedOperators.{u}}
    (e : reflection.obj x ⟶ z)
    (h : IsInert (projection.map (reflection.unit x ≫ ofAssociative.map e))) :
    IsInert (projection.map (ofAssociative.map e)) := by
  rw [Functor.map_comp] at h
  intro i
  obtain ⟨a, ha, ha'⟩ := h i
  refine ⟨(projection.map (reflection.unit x)).toFun a, ha, fun b hb ↦ ?_⟩
  cases b with
  | none => exact absurd ((Pointed.Hom.map_point _).symm.trans hb) (Option.some_ne_none i).symm
  | some b =>
    obtain ⟨a', h', -⟩ := isInert_reflection_unit x b
    obtain rfl := ha' a' ((congrArg _ h').trans hb)
    exact h'.symm

/-- The identity is the only inert endomorphism of the module color. -/
theorem eq_id_of_isInert (f : moduleColor.{u} ⟶ moduleColor) (hf : IsInert (projection.map f)) :
    f = 𝟙 _ := by
  obtain ⟨i, -, hi, -⟩ := exists_mem_fiber f
  refine toAssociative_injective (eq_of_isInert hf rfl (FinitePointed.hom_ext fun a ↦ ?_))
  cases a with
  | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  | some a =>
    obtain rfl : a = i := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    obtain rfl : a = point := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact hi.symm

/-! ### The decomposition of the fibers -/

/-- A morphism of the left module operad as an edge of the nerve. -/
abbrev operatorEdge {x y : LeftModuleOperators.{u}} (f : x ⟶ y) :
    (nerve LeftModuleOperators.{u}).Edge (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) :=
  nerve.edgeMk f

/-- Every edge of the nerve is given by an operation. -/
private theorem exists_operatorEdge_eq (e : (Δ[1] : SSet.{u}) ⟶ nerve LeftModuleOperators.{u}) :
    ∃ (s t : LeftModuleOperators.{u}) (g : s ⟶ t),
      SSet.yonedaEquiv.symm (operatorEdge g).edge = e := by
  obtain ⟨a, ha⟩ := SSet.yonedaEquiv.symm.surjective e
  exact ⟨a.obj 0, a.obj 1, a.hom,
    (congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_hom a)).trans ha⟩

/-- An edge over an inert morphism is given by an inert operation. If it lies over `ρ N i`, then its
target is one of the two colors. -/
theorem exists_operatorEdge_eq_of_isInertEdge
    (e : (Δ[1] : SSet.{u}) ⟶ nerve LeftModuleOperators.{u})
    (he : IsInertEdge (nerveMap.{u, u} projection) e) {N : FinitePointed.{u}} (i)
    (he' : e ≫ (nerveMap.{u, u} projection) = HigherToposTheory.nerveEdge (FinitePointed.ρ N i)) :
    ∃ (s : LeftModuleOperators.{u}), (∃ g : s ⟶ ofAssociative.obj ⟨1⟩,
        FinitePointed.IsInert (projection.map g) ∧
          SSet.yonedaEquiv.symm (operatorEdge g).edge = e) ∨
      ∃ g : s ⟶ moduleColor, FinitePointed.IsInert (projection.map g) ∧
          SSet.yonedaEquiv.symm (operatorEdge g).edge = e := by
  obtain ⟨s, t, g, rfl⟩ := exists_operatorEdge_eq e
  have hg : SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ (nerveMap.{u, u} projection) =
      HigherToposTheory.nerveEdge (projection.map g) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (nerveMap_app_mk₁ projection g))
  obtain ⟨M, N', f, hf, hf'⟩ := he.1
  have h₁ : Arrow.mk (projection.map g) = Arrow.mk f :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective (hg.symm.trans hf))
  have h₂ : Arrow.mk (projection.map g) = Arrow.mk (FinitePointed.ρ N i) :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective (hg.symm.trans he'))
  have hg' : FinitePointed.IsInert (projection.map g) := by
    cases h₁
    exact hf'
  have ht : (projection.obj t).arity = 1 := congrArg (fun a ↦ a.right.arity) h₂
  obtain ⟨⟨n⟩, S⟩ := t
  obtain rfl : n = 1 := ht
  refine ⟨s, ?_⟩
  by_cases hS : point.{u} ∈ S
  · obtain rfl : S = Set.univ := Set.eq_univ_of_forall fun a ↦ by
      obtain rfl : a = point := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
      exact hS
    exact .inr ⟨g, hg', rfl⟩
  · obtain rfl : S = ∅ := Set.eq_empty_of_forall_notMem fun a ha ↦ hS (by
      obtain rfl : a = point := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
      exact ha)
    exact .inl ⟨g, hg', rfl⟩

/-- An operation with an inert underlying map is an inert edge. -/
theorem isInertEdge_operatorEdge {x y : LeftModuleOperators.{u}} (g : x ⟶ y)
    (hg : FinitePointed.IsInert (projection.map g)) :
    IsInertEdge (nerveMap.{u, u} projection) (SSet.yonedaEquiv.symm (operatorEdge g).edge) := by
  have := isStronglyCocartesian_of_isInert g hg
  exact isInertEdge_iff.2 ⟨_, _, _, hg, isCocartesianLift_nerveMap g _⟩

/-- An operation of the associative operad with an inert underlying map is an inert edge. -/
theorem isInertEdge_ofAssociative {x y : FiberOrderedOperators.{u}} (g : x ⟶ y)
    (hg : FinitePointed.IsInert (projection.map (ofAssociative.map g))) :
    IsInertEdge (nerveMap.{u, u} ofAssociative ≫ nerveMap.{u, u} projection)
      (SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) := by
  have := isStronglyCocartesian_comp g (isStronglyCocartesian_of_isInert _ hg)
  have h : IsCocartesianLift (nerveMap.{u, u} (ofAssociative ⋙ projection)) (nerve.edgeMk g)
      ((ofAssociative ⋙ projection).map g) := isCocartesianLift_nerveMap g _
  exact isInertEdge_iff.2 ⟨_, _, _, hg, h⟩

/-- The homotopy given by the reflection is the universal morphism at each object. -/
theorem reflectionHomotopy_unit (x : LeftModuleOperators.{u}) :
    reflection.reflectionHomotopy.unit (ComposableArrows.mk₀ x) =
      SSet.yonedaEquiv.symm (operatorEdge (reflection.unit x)).edge := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  exact HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder
    reflection.unitNatTrans (ComposableArrows.mk₀ x)

/-- The homotopy given by the reflection ends at the reflection of each object. -/
theorem ι₁_reflectionHomotopy_app (x : LeftModuleOperators.{u}) :
    (ι₁ ≫ reflection.reflectionHomotopy.homotopy).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x)) := by
  rw [reflection.reflectionHomotopy.ι₁_homotopy]
  exact ComposableArrows.ext₀ rfl

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve LeftModuleOperators.{u}}

/-- The fiber of `X` over an object `x` is the product of the fiber over the reflection of `x` onto
the associative operad and of copies of the fiber over `m`. The projections to these copies are
given by all inert morphisms `x ⟶ m`. -/
theorem exists_inertLegs (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} projection)) (x : LeftModuleOperators.{u}) :
    ∃ (J : Type u) (_ : Finite J) (g : J → (x ⟶ moduleColor)),
      (∀ j, FinitePointed.IsInert (projection.map (g j))) ∧
      (∀ f : x ⟶ moduleColor, FinitePointed.IsInert (projection.map f) → ∃ j, g j = f) ∧
      ∀ {U HU} {F : ∀ _ : J, _} {H : ∀ _ : J, _},
        IsEdgeTransport q (operatorEdge (reflection.unit x)) U HU →
        (∀ j, IsEdgeTransport q (operatorEdge (g j)) (F j) (H j)) →
          categoricalEquivalences (lift (Pi.lift F) U) := by
  obtain ⟨e, ψ, g, hψ, hu, hg, hf⟩ := exists_decomposition x
  have hl {x y : LeftModuleOperators.{u}} (φ : x ⟶ y) {f : projection.obj x ⟶ projection.obj y}
      (h : projection.map φ = f) (hf : FinitePointed.IsInert f) :
      IsCocartesianLift (nerveMap.{u, u} projection) (operatorEdge φ) f := by
    subst h
    have := isStronglyCocartesian_of_isInert φ hf
    exact isCocartesianLift_nerveMap φ _
  refine ⟨x.2, inferInstance, g, fun j ↦ hg j ▸ FinitePointed.isInert_ρ _ _,
    hf, fun {U HU F H} hU hF ↦ ?_⟩
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  choose V HV hV using fun j ↦ exists_isEdgeTransport hq (operatorEdge (ψ j))
  have hUV (j) := hU.exists_comp
    ((nerve.nonempty_compStruct_iff (reflection.unit x) (ψ j) _).2 rfl).some (hV j)
  let T (y : ULift.{u} (Fin (projection.obj (ofAssociative.obj (reflection.obj x))).arity) ⊕ x.2) :
      (nerve LeftModuleOperators.{u}) _⦋0⦌ :=
    y.elim (fun _ ↦ ComposableArrows.mk₀ (ofAssociative.obj ⟨1⟩)) fun _ ↦
      ComposableArrows.mk₀ moduleColor
  let E (y) : (nerve LeftModuleOperators.{u}).Edge (ComposableArrows.mk₀ x) (T y) := match y with
    | .inl j => operatorEdge (reflection.unit x ≫ ψ j)
    | .inr i => operatorEdge (g i)
  let F' (y) : strictFiber q (ComposableArrows.mk₀ x) ⟶ strictFiber q (T y) := match y with
    | .inl j => U ≫ V j
    | .inr i => F i
  have hF' (y) : ∃ K, IsEdgeTransport q (E y) (F' y) K := match y with
    | .inl j => hUV j
    | .inr i => ⟨_, hF i⟩
  have hO := isInfinityOperad_leftModule.{u}
  refine categoricalEquivalences_lift_of_sum e (D := fun y ↦ strictFiber q (T y)) (F := F')
    (w := V) (fun _ ↦ rfl) ?_ ?_
  · refine hO.categoricalEquivalences_lift hq hX (N := projection.obj (ofAssociative.obj
      (reflection.obj x))) (g := fun j ↦ operatorEdge (ψ j)) ⟨?_, fun j ↦ ?_⟩ fun j ↦ ⟨_, hV j⟩
    · exact nerveMap_app_mk₀ projection _
    · exact hl _ (hψ j) (FinitePointed.isInert_ρ _ _)
  · refine hO.categoricalEquivalences_lift hq hX (N := projection.obj x) (g := fun k ↦ E (e k))
      ⟨nerveMap_app_mk₀ projection _, fun k ↦ ?_⟩ fun k ↦ hF' (e k)
    have key (y) : IsCocartesianLift (nerveMap.{u, u} projection) (E y)
        (FinitePointed.ρ (projection.obj x) (e.symm y)) := by
      cases y with
      | inl j => exact hl _ (hu j) (FinitePointed.isInert_ρ _ _)
      | inr i => exact hl _ (hg i) (FinitePointed.isInert_ρ _ _)
    exact (congrArg (fun i ↦ IsCocartesianLift (nerveMap.{u, u} projection) (E (e k))
      (FinitePointed.ρ (projection.obj x) i)) (e.symm_apply_apply k)).mp (key (e k))

end LeftModuleOperators

end HigherAlgebra
