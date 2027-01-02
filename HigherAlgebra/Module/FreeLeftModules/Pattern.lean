module

public import HigherAlgebra.Nerve.CoproductWithPoint
public import HigherAlgebra.Nerve.MapsOverValues
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.CocartesianComposite
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.RelativeCocartesianEdge
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
-- for the description of inert edges over a given morphism
import all HigherAlgebra.Operad.InertLimit
-- for the cancellation of inert morphisms of finite pointed sets
import all HigherAlgebra.Operad.InertFactorizations

/-!
# Patterns for free left modules

Free left modules are relative left Kan extensions. We collect the combinatorial properties of the
left module operad that are used for this in a structure `FreeModulePattern r i G`. Here `L` is the
category of operators of the operad with its functor `r` to finite pointed sets, `i : P ⥤ L` is the
inclusion of the morphisms that do not use the action, and `G` is a functor to `P` from the category
of operators `C` of associative algebras and one more object, the color of modules. Hence a map from
`P` is a pair of an algebra and an object without an action.

For a map `F` on `P`, a map `M` on `L` and an edge `α` from `F` to the restriction of `M` we define
the condition `FreeModulePattern.IsCocartesianAt` at an object of `L`. At the color of modules this
is the condition that the map from the tensor product of the algebra and the object to the module is
an equivalence. We show that it is enough to check the condition at the components of an object
(`FreeModulePattern.isCocartesianAt_of_components`), and that `M` is a map of operads if the
condition holds at all objects (`FreeModulePattern.preservesInert_of_isCocartesianAt`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad (HasInertLifts HasSegalMappingSpaces IsInertEdge IsInfinityOperad)
open HigherAlgebra.Nerve (WithIsolatedPoint valueMap restrictedValue)
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  overMappingSpace)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

variable {C L P : Type u} [SmallCategory C] [SmallCategory L] [SmallCategory P]

/-- A morphism of `L` is inert if its edge in the nerve is inert relative to `r`. -/
abbrev IsInertArrow (r : L ⥤ FinitePointed.{u}) {x y : L} (φ : x ⟶ y) : Prop :=
  IsInertEdge (nerveMap.{u, u} r) (nerveEdge φ)

/-- The combinatorial properties of the category of operators `L` of the left module operad, of its
morphisms without an action `i : P ⥤ L`, and of the functor `G` to `P` from the category of
operators of algebras and the color of modules. -/
structure FreeModulePattern (r : L ⥤ FinitePointed.{u}) (i : P ⥤ L) (G : WithIsolatedPoint C ⥤ P)
    where
  /-- Inert morphisms of finite pointed sets have coCartesian lifts to `L`. -/
  hasInertLifts : HasInertLifts (nerveMap.{u, u} r)
  /-- Mapping spaces of `L` decompose. -/
  hasSegalMappingSpaces : HasSegalMappingSpaces (nerveMap.{u, u} r)
  /-- The indices of the family of morphisms with source `x`. -/
  J : P → Type u
  /-- The family is not empty. -/
  nonempty_J (x : P) : Nonempty (J x)
  /-- The targets of the family of morphisms with source `x`. -/
  c (x : P) : J x → WithIsolatedPoint C
  /-- The family of morphisms with source `x`. -/
  f (x : P) (j : J x) : x ⟶ G.obj (c x j)
  /-- Every morphism from `x` to an object `G d` factors uniquely through the family. -/
  existsUnique_f (x : P) (d : WithIsolatedPoint C) (g : x ⟶ G.obj d) :
    ∃! y : Σ j, (c x j ⟶ d), f x y.1 ≫ G.map y.2 = g
  /-- The identity of `G d` belongs to the family up to an isomorphism. -/
  exists_f_eq_id (d : WithIsolatedPoint C) :
    ∃ (j : J (G.obj d)) (g : c _ j ⟶ d), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _
  /-- The morphisms of the family are inert. -/
  isInertArrow_f (x : P) (j : J x) : IsInertArrow r (i.map (f x j))
  /-- The elements of `x` are the elements of the targets of the family. -/
  elements (x : P) : (Σ j, ULift.{u} (Fin (r.obj (i.obj (G.obj (c x j)))).arity)) ≃
    ULift.{u} (Fin (r.obj (i.obj x)).arity)
  /-- The bijection `elements` is compatible with the morphisms of the family. -/
  f_elements (x : P) (s) : (r.map (i.map (f x s.1))).toFun (some (elements x s)) = some s.2
  /-- The free object on `x`. -/
  T : L → P
  /-- The projection from the free object on `x` to `x`. -/
  ε (x : L) : i.obj (T x) ⟶ x
  /-- The functor `i` has a right adjoint with counit `ε`. -/
  existsUnique_ε (x : L) (p : P) (g : i.obj p ⟶ x) : ∃! h : p ⟶ T x, i.map h ≫ ε x = g
  /-- The components of an object of `P` are objects in the image of `G`. -/
  exists_component (y : P) (b : ULift.{u} (Fin (r.obj (i.obj y)).arity)) :
    ∃ (d : WithIsolatedPoint C) (k : y ⟶ G.obj d),
      IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk (i.map k)) (ρ (r.obj (i.obj y)) b)
  /-- The right adjoint of `i` sends the projections to components to inert morphisms. -/
  isInertArrow_of_ε {x y : L} {φ : x ⟶ y} {a : ULift.{u} (Fin (r.obj x).arity)}
    (hφ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) a))
    {g : T x ⟶ T y} (hg : i.map g ≫ ε y = ε x ≫ φ) : IsInertArrow r (i.map g)
  /-- The components of an object of `L` are objects in the image of `G`. -/
  exists_eq_obj {x y : L} {φ : x ⟶ y} {a : ULift.{u} (Fin (r.obj x).arity)}
    (hφ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) a)) :
    ∃ d : WithIsolatedPoint C, y = i.obj (G.obj d)
  /-- The unit of the adjunction is invertible at the objects of `C`. -/
  isIso_unit (d : C) (g : G.obj (.of d) ⟶ T (i.obj (G.obj (.of d)))) (hg : i.map g ≫ ε _ = 𝟙 _) :
    IsIso g

variable {r : L ⥤ FinitePointed.{u}} {i : P ⥤ L} {G : WithIsolatedPoint C ⥤ P}

/-- A morphism of `L` is inert if and only if it is a coCartesian lift of an inert morphism of
finite pointed sets. -/
theorem isInertArrow_iff {x y : L} {φ : x ⟶ y} : IsInertArrow r φ ↔
    IsInert (r.map φ) ∧ IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge φ) :=
  ⟨fun h ↦ ⟨Operad.isInert_of_isInertEdge h (nerveEdge_comp_nerveMap r φ), h.2⟩,
    fun h ↦ ⟨⟨_, _, _, nerveEdge_comp_nerveMap r φ, h.1⟩, h.2⟩⟩

private theorem isCocartesianEdge_nerve_comp {x y z : L} {φ : x ⟶ y} (ψ : y ⟶ z)
    (h : IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge φ)) :
    IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge ψ) ↔
      IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge (φ ≫ ψ)) := by
  have : InnerFibration (nerveMap.{u, u} r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  exact isCocartesianEdge_iff_of_compStruct (Classical.choice
    ((nerve.nonempty_compStruct_iff φ ψ _).2 rfl)) h

/-- The composite of two inert morphisms of `L` is inert. -/
theorem IsInertArrow.comp {x y z : L} {φ : x ⟶ y} {ψ : y ⟶ z} (hφ : IsInertArrow r φ)
    (hψ : IsInertArrow r ψ) : IsInertArrow r (φ ≫ ψ) := by
  rw [isInertArrow_iff] at hφ hψ ⊢
  rw [r.map_comp]
  exact ⟨FinitePointed.IsInert.comp hφ.1 hψ.1, (isCocartesianEdge_nerve_comp ψ hφ.2).1 hψ.2⟩

/-- If `φ` and the composite of `φ` and `ψ` are inert, then `ψ` is inert. -/
theorem IsInertArrow.of_comp {x y z : L} {φ : x ⟶ y} {ψ : y ⟶ z} (hφ : IsInertArrow r φ)
    (h : IsInertArrow r (φ ≫ ψ)) : IsInertArrow r ψ := by
  rw [isInertArrow_iff] at hφ h ⊢
  rw [r.map_comp] at h
  exact ⟨Operad.inertCancel _ _ hφ.1 h.1, (isCocartesianEdge_nerve_comp ψ hφ.2).2 h.2⟩

/-! ### Maps that preserve inert morphisms -/

section Maps

variable {X : SSet.{u}} {q : X ⟶ nerve L}

/-- The values of `F` at inert morphisms are coCartesian. -/
def PreservesInert (r : L ⥤ FinitePointed.{u}) (i : P ⥤ L) {a : nerve P ⟶ nerve L}
    (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) : Prop :=
  ∀ ⦃x y : P⦄ (g : x ⟶ y), IsInertArrow r (i.map g) →
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F g).edge)

/-- The value of a map at a morphism over a given edge. -/
private theorem valueMap_app (F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌)
    {x y : P} (g : x ⟶ y) : q.app (op ⦋1⦌) (valueMap F g).edge = (nerve.edgeMk (i.map g)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, Nerve.valueMap_over, nerveEdge_comp_nerveMap]
  rfl

private theorem isCocartesianLift_of_edge {x y : X _⦋0⦌} {e : Edge x y} {s t : L} {φ : s ⟶ t}
    (he : q.app (op ⦋1⦌) e.edge = (nerve.edgeMk φ).edge)
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hφ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) f) :
    IsCocartesianLift (q ≫ nerveMap.{u, u} r) e f :=
  ⟨(congrArg ((nerveMap.{u, u} r).app (op ⦋1⦌)) he).trans hφ.1,
    Operads.isCocartesianEdge_comp q _ _ hc (by
      rw [SSet.yonedaEquiv_symm_comp, he]
      exact hφ.2)⟩

variable [X.Quasicategory]

/-- An edge of `X` is coCartesian if its composites with the coCartesian edges over the components
of its target are coCartesian. -/
private theorem isCocartesianEdge_of_components (hr : HasInertLifts (nerveMap.{u, u} r))
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r))
    {x y : X _⦋0⦌} (e : Edge x y) {t : L} (hy : q.app (op ⦋0⦌) y = nerveVertex t)
    (h : ∀ b, ∃ (w : L) (φ : t ⟶ w) (z : X _⦋0⦌) (c : Edge y z) (d : Edge x z),
      IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj t) b) ∧
        q.app (op ⦋1⦌) c.edge = (nerve.edgeMk φ).edge ∧
          IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) ∧
            IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) ∧ homMk e ≫ homMk c = homMk d) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
  choose w φ z c d hφ hc hc' hd hcd using h
  obtain ⟨y', a, ha, ha'⟩ := exists_cocartesian_edge hq (e.map q) rfl
  exact ((hr.isOperadFibration_of_isCocartesianFibration hq).isCocartesianEdge_iff_forall_ρ
    hX.1 hX.2.1 ha' ha (N := r.obj t)
    ((congrArg ((nerveMap.{u, u} r).app (op ⦋0⦌)) hy).trans (ComposableArrows.ext₀ rfl))
    (fun b ↦ isCocartesianLift_of_edge (hc b) (hc' b) (hφ b))
    fun b ↦ (nonempty_compStruct_iff.2 (hcd b)).some).2 hd

private theorem isCocartesianEdge_valueMap_comp [InnerFibration q]
    (F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌) {x y z : P} {g : x ⟶ y}
    (h : y ⟶ z) (hg : IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F g).edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F h).edge) ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (g ≫ h)).edge) :=
  isCocartesianEdge_iff_of_compStruct
    (nonempty_compStruct_iff.2 (Nerve.homMk_valueMap_comp F g h).symm).some hg

/-- A map preserves inert morphisms if its values at the families of the pattern and its values at
the inert morphisms between objects of `C` and the additional object are coCartesian. -/
theorem FreeModulePattern.preservesInert (H : FreeModulePattern r i G)
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r))
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    (h₁ : ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (H.f x j)).edge))
    (h₂ : ∀ ⦃d d' : WithIsolatedPoint C⦄ (h : d ⟶ d'), IsInertArrow r (i.map (G.map h)) →
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (G.map h)).edge)) :
    PreservesInert r i F := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have key {x : P} {d : WithIsolatedPoint C} (k : x ⟶ G.obj d) (hk : IsInertArrow r (i.map k)) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F k).edge) := by
    obtain ⟨⟨j, h⟩, rfl, -⟩ := H.existsUnique_f x d k
    rw [i.map_comp] at hk
    exact (isCocartesianEdge_valueMap_comp F _ (h₁ x j)).1
      (h₂ h ((H.isInertArrow_f x j).of_comp hk))
  intro x y g hg
  refine isCocartesianEdge_of_components H.hasInertLifts hq hX _ (t := i.obj y) ?_ fun b ↦ ?_
  · exact (EdgeOver.target (f := i.map g) (valueMap_app F g)).trans (ComposableArrows.ext₀ rfl)
  · obtain ⟨d, k, hk⟩ := H.exists_component y b
    have hk' : IsInertArrow r (i.map k) :=
      Operad.isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ _ _, hk⟩
    exact ⟨_, _, _, valueMap F k, valueMap F (g ≫ k), hk, valueMap_app F k, key k hk',
      key (g ≫ k) (by rw [i.map_comp]; exact hg.comp hk'), (Nerve.homMk_valueMap_comp F g k).symm⟩

/-! ### Edges to the restriction of a map -/

section Restriction

variable {c : overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q) ⟶
    overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)}
  (hc : c ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫ (pre (nerveMap i)).app X)
  {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
  {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}

omit [X.Quasicategory] in
/-- The value of a section at a morphism lies over this morphism. -/
private theorem valueMap_section_app
    (M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌)
    {x y : L} (φ : x ⟶ y) :
    q.app (op ⦋1⦌) (valueMap M φ).edge = (nerve.edgeMk φ).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, Nerve.valueMap_over, Category.comp_id]
  rfl

/-- The composite of the value of `α` at the free object on `x` with the value of `M` at the
projection to `x` is coCartesian. -/
def FreeModulePattern.IsCocartesianAt (H : FreeModulePattern r i G) (α : Edge F (c.app (op ⦋0⦌) M))
    (x : L) : Prop :=
  HasCocartesianComposite q (SSet.yonedaEquiv.symm (restrictedValue hc α (H.T x)).edge)
    (SSet.yonedaEquiv.symm (valueMap M (H.ε x)).edge)

variable (H : FreeModulePattern r i G) {α : Edge F (c.app (op ⦋0⦌) M)}

private theorem exists_lift (hr : HasInertLifts (nerveMap.{u, u} r)) (x : L)
    (b : ULift.{u} (Fin (r.obj x).arity)) : ∃ (w : L) (φ : x ⟶ w),
      IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) b) := by
  obtain ⟨w, d, hd⟩ := hr _ _ (ρ (r.obj x) b) (FinitePointed.isInert_ρ _ _)
    (nerveEquiv.symm x) (ComposableArrows.ext₀ rfl)
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨d, rfl⟩ := nerve.edgeMk_surjective d
  exact ⟨w, d, hd⟩

/-- The comparison of the composites at `x` and `y`, where `y` is a component of `x`. -/
private theorem FreeModulePattern.exists_square (hF : PreservesInert r i F) {x y : L} {φ : x ⟶ y}
    {a : ULift.{u} (Fin (r.obj x).arity)}
    (hφ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) a))
    (hy : H.IsCocartesianAt hc α y) :
    ∃ d : Edge ((overEvaluation _ q (nerveVertex (H.T x))).app (op ⦋0⦌) F)
        ((overEvaluation _ q (nerveVertex y)).app (op ⦋0⦌) M),
      IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) ∧
        homMk (restrictedValue hc α (H.T x)) ≫ homMk (valueMap M (H.ε x)) ≫
          homMk (valueMap M φ) = homMk d := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨g, hg, -⟩ := H.existsUnique_ε y (H.T x) (H.ε x ≫ φ)
  obtain ⟨e, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hc α (H.T y)) (valueMap M (H.ε y))
  have he := (hasCocartesianComposite_iff (homMk_comp_homMk τ)).1 hy
  obtain ⟨d, ⟨σ⟩⟩ := exists_compStruct (valueMap F g) e
  refine ⟨d, (isCocartesianEdge_iff_of_compStruct σ (hF g (H.isInertArrow_of_ε hφ hg))).1 he, ?_⟩
  rw [← homMk_comp_homMk σ, ← homMk_comp_homMk τ, ← Category.assoc (homMk (valueMap F g)),
    Nerve.homMk_restrictedValue_naturality, Category.assoc, ← Nerve.homMk_valueMap_comp,
    ← Nerve.homMk_valueMap_comp, hg]

/-- The composite at `x` is coCartesian if the composites at the components of `x` are. -/
theorem FreeModulePattern.isCocartesianAt_of_components (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r)) (hF : PreservesInert r i F)
    (hM : PreservesInert r (𝟭 L) M) (x : L)
    (h : ∀ (y : L) (φ : x ⟶ y) (a : ULift.{u} (Fin (r.obj x).arity)),
      IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) a) →
        H.IsCocartesianAt hc α y) : H.IsCocartesianAt hc α x := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨e, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hc α (H.T x)) (valueMap M (H.ε x))
  refine (hasCocartesianComposite_iff (homMk_comp_homMk τ)).2
    (isCocartesianEdge_of_components H.hasInertLifts hq hX e (t := x) ?_ fun b ↦ ?_)
  · exact (EdgeOver.target (f := H.ε x) (valueMap_section_app M _)).trans
      (ComposableArrows.ext₀ rfl)
  · obtain ⟨w, φ, hφ⟩ := exists_lift H.hasInertLifts x b
    obtain ⟨d, hd, hd'⟩ := H.exists_square hc hF hφ (h w φ b hφ)
    refine ⟨w, φ, _, valueMap M φ, d, hφ, valueMap_section_app M φ, hM φ ?_, hd, ?_⟩
    · exact Operad.isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ _ _, hφ⟩
    · rw [← homMk_comp_homMk τ, Category.assoc, hd']

/-- If the composites at all objects are coCartesian and `F` preserves inert morphisms, then `M`
preserves inert morphisms. -/
theorem FreeModulePattern.preservesInert_of_isCocartesianAt (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r)) (hF : PreservesInert r i F)
    (h : ∀ x, H.IsCocartesianAt hc α x) : PreservesInert r (𝟭 L) M := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have key {x y : L} {φ : x ⟶ y} {a : ULift.{u} (Fin (r.obj x).arity)}
      (hφ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk φ) (ρ (r.obj x) a)) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap M φ).edge) := by
    obtain ⟨e, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hc α (H.T x)) (valueMap M (H.ε x))
    obtain ⟨d, hd, hd'⟩ := H.exists_square hc hF hφ (h y)
    obtain ⟨σ⟩ := nonempty_compStruct_iff.2 (show homMk e ≫ homMk (valueMap M φ) = homMk d by
      rw [← homMk_comp_homMk τ, Category.assoc, hd'])
    exact (isCocartesianEdge_iff_of_compStruct σ
      ((hasCocartesianComposite_iff (homMk_comp_homMk τ)).1 (h x))).2 hd
  intro x y φ hφ
  refine isCocartesianEdge_of_components H.hasInertLifts hq hX _ (t := y) ?_ fun b ↦ ?_
  · exact (EdgeOver.target (f := φ) (valueMap_section_app M _)).trans (ComposableArrows.ext₀ rfl)
  · obtain ⟨w, ψ, hψ⟩ := exists_lift H.hasInertLifts y b
    obtain ⟨hφ₁, hφ₂⟩ := isInertArrow_iff.1 hφ
    obtain ⟨a, ha⟩ := Operad.exists_comp_ρ_eq hφ₁ b
    have hφψ : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk (φ ≫ ψ)) (ρ (r.obj x) a) := by
      have σ := Classical.choice ((nerve.nonempty_compStruct_iff φ ψ _).2 rfl)
      refine ⟨?_, (isCocartesianEdge_nerve_comp ψ hφ₂).1 hψ.2⟩
      have h₀ := EdgeOver.comp (p := nerveMap.{u, u} r) σ (nerveMap_app_mk₁ r φ) hψ.1
      rwa [show r.map φ ≫ ρ (r.obj y) b = ρ (r.obj x) a from ha] at h₀
    exact ⟨w, ψ, _, valueMap M ψ, valueMap M (φ ≫ ψ), hψ, valueMap_section_app M ψ, key hψ,
      key hφψ, (Nerve.homMk_valueMap_comp M φ ψ).symm⟩

/-- The composite at `y` is coCartesian if the free object on `y` is isomorphic to an object `G d`,
the projection to `y` is invertible, and the value of `α` at `G d` is an equivalence. -/
theorem FreeModulePattern.isCocartesianAt_of_isIso {y : L} [IsIso (H.ε y)]
    {d : WithIsolatedPoint C} (e : H.T y ≅ G.obj d)
    (h : IsIso (homMk (restrictedValue hc α (G.obj d)))) :
    H.IsCocartesianAt hc α y := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have h₁ := Nerve.isIso_homMk_valueMap F e.hom
  have h₂ := Nerve.isIso_homMk_valueMap M (i.map e.hom)
  have h₃ := Nerve.isIso_homMk_valueMap M (H.ε y)
  have h₄ : IsIso (homMk (restrictedValue hc α (H.T y))) :=
    IsIso.of_isIso_fac_right (Nerve.homMk_restrictedValue_naturality hc α e.hom).symm
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hc α (H.T y)) (valueMap M (H.ε y))
  have h₅ : IsIso (homMk k) := by
    rw [← homMk_comp_homMk τ]
    infer_instance
  exact (hasCocartesianComposite_iff (homMk_comp_homMk τ)).2 (isCocartesianEdge_of_isIso_homMk q k)

/-- The composite at `x` can be computed with any object isomorphic to `T x`. -/
theorem FreeModulePattern.isCocartesianAt_iff_of_iso [InnerFibration q] {x : L} {p : P}
    (g : p ≅ H.T x) {f : i.obj p ⟶ x} (hg : i.map g.hom ≫ H.ε x = f)
    {c : Edge ((overEvaluation (nerveMap i) q (nerveVertex p)).app (op ⦋0⦌) F)
      ((overEvaluation (𝟙 (nerve L)) q (nerveVertex x)).app (op ⦋0⦌) M)}
    (h : homMk (restrictedValue hc α p) ≫ homMk (valueMap M f) = homMk c) :
    H.IsCocartesianAt hc α x ↔ IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
  have h₁ := Nerve.isIso_homMk_valueMap F g.hom
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hc α (H.T x)) (valueMap M (H.ε x))
  refine (hasCocartesianComposite_iff (homMk_comp_homMk τ)).trans
    (isCocartesianEdge_iff_of_compStruct (nonempty_compStruct_iff.2 ?_).some
      (isCocartesianEdge_of_isIso_homMk q (valueMap F g.hom)))
  rw [← homMk_comp_homMk τ, ← h, ← hg, Nerve.homMk_valueMap_comp, ← Category.assoc,
    Nerve.homMk_restrictedValue_naturality, Category.assoc]

end Restriction

end Maps

end HigherAlgebra.Module
