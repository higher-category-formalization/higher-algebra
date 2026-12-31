module

public import HigherAlgebra.Operad.InertCones
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.RelativeLimitReflection
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
-- Use the vertex formulas for the cone of projections and the completion of an inert edge to an
-- inert decomposition. These lemmas are private.
import all HigherAlgebra.Operad.AlgebraLimits.ConePoint
import HigherAlgebra.Operad.FinalObjects
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction

/-!
# Limits of algebras relative to a reflective suboperad

Let `i : P ⟶ O` be a map of ∞-operads with a strict reflection of `O` onto `P`. Suppose that the
reflection sends inert decompositions to inert decompositions, and that an object over `⟨1⟩` which
does not come from `P` has its reflection over `⟨0⟩`. Then `O`-algebras are given by algebras over
`P` together with extra data at the colors that do not come from `P`.

We show that limits of `O`-algebras relative to their restriction to `P` can be computed at these
colors. The arrows from the value of an algebra at `x` to its value at the reflection of `x` play
the main role: a cone of algebras is such a relative limit if these arrows form relative limits.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherAlgebra.Quasicategory
open CartesianMonoidalCategory
open HigherAlgebra.Limits (transpose comp_transpose)
open HigherToposTheory (leftConeBaseVertex nerveEdge simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConePoint simplicialLeftConeVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ isInert_ρ)

variable {O P C D K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {sC : C ⟶ FinitePointed.nerve.{u}} {sD : D ⟶ FinitePointed.nerve.{u}} {p : C ⟶ D} {i : P ⟶ O}
  {N : FinitePointed.{u}}

/-- A strict reflection of an ∞-operad `O` onto `P` is compatible with the operad structures if
`i : P ⟶ O` preserves inert edges, if the reflection sends each inert decomposition of an object to
inert edges that partition the arity of its reflection, and if each object over `⟨1⟩` comes from `P`
or has its reflection over `⟨0⟩`. -/
structure IsOperadicReflection (r : O ⟶ FinitePointed.nerve.{u}) (h : ReflectionHomotopy i) :
    Prop where
  /-- The map `i` preserves inert edges. -/
  isOperadMap : IsOperadMap (i ≫ r) r i
  /-- The reflection of an inert decomposition consists of inert edges that partition the arity. -/
  exists_partition (N : FinitePointed.{u})
    (d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O)
    (hd : d ≫ r = inertCone N) (hd' : ∀ j, IsInertEdge r (discreteConeLeg j ≫ d)) :
    ∃ (M : FinitePointed.{u}) (S : ULift.{u} (Fin N.arity) → FinitePointed.{u}) (g : ∀ j, M ⟶ S j)
      (α : (Σ j, ULift.{u} (Fin (S j).arity)) ≃ ULift.{u} (Fin M.arity)),
      (∀ s, (g s.1).toFun (some (α s)) = some s.2) ∧
      (d ≫ h.retraction ≫ i ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex _) =
        ComposableArrows.mk₀ M ∧
      ∀ j, IsInertEdge (i ≫ r) (discreteConeLeg j ≫ d ≫ h.retraction) ∧
        discreteConeLeg j ≫ d ≫ h.retraction ≫ i ≫ r = nerveEdge (g j)
  /-- An object over `⟨1⟩` comes from `P` or has its reflection over `⟨0⟩`. -/
  mem_or_over_zero (x : O _⦋0⦌)
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    (∃ y, i.app (op ⦋0⦌) y = x) ∨ (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x =
      ComposableArrows.mk₀ (FinitePointed.obj 0)

/-- The arrows of a family at the object `d v`, for `v` in a cone. -/
private theorem lift_const_arrows {A : SSet.{u}} (h : ReflectionHomotopy i) (F : K ⊗ O ⟶ C)
    (d : A ⟶ O) (v : A _⦋0⦌) :
    lift (SSet.const v) (𝟙 K) ▷ Δ[1] ≫ ((β_ A K).hom ≫ K ◁ d) ▷ Δ[1] ≫ h.arrows F =
      K ◁ h.unit (d.app (op ⦋0⦌) v) ≫ F := by
  rw [← h.lift_arrows, ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _), lift_braiding_hom,
    lift_whiskerLeft, SSet.const_comp]

/-- The arrows of the member of a family at a vertex `k`, along `d`. -/
private theorem lift_arrows_const {A : SSet.{u}} (h : ReflectionHomotopy i) (F : K ⊗ O ⟶ C)
    (d : A ⟶ O) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 A) ▷ Δ[1] ≫ (K ◁ d) ▷ Δ[1] ≫ h.arrows F =
      d ▷ Δ[1] ≫ h.homotopy ≫ sliceRight F k := by
  rw [← comp_whiskerRight_assoc, lift_whiskerLeft, Category.id_comp, ReflectionHomotopy.arrows,
    sliceRight]
  simp only [← Category.assoc]
  congr 1

/-- A member of a family, along `d`. -/
private theorem slice_row {A B : SSet.{u}} (F : K ⊗ B ⟶ C) (d : A ⟶ B) (k : K _⦋0⦌) :
    sliceLeft ((β_ A K).hom ≫ K ◁ d ≫ F) k = d ≫ sliceRight F k := by
  rw [sliceLeft, sliceRight, ← Category.assoc, lift_braiding_hom, lift_whiskerLeft_assoc,
    comp_lift_assoc, SSet.comp_const, Category.id_comp, Category.comp_id]

/-- The value of a family at the object `d v`. -/
private theorem slice_column {A B : SSet.{u}} (F : K ⊗ B ⟶ C) (d : A ⟶ B) (v : A _⦋0⦌) :
    sliceRight ((β_ A K).hom ≫ K ◁ d ≫ F) v = sliceLeft F (d.app (op ⦋0⦌) v) := by
  rw [sliceLeft, sliceRight, ← Category.assoc, lift_braiding_hom, lift_whiskerLeft_assoc,
    SSet.const_comp]

/-- An object of an inert decomposition lies over `⟨1⟩`. -/
private theorem isOver_leg {d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O}
    (base : d ≫ r = inertCone N) (y : (nerve (Discrete (ULift.{u} (Fin N.arity)))) _⦋0⦌) :
    r.app (op ⦋0⦌) (d.app (op ⦋0⦌) (leftConeBaseVertex y)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1) := by
  let j := (y.obj 0).as
  have hy : y = ComposableArrows.mk₀ (Discrete.mk j) := ComposableArrows.ext₀ rfl
  have hv := vertex_inertCone N j
  rw [← base, ← Category.assoc] at hv
  have hu : discreteVertex j = SSet.const y := by rw [hy]
  rw [hu, SSet.const_comp, SSet.const_comp] at hv
  exact ((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv hv)).trans
    (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _)

private theorem slice_restrict {f : K ⊗ O ⟶ C} {b : simplicialLeftCone K ⊗ P ⟶ C}
    (hfb : K ◁ i ≫ f = simplicialLeftConeDiagram.app K ▷ P ≫ b) (y : P _⦋0⦌) :
    simplicialLeftConeDiagram.app K ≫ sliceLeft b y = sliceLeft f (i.app (op ⦋0⦌) y) := by
  have e (F : K ⊗ O ⟶ C) : sliceLeft F (i.app (op ⦋0⦌) y) = sliceLeft (K ◁ i ≫ F) y := by
    rw [sliceLeft, sliceLeft, lift_whiskerLeft_assoc, SSet.const_comp]
  rw [e, hfb, sliceLeft, sliceLeft, lift_whiskerRight_assoc, comp_lift_assoc, SSet.comp_const]
  rfl

private theorem slice_restrict' {b : K ⊗ P ⟶ C} {σ : K ⊗ O ⟶ D}
    (hbσ : b ≫ p = K ◁ i ≫ σ) (y : P _⦋0⦌) :
    sliceLeft b y ≫ p = sliceLeft σ (i.app (op ⦋0⦌) y) := by
  rw [sliceLeft, sliceLeft, Category.assoc, hbσ, lift_whiskerLeft_assoc, SSet.const_comp]

variable [C.Quasicategory] [D.Quasicategory]

/-- A cone of objects over `⟨0⟩` is a limit relative to every fibration of ∞-operads. -/
theorem IsOperadFibration.isRelativeLimitDiagram_of_over_zero (hp : IsOperadFibration sC sD p)
    (hc : HasSegalMappingSpaces sC) (hd : HasSegalMappingSpaces sD) (c : simplicialLeftCone K ⟶ C)
    (h : ∀ v, (c ≫ sC).app (op ⦋0⦌) v = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsRelativeLimitDiagram p c := by
  have key {X : SSet.{u}} [X.Quasicategory] {s : X ⟶ FinitePointed.nerve.{u}}
      (hs : HasSegalMappingSpaces s) (c : simplicialLeftCone K ⟶ X)
      (h : ∀ v, (c ≫ s).app (op ⦋0⦌) v = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
      IsRelativeLimitDiagram (Limits.terminal.from X) c := by
    refine isRelativeLimitDiagram_of_forall_vertex _ c fun v n a b _ hv ↦ ?_
    obtain ⟨l, hl⟩ := hs.isFinal_of_over_zero (h v) n a hv
    exact ⟨l, hl, Limits.terminal.hom_ext _ _⟩
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have : InnerFibration (Limits.terminal.from D) :=
    (quasicategory_iff_innerFibration D).1 inferInstance
  refine (isRelativeLimitDiagram_iff_comp p (Limits.terminal.from D) ?_).2 ?_
  · exact key hd (c ≫ p) (by rwa [Category.assoc, hp.1.1])
  · rw [Limits.terminal.hom_ext (p ≫ _) (Limits.terminal.from C)]
    exact key hc c h

variable {h : ReflectionHomotopy i}

/-- The reflection of an inert decomposition is a relative limit for algebras over `P`. -/
theorem IsOperadicReflection.isRelativeLimitDiagram_target (H : IsOperadicReflection r h)
    (hp : IsOperadFibration sC sD p) (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    {t : P ⟶ C} (ht : IsOperadMap (i ≫ r) sC t)
    {d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O}
    (hd₀ : d ≫ r = inertCone N) (hd₁ : ∀ j, IsInertEdge r (discreteConeLeg j ≫ d)) :
    IsRelativeLimitDiagram p (d ≫ h.retraction ≫ t) := by
  obtain ⟨M, S, g, α, hα, hM, hg⟩ := H.exists_partition N d hd₀ hd₁
  refine hp.isRelativeLimitDiagram_of_isInertEdge (g := g) hc.1 hc.2.1 hd.1 hd.2.1 α hα ?_
    (eq_const _) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [← SSet.yonedaEquiv_comp, ← hM, simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp,
      ← ht.1]
    simp only [Category.assoc]
  · simpa only [Category.assoc] using ht.2 _ (hg j).1
  · rw [← (hg j).2, ← ht.1]
    simp only [Category.assoc]

/-- For an algebra `s` over `O`, the arrows from the values of `s` on an inert decomposition to the
values on its reflection form a limit cone of arrows. -/
theorem IsOperadicReflection.isArrowLimitDiagram_row (H : IsOperadicReflection r h)
    (hp : IsOperadFibration sC sD p) (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    {s : O ⟶ C} (hs : IsOperadMap r sC s)
    {d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O}
    (hd₀ : d ≫ r = inertCone N) (hd₁ : ∀ j, IsInertEdge r (discreteConeLeg j ≫ d)) :
    IsArrowLimitDiagram p (d ▷ Δ[1] ≫ h.homotopy ≫ s) := by
  have hs' : IsOperadMap (i ≫ r) sC (i ≫ s) := H.isOperadMap.comp hs
  refine isArrowLimitDiagram_of_ends hp.2 ?_ ?_
  · rw [ι₀_comp_assoc, reassoc_of% h.ι₀_homotopy]
    refine hp.isRelativeLimitDiagram_of_isInertEdge (g := ρ N) hc.1 hc.2.1 hd.1 hd.2.1
      (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1)))
      (fun s ↦ (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl) ?_
      (eq_const _) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hs.1, hd₀, point_inertCone]
      exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
    · simpa only [Category.assoc] using hs.2 _ (hd₁ j)
    · rw [Category.assoc, Category.assoc, hs.1, hd₀, leg_inertCone]
  · rw [ι₁_comp_assoc, reassoc_of% h.ι₁_homotopy]
    exact H.isRelativeLimitDiagram_target hp hc hd hs' hd₀ hd₁

/-- Let `g` be a cone of algebras over `O`. If `g` is a relative limit at the colors that do not
come from `P`, then the arrows from its value at any object to its value at the reflection of this
object form a limit cone of arrows. -/
theorem IsOperadicReflection.isArrowLimitDiagram_unit (H : IsOperadicReflection r h)
    [O.Quasicategory] (hr : IsInfinityOperad r) (hp : IsOperadFibration sC sD p)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD) (g : simplicialLeftCone K ⊗ O ⟶ C)
    (hg : ∀ v, IsOperadMap r sC (sliceRight g v))
    (hx : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsRelativeLimitDiagram p (sliceLeft g x))
    (x : O _⦋0⦌) : IsArrowLimitDiagram p (simplicialLeftCone K ◁ h.unit x ≫ g) := by
  have iD : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  -- The condition holds at the colors.
  have color (x : O _⦋0⦌)
      (h₁ : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      IsArrowLimitDiagram p (simplicialLeftCone K ◁ h.unit x ≫ g) := by
    obtain ⟨y, rfl⟩ | h₀ := H.mem_or_over_zero x h₁
    · rw [h.whiskerLeft_unit_app]
      exact isArrowLimitDiagram_fst p _
    · refine isArrowLimitDiagram_of_ends hp.2 ?_ ?_
      · rw [h.ι₀_whiskerLeft_unit]
        exact hx x h₁ h₀
      · rw [h.ι₁_whiskerLeft_unit]
        refine hp.isRelativeLimitDiagram_of_over_zero hc.2.1 hd.2.1 _ fun v ↦ ?_
        rw [← h₀, ← (hg v).1]
        exact congrArg (sC.app (op ⦋0⦌)) ((HigherAlgebra.Limits.sliceLeft_app_zero g v _).trans
          (HigherAlgebra.Limits.sliceRight_app_zero g v _).symm)
  obtain ⟨N, hN⟩ := nerveEquiv.symm.surjective (r.app (op ⦋0⦌) x)
  obtain ⟨d, base, hpt, legs⟩ := exists_inertDecomposition hr x N hN.symm
  have point : d.app (op ⦋0⦌) (simplicialLeftConeVertex _) = x := by
    rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, hpt, SSet.yonedaEquiv_const]
  let G := (simplicialLeftCone K ◁ d) ▷ Δ[1] ≫ h.arrows g
  have col (y) : lift (𝟙 (simplicialLeftCone K)) (SSet.const y) ▷ Δ[1] ≫ G =
      simplicialLeftCone K ◁ h.unit (d.app (op ⦋0⦌) y) ≫ g := by
    rw [← h.lift_arrows, ← comp_whiskerRight_assoc, lift_whiskerLeft, SSet.const_comp]
  have row (v) : lift (SSet.const v) (𝟙 _) ▷ Δ[1] ≫ G =
      d ▷ Δ[1] ≫ h.homotopy ≫ sliceRight g v := lift_arrows_const h g d v
  rw [← point, ← col]
  refine isArrowLimitDiagram_productLeftCones hp.2 G (fun v ↦ ?_) fun y ↦ ?_
  · rw [row]
    exact H.isArrowLimitDiagram_row hp hc hd (hg v) base legs
  · rw [col]
    exact color _ (isOver_leg base y)

/-- Let `f` be a diagram of algebras over `O`, let `b` be a cone of algebras over `P` on its
restriction, and let `σ` be a cone of algebras in `D` on its image. If the values of `f` at the
colors that do not come from `P` have relative limits, then for every object `x` the arrows from the
value of `f` at `x` to its value at the reflection of `x` have a limit cone with targets
in `b`. -/
theorem IsOperadicReflection.exists_isArrowLimitDiagram_unit (H : IsOperadicReflection r h)
    [Mono i] [O.Quasicategory] (hr : IsInfinityOperad r) (hp : IsOperadFibration sC sD p)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD) (f : K ⊗ O ⟶ C)
    (b : simplicialLeftCone K ⊗ P ⟶ C) (σ : simplicialLeftCone K ⊗ O ⟶ D)
    (hfσ : f ≫ p = simplicialLeftConeDiagram.app K ▷ O ≫ σ)
    (hbσ : b ≫ p = simplicialLeftCone K ◁ i ≫ σ)
    (hfb : K ◁ i ≫ f = simplicialLeftConeDiagram.app K ▷ P ≫ b)
    (hf : ∀ k, IsOperadMap r sC (sliceRight f k))
    (hb : ∀ v, IsOperadMap (i ≫ r) sC (sliceRight b v))
    (hσ : ∀ v, IsOperadMap r sD (sliceRight σ v))
    (hx : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = sliceLeft f x ∧
        c ≫ p = sliceLeft σ x ∧ IsRelativeLimitDiagram p c)
    (x : O _⦋0⦌) :
    ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = K ◁ h.unit x ≫ f ∧
      ι₁ ≫ c = sliceLeft b (h.retraction.app (op ⦋0⦌) x) ∧
      c ≫ p = simplicialLeftCone K ◁ h.unit x ≫ σ ∧ IsArrowLimitDiagram p c := by
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  -- The case of a color.
  have color (x : O _⦋0⦌)
      (h₁ : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ C,
        simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = K ◁ h.unit x ≫ f ∧
        ι₁ ≫ c = sliceLeft b (h.retraction.app (op ⦋0⦌) x) ∧
        c ≫ p = simplicialLeftCone K ◁ h.unit x ≫ σ ∧ IsArrowLimitDiagram p c := by
    obtain ⟨y, rfl⟩ | h₀ := H.mem_or_over_zero x h₁
    · refine ⟨fst _ _ ≫ sliceLeft b y, ?_, ?_, ?_, isArrowLimitDiagram_fst p _⟩
      · rw [h.whiskerLeft_unit_app, whiskerRight_fst_assoc, slice_restrict hfb]
        rfl
      · rw [ι₁_fst_assoc]
        rw [h.retraction_app_app]
      · rw [h.whiskerLeft_unit_app, Category.assoc, slice_restrict' hbσ]
    · obtain ⟨c₀, h₂, h₃, h₄⟩ := hx x h₁ h₀
      have h₅ : IsRelativeLimitDiagram p (sliceLeft b (h.retraction.app (op ⦋0⦌) x)) := by
        refine hp.isRelativeLimitDiagram_of_over_zero hc.2.1 hd.2.1 _ fun v ↦ ?_
        rw [← h₀]
        refine (congrArg (sC.app (op ⦋0⦌)) ((HigherAlgebra.Limits.sliceLeft_app_zero b v _).trans
          (HigherAlgebra.Limits.sliceRight_app_zero b v _).symm)).trans ?_
        exact ConcreteCategory.congr_hom (congr_app (hb v).1 (op ⦋0⦌)) _
      obtain ⟨c, h₅, h₆, -, h₇, h₈⟩ := exists_isArrowLimitDiagram hp.2 h₄ h₅
        (K ◁ h.unit x ≫ f) (simplicialLeftCone K ◁ h.unit x ≫ σ)
        (by rw [Category.assoc, hfσ, whisker_exchange_assoc])
        (by rw [h.ι₀_whiskerLeft_unit, h₂])
        (by rw [h.ι₁_whiskerLeft_unit, slice_restrict hfb])
        (by rw [h₃, h.ι₀_whiskerLeft_unit])
        (by rw [slice_restrict' hbσ, h.ι₁_whiskerLeft_unit])
      exact ⟨c, h₅, h₇, h₆, h₈⟩
  obtain ⟨N, hN⟩ := nerveEquiv.symm.surjective (r.app (op ⦋0⦌) x)
  obtain ⟨d, base, hpt, legs⟩ := exists_inertDecomposition hr x N hN.symm
  have point : d.app (op ⦋0⦌) (simplicialLeftConeVertex _) = x := by
    rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, hpt, SSet.yonedaEquiv_const]
  let T := simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity))))
  have key := exists_isArrowLimitDiagram_conePoint hp.2
    (((β_ T K).hom ≫ K ◁ d) ▷ Δ[1] ≫ h.arrows f)
    ((β_ T (simplicialLeftCone K)).hom ≫ simplicialLeftCone K ◁ (d ≫ h.retraction) ≫ b)
    (((β_ T (simplicialLeftCone K)).hom ≫ simplicialLeftCone K ◁ d) ▷ Δ[1] ≫ h.arrows σ)
  refine Exists.elim (key ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · rw [Category.assoc, h.arrows_comp, hfσ, ← h.whiskerRight_arrows]
    simp only [← comp_whiskerRight_assoc, Category.assoc, whisker_exchange]
    simp only [← Category.assoc]
    rfl
  · rw [ι₁_comp_assoc, h.ι₁_arrows, hfb, Category.assoc, whiskerLeft_comp_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]
    simp only [← Category.assoc]
    rfl
  · rw [ι₁_comp_assoc, h.ι₁_arrows, Category.assoc, Category.assoc, hbσ, whiskerLeft_comp_assoc,
      Category.assoc]
  · intro k
    have e : lift (𝟙 T) (SSet.const k) ▷ Δ[1] ≫ ((β_ T K).hom ≫ K ◁ d) ▷ Δ[1] ≫ h.arrows f =
        d ▷ Δ[1] ≫ h.homotopy ≫ sliceRight f k := by
      rw [← lift_arrows_const, ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _),
        lift_braiding_hom, comp_whiskerRight_assoc]
    rw [e]
    exact H.isArrowLimitDiagram_row hp hc hd (hf k) base legs
  · intro v
    rw [slice_row, Category.assoc]
    exact H.isRelativeLimitDiagram_target hp hc hd (hb v) base legs
  · intro v
    have e : sliceLeft (ι₀ ≫ ((β_ T (simplicialLeftCone K)).hom ≫
        simplicialLeftCone K ◁ d) ▷ Δ[1] ≫ h.arrows σ) v = d ≫ sliceRight σ v := by
      rw [ι₀_comp_assoc, h.ι₀_arrows, Category.assoc, slice_row]
    rw [e]
    intro z hz
    obtain ⟨c, hc₁, hc₂, hl, -⟩ := hp.exists_inertLimitLift hc hd N z (d ≫ sliceRight σ v)
      (by rw [Category.assoc, (hσ v).1, base])
      (fun i ↦ by rw [← Category.assoc]; exact (hσ v).2 _ (legs i)) hz
    exact ⟨c, hc₁, hc₂, hl⟩
  · intro y
    obtain ⟨c, h₁, h₂, h₃, h₄⟩ := color _ (isOver_leg base y)
    refine ⟨c, h₁.trans (lift_const_arrows h f d _).symm, h₂.trans ?_,
      h₃.trans (lift_const_arrows h σ d _).symm, h₄⟩
    rw [slice_column]
    rfl
  · rintro c ⟨h₁, h₂, h₃, h₄⟩
    rw [lift_const_arrows, point] at h₁ h₃
    refine ⟨c, h₁, ?_, h₃, h₄⟩
    rw [h₂, slice_column, ← point]
    rfl

/-- A diagram of algebras over `O` with a cone on its restriction to `P` extends to a cone of
algebras over `O` if its values at the colors that do not come from `P` have relative limits. The
extension is a relative limit at these colors. -/
theorem IsOperadicReflection.exists_algebraCone (H : IsOperadicReflection r h)
    [Mono i] [O.Quasicategory] (hr : IsInfinityOperad r) (hp : IsOperadFibration sC sD p)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD) (f : K ⊗ O ⟶ C)
    (b : simplicialLeftCone K ⊗ P ⟶ C) (σ : simplicialLeftCone K ⊗ O ⟶ D)
    (hfσ : f ≫ p = simplicialLeftConeDiagram.app K ▷ O ≫ σ)
    (hbσ : b ≫ p = simplicialLeftCone K ◁ i ≫ σ)
    (hfb : K ◁ i ≫ f = simplicialLeftConeDiagram.app K ▷ P ≫ b)
    (hf : ∀ k, IsOperadMap r sC (sliceRight f k))
    (hb : ∀ v, IsOperadMap (i ≫ r) sC (sliceRight b v))
    (hσ : ∀ v, IsOperadMap r sD (sliceRight σ v))
    (hx : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = sliceLeft f x ∧
        c ≫ p = sliceLeft σ x ∧ IsRelativeLimitDiagram p c) :
    ∃ g : simplicialLeftCone K ⊗ O ⟶ C, simplicialLeftConeDiagram.app K ▷ O ≫ g = f ∧
      simplicialLeftCone K ◁ i ≫ g = b ∧ g ≫ p = σ ∧ (∀ v, IsOperadMap r sC (sliceRight g v)) ∧
      ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
        IsRelativeLimitDiagram p (sliceLeft g x) := by
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  obtain ⟨G, h₁, h₂, h₃, h₄, h₅⟩ := exists_family_of_arrows h hp.2 f b σ hfσ hbσ hfb
    (H.exists_isArrowLimitDiagram_unit hr hp hc hd f b σ hfσ hbσ hfb hf hb hσ hx)
  have e₁ : simplicialLeftConeDiagram.app K ▷ O ≫ ι₀ ≫ G = f := by
    rw [← ι₀_comp_assoc, h₁, h.ι₀_arrows]
  have e₂ : (ι₀ ≫ G) ≫ p = σ := by rw [Category.assoc, h₄, h.ι₀_arrows]
  have base (k : K _⦋0⦌) : sliceRight (ι₀ ≫ G) (leftConeBaseVertex k) = sliceRight f k := by
    rw [← e₁, sliceRight, sliceRight, lift_whiskerRight_assoc, SSet.const_comp]
    rfl
  refine ⟨ι₀ ≫ G, e₁, ?_, e₂, fun v ↦ ?_, fun x hx₁ hx₀ ↦ ?_⟩
  · rw [← ι₀_comp_assoc, h₂, ι₀_fst_assoc]
  · obtain rfl | ⟨k, rfl⟩ : v = simplicialLeftConeVertex K ∨ ∃ k, leftConeBaseVertex k = v := by
      rcases HigherToposTheory.MarkedSSet.leftCone_vertex_cases K (SSet.yonedaEquiv.symm v) with
        hv | ⟨k, hk⟩
      · exact .inl ((Equiv.apply_symm_apply _ v).symm.trans (congrArg SSet.yonedaEquiv hv))
      · refine .inr ⟨SSet.yonedaEquiv k, ?_⟩
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v, ← hk, SSet.yonedaEquiv_comp]
        rfl
    swap
    · rw [base]
      exact hf k
    let v := simplicialLeftConeVertex K
    have hv : sliceRight (ι₀ ≫ G) v ≫ p = sliceRight σ v := by
      rw [← e₂, sliceRight, sliceRight, Category.assoc]
    have over : sliceRight (ι₀ ≫ G) v ≫ sC = r := by
      rw [← hp.1.1, ← Category.assoc, hv, (hσ v).1]
    refine ⟨over, (forall_isInertEdge_iff_forall_ρ hr.1 hc.1 hc.2.1 over).2 ?_⟩
    intro N j e he hi
    obtain ⟨d, hd₀, legs, hj⟩ := exists_cone_with_leg hr.1 j e he hi
    let T := simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity))))
    let F : (T ⊗ simplicialLeftCone K) ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
      ((β_ T (simplicialLeftCone K)).hom ≫ simplicialLeftCone K ◁ d) ▷ Δ[1] ≫ G
    have col (w) : lift (𝟙 T) (SSet.const w) ▷ Δ[1] ≫ F =
        d ▷ Δ[1] ≫ lift (SSet.const w) (𝟙 O) ▷ Δ[1] ≫ G := by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _),
        lift_braiding_hom, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp,
        Category.comp_id]
    have row (y) : lift (SSet.const y) (𝟙 (simplicialLeftCone K)) ▷ Δ[1] ≫ F =
        lift (𝟙 _) (SSet.const (d.app (op ⦋0⦌) y)) ▷ Δ[1] ≫ G := by
      rw [← comp_whiskerRight_assoc, ← Category.assoc (lift _ _), lift_braiding_hom,
        lift_whiskerLeft, SSet.const_comp]
    have lim := isArrowLimitDiagram_productLeftCones hp.2 F (fun y ↦ by
      rw [row]
      exact h₅ _) fun k ↦ by
        rw [col]
        have : lift (SSet.const (leftConeBaseVertex k)) (𝟙 O) ▷ Δ[1] ≫ G =
            h.homotopy ≫ sliceRight f k := by
          have e₃ := lift_arrows_const h f (𝟙 O) k
          rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, id_whiskerRight,
            Category.id_comp, ← h₁, ← comp_whiskerRight_assoc, lift_whiskerRight,
            SSet.const_comp] at e₃
          exact e₃
        rw [this]
        exact H.isArrowLimitDiagram_row hp hc hd (hf k) hd₀ legs
    rw [col] at lim
    have src : ι₀ ≫ d ▷ Δ[1] ≫ lift (SSet.const v) (𝟙 O) ▷ Δ[1] ≫ G =
        d ≫ sliceRight (ι₀ ≫ G) v := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc]
      rfl
    have tgt : ι₁ ≫ d ▷ Δ[1] ≫ lift (SSet.const v) (𝟙 O) ▷ Δ[1] ≫ G =
        d ≫ h.retraction ≫ sliceRight b v := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, h₃, lift_whiskerLeft_assoc, sliceRight, comp_lift_assoc,
        comp_lift_assoc, comp_lift_assoc]
      simp only [SSet.comp_const, Category.id_comp, Category.comp_id]
    have low : (d ▷ Δ[1] ≫ lift (SSet.const v) (𝟙 O) ▷ Δ[1] ≫ G) ≫ p =
        d ▷ Δ[1] ≫ h.homotopy ≫ sliceRight σ v := by
      have e₃ := lift_arrows_const h σ (𝟙 O) v
      rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, id_whiskerRight,
        Category.id_comp] at e₃
      rw [Category.assoc, Category.assoc, h₄, e₃]
    have lim := lim.isRelativeLimitDiagram_ι₀_of_exists hp.2
      (tgt ▸ H.isRelativeLimitDiagram_target hp hc hd (hb v) hd₀ legs) (by
        obtain ⟨c, hc₁, hc₂, hl, -⟩ := hp.exists_inertLimitLift hc hd N
          (simplicialLeftConeDiagram.app _ ≫ d ≫ sliceRight (ι₀ ≫ G) v) (d ≫ sliceRight σ v)
          (by rw [Category.assoc, (hσ v).1, hd₀])
          (fun i ↦ by rw [← Category.assoc]; exact (hσ v).2 _ (legs i))
          ((Category.assoc _ _ _).trans (congrArg (simplicialLeftConeDiagram.app _ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) hv))))
        refine ⟨c, hc₁.trans (congrArg (simplicialLeftConeDiagram.app _ ≫ ·) src.symm),
          hc₂.trans ?_, hl⟩
        rw [low, ι₀_comp_assoc, reassoc_of% h.ι₀_homotopy])
    rw [src] at lim
    -- The image in `D` gives the second limit needed for composition.
    have below : IsRelativeLimitDiagram sD ((d ≫ sliceRight (ι₀ ≫ G) v) ≫ p) := by
      rw [Category.assoc, hv]
      obtain ⟨x, hx, hpt, hleg⟩ := mapped_cone hd₀ legs (hσ v)
      exact Operad.isRelativeLimitDiagram_of_isInertEdge hd.1 hd.2.1
        (g := ρ N) (partition N) partition_apply hx hpt
        (fun j ↦ (hleg j).1) (fun j ↦ (hleg j).2)
    have : InnerFibration sD :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory sD).2 ‹_›
    have whole := (isRelativeLimitDiagram_iff_comp p sD below).1 lim
    rw [hp.1.1] at whole
    rw [← hj, Category.assoc]
    exact isInertEdge_of_isRelativeLimitDiagram (N := N) hc
      (by rw [Category.assoc, over, hd₀]) whole j
  · have e : sliceLeft (ι₀ ≫ G) x = ι₀ ≫ lift (𝟙 _) (SSet.const x) ▷ Δ[1] ≫ G := by
      rw [ι₀_comp_assoc]
      rfl
    rw [e]
    refine (h₅ x).isRelativeLimitDiagram_ι₀_of_exists hp.2 ?_ ?_
    · rw [ι₁_comp_assoc, h₃, lift_whiskerLeft_assoc, SSet.const_comp]
      refine hp.isRelativeLimitDiagram_of_over_zero hc.2.1 hd.2.1 _ fun v ↦ ?_
      rw [← hx₀]
      refine (congrArg (sC.app (op ⦋0⦌)) ((HigherAlgebra.Limits.sliceLeft_app_zero b v _).trans
        (HigherAlgebra.Limits.sliceRight_app_zero b v _).symm)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app (hb v).1 (op ⦋0⦌)) _
    · obtain ⟨c, hc₁, hc₂, hc₃⟩ := hx x hx₁ hx₀
      refine ⟨c, hc₁.trans ?_, hc₂.trans ?_, hc₃⟩
      · rw [← e, ← e₁, sliceLeft, sliceLeft, lift_whiskerRight_assoc, comp_lift_assoc,
          SSet.comp_const]
        rfl
      · rw [Category.assoc, h₄, ι₀_comp_assoc, h.ι₀_arrows]
        rfl

end HigherAlgebra.Operad
