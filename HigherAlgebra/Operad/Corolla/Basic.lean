module

public import HigherAlgebra.ColoredOperad.Operators
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.ColoredOperad.PointedPreorder
import HigherAlgebra.Operad.OfColoredOperad
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.NerveSimplices

/-!
# The colored operad of a single active operation

For a finite pointed set `N` we define the colored operad `corollaOperad N`. It has the input colors
`some i`, one for each ordinary element `i` of `N`, and the output color `none`. Besides the unary
identities it has one operation: an active `N`-ary operation from `(some i)_i` to `none`.

We also define the colored operad `inputOperad N`, which has only the input colors and their
identities. It is the colored operad of the discrete category on these colors, in the sense of
`ColoredOperad.IsOfCategory`. Its nerve maps to the trivial ∞-operad. Its operators form the full
subcategory of the operators of `corollaOperad N` on the families of input colors. The nerve of the
remaining operation is the edge `activeEdge N`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open HigherToposTheory (nerveEdge nerveVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Corolla

/-! ### The corolla colored operad -/

/-- The colors of the `N`-corolla operad: `some i` are the input colors and `none` is the output
color. -/
abbrev CorollaColor (N : FinitePointed.{u}) : Type u :=
  Option (ULift.{u} (Fin N.arity))

/-- Existence of a unique operation in the `N`-corolla operad: either a unary identity on a color,
or the single active `N`-ary operation from all input colors to `none`. -/
def CorollaMulPred (N : FinitePointed.{u}) (I : Type u) (X : I → CorollaColor N)
    (Y : CorollaColor N) : Prop :=
  (∃ i₀ : I, (∀ i, i = i₀) ∧ X i₀ = Y) ∨
    (Y = none ∧ (∀ i, X i ≠ none) ∧ ∀ k : ULift.{u} (Fin N.arity), ∃! i : I, X i = some k)

/-- The operation type of the `N`-corolla operad (at most one operation for each profile). -/
abbrev CorollaMul (N : FinitePointed.{u}) (I : Type u) [Finite I] (X : I → CorollaColor N)
    (Y : CorollaColor N) : Type u :=
  ULift.{u} (PLift (CorollaMulPred N I X Y))

private theorem corollaMulPred_relabel {N : FinitePointed.{u}} {I I' : Type u}
    (e : I ≃ I') {X : I → CorollaColor N} {X' : I' → CorollaColor N}
    (hX : ∀ i, X i = X' (e i)) {Y : CorollaColor N}
    (h : CorollaMulPred N I X Y) : CorollaMulPred N I' X' Y := by
  rcases h with ⟨i₀, hi₀, hY⟩ | ⟨rfl, hne, hbij⟩
  · refine Or.inl ⟨e i₀, fun i' ↦ ?_, (hX i₀).symm.trans hY⟩
    simpa [hi₀ (e.symm i')] using (e.apply_symm_apply i').symm
  · refine Or.inr ⟨rfl, fun i' ↦ ?_, fun k ↦ ?_⟩
    · have h' := hX (e.symm i')
      rw [e.apply_symm_apply] at h'
      exact h' ▸ hne (e.symm i')
    · obtain ⟨i, hi, huniq⟩ := hbij k
      refine ⟨e i, (hX i).symm.trans hi, fun j hj ↦ ?_⟩
      have h' := hX (e.symm j)
      rw [e.apply_symm_apply] at h'
      have heq := huniq (e.symm j) (h'.trans hj)
      simpa [heq] using (e.apply_symm_apply j).symm

/-- The colored operad with `N.arity` input colors, one output color, and a single active `N`-ary
operation. -/
def corollaOperad (N : FinitePointed.{u}) :
    ColoredOperad (CorollaColor N) (CorollaMul N) where
  one Y := ⟨⟨Or.inl ⟨PUnit.unit, fun _ ↦ rfl, rfl⟩⟩⟩
  comp {I J} _ _ {F} _ e {X W Y Z} hW φ ψ := ⟨⟨by
    rcases ψ.down.down with ⟨j₀, hj₀, hY⟩ | ⟨rfl, hYne, hYbij⟩
    · let f : _ ≃ _ :=
        { toFun := fun i ↦ e ⟨j₀, i⟩
          invFun := fun k ↦ cast (congrArg _ (hj₀ (e.symm k).1)) (e.symm k).2
          left_inv := fun i ↦ eq_of_heq ((cast_heq _ _).trans (by rw [e.symm_apply_apply]))
          right_inv := fun k ↦ by
            have hk : (⟨j₀, cast (congrArg _ (hj₀ (e.symm k).1)) (e.symm k).2⟩ : Σ j, _) =
                e.symm k := Sigma.ext (hj₀ _).symm (cast_heq _ _)
            dsimp only
            rw [hk, e.apply_symm_apply] }
      exact corollaMulPred_relabel f (fun i ↦ hW j₀ i) (hY ▸ (φ j₀).down.down)
    · have hφ : ∀ j, ∃ i₀, (∀ i, i = i₀) ∧ _ = _ := fun j ↦
        (φ j).down.down.resolve_right fun h ↦ hYne j h.1
      choose i₀ hi₀ hXi₀ using hφ
      let f : _ ≃ _ :=
        { toFun := fun j ↦ e ⟨j, i₀ j⟩
          invFun := fun k ↦ (e.symm k).1
          left_inv := fun j ↦ by simp
          right_inv := fun k ↦ by
            have hk : (⟨(e.symm k).1, i₀ (e.symm k).1⟩ : Σ j, _) = e.symm k :=
              Sigma.ext rfl (heq_of_eq (hi₀ _ _).symm)
            dsimp only
            rw [hk, e.apply_symm_apply] }
      exact corollaMulPred_relabel f (fun j ↦ (hXi₀ j).symm.trans (hW j (i₀ j)))
        (Or.inr ⟨rfl, hYne, hYbij⟩)⟩⟩
  comp_one _ := rfl
  one_comp _ := rfl
  assoc _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- The nerve of the category of operators of the `N`-corolla operad. -/
noncomputable abbrev corollaNerve (N : FinitePointed.{u}) : SSet.{u} :=
  nerve (corollaOperad N).Operators

/-- The structure map of `corollaNerve N` to `N(Fin∗)`. -/
noncomputable abbrev corollaProj (N : FinitePointed.{u}) :
    corollaNerve N ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (corollaOperad N).projection

/-- `corollaNerve N` is an ∞-operad. -/
theorem isInfinityOperad_corollaProj (N : FinitePointed.{u}) :
    IsInfinityOperad (corollaProj N) :=
  ColoredOperad.isInfinityOperad_nerveMap_projection (corollaOperad N)

/-- A morphism in `(corollaOperad N).Operators` whose components are all unary identities is
inert in `corollaNerve N`. -/
theorem isInertEdge_corolla_of_unary {N : FinitePointed.{u}}
    {A B : (corollaOperad N).Operators} (f : A ⟶ B)
    (hf : ∀ j, ∃ i₀ : FinitePointed.Fiber f.1 j, (∀ i, i = i₀) ∧ A.2 i₀.1 = B.2 j) :
    IsInertEdge (corollaProj N) (nerveEdge f) := by
  have hinert : FinitePointed.IsInert f.1 := by
    intro j
    obtain ⟨⟨i₀, hi₀⟩, huniq, _⟩ := hf j
    refine ⟨some i₀, hi₀, fun x hx ↦ ?_⟩
    cases x with
    | none => exact absurd (f.1.map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some i => exact congrArg some (congrArg Subtype.val (huniq ⟨i, hx⟩))
  refine ⟨⟨_, _, f.1, nerveEdge_comp_nerveMap _ f, hinert⟩, ?_⟩
  choose s hs hcol using hf
  have aux : ∀ (Y : ULift.{u} (Fin B.1.arity) → CorollaColor N)
      (hY : Y = fun j ↦ A.2 (s j).1)
      (g : A ⟶ ColoredOperad.Operators.of (corollaOperad N) B.1 Y),
      g.1 = f.1 → (corollaOperad N).projection.IsStronglyCocartesian g.1 g := by
    intro Y hY g hg
    subst hY
    have hgeq : g = ColoredOperad.Operators.lift A f.1 s hs :=
      ColoredOperad.Operators.hom_ext_of_subsingleton hg
    rw [hgeq]
    exact ColoredOperad.Operators.isStronglyCocartesian_lift A f.1 s hs
  have hsc : (corollaOperad N).projection.IsStronglyCocartesian
      ((corollaOperad N).projection.map f) f :=
    aux B.2 (funext fun j ↦ (hcol j).symm) f rfl
  exact HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap (corollaOperad N).projection f

/-! ### The inert sub-operad on input colors -/

/-- Existence of a unary identity operation on input colors. -/
def InputMulPred (N : FinitePointed.{u}) (I : Type u) (X : I → ULift.{u} (Fin N.arity))
    (Y : ULift.{u} (Fin N.arity)) : Prop :=
  ∃ i₀ : I, (∀ i, i = i₀) ∧ X i₀ = Y

/-- The operation type of the inert sub-operad on the `N.arity` input colors. -/
abbrev InputMul (N : FinitePointed.{u}) (I : Type u) [Finite I] (X : I → ULift.{u} (Fin N.arity))
    (Y : ULift.{u} (Fin N.arity)) : Type u :=
  ULift.{u} (PLift (InputMulPred N I X Y))

/-- The trivial colored operad on the `N.arity` input colors. -/
def inputOperad (N : FinitePointed.{u}) :
    ColoredOperad (ULift.{u} (Fin N.arity)) (InputMul N) where
  one Y := ⟨⟨⟨PUnit.unit, fun _ ↦ rfl, rfl⟩⟩⟩
  comp {I J} _ _ {F} _ e {X W Y Z} hW φ ψ := ⟨⟨by
    obtain ⟨j₀, hj₀, hY⟩ := ψ.down.down
    obtain ⟨i₀, hi₀, hX⟩ := (φ j₀).down.down
    refine ⟨e ⟨j₀, i₀⟩, fun k ↦ ?_, (hW j₀ i₀).symm.trans (hX.trans hY)⟩
    have h1 : (e.symm k).1 = j₀ := hj₀ _
    have hk : e.symm k = ⟨j₀, i₀⟩ := by
      cases h : e.symm k with
      | mk j i =>
        have hj : j = j₀ := (h1.symm.trans (congrArg Sigma.fst h)).symm
        subst hj
        exact Sigma.ext rfl (heq_of_eq (hi₀ i))
    simpa [hk] using (e.apply_symm_apply k).symm⟩⟩
  comp_one _ := rfl
  one_comp _ := rfl
  assoc _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- The nerve of the inert sub-operad on the input colors. -/
noncomputable abbrev inputNerve (N : FinitePointed.{u}) : SSet.{u} :=
  nerve (inputOperad N).Operators

/-- The structure map of `inputNerve N` to `N(Fin∗)`. -/
noncomputable abbrev inputProj (N : FinitePointed.{u}) :
    inputNerve N ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (inputOperad N).projection

/-- `inputNerve N` is an ∞-operad. -/
theorem isInfinityOperad_inputProj (N : FinitePointed.{u}) :
    IsInfinityOperad (inputProj N) :=
  ColoredOperad.isInfinityOperad_nerveMap_projection (inputOperad N)

/-- Every morphism in `(inputOperad N).Operators` lies over an inert map of finite pointed sets. -/
theorem isInert_inputOperad_map {N : FinitePointed.{u}}
    {A B : (inputOperad N).Operators} (f : A ⟶ B) : FinitePointed.IsInert f.1 := by
  intro j
  obtain ⟨⟨i₀, hi₀⟩, huniq, _⟩ := (f.2 j).down.down
  refine ⟨some i₀, hi₀, fun x hx ↦ ?_⟩
  cases x with
  | none => exact absurd (f.1.map_point.symm.trans hx) (Option.some_ne_none _).symm
  | some i => exact congrArg some (congrArg Subtype.val (huniq ⟨i, hx⟩))

/-- The projection of `(inputOperad N).Operators` factors through the inert wide subcategory. -/
noncomputable def inputToInert (N : FinitePointed.{u}) :
    (inputOperad N).Operators ⥤ WideSubcategory FinitePointed.inert.{u} where
  obj A := ⟨A.1⟩
  map f := ⟨f.1, isInert_inputOperad_map f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion of the inert input sub-operad into the corolla operad. -/
noncomputable def inputToCorolla (N : FinitePointed.{u}) :
    (inputOperad N).Operators ⥤ (corollaOperad N).Operators where
  obj A := ⟨A.1, fun k ↦ some (A.2 k)⟩
  map f := ⟨f.1, fun j ↦ ⟨⟨Or.inl (by
    obtain ⟨i₀, hi₀, hX⟩ := (f.2 j).down.down
    exact ⟨i₀, hi₀, congrArg some hX⟩)⟩⟩⟩
  map_id _ := Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))
  map_comp _ _ := Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))

/-- The functor `inputToCorolla N` is injective on objects. -/
theorem inputToCorolla_obj_injective (N : FinitePointed.{u}) :
    Function.Injective (inputToCorolla N).obj := by
  rintro ⟨S, X⟩ ⟨S', X'⟩ h
  have hS : S = S' := congrArg Sigma.fst h
  subst hS
  have hX : (fun k ↦ some (X k)) = (fun k ↦ some (X' k)) := eq_of_heq (Sigma.mk.inj h).2
  exact Sigma.ext rfl (heq_of_eq (funext fun k ↦ Option.some.inj (congrFun hX k)))

instance inputToCorolla_faithful (N : FinitePointed.{u}) : (inputToCorolla N).Faithful where
  map_injective {A B _ _} h :=
    ColoredOperad.Operators.hom_ext_of_subsingleton
      (congrArg (fun u : (inputToCorolla N).obj A ⟶ (inputToCorolla N).obj B ↦ u.1) h)

instance inputToCorolla_full (N : FinitePointed.{u}) : (inputToCorolla N).Full where
  map_surjective {A B} f := by
    refine ⟨⟨f.1, fun j ↦ ⟨⟨?_⟩⟩⟩, Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))⟩
    rcases (f.2 j).down.down with ⟨i₀, hi₀, hX⟩ | ⟨hnone, _, _⟩
    · exact ⟨i₀, hi₀, Option.some.inj hX⟩
    · exact absurd hnone (Option.some_ne_none _)

/-- The inclusion of nerves `inputNerve N ⟶ corollaNerve N`. -/
noncomputable abbrev inputIncl (N : FinitePointed.{u}) : inputNerve N ⟶ corollaNerve N :=
  nerveMap.{u, u} (inputToCorolla N)

instance mono_inputIncl (N : FinitePointed.{u}) : Mono (inputIncl N) :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ (inputToCorolla_obj_injective N)

/-- The inclusion `inputIncl N` commutes with the projections to `N(Fin∗)`. -/
theorem inputIncl_comp_corollaProj (N : FinitePointed.{u}) :
    inputIncl N ≫ corollaProj N = inputProj N :=
  rfl

/-- `inputIncl N` is a map of ∞-operads. -/
theorem isOperadMap_inputIncl (N : FinitePointed.{u}) :
    IsOperadMap (inputProj N) (corollaProj N) (inputIncl N) := by
  refine ⟨inputIncl_comp_corollaProj N, fun e _ ↦ ?_⟩
  obtain ⟨A, B, f, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists e
  change IsInertEdge (corollaProj N) (nerveEdge f ≫ nerveMap (inputToCorolla N))
  rw [nerveEdge_comp_nerveMap]
  refine isInertEdge_corolla_of_unary ((inputToCorolla N).map f) fun j ↦ ?_
  obtain ⟨i₀, hi₀, hX⟩ := (f.2 j).down.down
  exact ⟨i₀, hi₀, congrArg some hX⟩

/-! ### Distinguished objects and the active edge -/

/-- The canonical `N`-tuple of all input colors in `(inputOperad N).Operators`. -/
abbrev allInputsObj (N : FinitePointed.{u}) : (inputOperad N).Operators :=
  ⟨N, id⟩

/-- The canonical `N`-tuple of all input colors in `(corollaOperad N).Operators`. -/
abbrev sourceObj (N : FinitePointed.{u}) : (corollaOperad N).Operators :=
  ⟨N, some⟩

/-- The single output color in `(corollaOperad N).Operators`. -/
abbrev outputObj (N : FinitePointed.{u}) : (corollaOperad N).Operators :=
  ColoredOperad.Operators.single (corollaOperad N) none

/-- The single active morphism `sourceObj N ⟶ outputObj N` over `allToOne N`. -/
def activeHom (N : FinitePointed.{u}) : sourceObj N ⟶ outputObj N :=
  ⟨FinitePointed.allToOne N, fun j ↦ ⟨⟨Or.inr ⟨rfl, fun _ ↦ Option.some_ne_none _, fun k ↦ by
    obtain rfl : j = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    refine ⟨⟨k, rfl⟩, rfl, fun ⟨i, _⟩ hi ↦ Subtype.ext (Option.some.inj hi)⟩⟩⟩⟩⟩

/-- The active edge `Δ[1] ⟶ corollaNerve N`. -/
noncomputable abbrev activeEdge (N : FinitePointed.{u}) : (Δ[1] : SSet.{u}) ⟶ corollaNerve N :=
  nerveEdge (activeHom N)

/-- The active edge projects to `allToOne N` in `N(Fin∗)`. -/
theorem activeEdge_comp_corollaProj (N : FinitePointed.{u}) :
    activeEdge N ≫ corollaProj N = nerveEdge (FinitePointed.allToOne N) :=
  nerveEdge_comp_nerveMap (corollaOperad N).projection (activeHom N)

/-- The source vertex of `activeEdge N` is `sourceObj N`. -/
theorem δ_one_activeEdge (N : FinitePointed.{u}) :
    stdSimplex.δ (1 : Fin 2) ≫ activeEdge N = SSet.const (nerveVertex (sourceObj N)) :=
  HigherAlgebra.Quasicategory.δ_one_nerveEdge (activeHom N)

/-- The target vertex of `activeEdge N` is `outputObj N`. -/
theorem δ_zero_activeEdge (N : FinitePointed.{u}) :
    stdSimplex.δ (0 : Fin 2) ≫ activeEdge N = SSet.const (nerveVertex (outputObj N)) :=
  HigherAlgebra.Quasicategory.δ_zero_nerveEdge (activeHom N)

end HigherAlgebra.Operad.Corolla
