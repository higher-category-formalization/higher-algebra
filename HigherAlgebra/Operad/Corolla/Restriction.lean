module

public import HigherAlgebra.Operad.Corolla.Basic
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.ColoredOperad.PointedPreorder
import HigherAlgebra.FinitePointed.DisjointMaps
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
import HigherAlgebra.Module.PushforwardRestriction
import HigherAlgebra.Nerve.TerminalArrowGluing
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Cartesian.ProductObjects
import HigherAlgebra.Operad.InertLegRestriction
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.GluedSectionRestriction
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import Mathlib.CategoryTheory.Adhesive.Basic
-- The collage of a functor is private there.
import all HigherAlgebra.Quasicategory.NerveSectionRestriction

/-!
# Algebras over the corolla operad and their restriction to the inputs

Let `d : Q ⟶ corollaNerve N` be a coCartesian fibration such that `d ≫ corollaProj N` is an
∞-operad. We show (`exists_trivialKanFibrations_corollaRestriction`) that an algebra over `Q` is
determined, up to contractible choice, by its restrictions to the base changes of `Q` along the
active edge and along the inclusion of the families of inputs.

The families of inputs and the output form a category `Shape N`. Each object `A` of the corolla
operad has finitely many inert morphisms to objects of this category, its legs: one to the family of
the inputs in `A`, and one to the output for each output in `A`. Every morphism from `A` to an
object of `Shape N` factors in exactly one way through a leg. So algebras over `Q` are relative
right Kan extensions of their restriction to the base change along `Shape N`. Up to an inner anodyne
map, the nerve of `Shape N` is the nerve of the families of inputs with the active edge glued to it.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
  (categoricalEquivalences_overPullback_of_innerAnodyne_of_isFlat)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  overMappingSpace sectionSpaceRestrictTo trivialKanFibrations)
open HigherToposTheory.OrdinaryCorrespondence (Collage)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Corolla

open FinitePointed (ChosenSubset IsInert ρ)

variable {N : FinitePointed.{u}}

/-! ### Morphisms to a family of inputs and to the output -/

/-- An inert map `f` from the index set of `A` lifts to an inert edge of the corolla operad, where
the colors of the target are those of the preimages. Every morphism from `A` that kills the elements
which `f` kills factors in exactly one way through this lift. -/
private theorem exists_inertLift {A : (corollaOperad N).Operators} {K : FinitePointed.{u}}
    {f : A.1 ⟶ K} (hf : IsInert f) (X : ULift.{u} (Fin K.arity) → CorollaColor N)
    (hX : ∀ i j, f.toFun (some i) = some j → A.2 i = X j) :
    ∃ l : A ⟶ (⟨K, X⟩ : (corollaOperad N).Operators), l.1 = f ∧
      IsInertEdge (corollaProj N) (nerveEdge l) ∧
        ∀ (C : (corollaOperad N).Operators) (g : A ⟶ C),
          (∀ i, f.toFun (some i) = none → g.1.toFun (some i) = none) → ∃! h, l ≫ h = g := by
  have hs (j) : ∃ s : FinitePointed.Fiber f j, ∀ i, i = s := by
    obtain ⟨_ | i, hi, hi'⟩ := hf j
    · exact absurd (f.map_point.symm.trans hi) (Option.some_ne_none _).symm
    · exact ⟨⟨i, hi⟩, fun i' ↦ Subtype.ext (Option.some.inj (hi' _ i'.2))⟩
  choose s hs using hs
  obtain rfl : X = fun j ↦ A.2 (s j).1 := funext fun j ↦ (hX _ _ (s j).2).symm
  refine ⟨ColoredOperad.Operators.lift A f s hs, rfl,
    isInertEdge_corolla_of_unary _ fun j ↦ ⟨s j, hs j, rfl⟩, fun C g hg ↦ ?_⟩
  let m : K ⟶ C.1 := ⟨fun y ↦ y.elim none fun j ↦ g.1.toFun (some (s j).1), rfl⟩
  have hm : g.1 = f ≫ m := FinitePointed.hom_ext fun x ↦ by
    change _ = m.toFun (f.toFun x)
    rcases x with _ | i
    · exact g.1.map_point.trans ((congrArg m.toFun f.map_point).trans m.map_point).symm
    · cases h : f.toFun (some i) with
      | none => exact hg i h
      | some j => exact congrArg (fun i ↦ g.1.toFun (some i)) (congrArg Subtype.val (hs j ⟨i, h⟩))
  obtain ⟨χ, ⟨-, h₂⟩, h₃⟩ := ColoredOperad.Operators.existsUnique_lift_comp_eq A f s hs m g hm
  refine ⟨χ, h₂, fun χ' h ↦ h₃ χ' ⟨FinitePointed.hom_ext fun y ↦ ?_, h⟩⟩
  rcases y with _ | j
  · exact χ'.1.map_point
  · have h' := congrArg (fun k : A ⟶ C ↦ k.1.toFun (some (s j).1)) h
    change χ'.1.toFun (f.toFun (some (s j).1)) = _ at h'
    rwa [(s j).2] at h'

/-- The input colors of a family `A` form a family of inputs `B`, with an inert edge from `A` to
`B` that kills the elements with output color. -/
private theorem exists_inputPart (A : (corollaOperad N).Operators) :
    ∃ (B : (inputOperad N).Operators) (l : A ⟶ (inputToCorolla N).obj B),
      IsInert l.1 ∧ IsInertEdge (corollaProj N) (nerveEdge l) ∧
        (∀ i, l.1.toFun (some i) = none ↔ A.2 i = none) ∧
        ∀ (C : (corollaOperad N).Operators) (g : A ⟶ C),
          (∀ i, A.2 i = none → g.1.toFun (some i) = none) → ∃! h, l ≫ h = g := by
  obtain ⟨K, f, hf, h⟩ := ChosenSubset.exists_isInert_inverseImage
    (ChosenSubset.mk A.1 {i | A.2 i ≠ none})
  have hi (i) : (∃ j ∈ Set.univ, f.toFun (some i) = some j) ↔ A.2 i ≠ none :=
    Set.ext_iff.1 (eq_of_heq (Sigma.mk.inj h).2) i
  have hi' (i) : f.toFun (some i) = none ↔ A.2 i = none := by
    rw [← not_iff_not, ← ne_eq, ← ne_eq, ← hi, Option.ne_none_iff_exists']
    simp
  have hc (j) : ∃ c, ∀ i, f.toFun (some i) = some j → A.2 i = some c := by
    obtain ⟨_ | i, h₁, h₂⟩ := hf j
    · exact absurd (f.map_point.symm.trans h₁) (Option.some_ne_none _).symm
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 ((hi i).1 ⟨j, Set.mem_univ _, h₁⟩)
      exact ⟨c, fun i' h ↦ Option.some.inj (h₂ _ h) ▸ hc⟩
  choose c hc using hc
  obtain ⟨l, rfl, hl, hl'⟩ := exists_inertLift hf (fun j ↦ some (c j)) fun i j ↦ hc j i
  exact ⟨⟨K, c⟩, l, hf, hl, hi', fun C g hg ↦ hl' C g fun i h ↦ hg i ((hi' i).1 h)⟩

/-- An element with output color gives an inert edge to the output. -/
private theorem exists_outputLeg {A : (corollaOperad N).Operators} {i : ULift.{u} (Fin A.1.arity)}
    (hi : A.2 i = none) : ∃ l : A ⟶ outputObj N, l.1 = ρ A.1 i ∧
      IsInertEdge (corollaProj N) (nerveEdge l) := by
  obtain ⟨l, h₁, h₂, -⟩ := exists_inertLift (FinitePointed.isInert_ρ A.1 i) (fun _ ↦ none)
    fun i' j h ↦ by
      obtain rfl := Option.some.inj ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 A.1) i j _).1 h)
      exact hi
  exact ⟨l, h₁, h₂⟩

/-- Every morphism from a family of inputs to the output factors in exactly one way through the
active morphism `activeHom N`. -/
private theorem existsUnique_comp_activeHom {B : (inputOperad N).Operators}
    (g : (inputToCorolla N).obj B ⟶ outputObj N) :
    ∃! h : B ⟶ allInputsObj N, (inputToCorolla N).map h ≫ activeHom N = g := by
  rcases (g.2 ⟨(0 : Fin 1)⟩).down.down with ⟨_, -, h⟩ | ⟨-, -, hb⟩
  · exact absurd h (Option.some_ne_none _)
  let m : B.1 ⟶ N := ⟨fun x ↦ x.elim none fun i ↦ (g.1.toFun (some i)).map fun _ ↦ B.2 i, rfl⟩
  have hm (i k) : m.toFun (some i) = some k ↔
      g.1.toFun (some i) = some ⟨(0 : Fin 1)⟩ ∧ B.2 i = k := by
    refine Option.map_eq_some_iff.trans ⟨?_, fun h ↦ ⟨_, h⟩⟩
    rintro ⟨y, h, h'⟩
    exact ⟨FinitePointed.eq_up_zero y ▸ h, h'⟩
  let h : B ⟶ allInputsObj N := ⟨m, fun k ↦ ⟨⟨by
    obtain ⟨⟨i, hi⟩, hi', hu⟩ := hb k
    refine ⟨⟨i, (hm i k).2 ⟨hi, Option.some.inj hi'⟩⟩, fun i' ↦ ?_, Option.some.inj hi'⟩
    obtain ⟨h₁, h₂⟩ := (hm i'.1 k).1 i'.2
    exact Subtype.ext (Subtype.mk.inj (hu ⟨i'.1, h₁⟩ (congrArg some h₂)))⟩⟩⟩
  refine ⟨h, ColoredOperad.Operators.hom_ext_of_subsingleton (FinitePointed.hom_ext fun x ↦ ?_),
    fun h' hh' ↦
      ColoredOperad.Operators.hom_ext_of_subsingleton (FinitePointed.hom_ext fun x ↦ ?_)⟩
  · change Option.map _ (m.toFun x) = _
    rcases x with _ | i
    · exact (congrArg _ m.map_point).trans g.1.map_point.symm
    · change Option.map _ (Option.map _ (g.1.toFun (some i))) = g.1.toFun (some i)
      cases g.1.toFun (some i) with
      | none => rfl
      | some y => exact congrArg some (FinitePointed.eq_up_zero y).symm
  · change h'.1.toFun x = m.toFun x
    rcases x with _ | i
    · exact h'.1.map_point.trans m.map_point.symm
    · have hi : Option.map (fun _ ↦ ⟨0⟩) (h'.1.toFun (some i)) = g.1.toFun (some i) :=
        congrArg (fun k : (inputToCorolla N).obj B ⟶ outputObj N ↦ k.1.toFun (some i)) hh'
      cases hk : h'.1.toFun (some i) with
      | none =>
        rw [hk] at hi
        exact (congrArg (Option.map _) hi.symm).symm
      | some k =>
        rw [hk] at hi
        obtain ⟨i₀, hi₀, hX⟩ := (h'.2 k).down.down
        exact ((hm i k).2 ⟨hi.symm, (congrArg (fun i ↦ B.2 i.1) (hi₀ ⟨i, hk⟩)).trans hX⟩).symm

/-! ### The family of inputs and the output as a category -/

/-- The category of the families of inputs and one further object, the output. The morphisms from a
family to the output are the morphisms to the family of all inputs. -/
private abbrev Shape (N : FinitePointed.{u}) : Type u :=
  Collage (arrowsTo (Functor.fromPUnit.{u} (allInputsObj N)))

/-- The functor from `Shape N` to the operators of the corolla operad. It sends the morphism of
the family of all inputs to the output to the active morphism. -/
private noncomputable def shapeFunctor (N : FinitePointed.{u}) :
    Shape N ⥤ (corollaOperad N).Operators where
  obj
    | .inl B => (inputToCorolla N).obj B
    | .inr _ => outputObj N
  map {a b} := match a, b with
    | .inl _, .inl _ => fun h ↦ (inputToCorolla N).map h
    | .inl _, .inr _ => fun h ↦ (inputToCorolla N).map h ≫ activeHom N
    | .inr _, .inr _ => fun _ ↦ 𝟙 _
    | .inr _, .inl _ => fun h ↦ h.elim
  map_id a := by
    rcases a with B | _
    · exact (inputToCorolla N).map_id B
    · rfl
  map_comp {a b c} f g := by
    rcases a with A | _ <;> rcases b with B | _ <;> rcases c with C | _
    · exact (inputToCorolla N).map_comp f g
    · change A ⟶ B at f
      change B ⟶ allInputsObj N at g
      change (inputToCorolla N).map (f ≫ g ≫ 𝟙 _) ≫ _ =
        (inputToCorolla N).map f ≫ (inputToCorolla N).map g ≫ _
      rw [Category.comp_id, Functor.map_comp]
      exact Category.assoc _ _ _
    · exact g.elim
    · change A ⟶ allInputsObj N at f
      change (inputToCorolla N).map (𝟙 _ ≫ f ≫ 𝟙 _) ≫ _ = ((inputToCorolla N).map f ≫ _) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, Category.comp_id]
    · exact f.elim
    · exact f.elim
    · exact g.elim
    · exact (Category.id_comp _).symm

private theorem output_hom_ext {a b : Discrete PUnit.{u + 1}}
    (f g : @Quiver.Hom (Shape N) _ (.inr a) (.inr b)) : f = g :=
  Subsingleton.elim (α := a ⟶ b) f g

private theorem shapeFunctor_injective : Function.Injective (shapeFunctor N).obj := by
  have hn (B) (h : outputObj N = (inputToCorolla N).obj B) : False := by
    obtain ⟨j, hj⟩ : ∃ j, ((inputToCorolla N).obj B).2 j = none := h ▸ ⟨⟨(0 : Fin 1)⟩, rfl⟩
    exact Option.some_ne_none _ hj
  rintro (A | ⟨⟨⟩⟩) (B | ⟨⟨⟩⟩) h
  · exact congrArg Sum.inl (inputToCorolla_obj_injective N h)
  · exact (hn A h.symm).elim
  · exact (hn B h).elim
  · rfl

private instance : (shapeFunctor N).Faithful where
  map_injective {a b f g} h := by
    rcases a with A | _ <;> rcases b with B | _
    · exact (inputToCorolla N).map_injective h
    · exact (existsUnique_comp_activeHom _).unique h rfl
    · exact f.elim
    · exact output_hom_ext _ _

/-- The index set of the legs of `A`: one leg for all input colors, and one for each element with
output color. -/
private abbrev LegIndex (A : (corollaOperad N).Operators) : Type u :=
  Option {i : ULift.{u} (Fin A.1.arity) // A.2 i = none}

private noncomputable def legTarget (A : (corollaOperad N).Operators) (j : LegIndex A) : Shape N :=
  match j with
  | none => .inl (exists_inputPart A).choose
  | some _ => .inr ⟨⟨⟩⟩

private noncomputable def leg (A : (corollaOperad N).Operators) (j : LegIndex A) :
    A ⟶ (shapeFunctor N).obj (legTarget A j) :=
  match j with
  | none => (exists_inputPart A).choose_spec.choose
  | some i => (exists_outputLeg i.2).choose

private theorem isInertEdge_leg (A : (corollaOperad N).Operators) (j) :
    IsInertEdge (corollaProj N) (nerveEdge (leg A j)) := by
  rcases j with _ | i
  · exact (exists_inputPart A).choose_spec.choose_spec.2.1
  · exact (exists_outputLeg i.2).choose_spec.2

private theorem leg_some (A : (corollaOperad N).Operators) (i) : (leg A (some i)).1 = ρ A.1 i :=
  (exists_outputLeg i.2).choose_spec.1

private theorem existsUnique_leg_comp (A : (corollaOperad N).Operators) (b : Shape N)
    (g : A ⟶ (shapeFunctor N).obj b) :
    ∃! y : Σ j, (legTarget A j ⟶ b), leg A y.1 ≫ (shapeFunctor N).map y.2 = g := by
  obtain ⟨-, -, hl, hu⟩ := (exists_inputPart A).choose_spec.choose_spec
  rcases b with B | ⟨⟨⟩⟩
  · obtain ⟨h, hh, hh'⟩ := hu _ g fun i hi ↦ by
      cases hg : g.1.toFun (some i) with
      | none => rfl
      | some j =>
        rcases (g.2 j).down.down with ⟨i₀, hi₀, h⟩ | ⟨h, -⟩
        · obtain rfl := hi₀ ⟨i, hg⟩
          exact absurd (h.symm.trans hi) (Option.some_ne_none _)
        · exact absurd h (Option.some_ne_none _)
    obtain ⟨h, rfl⟩ := (inputToCorolla N).map_surjective h
    refine ⟨⟨none, h⟩, hh, ?_⟩
    rintro ⟨_ | i, k⟩ hk
    · exact congrArg (Sigma.mk _) ((inputToCorolla N).map_injective (hh' _ hk))
    · exact k.elim
  have hs (i k) (h : leg A (some i) ≫ (shapeFunctor N).map k = g) :
      g.1.toFun (some i.1) = some ⟨(0 : Fin 1)⟩ := by
    have h' : g.1 = ρ A.1 i.1 := (congrArg Sigma.fst (h.symm.trans (Category.comp_id _))).trans
      (leg_some A i)
    rw [h']
    exact (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 A.1) i.1 _ _).2 rfl
  rcases (g.2 ⟨(0 : Fin 1)⟩).down.down with ⟨⟨k, hk⟩, hk', hX⟩ | ⟨-, hne, -⟩
  · refine ⟨⟨some ⟨k, hX⟩, 𝟙 _⟩, (Category.comp_id _).trans
      (ColoredOperad.Operators.hom_ext_of_subsingleton ((leg_some A ⟨k, hX⟩).trans
        (FinitePointed.hom_ext fun x ↦ Option.ext fun a ↦ ?_))), ?_⟩
    · obtain rfl := FinitePointed.eq_up_zero a
      refine (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 A.1) k _ x).trans
        ⟨fun h ↦ (congrArg g.1.toFun h).trans hk, fun h ↦ ?_⟩
      rcases x with _ | i
      · exact absurd (g.1.map_point.symm.trans h) (Option.some_ne_none _).symm
      · exact congrArg some (Subtype.mk.inj (hk' ⟨i, h⟩))
    · rintro ⟨_ | i, h⟩ hh
      · have h₁ := congrArg (fun f : A ⟶ outputObj N ↦ f.1.toFun (some k)) hh
        have h₂ := congrArg ((shapeFunctor N).map h).1.toFun ((hl k).2 hX)
        exact absurd (((shapeFunctor N).map h).1.map_point.symm.trans
          (h₂.symm.trans (h₁.trans hk))) (Option.some_ne_none _).symm
      · obtain rfl : i = ⟨k, hX⟩ := Subtype.ext (Subtype.mk.inj (hk' ⟨i.1, hs i h hh⟩))
        exact congrArg (Sigma.mk _) (output_hom_ext _ _)
  · obtain ⟨h, hh, hh'⟩ := hu _ g fun i hi ↦ by
      cases hg : g.1.toFun (some i) with
      | none => rfl
      | some j => exact absurd hi (hne ⟨i, FinitePointed.eq_up_zero j ▸ hg⟩)
    obtain ⟨k, rfl, hk⟩ := existsUnique_comp_activeHom h
    refine ⟨⟨none, k⟩, hh, ?_⟩
    rintro ⟨_ | i, k'⟩ hk'
    · exact congrArg (Sigma.mk _) (hk _ (hh' _ hk'))
    · exact absurd i.2 (hne ⟨i.1, hs i k' hk'⟩)

private theorem exists_leg_comp_eq_id (b : Shape N) :
    ∃ (j : LegIndex ((shapeFunctor N).obj b)) (g : legTarget _ j ⟶ b), IsIso g ∧
      leg _ j ≫ (shapeFunctor N).map g = 𝟙 _ := by
  obtain ⟨⟨j, g⟩, hg, hg'⟩ := existsUnique_leg_comp _ b (𝟙 _)
  obtain ⟨-, -, hl, hu⟩ := (exists_inputPart ((shapeFunctor N).obj b)).choose_spec.choose_spec
  refine ⟨j, g, ?_, hg⟩
  rcases b with B | ⟨⟨⟩⟩ <;> rcases j with _ | i
  · change (exists_inputPart _).choose ⟶ B at g
    have h : IsIso ((inputToCorolla N).map g) := by
      refine ⟨leg _ none, (hu _ (leg _ none) fun i ↦ (hl i).2).unique ?_ (Category.comp_id _), hg⟩
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans (Category.id_comp _))
    have : IsIso g := isIso_of_reflects_iso g (inputToCorolla N)
    exact (collageLeft (Functor.fromPUnit.{u} (allInputsObj N))).map_isIso g
  · exact g.elim
  · have h := congrArg (fun f : outputObj N ⟶ outputObj N ↦ f.1.toFun (some ⟨(0 : Fin 1)⟩)) hg
    exact absurd (((shapeFunctor N).map g).1.map_point.symm.trans
      ((congrArg ((shapeFunctor N).map g).1.toFun ((hl ⟨(0 : Fin 1)⟩).2 rfl)).symm.trans h))
      (Option.some_ne_none _).symm
  · obtain rfl : g = 𝟙 _ := output_hom_ext _ _
    exact IsIso.id (C := Shape N) (.inr ⟨⟨⟩⟩)

/-- The legs of `A` identify the elements of `A` with the disjoint union of those of their
targets. -/
private theorem exists_legEquiv (A : (corollaOperad N).Operators) :
    ∃ α : (Σ j, ULift.{u} (Fin ((shapeFunctor N).obj (legTarget A j)).1.arity)) ≃
      ULift.{u} (Fin A.1.arity), ∀ s, (leg A s.1).1.toFun (some (α s)) = some s.2 := by
  have hi (j) : IsInert (leg A j).1 := by
    rcases j with _ | i
    · exact (exists_inputPart A).choose_spec.choose_spec.1
    · exact leg_some A i ▸ FinitePointed.isInert_ρ _ _
  have hl : ∀ i, (leg A none).1.toFun (some i) = none ↔ A.2 i = none :=
    (exists_inputPart A).choose_spec.choose_spec.2.2.1
  have h (i) : ∃! s : Σ j, ULift.{u} (Fin ((shapeFunctor N).obj (legTarget A j)).1.arity),
      (leg A s.1).1.toFun (some i) = some s.2 := by
    have hρ (k s) : (leg A (some k)).1.toFun (some i) = some s ↔ i = k.1 := by
      rw [leg_some, FinitePointed.eq_up_zero s]
      exact (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 A.1) k.1 _ _).trans Option.some_inj
    by_cases hA : A.2 i = none
    · refine ⟨⟨some ⟨i, hA⟩, ⟨(0 : Fin 1)⟩⟩, (hρ _ _).2 rfl, ?_⟩
      rintro ⟨_ | k, s⟩ hs
      · exact absurd (((hl i).2 hA).symm.trans hs) (Option.some_ne_none _).symm
      · obtain rfl : k = ⟨i, hA⟩ := Subtype.ext ((hρ _ _).1 hs).symm
        exact congrArg (Sigma.mk _) (FinitePointed.eq_up_zero s)
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (hl i).1 hA)
      refine ⟨⟨none, y⟩, hy, ?_⟩
      rintro ⟨_ | k, s⟩ hs
      · exact congrArg (Sigma.mk _) (Option.some.inj (hs.symm.trans hy))
      · exact absurd ((hρ _ _).1 hs ▸ k.2) hA
  choose σ hσ hσ' using h
  have hb : Function.Bijective σ := by
    refine ⟨fun i i' h ↦ ?_, fun s ↦ ?_⟩
    · exact Option.some.inj ((hi _ _).unique (hσ i) (h ▸ hσ i'))
    · obtain ⟨_ | i, h, -⟩ := hi s.1 s.2
      · exact absurd ((leg A s.1).1.map_point.symm.trans h) (Option.some_ne_none _).symm
      · exact ⟨i, (hσ' i s h).symm⟩
  let α := Equiv.ofBijective σ hb
  refine ⟨α.symm, fun s ↦ ?_⟩
  obtain ⟨i, rfl⟩ := α.surjective s
  rw [α.symm_apply_apply]
  exact hσ i

/-! ### Gluing the active edge to the families of inputs -/

private theorem isPullback_of_comp_snd {A B S Q : SSet.{u}} {x : A ⟶ B} {y : B ⟶ S} {c : A ⟶ S}
    {d : Q ⟶ S} (hc : x ≫ y = c) {x' : pullback c d ⟶ pullback y d}
    (h₁ : x' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ x)
    (h₂ : x' ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsPullback x' (pullback.fst _ _) (pullback.fst _ _) x := by
  subst hc
  exact .of_right (h₂ ▸ (IsPullback.of_hasPullback (x ≫ y) d).flip) h₁
    (IsPullback.of_hasPullback y d).flip

/-- Base change along a map `d` preserves pushouts of simplicial sets along monomorphisms. -/
private theorem isPushout_pullback {A T B K S Q : SSet.{u}} {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ K}
    {b : B ⟶ K} (h : IsPushout a i j b) [Mono i] {k : K ⟶ S} (d : Q ⟶ S) {t : T ⟶ S} {l : B ⟶ S}
    {c : A ⟶ S} (ht : j ≫ k = t) (hl : b ≫ k = l) (ha : a ≫ t = c)
    {a' : pullback c d ⟶ pullback t d} {i' : pullback c d ⟶ pullback l d}
    (ha₁ : a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
    (ha₂ : a' ≫ pullback.snd _ _ = pullback.snd _ _)
    (hi₁ : i' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i)
    (hi₂ : i' ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (j' : pullback t d ⟶ pullback k d) (b' : pullback l d ⟶ pullback k d),
      j' ≫ pullback.snd _ _ = pullback.snd _ _ ∧ b' ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        IsPushout a' i' j' b' := by
  have hc : a ≫ j ≫ k = i ≫ b ≫ k := h.w_assoc k
  subst ht hl
  let j' : pullback (j ≫ k) d ⟶ pullback k d := pullback.lift (pullback.fst _ _ ≫ j)
    (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  let b' : pullback (b ≫ k) d ⟶ pullback k d := pullback.lift (pullback.fst _ _ ≫ b)
    (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have hj : IsPullback j' (pullback.fst _ _) (pullback.fst _ _) j :=
    isPullback_of_comp_snd rfl (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hb : IsPullback b' (pullback.fst _ _) (pullback.fst _ _) b :=
    isPullback_of_comp_snd rfl (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  refine ⟨j', b', pullback.lift_snd _ _ _, pullback.lift_snd _ _ _, ?_⟩
  have w : CommSq i' a' b' j' := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, hj.w, reassoc_of% hi₁, reassoc_of% ha₁, h.w]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, hi₂, ha₂]⟩
  exact ((CategoryTheory.Adhesive.van_kampen h.flip _ _ _ _ _ _ _ _
    (isPullback_of_comp_snd (hc.symm.trans ha) hi₁ hi₂) (isPullback_of_comp_snd ha ha₁ ha₂)
      hb.toCommSq hj.toCommSq w).2 ⟨hb, hj⟩).flip

/-- The simplicial set obtained from the nerve of the families of inputs by gluing an edge at the
family of all inputs is equivalent to the nerve of `Shape N`. -/
private theorem exists_gluing (N : FinitePointed.{u}) : ∃ (K : SSet.{u}) (i : inputNerve N ⟶ K)
    (j : (Δ[1] : SSet.{u}) ⟶ K) (v : K ⟶ nerve (Shape N)),
    IsPushout (SSet.const (nerveVertex (allInputsObj N))) (stdSimplex.δ 1) i j ∧
      SSet.innerAnodyneExtensions v ∧ i ≫ v ≫ nerveMap (shapeFunctor N) = inputIncl N ∧
        j ≫ v ≫ nerveMap (shapeFunctor N) = activeEdge N := by
  let L := collageLeft (Functor.fromPUnit.{u} (allInputsObj N))
  have : L.Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
  have : L.Faithful := ⟨fun h ↦ h⟩
  let t : Shape N := .inr ⟨⟨⟩⟩
  have : Subsingleton (t ⟶ t) := ⟨output_hom_ext⟩
  let σ : L.obj (allInputsObj N) ⟶ t := collageArrow _ (𝟙 (allInputsObj N))
  have hσ : stdSimplex.δ 1 ≫ nerveEdge σ =
      SSet.const (nerveVertex (allInputsObj N)) ≫ nerveMap L := by
    rw [δ_one_nerveEdge, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let v := pushout.desc (nerveMap L) (nerveEdge σ) hσ.symm
  have hv₁ : pushout.inl _ _ ≫ v = nerveMap L := pushout.inl_desc _ _ _
  have hv₂ : pushout.inr _ _ ≫ v = nerveEdge σ := pushout.inr_desc _ _ _
  refine ⟨_, _, _, v, IsPushout.of_hasPushout _ _,
    HigherAlgebra.Nerve.innerAnodyneExtensions_of_isPushout_terminalArrow L
      (fun _ _ h ↦ Sum.inl_injective h) σ (fun x ↦ ?_) (fun x f ↦ ?_) (fun a g ↦ ?_)
        (IsPushout.of_hasPushout _ _) hv₁ hv₂, ?_, ?_⟩
  · rcases x with A | ⟨⟨⟩⟩
    · exact ⟨fun _ ↦ ⟨A, rfl⟩, fun _ h ↦ nomatch h⟩
    · exact ⟨fun h ↦ (h rfl).elim, fun ⟨_, h⟩ ↦ nomatch h⟩
  · rcases x with A | ⟨⟨⟩⟩
    · exact f.elim
    · rfl
  · have h (k : a ⟶ allInputsObj N) : L.map k ≫ σ = k :=
      (collageLeft_map_comp_collageArrow _ k _).trans (Category.comp_id k)
    exact ⟨g, h g, fun k hk ↦ (h k).symm.trans hk⟩
  · rw [reassoc_of% hv₁]
    rfl
  · rw [reassoc_of% hv₂, nerveEdge_comp_nerveMap]
    exact congrArg nerveEdge ((congrArg (· ≫ activeHom N) ((inputToCorolla N).map_id _)).trans
      (Category.id_comp _))

/-! ### Maps of ∞-operads in terms of the legs -/

section Sections

variable {Q Z : SSet.{u}} [Q.Quasicategory] [Z.Quasicategory] {d : Q ⟶ corollaNerve N} {q : Z ⟶ Q}

private theorem isCocartesianLift_comp {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (τ : Edge.CompStruct a b c) {K L M : FinitePointed.{u}} {f : K ⟶ L} {g : L ⟶ M}
    (ha : IsCocartesianLift p a f) (hb : IsCocartesianLift p b g) :
    IsCocartesianLift p c (f ≫ g) :=
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  ⟨ha.1.comp τ hb.1, (isCocartesianEdge_iff_of_compStruct τ ha.2).1 hb.2⟩

/-- The base change of `Q` to the families of inputs is an ∞-operad, and its map to `Q` is a map of
∞-operads. -/
private theorem isOperadMap_pullback_snd (hd : IsCocartesianFibration d)
    (hQ : IsInfinityOperad (d ≫ corollaProj N)) :
    ∃ _ : (pullback (inputIncl N) d).Quasicategory,
      IsInfinityOperad (pullback.snd (inputIncl N) d ≫ d ≫ corollaProj N) ∧
      IsOperadMap (pullback.snd (inputIncl N) d ≫ d ≫ corollaProj N) (d ≫ corollaProj N)
        (pullback.snd (inputIncl N) d) := by
  have sq := (IsPullback.of_hasPullback (inputIncl N) d).flip
  have hw : pullback.snd (inputIncl N) d ≫ d ≫ corollaProj N =
      pullback.fst (inputIncl N) d ≫ inputProj N := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, inputIncl_comp_corollaProj]
  have := quasicategory_of_isPullback_isCocartesianFibration sq hd
  refine ⟨this, hw ▸ IsInfinityOperad.of_isPullback sq (isInfinityOperad_inputProj N)
    (isInfinityOperad_corollaProj N) (isOperadMap_inputIncl N) hd hQ, rfl, fun a ha ↦ ?_⟩
  rw [hw, (isInfinityOperad_inputProj N).1.isInertEdge_comp_iff
    (HigherToposTheory.isCocartesianFibration_of_isPullback sq hd)] at ha
  refine ((isInfinityOperad_corollaProj N).1.isInertEdge_comp_iff hd).2 ⟨?_,
    (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      hd sq a).1 ha.2⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  exact (isOperadMap_inputIncl N).2 _ ha.1

/-- A section `F` of `q` is a map of ∞-operads if and only if it sends coCartesian lifts of the legs
to inert edges and its restriction to the families of inputs is a map of ∞-operads. -/
private theorem isOperadMap_section_iff (hd : IsCocartesianFibration d)
    (hQ : IsInfinityOperad (d ≫ corollaProj N)) (hZ : IsInfinityOperad (q ≫ d ≫ corollaProj N))
    {F : Q ⟶ Z} (hF : F ≫ q = 𝟙 Q) :
    IsOperadMap (d ≫ corollaProj N) (q ≫ d ≫ corollaProj N) F ↔
      (∀ A j (e : (Δ[1] : SSet.{u}) ⟶ Q), e ≫ d = nerveEdge (leg A j) → IsCocartesianEdge d e →
        IsInertEdge (q ≫ d ≫ corollaProj N) (e ≫ F)) ∧
      IsOperadMap (pullback.snd (inputIncl N) d ≫ d ≫ corollaProj N) (q ≫ d ≫ corollaProj N)
        (pullback.snd (inputIncl N) d ≫ F) := by
  obtain ⟨_, hQ₀, hi₀⟩ := isOperadMap_pullback_snd hd hQ
  have hl (A j) {e : (Δ[1] : SSet.{u}) ⟶ Q} (he : e ≫ d = nerveEdge (leg A j))
      (he' : IsCocartesianEdge d e) : IsInertEdge (d ≫ corollaProj N) e :=
    ((isInfinityOperad_corollaProj N).1.isInertEdge_comp_iff hd).2 ⟨he ▸ isInertEdge_leg A j, he'⟩
  refine ⟨fun h ↦ ⟨fun A j e he he' ↦ h.2 e (hl A j he he'), hi₀.comp h⟩, fun ⟨h, h₀⟩ ↦ ?_⟩
  have hF' : F ≫ q ≫ d ≫ corollaProj N = d ≫ corollaProj N := by rw [reassoc_of% hF]
  -- CoCartesian lifts of the legs, with coCartesian image.
  have lift (x : Q _⦋0⦌) (A) (hx : d.app (op ⦋0⦌) x = nerveVertex A) (j) :
      ∃ (y : Q _⦋0⦌) (e : Edge x y),
        d.app (op ⦋0⦌) y = nerveVertex ((shapeFunctor N).obj (legTarget A j)) ∧
        IsCocartesianLift (d ≫ corollaProj N) e (leg A j).1 ∧
          IsCocartesianLift (q ≫ d ≫ corollaProj N) (e.map F) (leg A j).1 := by
    obtain ⟨y, e, he, he'⟩ := exists_cocartesian_edge hd (nerve.edgeMk (leg A j)) hx
    have hed : SSet.yonedaEquiv.symm e.edge ≫ d = nerveEdge (leg A j) :=
      (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ he)
    have hr : EdgeOver (d ≫ corollaProj N) e (leg A j).1 :=
      (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by
        rw [reassoc_of% hed]
        exact nerveEdge_comp_nerveMap (corollaOperad N).projection _)
    refine ⟨y, e, ?_, ⟨hr, (hl A j hed he').2⟩,
      hr.map_of_comp_eq hF', ?_⟩
    · exact EdgeOver.target (p := d) he
    · have := (h A j _ hed he').2
      rwa [SSet.yonedaEquiv_symm_comp] at this
  -- It is enough to consider one lift of each morphism `ρ M i`.
  have key (M : FinitePointed.{u}) (i) (x : Q _⦋0⦌)
      (hx : (d ≫ corollaProj N).app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
      ∃ (y : Q _⦋0⦌) (e : Edge x y), IsCocartesianLift (d ≫ corollaProj N) e (ρ M i) ∧
        IsCocartesianLift (q ≫ d ≫ corollaProj N) (e.map F) (ρ M i) := by
    obtain ⟨A, hA⟩ : ∃ A, d.app (op ⦋0⦌) x = nerveVertex A := ⟨_, ComposableArrows.ext₀ rfl⟩
    obtain rfl : A.1 = M := congrArg (fun s : ComposableArrows FinitePointed.{u} 0 ↦ s.obj 0)
      ((congrArg ((corollaProj N).app (op ⦋0⦌)) hA).symm.trans hx)
    by_cases hi : A.2 i = none
    · obtain ⟨y, e, -, he, he'⟩ := lift x A hA (some ⟨i, hi⟩)
      rw [leg_some] at he he'
      exact ⟨y, e, he, he'⟩
    · obtain ⟨hin, -, hn, -⟩ := (exists_inputPart A).choose_spec.choose_spec
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (mt (hn i).1 hi)
      obtain ⟨y, e, hy, he, he'⟩ := lift x A hA none
      obtain ⟨y₀, -, rfl⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback (inputIncl N)
        d).map ((evaluation _ _).obj (op ⦋0⦌))) (nerveVertex (exists_inputPart A).choose) y
          ((ComposableArrows.ext₀ rfl).trans hy.symm)
      obtain ⟨z, a, ha⟩ := hQ₀.1 _ _ (ρ _ j) (FinitePointed.isInert_ρ _ j) y₀ he.1.target
      have hae := (isInertEdge_iff (e := a)).2 ⟨_, _, _, FinitePointed.isInert_ρ _ j, ha⟩
      have h₁ := hi₀.2 _ hae
      have h₂ := h₀.2 _ hae
      rw [SSet.yonedaEquiv_symm_comp] at h₁ h₂
      obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct e (a.map (pullback.snd (inputIncl N) d))
      refine ⟨_, c, comp_ρ_eq hin hj ▸ isCocartesianLift_comp τ he ⟨ha.1, h₁.2⟩,
        comp_ρ_eq hin hj ▸ isCocartesianLift_comp (τ.map F) he'
          ⟨(ha.1.map_of_comp_eq rfl).map_of_comp_eq hF', h₂.2⟩⟩
  refine ⟨hF', (forall_isInertEdge_iff_forall_ρ hQ.1 hZ.1 hZ.2.1 hF').2 fun M i e he hi ↦ ?_⟩
  have : InnerFibration (q ≫ d ≫ corollaProj N) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨x, z, e, rfl⟩ : ∃ (x z : Q _⦋0⦌) (k : Edge x z), SSet.yonedaEquiv.symm k.edge = e :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
  have hr := (symm_edge_comp_eq_nerveEdge_iff _ _).1 he
  obtain ⟨y, a, ha, ha'⟩ := key M i x hr.source
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := ha.exists_invStruct ⟨hr, hi.2⟩
  have : IsIso (HomotopyCategory.homMk (k.map F)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map F⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact isInertEdge_iff (e := e.map F).2 ⟨_, _, _, FinitePointed.isInert_ρ M i,
    hr.map_of_comp_eq hF', (isCocartesianEdge_iff_of_compStruct (τ.map F) ha'.2).1
      (isCocartesianEdge_of_isIso_homMk _ _)⟩

end Sections

/-- Base change along a coCartesian fibration takes inner anodyne maps to categorical
equivalences. -/
private theorem exists_categoricalEquivalence_pullback {Q A B S : SSet.{u}} {d : Q ⟶ S}
    (hd : IsCocartesianFibration d) {v : A ⟶ B} (hv : SSet.innerAnodyneExtensions v) (f : B ⟶ S) :
    ∃ r : pullback (v ≫ f) d ⟶ pullback f d, categoricalEquivalences r ∧
      r ≫ pullback.snd f d = pullback.snd (v ≫ f) d := by
  have hf := (HigherAlgebra.Module.isFlat_of_isCartesianFibration hd).op
  let i := SSet.opFunctorCompOpFunctorIso.{u}
  have sq : IsPullback (i.app Q).inv d (SSet.opFunctor.map (SSet.opFunctor.map d)) (i.app S).inv :=
    IsPullback.of_horiz_isIso ⟨(i.inv.naturality d).symm⟩
  have : InnerFibration d :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge d).1 hd).1
  exact ⟨_, categoricalEquivalences_overPullback_of_innerAnodyne_of_isFlat d
    (mem_innerFibrations d) (hf.of_isPullback sq) (Over.homMk (U := Over.mk (v ≫ f))
      (V := Over.mk f) v) hv, pullback.lift_snd _ _ _⟩

/-! ### The restriction -/

/-- Let `d : Q ⟶ corollaNerve N` be a coCartesian fibration such that `d ≫ corollaProj N` is an
∞-operad, and let `q : Z ⟶ Q` be a fibration of ∞-operads. Let `Q_ε`, `Q_0` and `Q_src` be the base
changes of `Q` along the active edge, the inclusion of the families of inputs and the source of the
active edge. Restriction to `Q_ε` and `Q_0` is a trivial Kan fibration from the algebras over `Q` to
the pairs of a section over `Q_ε` and an algebra over `Q_0` that agree on `Q_src`. -/
theorem exists_trivialKanFibrations_corollaRestriction {N : FinitePointed.{u}}
    {Q Z : SSet.{u}} [Q.Quasicategory] [Z.Quasicategory]
    {d : Q ⟶ corollaNerve N} (hd : IsCocartesianFibration d)
    (hQ : IsInfinityOperad (d ≫ corollaProj N))
    {q : Z ⟶ Q} (hq : IsOperadFibration (q ≫ d ≫ corollaProj N) (d ≫ corollaProj N) q)
    (hZ : IsInfinityOperad (q ≫ d ≫ corollaProj N)) :
    let i_ε : pullback (activeEdge N) d ⟶ Q := pullback.snd (activeEdge N) d
    let i_0 : pullback (inputIncl N) d ⟶ Q := pullback.snd (inputIncl N) d
    let i_src : pullback (SSet.const (nerveVertex (sourceObj N))) d ⟶ Q :=
      pullback.snd (SSet.const (nerveVertex (sourceObj N))) d
    let j_ε : pullback (SSet.const (nerveVertex (sourceObj N))) d ⟶
        pullback (activeEdge N) d :=
      pullback.lift (pullback.fst _ _ ≫ stdSimplex.δ (1 : Fin 2)) (pullback.snd _ _)
        (by rw [Category.assoc, δ_one_activeEdge, pullback.condition])
    let j_0 : pullback (SSet.const (nerveVertex (sourceObj N))) d ⟶
        pullback (inputIncl N) d :=
      pullback.lift (pullback.fst _ _ ≫ SSet.const (nerveVertex (allInputsObj N)))
        (pullback.snd _ _) (by
          rw [Category.assoc, SSet.const_comp]
          exact pullback.condition)
    let Q_alg : (Q ⟶ Z) → Prop :=
      fun F ↦ IsOperadMap (d ≫ corollaProj N) (q ≫ d ≫ corollaProj N) F
    let Q0_alg : (pullback (inputIncl N) d ⟶ Z) → Prop :=
      fun F ↦ IsOperadMap (i_0 ≫ d ≫ corollaProj N) (q ≫ d ≫ corollaProj N) F
    let s_ε : overMappingSpace (Over.mk i_ε) (Over.mk q) ⟶
        overMappingSpace (Over.mk i_src) (Over.mk q) :=
      sectionSpaceRestrictTo q j_ε (pullback.lift_snd _ _ _)
    let s_0 : (mapsOverSubcomplex i_0 q Q0_alg : SSet.{u}) ⟶
        overMappingSpace (Over.mk i_src) (Over.mk q) :=
      (mapsOverSubcomplex i_0 q Q0_alg).ι ≫
        sectionSpaceRestrictTo q j_0 (pullback.lift_snd _ _ _)
    ∃ θ : (mapsOverSubcomplex (𝟙 Q) q Q_alg : SSet.{u}) ⟶ pullback s_ε s_0,
      θ ≫ pullback.fst s_ε s_0 ≫ pullback.fst _ _ =
        mapsOverInclusion (𝟙 Q) q Q_alg ≫ (pre i_ε).app Z ∧
      θ ≫ pullback.snd s_ε s_0 ≫ mapsOverInclusion i_0 q Q0_alg =
        mapsOverInclusion (𝟙 Q) q Q_alg ≫ (pre i_0).app Z ∧
      trivialKanFibrations θ := by
  intro i_ε i_0 i_src j_ε j_0 Q_alg Q0_alg s_ε s_0
  obtain ⟨K, i, j, v, po, hv, hi, hj⟩ := exists_gluing N
  obtain ⟨j', b', hj', hb', po'⟩ := isPushout_pullback po d hi hj (SSet.const_comp _ _)
    (a' := j_0) (i' := j_ε) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨r, hr, hr'⟩ := exists_categoricalEquivalence_pullback hd hv (nerveMap (shapeFunctor N))
  have : Mono v :=
    HigherToposTheory.anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hv)
  have : Mono (nerveMap (shapeFunctor N)) :=
    HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ shapeFunctor_injective
  have : Mono (r ≫ pullback.snd (nerveMap (shapeFunctor N)) d) := hr' ▸ inferInstance
  choose α hα using exists_legEquiv (N := N)
  obtain ⟨R, hR, hR'⟩ := exists_trivialKanFibrations_restriction_of_isInert
    (isInfinityOperad_corollaProj N).1 hd hQ hq hZ (IsPullback.of_hasPullback _ d) leg
    existsUnique_leg_comp exists_leg_comp_eq_id isInertEdge_leg α hα (fun _ _ ↦ Iff.rfl) r hr
    (hr'.trans (Category.comp_id _).symm)
  exact exists_trivialKanFibrations_pushout po' _ hj' hb'
    (fun F hF ↦ isOperadMap_section_iff hd hQ hZ hF) hR hR' (Category.comp_id _)
    (Category.comp_id _) (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)

end HigherAlgebra.Operad.Corolla
