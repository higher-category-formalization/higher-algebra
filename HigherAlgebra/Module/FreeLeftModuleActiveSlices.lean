module

public import HigherAlgebra.Module.LeftModuleFactorization
public import HigherAlgebra.FinitePointed.Active
public import HigherAlgebra.FinitePointed.InverseImageMaps
public import Mathlib.CategoryTheory.Widesubcategory
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
-- Reuse the binary operation and its inert projections.
import all HigherAlgebra.Module.AbsoluteColimits
import all HigherAlgebra.Module.LeftModuleFactorization

/-!
# Active slices for free left modules (HA 4.2.4.2, p. 530)

The printed preimage interchanges the two markings. Following the
[active-arrow correction](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3710#issuecomment-8275099288),
we require the preimage of the target marking to equal the source marking.
Only the maps between slice objects have this extra requirement.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherAlgebra.LeftModuleOperators

/-- Active arrows of LM. -/
@[expose] def active : MorphismProperty LeftModuleOperators.{u} :=
  fun _ _ f ↦ FinitePointed.IsActive (projection.map f)

instance : active.{u}.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g := FinitePointed.active_comp _ _ _ (projection.map f) (projection.map g)

/-- Active arrows of LM₀, viewing both markings as sets of nonbasepoints. -/
@[expose] def active₀ : MorphismProperty LeftModuleOperators.{u} :=
  fun X Y f ↦ active f ∧ (projection.map f).toFun ⁻¹' (some '' Y.2) = some '' X.2

instance : active₀.{u}.IsMultiplicative where
  id_mem _ := ⟨rfl, rfl⟩
  comp_mem {X Y Z} f g hf hg := by
    refine ⟨active.comp_mem f g hf.1 hg.1, ?_⟩
    change (projection.map f).toFun ⁻¹' ((projection.map g).toFun ⁻¹' (some '' Z.2)) = _
    exact (congrArg (Set.preimage (projection.map f).toFun) hg.2).trans hf.2

/-- Inclusion of active LM₀ into active LM. -/
@[expose] def activeInclusion : WideSubcategory active₀.{u} ⥤ WideSubcategory active.{u} where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, f.property.1⟩

/-- The active comma category over a color of LM. -/
abbrev FreeModuleSlice (X : LeftModuleOperators.{u}) :=
  CostructuredArrow activeInclusion (⟨X⟩ : WideSubcategory active)

variable {X Y : LeftModuleOperators.{u}}

/-- An active operation defines a slice object, even when it does not belong to LM₀. -/
@[expose] def sliceObject (f : X ⟶ Y) (hf : active f) : FreeModuleSlice Y :=
  CostructuredArrow.mk (Y := (⟨X⟩ : WideSubcategory active₀)) ⟨f, hf⟩

private noncomputable def terminalOfFactorization (f : X ⟶ Y) (hf : active f)
    (factor : ∀ {Z : LeftModuleOperators.{u}} (g : Z ⟶ Y), active g →
      ∃! d : Z ⟶ X, active₀ d ∧ d ≫ f = g) :
    IsTerminal (sliceObject f hf) := by
  have h (A : FreeModuleSlice Y) := factor A.hom.hom A.hom.property
  refine IsTerminal.ofUniqueHom (fun A ↦ CostructuredArrow.homMk
    ⟨(h A).choose, (h A).choose_spec.1.1⟩ (WideSubcategory.hom_ext _ (h A).choose_spec.1.2)) ?_
  intro A k
  refine CostructuredArrow.hom_ext _ _ (WideSubcategory.hom_ext _
    ((h A).choose_spec.2 k.left.hom ⟨k.left.property, ?_⟩))
  exact congrArg (fun t ↦ t.hom) (CostructuredArrow.w k)

/-- An active operation over the algebra color has no module inputs. -/
theorem marking_eq_empty (g : X ⟶ algebraColor) (hg : active g) : X.2 = ∅ := by
  obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists _ _ (projection.map g)).1 hg
  exact Set.eq_empty_of_forall_notMem fun i hi ↦
    ((isOperation_iff g.1).1 g.2).1 i hi _ (ha i)

/-- The identity of the algebra color is terminal in the active comma slice. -/
noncomputable def algebraIdentityTerminal :
    IsTerminal (sliceObject (𝟙 algebraColor.{u}) (active.id_mem _)) := by
  apply terminalOfFactorization
  intro Z g hg
  refine ⟨g, ⟨⟨hg, ?_⟩, Category.comp_id _⟩, fun d hd ↦ (Category.comp_id d).symm.trans hd.2⟩
  change (projection.map g).toFun ⁻¹' (some '' ∅) = some '' Z.2
  rw [marking_eq_empty g hg, Set.image_empty, Set.image_empty, Set.preimage_empty]
  rfl

private theorem toPoint (g : X ⟶ moduleColor) (hg : active g) (i) :
    (projection.map g).toFun (some i) = some point := by
  obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists _ _ (projection.map g)).1 hg
  exact (ha i).trans (congrArg some (eq_zero _))

/-- The unique marked input is last in the order of the operation, irrespective of its label. -/
theorem markedLast (g : X ⟶ moduleColor) (hg : active g) :
    ∃ i, X.2 = {i} ∧ ∀ x, FiberOrderedOperators.Hom.rel g.1 x i := by
  obtain ⟨i, hi, _, hu, hl⟩ := exists_mem_fiber g
  exact ⟨i, Set.ext fun j ↦ ⟨fun hj ↦ hu j hj (toPoint g hg j),
    fun e ↦ (show j = i from e).symm ▸ hi⟩, fun x ↦ hl x (toPoint g hg x)⟩

/-- The binary operation with the algebra input before the module input. -/
noncomputable def binaryAction : actionObject.{u} ⟶ moduleColor :=
  exists_binaryAction.choose

theorem binaryAction_active : active binaryAction.{u} :=
  (FinitePointed.active_iff_exists _ _ (projection.map binaryAction)).2
    ⟨fun _ ↦ point, exists_binaryAction.choose_spec⟩

private theorem actionDiagram :
    ∃ (l : actionObject.{u} ⟶ algebraColor) (r : actionObject ⟶ moduleColor),
      IsActionDiagram l r binaryAction := by
  obtain ⟨l, r, hl, hr, _, _⟩ := exists_actionProjections.{u}
  refine ⟨l, r, ?_, ?_, ?_, ?_, exists_binaryAction.choose_spec⟩ <;>
    first | rw [hl]; rfl | rw [hr]; rfl

private theorem wide_iff (d : X ⟶ actionObject) (hd : active d) :
    active₀ d ↔ ∀ i, (projection.map d).toFun (some i) = some second ↔ i ∈ X.2 := by
  have h (i) : some i ∈ (projection.map d).toFun ⁻¹' (some '' actionObject.2) ↔
      (projection.map d).toFun (some i) = some second := by
    exact ⟨fun ⟨j, hj, he⟩ ↦ he.symm.trans (congrArg some (show j = second from hj)),
      fun he ↦ ⟨second, rfl, he.symm⟩⟩
  have k (i) : some i ∈ some '' X.2 ↔ i ∈ X.2 :=
    ⟨fun ⟨_, hj, he⟩ ↦ Option.some.inj he ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  refine ⟨fun e i ↦ (h i).symm.trans ((Set.ext_iff.mp e.2 _).trans (k i)),
    fun e ↦ ⟨hd, Set.ext ?_⟩⟩
  rintro (_ | i)
  · exact iff_of_false (fun ⟨_, _, he⟩ ↦ Option.some_ne_none _ (he.trans
      (projection.map d).map_point)) (fun ⟨_, _, he⟩ ↦ Option.some_ne_none _ he)
  · exact (h i).trans ((e i).trans (k i).symm)

/-- The two fibers of a wide map to the action are exactly the algebra and module inputs. -/
theorem actionInputs (d : X ⟶ actionObject) (hd : active₀ d) (i) :
    ((projection.map d).toFun (some i) = some first ↔ i ∉ X.2) ∧
    ((projection.map d).toFun (some i) = some second ↔ i ∈ X.2) := by
  have h := (wide_iff d hd.1).1 hd i
  obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists _ _ (projection.map d)).1 hd.1
  refine ⟨⟨fun e hi ↦ zero_ne_one (Option.some.inj (e.symm.trans (h.2 hi))), fun hi ↦ ?_⟩, h⟩
  exact (ha i).trans (congrArg some ((eq_zero_or_one (a i)).resolve_right fun e ↦
    hi (h.1 ((ha i).trans (congrArg some e)))))

/-- On each of the two fibers the factor carries the original order. -/
theorem actionOrder (d : X ⟶ actionObject) {i j k}
    (hi : (projection.map d).toFun (some i) = some k)
    (hj : (projection.map d).toFun (some j) = some k) :
    FiberOrderedOperators.Hom.rel d.1 i j ↔
      FiberOrderedOperators.Hom.rel (d ≫ binaryAction).1 i j := by
  refine Iff.trans ?_ (rel_comp d binaryAction i j).symm
  refine ⟨fun h ↦ ⟨k, k, hi, hj, ?_, fun _ ↦ h⟩, ?_⟩
  · exact (FiberOrderedOperators.Hom.isFiberwiseOrder_rel binaryAction.1).2.1 _ _
      (toPoint binaryAction binaryAction_active k)
  · rintro ⟨a, b, ha, hb, _, h⟩
    exact h (Option.some.inj (ha.symm.trans (hi.trans (hj.symm.trans hb))))

private theorem factor_ext {d e : X ⟶ actionObject} (hd : active₀ d) (he : active₀ e)
    (w : d ≫ binaryAction = e ≫ binaryAction) : d = e := by
  have same (i) : (projection.map d).toFun (some i) = (projection.map e).toFun (some i) := by
    by_cases h : i ∈ X.2
    · exact ((actionInputs d hd i).2.2 h).trans ((actionInputs e he i).2.2 h).symm
    · exact ((actionInputs d hd i).1.2 h).trans ((actionInputs e he i).1.2 h).symm
  refine hom_ext_rel (Pointed.Hom.ext (funext ?_)) fun i j ↦ ?_
  · rintro (_ | i)
    · exact (projection.map d).map_point.trans (projection.map e).map_point.symm
    · exact same i
  · constructor
    · intro h
      obtain ⟨k, hi, hj⟩ := (FiberOrderedOperators.Hom.isFiberwiseOrder_rel d.1).1 i j h
      apply (actionOrder e ((same i).symm.trans hi) ((same j).symm.trans hj)).2
      rw [← w]
      exact (actionOrder d hi hj).1 h
    · intro h
      obtain ⟨k, hi, hj⟩ := (FiberOrderedOperators.Hom.isFiberwiseOrder_rel e.1).1 i j h
      apply (actionOrder d ((same i).trans hi) ((same j).trans hj)).2
      rw [w]
      exact (actionOrder e hi hj).1 h

/-- Split off the last, marked input. The initial segment may be empty. -/
theorem existsUnique_actionFactor (g : X ⟶ moduleColor) (hg : active g) :
    ∃! d : X ⟶ actionObject, active₀ d ∧ d ≫ binaryAction = g := by
  obtain ⟨m, hm, last⟩ := markedLast g hg
  obtain ⟨l, r, h⟩ := actionDiagram.{u}
  obtain ⟨d, w, _, right⟩ := exists_factorization h g X.2ᶜ
    (fun i hi ↦ ⟨hi, toPoint g hg i⟩) fun i _ j hj _ ↦ by
      have hj' : j ∈ X.2 := not_not.mp hj
      rw [hm] at hj'
      obtain rfl : j = m := hj'
      exact last i
  have ad : active d := by
    have a : FinitePointed.IsActive (projection.map (d ≫ binaryAction)) := w.symm ▸ hg
    change (projection.map d).toFun ⁻¹' ((projection.map binaryAction).toFun ⁻¹' {none}) =
      {none} at a
    exact (congrArg (Set.preimage (projection.map d).toFun)
      (show (projection.map binaryAction).toFun ⁻¹' {none} = {none} from
        binaryAction_active)).symm.trans a
  have hd : active₀ d := by
    apply (wide_iff d ad).2
    intro i
    refine ⟨fun hi ↦ not_not.mp (((right i).1 ?_).1), fun hi ↦ ?_⟩
    · exact (congrArg (projection.map r).toFun hi).trans h.right_one
    · obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists _ _ (projection.map d)).1 ad
      exact (ha i).trans (congrArg some (((isOperation_iff d.1).1 d.2).1 i hi _ (ha i)))
  exact ⟨d, ⟨hd, w⟩, fun _ he ↦ factor_ext he.1 hd (he.2.trans w.symm)⟩

private theorem binaryOrder (g : actionObject.{u} ⟶ moduleColor) (hg : active g) (i j) :
    FiberOrderedOperators.Hom.rel g.1 i j ↔ i = first ∨ j = second := by
  obtain ⟨m, hm, last⟩ := markedLast g hg
  have e : second = m := Set.ext_iff.mp hm second |>.mp rfl
  subst m
  obtain rfl | rfl := eq_zero_or_one j
  · refine ⟨fun h ↦ .inl ((FiberOrderedOperators.Hom.isFiberwiseOrder_rel g.1).2.2.2.1
      _ _ h ?_), fun h ↦ ?_⟩
    · obtain rfl | rfl := eq_zero_or_one i
      · exact h
      · exact last first
    · obtain rfl := h.resolve_right zero_ne_one
      exact (FiberOrderedOperators.Hom.isFiberwiseOrder_rel g.1).2.1 _ _ (toPoint g hg _)
  · exact iff_of_true (last i) (.inr rfl)

/-- There is only one active operation with these two inputs and module output. -/
theorem eq_binaryAction (g : actionObject.{u} ⟶ moduleColor) (hg : active g) :
    g = binaryAction := by
  refine hom_ext_rel (Pointed.Hom.ext (funext ?_)) fun i j ↦
    (binaryOrder g hg i j).trans (binaryOrder binaryAction binaryAction_active i j).symm
  rintro (_ | i)
  · exact (projection.map g).map_point.trans (projection.map binaryAction).map_point.symm
  · exact (toPoint g hg i).trans (toPoint binaryAction binaryAction_active i).symm

/-- The action itself is a slice object, but does not preserve the algebra input's color. -/
theorem binaryAction_not_active₀ : ¬ active₀ binaryAction.{u} := by
  intro h
  have he := Set.ext_iff.mp h.2 (some first)
  obtain ⟨j, hj, e⟩ := he.mp ⟨point, trivial, (toPoint binaryAction binaryAction_active first).symm⟩
  exact zero_ne_one ((Option.some.inj e).symm.trans (show j = second from hj))

/-- The binary action is terminal over the module color. -/
noncomputable def binaryActionTerminal :
    IsTerminal (sliceObject binaryAction.{u} binaryAction_active) :=
  terminalOfFactorization _ _ existsUnique_actionFactor

open LeanFormalizations.Quasicategories

/-- HA 4.2.4.2, algebra color. -/
theorem isFinal_algebraIdentity :
    IsFinal (nerve (FreeModuleSlice algebraColor.{u}))
      (nerveEquiv.symm (sliceObject (𝟙 algebraColor) (active.id_mem _))) :=
  (HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨algebraIdentityTerminal⟩

/-- HA 4.2.4.2, module color. -/
theorem isFinal_binaryAction :
    IsFinal (nerve (FreeModuleSlice moduleColor.{u}))
      (nerveEquiv.symm (sliceObject binaryAction binaryAction_active)) :=
  (HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨binaryActionTerminal⟩

end HigherAlgebra.LeftModuleOperators
