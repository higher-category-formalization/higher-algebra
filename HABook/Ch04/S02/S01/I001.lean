module

public import HASpec.Ch04.S02.S01.I001
import HigherAlgebra.ColoredOperad.Associative

open HigherAlgebra.ColoredOperad

universe u

private abbrev IsOrder {I : Type u} (r : I → I → Prop) : Prop :=
  (∀ a, r a a) ∧
  (∀ a b c, r a b → r b c → r a c) ∧
  (∀ a b, r a b → r b a → a = b) ∧
  (∀ a b, r a b ∨ r b a)

private abbrev Order (I : Type u) : Type u := { r : I → I → Prop // IsOrder r }

@[instance_reducible]
private noncomputable def toLinearOrder {I : Type u} (r : Order I) : LinearOrder I where
  le := r.1
  le_refl := r.2.1
  le_trans := r.2.2.1
  le_antisymm := r.2.2.2.1
  le_total := r.2.2.2.2
  toDecidableLE := Classical.decRel _

private theorem toLinearOrder_injective {I : Type u} :
    Function.Injective (toLinearOrder (I := I)) := by
  intro r s h
  exact Subtype.ext (congrArg (fun o : LinearOrder I ↦ o.le) h)

private theorem singletonOrder_eq (r : Order PUnit.{u + 1}) :
    toLinearOrder r = associative.one PUnit.unit := by
  apply LinearOrder.ext_lt
  rintro ⟨⟩ ⟨⟩
  exact ⟨fun h ↦ (@lt_irrefl _ (toLinearOrder r).toPreorder _ h).elim,
    fun h ↦ (@lt_irrefl _ (associative.one PUnit.unit).toPreorder _ h).elim⟩

/-- Express the bundled lexicographic comparison in the relation form used by the specification. -/
private theorem substitution_le {I J : Type u} {F : J → Type u}
    (e : (Σ j, F j) ≃ I) (φ : ∀ j, Order (F j)) (ψ : Order J)
    (j k : J) (a : F j) (b : F k)
    (hlt : (substitutionOrder e (fun l ↦ toLinearOrder (φ l)) (toLinearOrder ψ)).lt
        (e ⟨k, b⟩) (e ⟨j, a⟩) ↔
      (toLinearOrder ψ).lt k j ∨
        ∃ h : k = j, (toLinearOrder (φ j)).lt (h ▸ b) a) :
    (substitutionOrder e (fun l ↦ toLinearOrder (φ l)) (toLinearOrder ψ)).le
        (e ⟨j, a⟩) (e ⟨k, b⟩) ↔
      ψ.1 j k ∧ ∀ h : j = k, (φ k).1 (h ▸ a) b := by
  let _ := substitutionOrder e (fun l ↦ toLinearOrder (φ l)) (toLinearOrder ψ)
  change e ⟨j, a⟩ ≤ e ⟨k, b⟩ ↔ _
  rw [← not_lt, hlt, not_or]
  by_cases h : j = k
  · subst k
    let _ := toLinearOrder (φ j)
    have hin : ¬ (toLinearOrder (φ j)).lt b a ↔ (φ j).1 a b := not_lt
    constructor
    · intro hab
      exact ⟨ψ.2.1 j, fun _ ↦ hin.mp (fun hba ↦ hab.2 ⟨rfl, hba⟩)⟩
    · intro hab
      exact ⟨@lt_irrefl _ (toLinearOrder ψ).toPreorder j,
        fun ⟨_, hba⟩ ↦ hin.mpr (hab.2 rfl) hba⟩
  · let _ := toLinearOrder ψ
    have hout : ¬ (toLinearOrder ψ).lt k j ↔ ψ.1 j k := not_lt
    simp [h, Ne.symm h, hout]

private theorem linearOrder_eq_of_le_iff {I : Type u} {r s : LinearOrder I}
    (h : ∀ a b, r.le a b ↔ s.le a b) : r = s := by
  apply LinearOrder.ext_lt
  intro a b
  rw [@lt_iff_le_not_ge _ r.toPreorder, @lt_iff_le_not_ge _ s.toPreorder, h a b, h b a]

namespace HABook

/-- Higher Algebra, Definition 4.2.1.1 (pp. 504–505) and its ordered-operation comparisons. -/
public theorem leftModuleColoredOperad : HASpec.leftModuleColoredOperad.{u} := by
  unfold HASpec.leftModuleColoredOperad
  intro IsLinOrd LinOrd assocMul assocOne assocComp LMColor colA colM lmMul lmOne lmComp
    IsColoredOperad
  have comp_toLinearOrder {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinOrd (F j)) (ψ : LinOrd J) :
      toLinearOrder (assocComp e (X := fun _ ↦ ⟨⟩) (W := fun _ _ ↦ ⟨⟩)
        (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩) (fun _ _ ↦ rfl) φ ψ) =
        substitutionOrder e (fun j ↦ toLinearOrder (φ j)) (toLinearOrder ψ) := by
    apply linearOrder_eq_of_le_iff
    intro i i'
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨k, b⟩, rfl⟩ := e.surjective i'
    refine Iff.trans ?_ (substitution_le e φ ψ j k a b
      (substitutionOrder_lt_iff e (fun l ↦ toLinearOrder (φ l)) (toLinearOrder ψ) k j b a)).symm
    change
      (ψ.1 (e.symm (e ⟨j, a⟩)).1 (e.symm (e ⟨k, b⟩)).1 ∧
        ∀ h : (e.symm (e ⟨j, a⟩)).1 = (e.symm (e ⟨k, b⟩)).1,
          (φ (e.symm (e ⟨k, b⟩)).1).1 (h ▸ (e.symm (e ⟨j, a⟩)).2) (e.symm (e ⟨k, b⟩)).2) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  -- Transport the mounted associative laws along the injective bundling of orders.
  have assoc_laws : IsColoredOperad PUnit.{u + 1} assocMul assocOne assocComp := by
    refine ⟨?_, ?_, ?_⟩
    · intro I _ X Y φ
      apply toLinearOrder_injective
      simp only [comp_toLinearOrder, singletonOrder_eq]
      exact associative.comp_one (X := fun _ ↦ PUnit.unit) (Y := PUnit.unit) (toLinearOrder φ)
    · intro I _ X Y φ
      apply toLinearOrder_injective
      simp only [comp_toLinearOrder, singletonOrder_eq]
      exact associative.one_comp (X := fun _ ↦ PUnit.unit) (Y := PUnit.unit) (toLinearOrder φ)
    · intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
      apply toLinearOrder_injective
      simp only [comp_toLinearOrder]
      exact associative.assoc g f h r hr (W := fun _ ↦ PUnit.unit) (X := fun _ ↦ PUnit.unit)
        (Y := fun _ ↦ PUnit.unit) (Z := PUnit.unit)
        (fun j ↦ toLinearOrder (φ j)) (fun k ↦ toLinearOrder (ψ k)) (toLinearOrder χ)
  refine ⟨?_, ?_, ?_, ?_, assoc_laws, ?_, ?_, ?_⟩
  -- The color and maximality conditions are propositions on top of the same ordered operations.
  · obtain ⟨comp_one, one_comp, assoc⟩ := assoc_laws
    refine ⟨?_, ?_, ?_⟩
    · intro I _ X Y φ
      apply Subtype.ext
      exact comp_one (X := fun _ ↦ PUnit.unit) (Y := PUnit.unit) φ.1
    · intro I _ X Y φ
      apply Subtype.ext
      exact one_comp (X := fun _ ↦ PUnit.unit) (Y := PUnit.unit) φ.1
    · intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
      apply Subtype.ext
      exact assoc g f h r hr (W := fun _ ↦ PUnit.unit) (X := fun _ ↦ PUnit.unit)
        (Y := fun _ ↦ PUnit.unit) (Z := PUnit.unit) (fun j ↦ (φ j).1) (fun k ↦ (ψ k).1) χ.1
  · rintro I _ X ⟨i, hi⟩
    exact ⟨fun φ ↦ Bool.noConfusion (congrArg ULift.down (hi.symm.trans (φ.2.1 rfl i)))⟩
  · exact ⟨fun φ ↦ (φ.2.2 rfl).elim (fun i _ ↦ i.elim)⟩
  · let ord : LinOrd (ULift.{u} Bool) :=
      ⟨fun x y ↦ x.down ≤ y.down,
        ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans, fun _ _ h h' ↦ ULift.ext (le_antisymm h h'),
          fun _ _ ↦ le_total _ _⟩⟩
    let binary : lmMul (ULift.{u} Bool) (fun b ↦ b) colM :=
      ⟨ord, ⟨fun h ↦ Bool.noConfusion (congrArg ULift.down h), fun _ ↦
        ⟨colM, rfl, fun ⟨b⟩ hb ↦ by cases b <;> first | rfl | exact (hb rfl).elim,
          fun ⟨b⟩ ↦ by change b ≤ true; cases b <;> decide⟩⟩⟩
    refine ⟨binary, trivial, fun φ _ ↦ ?_⟩
    obtain ⟨m, hm, _, hmax⟩ := φ.2.2 rfl
    change m = colM at hm
    subst m
    have hnot : ¬ φ.1.1 colM colA := by
      intro h
      exact Bool.noConfusion (congrArg ULift.down (φ.1.2.2.2.1 _ _ h (hmax _)))
    apply Subtype.ext
    apply Subtype.ext
    funext x y
    apply propext
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · exact iff_of_true (φ.1.2.1 _) (by decide)
    · exact iff_of_true (hmax _) (by decide)
    · exact iff_of_false hnot (by decide)
    · exact iff_of_true (φ.1.2.1 _) (by decide)
  · intro I _
    refine ⟨Subtype.val_injective, fun r ↦ ?_⟩
    exact ⟨⟨r, ⟨fun _ _ ↦ rfl, fun h ↦ Bool.noConfusion (congrArg ULift.down h)⟩⟩, rfl⟩
  · intro X
    rfl
  · intros
    rfl

end HABook
