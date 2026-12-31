module

public import HASpec.Ch04.S02.S02.I006

public section

open CategoryTheory Opposite SSet
open HASpec.Ch04S05S01
open scoped Simplicial

universe u

namespace HABook

/-- A nonempty lower set in a finite ordinal is the initial segment at its maximum. -/
private theorem lowerSet_eq_Iic {n : ℕ} {U : Set (Fin (n + 1))}
    (h : IsLowerSet U) (hne : U.Nonempty) : ∃ i, U = Set.Iic i := by
  obtain ⟨i, hi, hm⟩ := U.toFinite.exists_maximal hne
  refine ⟨i, Set.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ h hj hi⟩⟩
  exact le_of_not_gt fun hlt ↦ hlt.not_ge (hm hj hlt.le)

/-- Recover the common cut index in the original finite ordinal. -/
private theorem lcutFun_of_image {m n : ℕ} {α : ⦋m⦌ ⟶ ⦋n⦌}
    {i : ULift.{u} (Fin (n + 1))} {k : ULift.{u} (Fin (m + 1))}
    (h : (LMHom.toAssoc (lcutHom.{u} α)).toFinStar.toFun (some i) = some k) :
    lcutFun α i.down = some k.down := by
  change (lcutFun α i.down).map ULift.up = some k at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hj

private noncomputable def leftCut : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ LMOperad.{u} where
  obj n := γObj.{u} (AsSmall.down.obj n).unop.len 0
  map α := lcutHom.{u} (AsSmall.down.map α).unop
  map_id n := lcutHom_id.{u} (AsSmall.down.obj n).unop.len
  map_comp α β := lcutHom_comp.{u} (AsSmall.down.map β).unop (AsSmall.down.map α).unop

/-- Higher Algebra, Construction 4.2.2.6. Left cuts act by inverse image.
Their strict order in a nonempty fiber is proper inclusion, and the induced
map on nerves agrees with the left endpoint of γ. -/
theorem leftCutConstruction : HASpec.leftCutConstruction.{u} := by
  unfold HASpec.leftCutConstruction
  intro cut act
  refine ⟨fun n ↦ ⟨?_, ?_, ?_⟩, fun m n α ↦ ⟨?_, ?_⟩, leftCut, fun _ ↦ rfl, ?_, ?_⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact (Set.nonempty_Iic.ne_empty h.symm).elim
    · exact (Set.nonempty_Iic.ne_empty h).elim
    · exact congrArg some (ULift.ext (Set.Iic_injective h))
  · intro U
    constructor
    · rintro ⟨_ | i, rfl⟩
      · exact isLowerSet_empty
      · exact IsLowerSet.Iic _
    · intro h
      rcases U.eq_empty_or_nonempty with rfl | hne
      · exact ⟨none, rfl⟩
      obtain ⟨i, rfl⟩ := lowerSet_eq_Iic h hne
      exact ⟨some (ULift.up i), rfl⟩
  · intro i
    have hlast : Set.Iic (Fin.last n) = Set.univ := Set.Iic_top
    change i = ULift.up (Fin.last n) ↔ Set.Iic i.down = Set.univ
    constructor
    · rintro rfl
      exact hlast
    · intro h
      exact ULift.ext (Set.Iic_injective (h.trans hlast.symm))
  · rintro (_ | i)
    · rfl
    · change cut m ((lcutFun α i.down).map ULift.up) = _
      cases he : lcutFun α i.down with
      | none =>
        apply Set.ext
        intro r
        change False ↔ α.toOrderHom r ≤ i.down
        exact iff_of_false id (not_le_of_gt ((lcutFun_eq_none_iff _ _).1 he r))
      | some j =>
        have hj := (lcutFun_eq_some_iff _ _ _).1 he
        exact Set.ext fun r ↦
          ⟨fun hr ↦ (α.toOrderHom.monotone hr).trans hj.1, hj.2 r⟩
  · intro i j k hi hj
    change (i.down < j.down ∧ ∃ r, lcutFun α i.down = some r ∧ lcutFun α j.down = some r) ↔
      Set.Iic i.down ⊂ Set.Iic j.down
    rw [Set.Iic_ssubset_Iic]
    exact ⟨And.left, fun h ↦ ⟨h, k.down, lcutFun_of_image hi, lcutFun_of_image hj⟩⟩
  · intro m n α
    change 𝟙 _ ≫ lcutHom.{u} α ≫ 𝟙 _ = lcutHom.{u} α
    rw [Category.id_comp, Category.comp_id]
  · ext n x
    refine ComposableArrows.ext (fun k ↦ rfl) (fun k hk ↦ ?_)
    exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

end HABook
