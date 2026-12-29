module

public import HASpec.Ch01.S03.S01.I020
import HigherAlgebra.DGCategory.Nerve.RightQuillen

public section

open CategoryTheory HomotopicalAlgebra HigherAlgebra

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.3.1.20. The differential graded nerve is a right Quillen functor
from differential graded categories to simplicial sets with the Joyal model structure. -/
theorem dgNerveRightQuillen : HASpec.dgNerveRightQuillen.{u} := by
  intro k _ IsSub Fam Eqn op Data IsDG DG Ob Map comp one Fun Hty IsInv IsW IsF
  let _ : Category.{u} DG :=
    { Hom := Fun
      id := fun _ => ⟨⟨fun X => X, fun _ _ => 𝟙 _⟩, fun _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
      comp := fun F G => ⟨⟨fun X => G.1.1 (F.1.1 X), fun X Y => F.1.2 X Y ≫ G.1.2 _ _⟩,
        fun X => (congrArg _ (F.2.1 X)).trans (G.2.1 _),
        fun X Y Z p q n h f g =>
          (congrArg _ (F.2.2 X Y Z p q n h f g)).trans (G.2.2 _ _ _ p q n h _ _)⟩
      id_comp := fun _ => Subtype.ext
        (Sigma.ext rfl (heq_of_eq (funext₂ fun _ _ => Category.id_comp _)))
      comp_id := fun _ => Subtype.ext
        (Sigma.ext rfl (heq_of_eq (funext₂ fun _ _ => Category.comp_id _)))
      assoc := fun _ _ _ => Subtype.ext
        (Sigma.ext rfl (heq_of_eq (funext₂ fun _ _ => Category.assoc _ _ _))) }
  let Φ : DG ⥤ DGCat.{u, u} k :=
    { obj := fun C => ⟨Ob C, Map C, fun h => C.1.2.2.1 _ _ _ h, one C, C.2.1 _ _ _ _ _ _,
        (C.2.2.1 _ _ _).1, (C.2.2.1 _ _ _).2, C.2.2.2 _ _ _ _ _ _ _ _ _ _⟩
      map := fun F => ⟨F.1.1, F.1.2, F.2.1, fun h g f => F.2.2 _ _ _ _ _ _ h f g⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hΦ : Φ.FullyFaithful :=
    { preimage := fun F =>
        ⟨⟨DGFunctor.obj F, DGFunctor.map F⟩, DGFunctor.map_one F,
          fun _ _ _ _ _ _ h f g => DGFunctor.map_comp F h g f⟩ }
  have := hΦ.full
  have := hΦ.faithful
  have : Φ.EssSurj := ⟨fun D => ⟨⟨⟨D.carrier, D.str.Map, fun _ _ _ _ _ _ h => D.str.comp h,
    D.str.one⟩, fun _ _ _ _ _ _ h g f => D.str.leibniz h g f,
    fun _ _ _ => ⟨D.str.comp_one, D.str.one_comp⟩,
    fun _ _ _ _ _ _ _ _ _ _ hrq hqp ha hb f g h => D.str.assoc hrq hqp ha hb f g h⟩,
      ⟨Iso.refl _⟩⟩⟩
  have : Φ.IsEquivalence := {}
  have hInv {C : DG} {X Y : Ob C} (f : (Map C X Y).X 0) :
      IsInv f ↔ DGCategory.IsHomotopyEquivalence (D := (Φ.obj C).str) f :=
    (DGCategory.isHomotopyEquivalence_iff (D := (Φ.obj C).str) f).symm
  have hHty {K : ChainComplex (ModuleCat.{u} k) ℤ} (x : K.X 0) :
      (∃ z, K.d 1 0 z = x) ↔ IsBoundary x := (isBoundary_iff (by simp) x).symm
  have hW {C D : DG} (F : C ⟶ D) (h : IsW F) : DGCat.quasiEquivalences k (Φ.map F) := by
    obtain ⟨-, -, h, h'⟩ := h
    refine ⟨h', fun Y => ?_⟩
    obtain ⟨X, f, hf⟩ := h Y
    exact ⟨X, f, (hInv f).1 hf⟩
  have hF {C D : DG} (F : C ⟶ D) (h : IsF F) : DGCat.fibrations k (Φ.map F) := by
    refine (DGFunctor.isFibration_iff_exists_isBoundary (Φ.map F)).2 ⟨h.2, fun X Y b hb => ?_⟩
    obtain ⟨Y', a, b', ha, hab, hb'⟩ := h.1 X Y b ((hInv (C := D) (X := F.1.1 X) (Y := Y) b).2 hb)
    exact ⟨Y', a, b', (hInv a).1 ha, (hHty ((F.1.2 X Y').f 0 a - b')).1 hab, hb'⟩
  have h := DGCat.nerveFunctor_isRightQuillen k
  have := h.1
  refine ⟨Φ ⋙ DGCat.nerveFunctor k, fun C n => Equiv.refl _, fun C m n α s => rfl,
    fun C D F n s => rfl, inferInstance, fun C D F h' => h.2.1 _ (hF F h'),
    fun C D F h' h'' => h.2.2 _ (hF F h') (hW F h'')⟩

end HABook
