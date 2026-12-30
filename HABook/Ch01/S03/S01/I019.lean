module

public import HASpec.Ch01.S03.S01.I019
import HigherAlgebra.DGCategory.ModelStructure

public section

open CategoryTheory HomotopicalAlgebra HigherAlgebra

universe u

namespace HABook

/-- Higher Algebra, Proposition 1.3.1.19. The category of differential graded categories has a
combinatorial model structure, and its weak equivalences and fibrations determine it. -/
theorem dgCategoryModelStructure : HASpec.dgCategoryModelStructure.{u} := by
  intro k _ Data IsDG DG Ob Map comp one Fun Hty IsInv IsW IsF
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
  have h₀ : (ComplexShape.down ℤ).Rel 0 (-1) := by simp
  have hHty {K : ChainComplex (ModuleCat.{u} k) ℤ} (x : K.X 0) :
      (∃ z, K.d 1 0 z = x) ↔ IsBoundary x := (isBoundary_iff (by simp) x).symm
  have hW {C D : DG} (F : C ⟶ D) : IsW F ↔ DGCat.quasiEquivalences k (Φ.map F) := by
    refine ⟨fun h => ⟨h.2.2.2, fun Y => ?_⟩, fun h => ⟨fun X Y f g hf hg hfg => ?_,
      fun X Y g hg => ?_, fun Y => ?_, h.1⟩⟩
    · obtain ⟨X, f, hf⟩ := h.2.2.1 Y
      exact ⟨X, f, (hInv f).1 hf⟩
    · refine (hHty _).2 (((quasiIso_iff_isBoundary _).1 (h.1 X Y)).1 0 (f - g)
        (((isCycle_iff h₀ f).2 hf).sub ((isCycle_iff h₀ g).2 hg)) ?_)
      rw [map_sub]
      exact (hHty _).1 hfg
    · obtain ⟨f, hf, hfg⟩ := ((quasiIso_iff_isBoundary _).1 (h.1 X Y)).2 0 g
        ((isCycle_iff h₀ g).2 hg)
      exact ⟨f, hf _, (hHty _).2 hfg⟩
    · obtain ⟨X, f, hf⟩ := h.2 Y
      exact ⟨X, f, (hInv f).2 hf⟩
  have hF {C D : DG} (F : C ⟶ D) : IsF F ↔ DGCat.fibrations k (Φ.map F) := by
    have h {X Y : Ob C} (a : (Map C X Y).X 0) (b : (Map D (F.1.1 X) (F.1.1 Y)).X 0) :=
      hHty ((F.1.2 X Y).f 0 a - b)
    refine ⟨fun hF => (DGFunctor.isFibration_iff_exists_isBoundary (Φ.map F)).2
      ⟨hF.2, fun X Y b hb => ?_⟩, fun hF => ⟨fun X Y b hb => ?_, hF.1⟩⟩
    · obtain ⟨Y', a, b', ha, hab, hb'⟩ := hF.1 X Y b ((hInv b).2 hb)
      exact ⟨Y', a, b', (hInv a).1 ha, (h a b').1 hab, hb'⟩
    · obtain ⟨Y', a, b', ha, hab, hb'⟩ :=
        ((DGFunctor.isFibration_iff_exists_isBoundary (Φ.map F)).1 hF).2 X Y b ((hInv b).1 hb)
      exact ⟨Y', a, b', (hInv a).2 ha, (h a b').2 hab, hb'⟩
  exact (DGCat.exists_modelCategory_of_isEquivalence Φ).imp fun M h =>
    ⟨⟨fun C D F => (h.1.1 F).trans (hW F).symm, fun C D F => (h.1.2.1 F).trans (hF F).symm,
      h.1.2.2⟩, fun M' h' =>
        h.2 M' ⟨fun C D F => (h'.1 F).trans (hW F), fun C D F => (h'.2 F).trans (hF F)⟩⟩

end HABook
