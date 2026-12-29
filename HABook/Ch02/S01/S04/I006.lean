module

public import HASpec.Ch02.S01.S04.I006
import HigherAlgebra.MarkedSimplicialSet.NaturalMarking
import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Operad.PreoperadModel
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

/-- The simplicial set `X` over `N(Fin∗)` with its inert edges marked. -/
private def natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | IsInertEdge p e}) p, by
    rintro _ (h | ⟨x, rfl⟩)
    · exact h.1
    · exact SSet.const_comp x p ▸ const_mem_inertEdges _⟩

/-- For an inner fibration no other edge of `natural X p` is marked. -/
private theorem marked_natural {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) [X.Quasicategory] :
    (natural X p).obj.left.marked = {e | IsInertEdge p e} :=
  have : InnerFibration (natural X p).obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  (natural X p).marked_eq_cocartesian rfl

private theorem isMarkedOperad_natural {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (h : IsInfinityOperad p) : IsMarkedOperad (natural X p) :=
  ⟨inferInstanceAs X.Quasicategory, h, marked_natural p⟩

/-- A marked ∞-operad is determined by its map to `N(Fin∗)`. -/
private theorem natural_eq {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    natural Z.obj.left.obj Z.obj.hom.hom = Z := by
  obtain ⟨_, -, hm⟩ := hZ
  have h := (marked_natural Z.obj.hom.hom).trans hm.symm
  obtain ⟨⟨⟨X, m, hc⟩, ⟨⟨⟩⟩, ⟨p, hp⟩⟩, hZ⟩ := Z
  have key : ∀ m' hc' hp' hZ', (natural X p).obj.left.marked = m' →
      natural X p = ⟨⟨⟨X, m', hc'⟩, ⟨⟨⟩⟩, ⟨p, hp'⟩⟩, hZ'⟩ := by
    rintro _ _ _ _ rfl
    rfl
  exact key m hc hp hZ h

private theorem exists_natural {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    ∃ (X : SSet.{u}) (_ : X.Quasicategory) (p : X ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad p ∧ natural X p = Z :=
  ⟨_, hZ.choose, _, hZ.choose_spec.1, natural_eq hZ⟩

/-- Higher Algebra, Proposition 2.1.4.6. The general theorem describes the fibrant objects as the
∞-operads whose marked edges are the inert edges. They are the objects `natural X p`. -/
theorem preoperadModelStructure : HASpec.preoperadModelStructure.{u} := by
  obtain ⟨M, hC, hW, hl, hc, hs, hf, hF⟩ := exists_modelCategory.{u}
  let := M
  have hn {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (h : IsInfinityOperad p) := isMarkedOperad_natural h
  have hC' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) :
      Cofibration f ↔ Mono f.hom.left.hom := by
    rw [cofibration_iff, hC]
    rfl
  have hW' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) : WeakEquivalence f ↔
      ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), IsInfinityOperad p →
        HigherToposTheory.simplicialGeometricWeakEquivalences
          (eHomWhiskerRight SSet.{u} f (natural O p)) := by
    refine (hW f).trans ⟨fun h O _ p hp ↦ h _ (hn hp), fun h Z hZ ↦ ?_⟩
    obtain ⟨X, _, p, hp, rfl⟩ := exists_natural hZ
    exact h X p hp
  have hF' (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u})
      (hp : IsInfinityOperad p) (X : MarkedOver inertEdges.{u}) (α : X ⟶ natural O p) :
      Fibration α ↔ ∃ (C : SSet.{u}) (_ : C.Quasicategory) (q : C ⟶ FinitePointed.nerve.{u})
        (F : C ⟶ O) (e : X ≅ natural C q), IsInfinityOperad q ∧
          IsOperadFibration q p F ∧
            α.hom.left.hom = e.hom.hom.left.hom ≫ F := by
    constructor
    · intro hα
      obtain ⟨hX, hα⟩ := (hF α (hn hp)).1 hα
      obtain ⟨C, _, q, hq, rfl⟩ := exists_natural hX
      refine ⟨C, inferInstance, q, α.hom.left.hom, Iso.refl _, hq, ⟨⟨hom_comp α, fun e he ↦ ?_⟩,
        hα⟩, (Category.id_comp _).symm⟩
      exact (marked_natural p).le (α.hom.left.map_mem (Or.inl he))
    · rintro ⟨C, _, q, F, e, hq, ⟨-, h⟩, hα⟩
      have hβ : (e.inv ≫ α).hom.left.hom = F := by
        refine (congrArg (e.inv.hom.left.hom ≫ ·) hα).trans ((Category.assoc _ _ _).symm.trans ?_)
        exact (congrArg (fun k ↦ k.hom.left.hom ≫ F) e.inv_hom_id).trans (Category.id_comp _)
      have : Fibration (e.inv ≫ α) := (hF _ (hn hp)).2 ⟨hn hq, hβ ▸ h⟩
      rw [← e.hom_inv_id_assoc α]
      infer_instance
  have hf' (X : MarkedOver inertEdges.{u}) : IsFibrant X ↔ ∃ (C : SSet.{u}) (_ : C.Quasicategory)
      (q : C ⟶ FinitePointed.nerve.{u}), IsInfinityOperad q ∧ Nonempty (X ≅ natural C q) := by
    constructor
    · intro hX
      obtain ⟨C, _, q, hq, rfl⟩ := exists_natural ((hf X).1 hX)
      exact ⟨C, inferInstance, q, hq, ⟨Iso.refl _⟩⟩
    · rintro ⟨C, _, q, hq, ⟨e⟩⟩
      have : IsFibrant (natural C q) := (hf _).2 (hn hq)
      exact isFibrant_of_fibration e.hom
  have ht := isTerminalBase const_mem_inertEdges.{u}
  have hb := (hf _).1 ((isFibrant_iff_of_isTerminal (𝟙 (base const_mem_inertEdges.{u})) ht).2
    inferInstance)
  have ht' : IsTerminal (natural FinitePointed.nerve.{u} (𝟙 _)) :=
    ht.ofIso (eqToIso (natural_eq hb).symm)
  refine ⟨M, ⟨hC', hW', hl, hc, hs, hF', hf'⟩, ⟨hb.choose_spec.1, ⟨ht'⟩⟩, fun M' h ↦ ?_⟩
  have hC₂ : @cofibrations (MarkedOver inertEdges.{u}) _ M'.categoryWithCofibrations =
      cofibrations (MarkedOver inertEdges.{u}) := by
    ext X Y f
    exact ⟨fun hi ↦ ((hC' f).2 ((h.1 f).1 ⟨hi⟩)).mem, fun hi ↦ ((h.1 f).2 ((hC' f).1 ⟨hi⟩)).mem⟩
  have hW₂ : @weakEquivalences (MarkedOver inertEdges.{u}) _ M'.categoryWithWeakEquivalences =
      weakEquivalences (MarkedOver inertEdges.{u}) := by
    ext X Y f
    exact ⟨fun hi ↦ ((hW' f).2 ((h.2 f).1 ⟨hi⟩)).mem, fun hi ↦ ((h.2 f).2 ((hW' f).1 ⟨hi⟩)).mem⟩
  exact modelCategory_eq_of_cofibrations_weakEquivalences hC₂ hW₂

end HABook
