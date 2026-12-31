module

public import HASpec.Ch02.S04.S01.I001
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
import HigherToposTheory.Chapter6.SlicePullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import all HigherToposTheory.Chapter1.SimplicialJoin

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint IsFinal)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open SSet.HomotopyCategory (homMk mk)
open MonoidalClosed
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

private abbrev fiberPoint (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj n))

private abbrev fold (M : FinitePointed.{u}) : M ⟶ FinitePointed.obj 1 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

private theorem fold_active (M : FinitePointed.{u}) :
    (fold M).toFun ⁻¹' {none} = {none} := by
  ext x
  cases x <;> simp

private abbrev atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  lift (SSet.const a) (𝟙 _) ≫ H

private theorem source_atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    stdSimplex.δ 1 ≫ atVertex H a = SSet.const a ≫ ι₀ ≫ H := by
  simp only [atVertex, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, ι₀_fst, Category.comp_id, SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id, ι₀_snd, SSet.comp_const,
      stdSimplex.δ_one_eq_const]

private theorem target_atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    stdSimplex.δ 0 ≫ atVertex H a = SSet.const a ≫ ι₁ ≫ H := by
  simp only [atVertex, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, ι₁_fst, Category.comp_id, SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id, ι₁_snd, SSet.comp_const,
      stdSimplex.δ_zero_eq_const]

private theorem atVertex_over {A X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {M N : FinitePointed.{u}} {f : M ⟶ N} {H : A ⊗ Δ[1] ⟶ X}
    (h : H ≫ p = snd _ _ ≫ nerveEdge f) (a : A _⦋0⦌) :
    atVertex H a ≫ p = nerveEdge f := by
  simp [atVertex, Category.assoc, h]

private theorem transportSource_over {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {n : ℕ} {f : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1} {b : (Δ[1] : SSet.{u}) ⟶ X}
    (h : b ≫ p = nerveEdge f) :
    p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ b)) =
      ComposableArrows.mk₀ (FinitePointed.obj n) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h, stdSimplex.yonedaEquiv_δ_comp,
    show SSet.yonedaEquiv (nerveEdge f) = (ComposableArrows.mk₁ f :
      FinitePointed.nerve.{u} _⦋1⦌) from Equiv.apply_symm_apply _ _]
  exact ComposableArrows.ext₀ rfl

private theorem final_image_of_equivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (e : C _⦋0⦌) :
    IsFinal C e ↔ IsFinal D (F.app (op ⦋0⦌) e) := by
  rw [isFinal_iff_isProductDiagram_emptyProductCone,
    isFinal_iff_isProductDiagram_emptyProductCone, ← emptyProductCone_comp]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hF _).symm

private theorem unit_isFinal {X D : SSet.{u}} [D.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} [InnerFibration p] (π : X ⟶ D)
    (hπ : categoricalEquivalences (pullback.fst p (fiberPoint 1) ≫ π))
    (e : (Δ[0] : SSet.{u}) ⟶ pullback p (fiberPoint 1))
    (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hOver : H ≫ p = snd _ _ ≫ nerveEdge (fold (FinitePointed.obj 0)))
    (hCocart : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌, IsCocartesianEdge p (atVertex H a))
    (hTarget : ι₁ ≫ H = e ≫ pullback.fst p (fiberPoint 1))
    (hActive : ∀ b : (Δ[1] : SSet.{u}) ⟶ X,
      b ≫ p = nerveEdge (fold (FinitePointed.obj 0)) → IsCocartesianEdge p b →
        IsEquivalenceEdge (b ≫ π))
    (hLax : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 0)))) ⟶ D,
        simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 0)))) ≫ g =
          SSet.const (π.app (op ⦋0⦌) x) ∧ IsProductDiagram g) :
    IsFinal (pullback p (fiberPoint 1)) (SSet.yonedaEquiv e) := by
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  let b := atVertex H a
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ b)
  obtain ⟨g, hg, hProduct⟩ := hLax x (transportSource_over (atVertex_over hOver a))
  have hEmpty : Limits.IsInitial (nerve (Discrete (ULift.{u} (Fin 0)))) := by
    apply Nonempty.some
    apply nonempty_isInitial_iff_isEmpty.mpr
    exact ⟨fun v ↦ (v.obj 0).as.down.elim0⟩
  have hx : IsFinal D (π.app (op ⦋0⦌) x) := by
    simpa only [hg, SSet.yonedaEquiv_const] using
      (isLimitDiagram_iff_isFinal_of_isInitial hEmpty g).mp hProduct
  let F := pullback.fst p (fiberPoint 1) ≫ π
  let : (pullback p (fiberPoint 1)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := p)
      (ComposableArrows.mk₀ (FinitePointed.obj 1))
  apply (final_image_of_equivalence hπ (SSet.yonedaEquiv e)).mpr
  let k := Edge.mk' (SSet.yonedaEquiv (b ≫ π))
  have hk : IsIso (HomotopyCategory.homMk k) := hActive b (atVertex_over hOver a) (hCocart a)
  have hs : D.δ 1 (SSet.yonedaEquiv (b ≫ π)) = π.app (op ⦋0⦌) x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
  have ht : D.δ 0 (SSet.yonedaEquiv (b ≫ π)) = F.app (op ⦋0⦌) (SSet.yonedaEquiv e) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, target_atVertex, Category.assoc,
      hTarget, show (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.assoc]
    exact SSet.yonedaEquiv_comp e F
  have hf := isFinal_of_iso (asIso (HomotopyCategory.homMk k)) (hs.symm ▸ hx)
  exact ht ▸ hf

noncomputable section

private abbrev coneShape (J : Type u) : SSet.{u} :=
  simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J))

private abbrev leg {J : Type u} (i : J) : (Δ[1] : SSet.{u}) ⟶ coneShape J :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialLeftConeFunctor.map (SSet.const (discreteVertex i))

set_option backward.isDefEq.respectTransparency false in
private theorem leg_source {J : Type u} (i : J) :
    stdSimplex.δ 1 ≫ leg i = simplicialJoinInl _ _ := by
  have hs : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
      CosimplicialObject.δ]
    congr 1
    ext i : 3
    fin_cases i
    rfl
  rw [leg, ← Category.assoc, hs]
  exact (simplicialJoinInl_naturality (𝟙 _) _).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem leg_target {J : Type u} (i : J) :
    stdSimplex.δ 0 ≫ leg i = SSet.const (discreteVertex i) ≫ simplicialJoinInr _ _ := by
  have ht : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
      CosimplicialObject.δ]
    congr 1
    ext i : 3
    fin_cases i
    rfl
  rw [leg, ← Category.assoc, ht]
  exact simplicialJoinInr_naturality (𝟙 _) _

private def discreteCofan (J : Type u) :
    IsColimit (Cofan.mk (nerve (Discrete J)) fun i : J ↦
      (SSet.const (discreteVertex i) : (Δ[0] : SSet.{u}) ⟶ _)) :=
  (coproductIsCoproduct fun _ : J ↦ (Δ[0] : SSet.{u})).ofIsoColimit
    (Cofan.ext (discreteNerveIsoCoproduct J).symm fun i ↦
      (discreteNerveIsoCoproduct_inv_comp_ι J i).trans (SSet.yonedaEquiv_symm_zero _))

private def joinedCofan (J : Type u) :
    IsColimit (Cofan.mk ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj (nerve (Discrete J)))
      fun i : J ↦ (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map
        (SSet.const (discreteVertex i) : (Δ[0] : SSet.{u}) ⟶ _)) := by
  let _ := simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete J) (Δ[0] : SSet.{u})
  exact isColimitCofanMkObjOfIsColimit _ _ _ (discreteCofan J)

set_option backward.isDefEq.respectTransparency false in
private theorem cone_from_legs {J : Type u} {D : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ D)
    (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) (he : ∀ i, stdSimplex.δ 1 ≫ e i = a) :
    ∃ g : coneShape J ⟶ D, simplicialJoinInl _ _ ≫ g = a ∧ ∀ i, leg i ≫ g = e i := by
  let v (i : J) : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[0] ⟶ Under.mk a :=
    Under.homMk ((simplicialJoinStdIso 0 0).hom ≫ e i) (by
      change (simplicialJoinInl _ _ : (Δ[0] : SSet.{u}) ⟶ _) ≫ _ = _
      have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ 1 := by
        rw [simplicialJoinStdIso_inl, CosimplicialObject.δ]
        congr 1
        ext i : 3
        fin_cases i
        rfl
      rw [← Category.assoc, h]
      exact he i)
  let desc := Cofan.IsColimit.desc (joinedCofan J) v
  refine ⟨desc.right, Under.w desc, fun i ↦ ?_⟩
  have eq := congrArg (fun m ↦ m.right) (Cofan.IsColimit.fac (joinedCofan J) v i)
  change simplicialLeftConeFunctor.map (SSet.const (discreteVertex i)) ≫ desc.right =
    (simplicialJoinStdIso 0 0).hom ≫ e i at eq
  rw [leg, Category.assoc, eq, Iso.inv_hom_id_assoc]

private theorem cone_ext {J : Type u} {D : SSet.{u}} {f g : coneShape J ⟶ D}
    (h₀ : simplicialJoinInl _ _ ≫ f = simplicialJoinInl _ _ ≫ g)
    (h : ∀ i : J, leg i ≫ f = leg i ≫ g) : f = g := by
  let F : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj (nerve (Discrete J)) ⟶
      Under.mk (simplicialJoinInl _ _ ≫ g) := Under.homMk f h₀
  let G : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj (nerve (Discrete J)) ⟶
      Under.mk (simplicialJoinInl _ _ ≫ g) := Under.homMk g rfl
  apply congrArg (fun t ↦ t.right) (Cofan.IsColimit.hom_ext (joinedCofan J) F G ?_)
  intro i
  apply Under.UnderMorphism.ext
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).mp
  exact (Category.assoc _ _ _).symm.trans ((h i).trans (Category.assoc _ _ _))

private abbrev edgeHom {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) :
    (Δ[1] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm e.edge

-- The product still has its full simplicial universal property. The homotopy category
-- suffices to see that a projection away from final factors is invertible.
private theorem product_leg_iso_of_other_final {J : Type u} {D : SSet.{u}} [D.Quasicategory]
    {g : coneShape J ⟶ D} (hg : IsProductDiagram g) (i : J)
    (hj : ∀ j : J, j ≠ i →
      IsFinal D ((simplicialJoinInr _ _ ≫ g).app (op ⦋0⦌) (discreteVertex j))) :
    IsIso (homMk (limitConeLeg g (discreteVertex i))) := by
  classical
  let z (j : J) := (simplicialJoinInr _ _ ≫ g).app (op ⦋0⦌) (discreteVertex j)
  let φ (j : J) : mk (z i) ⟶ mk (z j) :=
    if h : j = i then eqToHom (congrArg (fun j ↦ mk (z j)) h.symm)
    else ((SimplicialMap.isHFinal_iff_isFinal (z j)).mpr (hj j h)).isTerminal_homotopyCategory.some.from _
  obtain ⟨r, hr⟩ := hg.exists_comp_leg φ
  have hi : r ≫ homMk (limitConeLeg g (discreteVertex i)) = 𝟙 _ := by
    simpa [φ] using hr i
  refine ⟨r, hg.hom_ext (fun j ↦ ?_), hi⟩
  by_cases h : j = i
  · subst j
    rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
  · exact ((SimplicialMap.isHFinal_iff_isFinal (z j)).mpr
      (hj j h)).isTerminal_homotopyCategory.some.hom_ext _ _

private theorem square_of_comm {D : SSet.{u}} [D.Quasicategory] {x y z w : D _⦋0⦌}
    {a : Edge x y} {b : Edge x z} {c : Edge y w} {d : Edge z w}
    (h : homMk a ≫ homMk c = homMk b ≫ homMk d) :
    ∃ Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      ι₀ ≫ Q = edgeHom a ∧ ι₁ ≫ Q = edgeHom d ∧
      leftCylinderEndpoint 0 Δ[1] ≫ Q = edgeHom b ∧
      leftCylinderEndpoint 1 Δ[1] ≫ Q = edgeHom c := by
  obtain ⟨k, hk⟩ : ∃ k : Edge x w, homMk k = homMk a ≫ homMk c :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk c)
  obtain ⟨s⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk.symm
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (h.symm.trans hk.symm)
  have face {v : D _⦋2⦌} (j : Fin 3) :
      stdSimplex.δ j ≫ SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm (D.δ j v) :=
    stdSimplex.δ_comp_yonedaEquiv_symm _ _
  refine ⟨glue (SSet.yonedaEquiv.symm s.simplex) (SSet.yonedaEquiv.symm t.simplex)
    (by rw [face, face, s.d₁, t.d₁]), ?_, ?_, ?_, ?_⟩
  · rw [horizontal0_glue, face, s.d₂]
  · rw [horizontal1_glue, face, t.d₀]
  · rw [vertical0_glue, face, t.d₂]
  · rw [vertical1_glue, face, s.d₀]

private theorem iso_homMk_iff {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge (edgeHom e) ↔ IsIso (homMk e) := by
  unfold IsEquivalenceEdge
  rw [Equiv.apply_symm_apply]
  cases e with
  | mk edge hs ht =>
    cases hs
    cases ht
    rfl

private theorem vertex_on_leg {J : Type u} [Nonempty J] (v : (coneShape J) _⦋0⦌) :
    ∃ (i : J) (t : (Δ[1] : SSet.{u}) _⦋0⦌), (leg i).app (op ⦋0⦌) t = v := by
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u})
    (nerve (Discrete J)) v
  · let i := Classical.choice (inferInstance : Nonempty J)
    let v₀ := SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2))
    refine ⟨i, v₀, ?_⟩
    rw [← SSet.yonedaEquiv_comp, leg_source]
    have ht : t = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, ← SSet.yonedaEquiv_comp, Category.id_comp]
  · let i := (t.obj 0).as
    let v₁ := SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2))
    refine ⟨i, v₁, ?_⟩
    rw [← SSet.yonedaEquiv_comp, leg_target, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    congr 1
    exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the component squares into an equivalence of the two discrete cones. -/
private theorem product_of_leg_squares {J : Type u} [Nonempty J]
    {D : SSet.{u}} [D.Quasicategory] {f g : coneShape J ⟶ D} (hf : IsProductDiagram f)
    (b : (Δ[1] : SSet.{u}) ⟶ D) (hb : IsEquivalenceEdge b)
    (Q : J → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D))
    (h₀ : ∀ i, ι₀ ≫ Q i = leg i ≫ f)
    (h₁ : ∀ i, ι₁ ≫ Q i = leg i ≫ g)
    (ha : ∀ i, leftCylinderEndpoint 0 Δ[1] ≫ Q i = b)
    (ht : ∀ i, IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ Q i)) :
    IsProductDiagram g := by
  let I : SSet.{u} := Δ[1]
  let swap (A : SSet.{u}) := (β_ A I).hom
  obtain ⟨G, -, hG⟩ := cone_from_legs
    (curry (fst I (Δ[0] : SSet.{u}) ≫ b))
    (fun i ↦ curry (swap I ≫ Q i)) (fun i ↦ by
      rw [← MonoidalClosed.curry_natural_left, ← Category.assoc]
      congr 1
      have h : I ◁ stdSimplex.δ.{u} (1 : Fin 2) ≫ swap I =
          fst I (Δ[0] : SSet.{u}) ≫ leftCylinderEndpoint 0 I := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [swap, I, leftCylinderEndpoint, SSet.comp_const, stdSimplex.δ_one_eq_const]
      rw [h, Category.assoc, ha])
  let H := swap (coneShape J) ≫ uncurry G
  have hH (i : J) : (leg i ▷ I) ≫ H = Q i := by
    have hh := congrArg MonoidalClosed.uncurry (hG i)
    rw [uncurry_natural_left, uncurry_curry] at hh
    dsimp only [H]
    rw [← Category.assoc]
    have hswap : (leg i ▷ I) ≫ swap (coneShape J) = swap I ≫ I ◁ leg i := by
      exact BraidedCategory.braiding_naturality_left (leg i) I
    rw [hswap, Category.assoc, hh, ← Category.assoc]
    have hs : swap I ≫ swap I = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [swap]
    rw [hs, Category.id_comp]
  have endpoint₀ (i : J) : leg i ≫ ι₀ ≫ H = leg i ≫ f := by
    rw [← Category.assoc, ← ι₀_comp, Category.assoc, hH, h₀]
  have endpoint₁ (i : J) : leg i ≫ ι₁ ≫ H = leg i ≫ g := by
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, hH, h₁]
  let i₀ : J := Classical.choice inferInstance
  have eq₀ : ι₀ ≫ H = f :=
    cone_ext (by
      have h := congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ D ↦ stdSimplex.δ 1 ≫ m) (endpoint₀ i₀)
      rw [← Category.assoc (stdSimplex.δ 1) (leg i₀), leg_source,
        ← Category.assoc (stdSimplex.δ 1) (leg i₀), leg_source] at h
      exact h) endpoint₀
  have eq₁ : ι₁ ≫ H = g :=
    cone_ext (by
      have h := congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ D ↦ stdSimplex.δ 1 ≫ m) (endpoint₁ i₀)
      rw [← Category.assoc (stdSimplex.δ 1) (leg i₀), leg_source,
        ← Category.assoc (stdSimplex.δ 1) (leg i₀), leg_source] at h
      exact h) endpoint₁
  have hEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
    apply (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).mpr
    intro v
    obtain ⟨i, t, rfl⟩ := vertex_on_leg v
    rw [← cylinderEdge_whiskerRight, hH]
    generalize hj : stdSimplex.obj₀Equiv t = j
    have he : t = stdSimplex.obj₀Equiv.symm j :=
      stdSimplex.obj₀Equiv.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
    rw [he]
    fin_cases j
    · change IsEquivalenceEdge (leftCylinderEndpoint 0 I ≫ Q i)
      rwa [ha]
    · change IsEquivalenceEdge (leftCylinderEndpoint 1 I ≫ Q i)
      exact ht i
  have transport := isLimitDiagram_iff_of_equivalenceCylinder H hEq
  change IsLimitDiagram (ι₀ ≫ H) ↔ IsLimitDiagram (ι₁ ≫ H) at transport
  rw [eq₀, eq₁] at transport
  exact transport.mp hf

private def component {A D : SSet.{u}} (H : A ⊗ Δ[1] ⟶ D)
    {F G : A ⟶ D} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) (a : A _⦋0⦌) :
    Edge (F.app (op ⦋0⦌) a) (G.app (op ⦋0⦌) a) :=
  Edge.mk (cylinderEdge H a)
    ((cylinderEdge_src H a).trans (congrArg (fun f : A ⟶ D ↦ f.app (op ⦋0⦌) a) h₀))
    ((cylinderEdge_tgt H a).trans (congrArg (fun f : A ⟶ D ↦ f.app (op ⦋0⦌) a) h₁))

private theorem component_edgeHom {A D : SSet.{u}} (H : A ⊗ Δ[1] ⟶ D)
    {F G : A ⟶ D} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) (a : A _⦋0⦌) :
    edgeHom (component H h₀ h₁ a) = atVertex H a :=
  Equiv.symm_apply_apply _ _

private theorem edgeHom_map {A D : SSet.{u}} {x y : A _⦋0⦌} (e : Edge x y) (F : A ⟶ D) :
    edgeHom (e.map F) = edgeHom e ≫ F := SSet.yonedaEquiv_symm_comp _ _ |>.symm

private theorem component_naturality {A D : SSet.{u}} (H : A ⊗ Δ[1] ⟶ D)
    {F G : A ⟶ D} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) {a b : A _⦋0⦌}
    (e : Edge a b) :
    homMk (e.map F) ≫ homMk (component H h₀ h₁ b) =
      homMk (component H h₀ h₁ a) ≫ homMk (e.map G) := by
  subst F G
  apply homMk_comp_eq_of_square (s := (edgeHom e ▷ Δ[1]) ≫ H)
  · change edgeHom (e.map (ι₀ ≫ H)) = ι₀ ≫ ((edgeHom e ▷ Δ[1]) ≫ H)
    rw [← Category.assoc, ι₀_comp, Category.assoc, edgeHom_map]
  · change edgeHom (component H rfl rfl a) = leftCylinderEndpoint 0 Δ[1] ≫
      ((edgeHom e ▷ Δ[1]) ≫ H)
    have h : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ edgeHom e =
        (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A) := by
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
        ← stdSimplex.δ_one_eq_const, Category.assoc]
      change _ ≫ (stdSimplex.δ 1 ≫ (SSet.yonedaEquiv.symm e.edge)) = _
      rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [component_edgeHom, leftCylinderEndpoint, ← Category.assoc, lift_whiskerRight, h]
  · change edgeHom (component H rfl rfl b) = leftCylinderEndpoint 1 Δ[1] ≫
      ((edgeHom e ▷ Δ[1]) ≫ H)
    have h : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ edgeHom e =
        (SSet.const b : (Δ[1] : SSet.{u}) ⟶ A) := by
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
        ← stdSimplex.δ_zero_eq_const, Category.assoc]
      change _ ≫ (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv.symm e.edge)) = _
      rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [component_edgeHom, leftCylinderEndpoint, ← Category.assoc, lift_whiskerRight, h]
  · change edgeHom (e.map (ι₁ ≫ H)) = ι₁ ≫ ((edgeHom e ▷ Δ[1]) ≫ H)
    rw [← Category.assoc, ι₁_comp, Category.assoc, edgeHom_map]

private abbrev inertLeg (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    M ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

private abbrev productCone {C : SSet.{u}} {J : Type u} (a : C _⦋0⦌)
    (l : J → ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
  ∃ g : coneShape J ⟶ C, simplicialJoinInl _ _ ≫ g = SSet.const a ∧
    (∀ i, leg i ≫ g = l i) ∧ IsProductDiagram g

private abbrev laxProducts {X D : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
  ∀ (n : ℕ) (a : X _⦋0⦌), p.app (op ⦋0⦌) a = ComposableArrows.mk₀ (FinitePointed.obj n) →
    ∀ l : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
      (∀ i, stdSimplex.δ 1 ≫ l i = SSet.const a ∧
        l i ≫ p = nerveEdge (inertLeg (FinitePointed.obj n) i) ∧ IsCocartesianEdge p (l i)) →
      productCone (π.app (op ⦋0⦌) a) (fun i ↦ l i ≫ π)

private abbrev transport {A X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    {M N : FinitePointed.{u}} (f : M ⟶ N) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
  H ≫ p = snd _ _ ≫ nerveEdge f ∧ ∀ a : A _⦋0⦌, IsCocartesianEdge p (atVertex H a)

private abbrev TensorIndex := ULift.{u} (Fin 2)

private abbrev coordinate (C : SSet.{u}) (i : TensorIndex.{u}) : C ⊗ C ⟶ C :=
  ![fst C C, snd C C] i.down

private theorem product_at_pair {X D C : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (π : X ⟶ D) (hLax : laxProducts p π) (H : (C ⊗ C) ⊗ Δ[1] ⟶ X)
    (hH : transport p (fold (FinitePointed.obj 2)) H)
    (K : TensorIndex.{u} → ((C ⊗ C) ⊗ Δ[1] ⟶ X))
    (hK : ∀ i, transport p (inertLeg (FinitePointed.obj 2) i) (K i) ∧ ι₀ ≫ K i = ι₀ ≫ H)
    (a : (C ⊗ C) _⦋0⦌) :
    productCone ((ι₀ ≫ H ≫ π).app (op ⦋0⦌) a) (fun i ↦ atVertex (K i ≫ π) a) := by
  let x := (ι₀ ≫ H).app (op ⦋0⦌) a
  have hx : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ atVertex H a) = x := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    exact cylinderEdge_src H a
  have liftSrc (i : TensorIndex.{u}) :
      stdSimplex.δ 1 ≫ atVertex (K i) a = SSet.const x := by
    rw [source_atVertex, (hK i).2, SSet.const_comp]
  have hxOver := transportSource_over (atVertex_over hH.1 a)
  rw [hx] at hxOver
  exact hLax 2 x hxOver (fun i ↦ atVertex (K i) a)
    (fun i ↦ ⟨liftSrc i, atVertex_over (hK i).1.1 a, (hK i).1.2 a⟩)

private theorem leg_component_equiv {A D : SSet.{u}} [D.Quasicategory]
    {J : Type u} {G : A ⟶ D} {P : J → (A ⟶ D)} (K : J → (A ⊗ Δ[1] ⟶ D))
    (h₀ : ∀ i, ι₀ ≫ K i = G) (h₁ : ∀ i, ι₁ ≫ K i = P i) (a : A _⦋0⦌)
    (hProduct : productCone (G.app (op ⦋0⦌) a) (fun i ↦ atVertex (K i) a))
    (i : J) (hFinal : ∀ j, j ≠ i → IsFinal D ((P j).app (op ⦋0⦌) a)) :
    IsIso (homMk (component (K i) (h₀ i) (h₁ i) a)) := by
  obtain ⟨q, _, hq, hLim⟩ := hProduct
  have hLeg (j : J) : edgeHom (limitConeLeg q (discreteVertex j)) =
      edgeHom (component (K j) (h₀ j) (h₁ j) a) := by
    rw [component_edgeHom, edgeHom, limitConeLeg_edge, Equiv.symm_apply_apply, ← Category.assoc]
    exact hq j
  have hTarget (j : J) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j) =
      (P j).app (op ⦋0⦌) a := by
    have h := congrArg (fun e : (Δ[1] : SSet.{u}) ⟶ D ↦
      SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)) (hLeg j)
    simpa only [Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply] using h
  apply (iso_homMk_iff _).mp
  rw [← hLeg i]
  exact (iso_homMk_iff _).mpr (product_leg_iso_of_other_final hLim i fun j hj ↦
    (hTarget j).symm ▸ hFinal j hj)

private theorem exists_tensor_leg_square {A D : SSet.{u}} [D.Quasicategory]
    {G P U : A ⟶ D} (K H : A ⊗ Δ[1] ⟶ D) (k₀ : ι₀ ≫ K = G) (k₁ : ι₁ ≫ K = P)
    (h₀ : ι₀ ≫ H = G) (h₁ : ι₁ ≫ H = U) {a b : A _⦋0⦌} (t : Edge a b)
    (ht : IsIso (homMk (t.map P))) (hK : IsIso (homMk (component K k₀ k₁ b)))
    (hH : IsIso (homMk (component H h₀ h₁ b))) :
    ∃ Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
      ι₀ ≫ Q = atVertex K a ∧ ι₁ ≫ Q = edgeHom t ≫ U ∧
      leftCylinderEndpoint 0 Δ[1] ≫ Q = atVertex H a ∧
      IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ Q) := by
  -- At the endpoint of the coordinate path, the inert projection and the fold are
  -- equivalences. The right side of the comparison square uses the inverse projection.
  let comparison := homMk (t.map P) ≫ inv (homMk (component K k₀ k₁ b)) ≫
    homMk (component H h₀ h₁ b)
  obtain ⟨r, hr⟩ : ∃ r : Edge (P.app (op ⦋0⦌) a) (U.app (op ⦋0⦌) b),
      homMk r = comparison :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom comparison
  have h : homMk (component K k₀ k₁ a) ≫ homMk r =
      homMk (component H h₀ h₁ a) ≫ homMk (t.map U) := by
    rw [hr]
    dsimp only [comparison]
    rw [← Category.assoc, ← Category.assoc, ← component_naturality K k₀ k₁,
      Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, component_naturality H h₀ h₁]
  obtain ⟨Q, hQ₀, hQ₁, hQ₂, hQ₃⟩ := square_of_comm h
  rw [component_edgeHom] at hQ₀ hQ₂
  rw [edgeHom_map] at hQ₁
  refine ⟨Q, hQ₀, hQ₁, hQ₂, ?_⟩
  rw [hQ₃, iso_homMk_iff, hr]
  change IsIso (homMk (t.map P) ≫ inv (homMk (component K k₀ k₁ b)) ≫
    homMk (component H h₀ h₁ b))
  infer_instance

private def edgeOf {A : SSet.{u}} {x y : A _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ A)
    (hx : stdSimplex.δ 1 ≫ e = SSet.const x) (hy : stdSimplex.δ 0 ≫ e = SSet.const y) :
    Edge x y :=
  Edge.mk (SSet.yonedaEquiv e)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hy, SSet.yonedaEquiv_const])

set_option backward.isDefEq.respectTransparency false in
private theorem lift_const_pair {A C : SSet.{u}} (x y : C _⦋0⦌) :
    lift (SSet.const x : A ⟶ C) (SSet.const y : A ⟶ C) = SSet.const (x, y) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, SSet.const_comp]; rfl
  · rw [lift_snd, SSet.const_comp]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem tensor_product_after_projection {X D C : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) (hLax : laxProducts p π)
    {ι : C ⟶ X} (hπ : categoricalEquivalences (ι ≫ π))
    (e : (Δ[0] : SSet.{u}) ⟶ C) (he : IsFinal C (SSet.yonedaEquiv e))
    (T : C ⊗ C ⟶ C) (H : (C ⊗ C) ⊗ Δ[1] ⟶ X)
    (hH : transport p (fold (FinitePointed.obj 2)) H) (hT : ι₁ ≫ H = T ≫ ι)
    (hAct : ∀ b : (Δ[1] : SSet.{u}) ⟶ X,
      b ≫ p = nerveEdge (fold (FinitePointed.obj 2)) → IsCocartesianEdge p b →
        IsEquivalenceEdge (b ≫ π))
    (K : TensorIndex.{u} → ((C ⊗ C) ⊗ Δ[1] ⟶ X))
    (hK : ∀ i, transport p (inertLeg (FinitePointed.obj 2) i) (K i) ∧
      ι₀ ≫ K i = ι₀ ≫ H ∧ ι₁ ≫ K i = coordinate C i ≫ ι)
    (c d : C _⦋0⦌) (tc td : (Δ[1] : SSet.{u}) ⟶ C)
    (hc₀ : stdSimplex.δ 1 ≫ tc = SSet.const c) (hc₁ : stdSimplex.δ 0 ≫ tc = e)
    (hd₀ : stdSimplex.δ 1 ≫ td = SSet.const d) (hd₁ : stdSimplex.δ 0 ≫ td = e) :
    ∃ q : coneShape TensorIndex.{u} ⟶ C,
      simplicialJoinInl _ _ ≫ q = SSet.const (T.app (op ⦋0⦌) (c, d)) ∧
      (∀ i : TensorIndex.{u}, leg i ≫ q =
        if i.down = 0 then lift (SSet.const c) td ≫ T else lift tc (SSet.const d) ≫ T) ∧
      IsProductDiagram (q ≫ ι ≫ π) := by
  let a : (C ⊗ C) _⦋0⦌ := (c, d)
  let v := SSet.yonedaEquiv e
  have hev : e = SSet.const v := (Equiv.symm_apply_apply _ e).symm.trans
    (SSet.yonedaEquiv_symm_zero v)
  let b (i : TensorIndex.{u}) : (C ⊗ C) _⦋0⦌ :=
    if i.down = 0 then (c, v) else (v, d)
  let path (i : TensorIndex.{u}) : (Δ[1] : SSet.{u}) ⟶ C ⊗ C :=
    if i.down = 0 then lift (SSet.const c) td else lift tc (SSet.const d)
  have hp₀ (i : TensorIndex.{u}) : stdSimplex.δ 1 ≫ path i = SSet.const a := by
    by_cases hi : i.down = 0
    · dsimp only [path]
      rw [ite_eq_left hi, comp_lift, SSet.comp_const, hd₀, lift_const_pair]
    · dsimp only [path]
      rw [ite_eq_right hi, comp_lift, SSet.comp_const, hc₀, lift_const_pair]
  have hp₁ (i : TensorIndex.{u}) : stdSimplex.δ 0 ≫ path i = SSet.const (b i) := by
    by_cases hi : i.down = 0
    · dsimp only [path, b]
      rw [ite_eq_left hi, ite_eq_left hi, comp_lift, SSet.comp_const, hd₁, hev, lift_const_pair]
    · dsimp only [path, b]
      rw [ite_eq_right hi, ite_eq_right hi, comp_lift, SSet.comp_const, hc₁, hev, lift_const_pair]
  let t (i : TensorIndex.{u}) : Edge a (b i) := edgeOf (path i) (hp₀ i) (hp₁ i)
  have ht (i : TensorIndex.{u}) : edgeHom (t i) = path i := Equiv.symm_apply_apply _ _
  let F := ι ≫ π
  let G := ι₀ ≫ H ≫ π
  let P (i : TensorIndex.{u}) := coordinate C i ≫ F
  let KH (i : TensorIndex.{u}) := K i ≫ π
  let HH := H ≫ π
  have k₀ (i : TensorIndex.{u}) : ι₀ ≫ KH i = G := by
    dsimp only [KH]
    rw [← Category.assoc, (hK i).2.1, Category.assoc]
  have k₁ (i : TensorIndex.{u}) : ι₁ ≫ KH i = P i := by
    dsimp only [KH]
    rw [← Category.assoc, (hK i).2.2, Category.assoc]
  have hEnd : ι₁ ≫ HH = T ≫ F := by
    dsimp only [HH]
    rw [← Category.assoc, hT, Category.assoc]
  have hFold (z : (C ⊗ C) _⦋0⦌) : IsEquivalenceEdge (atVertex HH z) :=
    hAct _ (atVertex_over hH.1 z) (hH.2 z)
  have hProd (z : (C ⊗ C) _⦋0⦌) :
      productCone (G.app (op ⦋0⦌) z) (fun i ↦ atVertex (KH i) z) :=
    product_at_pair p π hLax H hH K (fun i ↦ ⟨(hK i).1, (hK i).2.1⟩) z
  have hProjected (i : TensorIndex.{u}) : IsIso (homMk ((t i).map (P i))) := by
    apply (iso_homMk_iff _).mp
    rw [edgeHom_map, ht]
    rcases i with ⟨i⟩
    fin_cases i
    · change IsEquivalenceEdge (lift (SSet.const c) td ≫ fst C C ≫ F)
      rw [lift_fst_assoc, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · change IsEquivalenceEdge (lift tc (SSet.const d) ≫ snd C C ≫ F)
      rw [lift_snd_assoc, SSet.const_comp]
      exact isEquivalenceEdge_const _
  have hOther (i j : TensorIndex.{u}) (hj : j ≠ i) :
      IsFinal D ((P j).app (op ⦋0⦌) (b i)) := by
    rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    fin_cases i <;> fin_cases j
    · exact (hj rfl).elim
    · exact (final_image_of_equivalence hπ v).mp he
    · exact (final_image_of_equivalence hπ v).mp he
    · exact (hj rfl).elim
  have hInert (i : TensorIndex.{u}) :
      IsIso (homMk (component (KH i) (k₀ i) (k₁ i) (b i))) :=
    leg_component_equiv KH k₀ k₁ _ (hProd (b i)) i (fun j hj ↦ hOther i j hj)
  obtain ⟨g, _, hg, hgLim⟩ := hProd a
  obtain ⟨q, hq₀, hq₁⟩ := cone_from_legs (SSet.const (T.app (op ⦋0⦌) a))
    (fun i ↦ path i ≫ T) (fun i ↦ by rw [← Category.assoc, hp₀, SSet.const_comp])
  have squares (i : TensorIndex.{u}) := exists_tensor_leg_square (KH i) HH (k₀ i) (k₁ i)
    rfl hEnd (t i) (hProjected i) (hInert i)
    ((iso_homMk_iff _).mp ((component_edgeHom HH rfl hEnd (b i)).symm ▸ hFold (b i)))
  choose Q hQ₀ hQ₁ hQ₂ hQ₃ using squares
  have hqLim : IsProductDiagram (q ≫ F) := by
    refine product_of_leg_squares hgLim _ (hFold a) Q (fun i ↦ (hQ₀ i).trans (hg i).symm)
      (fun i ↦ ?_) hQ₂ hQ₃
    rw [← Category.assoc, hq₁, Category.assoc, ← ht i]
    exact hQ₁ i
  refine ⟨q, hq₀, fun i ↦ ?_, hqLim⟩
  rw [hq₁]
  dsimp only [path]
  by_cases hi : i.down = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]


/-- A Cartesian structure induces a Cartesian symmetric monoidal structure
(HA 2.4.1.1 and the following remark). -/
public theorem cartesianStructure : HASpec.cartesianStructure := by
  unfold HASpec.cartesianStructure
  dsimp only
  intro X D _ _ p π h
  obtain ⟨⟨hLax, hSymm, hAct⟩, hπ⟩ := h
  refine ⟨hSymm, ?_⟩
  intro e T K₀ H₀ K H h₀ he h₂ hT
  let : InnerFibration p :=
    (innerFibration_iff p).mpr ((isCocartesianFibration_iff_shared p).mp hSymm.1).1
  let : (pullback p (fiberPoint 1)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := p)
      (ComposableArrows.mk₀ (FinitePointed.obj 1))
  have hUnit := unit_isFinal π hπ e H₀ h₀.2.1 h₀.2.2 he
    (hAct 0 _ (fold_active _)) (by
      intro x hx
      obtain ⟨q, hq₀, _, hqLim⟩ := hLax 0 x hx
        (fun i ↦ i.down.elim0) (fun i ↦ i.down.elim0)
      exact ⟨q, hq₀, hqLim⟩)
  refine ⟨hUnit, ?_⟩
  intro c d tc td hc₀ hc₁ hd₀ hd₁
  obtain ⟨q, hq₀, hq₁, hLim⟩ :=
    tensor_product_after_projection p π hLax hπ e hUnit T H h₂.2 hT
      (hAct 2 _ (fold_active _)) K h₂.1 c d tc td hc₀ hc₁ hd₀ hd₁
  exact ⟨q, hq₀, hq₁, (isLimitDiagram_comp_iff_of_categoricalEquivalences hπ q).mp hLim⟩

end
end HABook
