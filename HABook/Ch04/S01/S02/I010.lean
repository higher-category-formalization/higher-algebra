module

public import HASpec.Ch04.S01.S02.I010
import HABook.Ch02.S03.S03.I010
import HABook.Ch02.S04.S02.I011
import HABook.Ch04.S01.S02.I009
-- Use the labeled replacement and the uniqueness calculations of 4.1.2.11.
import all HABook.Ch04.S01.S02.I011
import HigherAlgebra.Limits.ProductCones
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.Generalized.Families
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
-- Compare the two standard isomorphisms identifying the join of two points.
import all HigherAlgebra.Operad.Approximation

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherAlgebra
open HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open HigherToposTheory.NerveSimplices
open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (cutMapFun_eq_some)
open scoped Simplicial

universe u

namespace HABook

private abbrev Ar (n : ℕ) := ULift.{u} (Fin n)
private abbrev pt (n : ℕ) := FinitePointed.obj.{u} n

private theorem allProducts {C : SSet.{u}} [C.Quasicategory]
    (h : ∀ (n : ℕ) (x : Ar.{u} n → C _⦋0⦌),
      ∃ q : simplicialLeftCone (nerve (Discrete (Ar.{u} n))) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ q = discreteDiagram x ∧ IsLimitDiagram q) :
    AdmitsFiniteProducts C := by
  apply admitsFiniteProducts_of_exists
  intro J hJ Z
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let a : Ar.{u} n ≃ J := Equiv.ulift.trans e.symm
  obtain ⟨g, hg, hl⟩ := h n fun j ↦ HomotopyCategory.objEquiv (Z (a j))
  obtain ⟨x, z, b, hx, hb, hz⟩ := exists_edges_discreteCone g
  have he : z = fun j ↦ HomotopyCategory.objEquiv (Z (a j)) := by
    funext j
    apply SSet.yonedaEquiv.symm.injective
    erw [← hz, hg]
    have hv : discreteVertex j = discreteNerveVertex _ j :=
      (SSet.yonedaEquiv_symm_zero _).symm
    rw [hv, discreteNerveVertex_comp_discreteDiagram]
  subst z
  have hp := (isProductDiagram_iff_exhibitsProduct hx hb).1 hl
  let φ (j : J) : HomotopyCategory.mk x ⟶ Z j :=
    HomotopyCategory.homMk (b (a.symm j)) ≫ eqToHom (congrArg Z (a.apply_symm_apply j))
  refine ⟨_, φ, (ExhibitsProduct.equiv_comp_iff a).1 ?_⟩
  have eq : (fun j ↦ φ (a j)) = fun j ↦ HomotopyCategory.homMk (b j) := by
    funext j
    dsimp only [φ]
    generalize_proofs h
    revert h
    rw [a.symm_apply_apply]
    intro h
    exact Category.comp_id _
  rwa [eq]

private noncomputable abbrev leg {J : Type u} (j : J) :
    (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (discreteVertex j)

private def Tests {X C : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (P : ((Δ[1] : SSet.{u}) ⟶ X) → Prop) (M : X ⟶ C) : Prop :=
  ∀ (N : FinitePointed.{u}) (s : X _⦋0⦌), p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
    ∀ c : simplicialLeftCone (nerve (Discrete (Ar.{u} N.arity))) ⟶ X,
      simplicialLeftConePoint.app _ ≫ c = SSet.const s →
      (∀ j, P (leg j ≫ c)) →
      (∀ j, leg j ≫ c ≫ p = nerveEdge (FinitePointed.ρ N j)) → IsLimitDiagram (c ≫ M)

private def Product {C : SSet.{u}} {J : Type u} (x : C _⦋0⦌)
    (e : J → ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
  ∃ q : simplicialLeftCone (nerve (Discrete J)) ⟶ C,
    simplicialLeftConePoint.app _ ≫ q = SSet.const x ∧
    (∀ j, simplicialLeftConeFunctor.map (discreteNerveVertex J j) ≫ q =
      (simplicialJoinStdIso 0 0).hom ≫ e j) ∧ IsLimitDiagram q

private theorem product_iff {C : SSet.{u}} {J : Type u} (x : C _⦋0⦌)
    (e : J → ((Δ[1] : SSet.{u}) ⟶ C)) :
    Product x e ↔ IsProductCone x e := by
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  have hv : discreteNerveVertex J j = discreteVertex j := SSet.yonedaEquiv_symm_zero _
  erw [hv, ← Iso.inv_comp_eq, ← Category.assoc, joinInv]
  rfl

variable {D : Type u} [SmallCategory D]

/-- The base determines the object and each arrow over a standard projection. -/
private structure Projections (p : D ⥤ FinitePointed.{u}) (a : ℕ → D)
    (r : ∀ n, Ar.{u} n → (a n ⟶ a 1)) : Prop where
  obj : ∀ n, p.obj (a n) = pt n
  unique : ∀ x, x = a (p.obj x).arity
  over : ∀ n i, edge (r n i) ≫ nerveMap.{u,u} p = edge (FinitePointed.ρ (pt n) i)
  only : ∀ n i (f : a n ⟶ a 1), edge (p.map f) = edge (FinitePointed.ρ (pt n) i) → f = r n i

variable {p : D ⥤ FinitePointed.{u}} {a : ℕ → D} {r : ∀ n, Ar.{u} n → (a n ⟶ a 1)}

private theorem Projections.edge_eq (h : Projections p a r) (n : ℕ) (i : Ar.{u} n)
    (e : (Δ[1] : SSet.{u}) ⟶ nerve D)
    (he : e ≫ nerveMap.{u,u} p = edge (FinitePointed.ρ (pt n) i)) : e = edge (r n i) := by
  obtain ⟨x, y, f, rfl⟩ := edge_exists e
  rw [edge_map] at he
  have eq := arrow_eq_of_edge_eq he
  obtain rfl : x = a n := (h.unique x).trans
    (congrArg (fun N : FinitePointed ↦ a N.arity) (congrArg Arrow.left eq))
  obtain rfl : y = a 1 := (h.unique y).trans
    (congrArg (fun N : FinitePointed ↦ a N.arity) (congrArg Arrow.right eq))
  rw [h.only n i f he]

/-- Uniqueness of discrete cones compares the tests even when there are no legs. -/
private theorem Projections.tests (h : Projections p a r)
    {P : ((Δ[1] : SSet.{u}) ⟶ nerve D) → Prop} (hr : ∀ n i, P (edge (r n i)))
    {C : SSet.{u}} (M : nerve D ⟶ C) :
    Tests (nerveMap.{u,u} p) P M ↔ ∀ n, Product (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (a n)))
      (fun i ↦ edge (r n i) ≫ M) := by
  simp only [Tests, leg, joinInv, product_iff]
  constructor
  · intro H n
    obtain ⟨c, hc, hl⟩ := (existsUnique_discreteCone (X := nerve D)
      (ComposableArrows.mk₀ (a n)) (fun i ↦ edge (r n i)) fun i ↦
        (edge_source (r n i)).trans (SSet.yonedaEquiv_symm_zero _)).exists
    refine ⟨c ≫ M, by erw [← Category.assoc, hc, SSet.const_comp],
      fun j ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) (hl j)),
      H (pt n) _ ((nerveMap_app_mk₀ p (a n)).trans (congrArg ComposableArrows.mk₀ (h.obj n)))
        c hc (fun j ↦ (hl j).symm ▸ hr n j) ?_⟩
    intro j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap.{u,u} p) (hl j)).trans (h.over n j))
  · rintro H ⟨n⟩ s hs c hc _ hl
    obtain ⟨x, rfl⟩ := (nerveEquiv (C := D)).symm.surjective s
    have hx : p.obj x = pt n := congrArg (fun t : ComposableArrows FinitePointed 0 ↦ t.obj 0) hs
    obtain rfl : x = a n := (h.unique x).trans (congrArg (fun N : FinitePointed ↦ a N.arity) hx)
    obtain ⟨q, hq, he, lim⟩ := H n
    have eq : q = c ≫ M := by
      apply (existsUnique_discreteCone _ (fun i ↦ edge (r n i) ≫ M)
        (fun i ↦ by rw [← Category.assoc, edge_source (r n i)]; exact
          (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv_symm_zero _))).unique
      · exact ⟨hq, he⟩
      · refine ⟨by erw [← Category.assoc, hc, SSet.const_comp], fun j ↦ ?_⟩
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M)
          (h.edge_eq n j _ ((Category.assoc _ _ _).trans (hl j))))
    subst q
    exact lim

private noncomputable abbrev one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (pt 1))

/-- Every simplex over the unary identity is constant. -/
private theorem Projections.unary (h : Projections p a r) :
    IsIso (pullback.snd (nerveMap.{u,u} p) one) := by
  let v : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.const (ComposableArrows.mk₀ (a 1))
  have hv : v ≫ nerveMap p = 𝟙 _ ≫ one := by
    unfold v one
    erw [SSet.const_comp, nerveMap_app_mk₀, h.obj, Category.id_comp]
  refine ⟨pullback.lift v (𝟙 _) hv, ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pullback.lift_fst, Category.id_comp]
  let K := pullback (nerveMap.{u,u} p) one
  have eq (g : K ⟶ nerve D) (hg : g ≫ nerveMap p = pullback.snd (nerveMap p) one ≫ one)
      (s : K _⦋1⦌) : SSet.yonedaEquiv.symm s ≫ g = edge (r 1 ⟨0⟩) := by
    apply h.edge_eq
    rw [Category.assoc, hg]
    unfold one
    erw [SSet.comp_const]
    have hi : FinitePointed.ρ (pt.{u} 1) ⟨0⟩ = 𝟙 _ := rhoOne
    rw [hi]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq (pt 1)).symm).symm
  refine nerve_hom_ext_of_edges fun s ↦ SSet.yonedaEquiv.symm.injective ?_
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  exact (eq _ (by rw [Category.assoc, hv, Category.id_comp]) s).trans
    (eq _ pullback.condition s).symm
noncomputable section

/-- The single color tag in the reviewed statement, with the same fiber orders. -/
private def Tagged := Σ _ : PUnit.{1}, FinitePointed.{u}

private instance : SmallCategory Tagged.{u} where
  Hom A B := AssocOperators.of A.2 ⟶ AssocOperators.of B.2
  id A := 𝟙 (AssocOperators.of A.2)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

private def tag : AssocOperators.{u} ⥤ Tagged.{u} where
  obj A := ⟨PUnit.unit, A.base⟩
  map f := f

private def untag : Tagged.{u} ⥤ AssocOperators.{u} where
  obj A := AssocOperators.of A.2
  map f := f

private abbrev forgetTag := untag.{u} ⋙ AssocOperators.projection
private abbrev t (n : ℕ) : Tagged.{u} := ⟨PUnit.unit, pt n⟩

private def tagIso : nerve AssocOperators.{u} ≅ nerve Tagged.{u} := by
  refine nerveIsoOfInverse tag untag rfl ?_
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) ?_
  · rcases a with ⟨⟨⟩, M⟩
    rfl
  · rintro ⟨⟨⟩, X⟩ ⟨⟨⟩, Y⟩ f
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private def ordinary : Tagged.{u} ⥤ AssociativeOperators.{u} where
  obj A := AssociativeOperators.of A.2
  map f := f

private theorem ordinaryIso : IsIso (nerveMap.{u,u} ordinary.{u}) := by
  let back : AssociativeOperators.{u} ⥤ Tagged.{u} :=
    { obj := fun a ↦ ⟨PUnit.unit, a.1⟩
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have h₁ (a : Tagged.{u}) : (ordinary ⋙ back).obj a = a := by
    rcases a with ⟨⟨⟩, M⟩
    rfl
  have h₂ (a : AssociativeOperators.{u}) : (back ⋙ ordinary).obj a = a :=
    Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  refine (nerveIsoOfInverse ordinary back (CategoryTheory.Functor.ext h₁ ?_)
    (CategoryTheory.Functor.ext h₂ ?_)).isIso_hom
  · rintro ⟨⟨⟩, X⟩ ⟨⟨⟩, Y⟩ f
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rintro ⟨M, c⟩ ⟨N, d⟩ f
    obtain rfl : c = fun _ ↦ PUnit.unit := Subsingleton.elim _ _
    obtain rfl : d = fun _ ↦ PUnit.unit := Subsingleton.elim _ _
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem taggedProjections (b : ∀ n, Ar.{u} n → (t n ⟶ t 1))
    (hb : ∀ n i, forgetTag.map (b n i) = FinitePointed.ρ (pt n) i) :
    Projections forgetTag t b := by
  refine ⟨fun _ ↦ rfl, ?_, fun n i ↦ (edge_map forgetTag _).trans
    (congrArg (fun f : pt n ⟶ pt 1 ↦ edge f) (hb n i)), ?_⟩
  · rintro ⟨⟨⟩, M⟩
    rfl
  intro n i f hf
  have h : forgetTag.map f = forgetTag.map (b n i) := (eq_of_edge_eq hf).trans (hb n i).symm
  let F : AssocOperators.of (pt.{u} n) ⟶ AssocOperators.of (pt 1) := f
  let G : AssocOperators.of (pt.{u} n) ⟶ AssocOperators.of (pt 1) := b n i
  change F.1.1 = G.1.1 at h
  apply AssocOperators.hom_ext h
  have inert : FinitePointed.IsInert G.1.1 := by
    change FinitePointed.IsInert (forgetTag.map (b n i))
    rw [hb]
    exact FinitePointed.isInert_ρ _ i
  intro x y
  have iff (k : AssocOperators.of (pt.{u} n) ⟶ AssocOperators.of (pt 1))
      (hk : k.1.1 = G.1.1) : k.1.2 x y ↔ x = y ∧ ∃ j, G.1.1.toFun (some x) = some j := by
    constructor
    · intro hxy
      obtain ⟨j, hx, hy⟩ := k.2.1 x y hxy
      rw [hk] at hx hy
      exact ⟨Option.some.inj ((inert j).unique hx hy), j, hx⟩
    · rintro ⟨rfl, j, hx⟩
      exact k.2.2.1 _ j (hk.symm ▸ hx)
  exact (iff F h).trans (iff G rfl).symm

private abbrev Δo := (AsSmall.{u} SimplexCategory)ᵒᵖ
private abbrev d (n : ℕ) : Δo.{u} := op (AsSmall.up.obj ⦋n⦌)
private abbrev inc (n : ℕ) (i : Ar.{u} n) : d.{u} n ⟶ d 1 :=
  (AsSmall.up.map (adjacent i.down)).op
private abbrev changeSize : Δo.{u} ≌ Ch04S08S04I010Helpers.DeltaOp.{u} :=
  (AsSmall.equiv (C := SimplexCategory)).symm.op.trans (AsSmall.equiv (C := SimplexCategoryᵒᵖ))
private abbrev cut := Ch04S08S04I010Helpers.cutFunctor.{u}
private abbrev F := changeSize.{u}.functor ⋙ cut ⋙ tag
private abbrev baseCut := F.{u} ⋙ forgetTag

private theorem deltaProjections : Projections baseCut.{u} d inc := by
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟨n⟩⟩⟩
    rfl
  · intro n i
    rw [edge_map]
    exact congrArg (fun f : pt.{u} n ⟶ pt 1 ↦ edge f) (cutAdjacent i.down)
  · intro n i f hf
    have h : baseCut.map f = FinitePointed.ρ (pt n) i := eq_of_edge_eq hf
    have eq := eq_adjacent_of_cut_eq i.down (AsSmall.down.map f.unop) h
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ ↦ (AsSmall.up.map g).op) eq

private abbrev incl := changeSize.{u}.functor ⋙ replacementInclusion cut
private abbrev proj := assocProjection.{u} ⋙ tag

/-- In the labeled replacement the adjacent interval is the unique lift of its projection. -/
private theorem localInc (n : ℕ) (i : Ar.{u} n) :
    IsLocallyCocartesianEdge (nerveMap proj.{u} ≫ nerveMap forgetTag)
      (edge (inc n i) ≫ nerveMap incl) := by
  have hb : nerveMap proj.{u} ≫ nerveMap forgetTag = nerveMap labeledProjection.{u} := by
    rw [nerveComposition]
    rfl
  rw [hb, edge_map]
  let x := incl.obj (d.{u} n)
  obtain ⟨f, hf, hl, _⟩ := labeledInertLift x i
  have eq : incl.map (inc n i) = f := by
    apply (unique_labeledAdjacent x i).unique _ hf
    erw [labeledProjection_map_to_one]
    change 𝟙 _ ≫ _ = _
    erw [Category.id_comp]
    exact cutAdjacent i.down
  rw [eq]
  exact hl

private theorem factorCut : nerveMap incl.{u} ≫ nerveMap proj = nerveMap F := by
  rw [nerveComposition]
  apply congrArg nerveMap
  unfold incl proj assocProjection F cut
  rw [CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc (replacementInclusion _) _ _,
    replacementInclusion_comp_projection]

private theorem inclEquiv : IsCategoricalEquivalence (nerveMap.{u,u} incl.{u}) := by
  let : changeSize.{u}.functor.IsEquivalence := changeSize.isEquivalence_functor
  have h := IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_nerveMap changeSize.{u}.functor)
  exact (nerveComposition changeSize.functor (replacementInclusion cut)) ▸
    h.comp (replacementInclusion_nerveEquivalence cut)

private theorem projFib : IsCategoricalFibration (nerveMap.{u,u} proj.{u}) := by
  let : IsIso (nerveMap.{u,u} tag.{u}) := tagIso.isIso_hom
  rw [show nerveMap proj.{u} = nerveMap assocProjection ≫ nerveMap tag from
    (nerveComposition _ _).symm]
  apply IsCategoricalFibration.of_categoricalFibrations
  exact categoricalFibrations.comp_mem _ _
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
      (replacementProjection_nerveFibration cut)) (categoricalFibrations.of_isIso _)

private theorem unaryCut :
    IsCategoricalEquivalence (pullback.lift
      (pullback.fst (nerveMap F.{u} ≫ nerveMap forgetTag.{u}) one ≫ nerveMap F.{u})
      (pullback.snd (nerveMap F.{u} ≫ nerveMap forgetTag.{u}) one)
      (by rw [Category.assoc, pullback.condition]) :
      _ ⟶ pullback (nerveMap forgetTag.{u}) one) := by
  have h : IsIso (pullback.snd (nerveMap F.{u} ≫ nerveMap forgetTag.{u}) one) :=
    (congrArg (fun f : nerve Δo.{u} ⟶ FinitePointed.nerve.{u} ↦ IsIso (pullback.snd f one))
      (nerveComposition F forgetTag)).mpr deltaProjections.unary
  have h' : IsIso (pullback.snd (nerveMap.{u,u} forgetTag.{u}) one) := by
    let b (n : ℕ) (i : Ar.{u} n) : t n ⟶ t 1 := F.{u}.map (inc n i)
    exact (taggedProjections b (fun n i ↦ cutAdjacent i.down)).unary
  apply IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_postcomp _ (pullback.snd _ _) (categoricalEquivalences.of_isIso _)
  rw [pullback.lift_snd]
  exact categoricalEquivalences.of_isIso _

private theorem inertTagged (hop : IsInfinityOperad (nerveMap.{u,u} forgetTag.{u}))
    {b : ∀ n, Ar.{u} n → (t.{u} n ⟶ t 1)} (h : Projections forgetTag t b)
    (n : ℕ) (i : Ar.{u} n) :
    HASpec.Ch04S05S01.isInertEdge (nerveMap.{u,u} forgetTag.{u}) (edge (b n i)) := by
  obtain ⟨y, e, he, hc⟩ := hop.1 (pt n) (pt 1) _ (FinitePointed.isInert_ρ _ i)
    (ComposableArrows.mk₀ (t n)) (nerveMap_app_mk₀.{u,u} forgetTag (t n))
  have eq := h.edge_eq n i (SSet.yonedaEquiv.symm e.edge)
    ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm he))
  exact ⟨⟨_, _, _, h.over n i, FinitePointed.isInert_ρ _ i⟩, eq ▸ hc⟩

set_option maxHeartbeats 1600000 in
/-- HA 4.1.2.10, pp. 463–464. Restriction is along the original Cut functor. -/
public theorem assocMonoidEquivMonoid : HASpec.assocMonoidEquivMonoid.{u} := by
  unfold HASpec.assocMonoidEquivMonoid
  intro rho A mkA hom rel idRel relId assocRel delta ND NA obj edgeIncl rhoA isCut
    product finite assocMon mon MonA Mon
  have hF : isCut F.{u} := by
    refine ⟨fun _ ↦ rfl, ?_⟩
    intro n m α
    have eq : 𝟙 _ ≫ F.{u}.map (AsSmall.up.map α).op ≫ 𝟙 _ =
        F.{u}.map (AsSmall.up.map α).op := (Category.id_comp _).trans (Category.comp_id _)
    dsimp only
    erw [eq]
    exact ⟨fun i j ↦ cutMapFun_eq_some α i j, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨_, _, uniq, _⟩ := cutFunctor.{u}.2
  obtain ⟨G, hG, happrox⟩ := cutIsApproximation.{u}
  have same : G = F.{u} := (uniq G hG).trans (uniq F hF).symm
  subst G
  let : IsIso (nerveMap.{u,u} ordinary.{u}) := ordinaryIso
  have hop : IsInfinityOperad (nerveMap.{u,u} forgetTag.{u}) :=
    (IsInfinityOperad.of_isIso isInfinityOperad_associative.{u} (nerveMap.{u,u} ordinary.{u})
      (nerveComposition ordinary.{u} AssociativeOperators.projection)).choose_spec
  have hw : HASpec.Ch02S03S03.isWeakApproximation (nerveMap.{u,u} forgetTag.{u}) (nerveMap F.{u}) := by
    apply approximationImpliesWeakApproximation _ _ hop
    obtain ⟨Y, hY, i, g, w, hi, hg, hl, ha⟩ := happrox
    refine ⟨Y, hY, i, g, w, hi, hg, ?_, ?_⟩
    · intro c N hN j
      obtain ⟨y, e, he, hc, ht⟩ := hl c N hN j
      exact ⟨SSet.yonedaEquiv.symm e.edge, e.δ_one_yonedaEquiv_symm.trans
        (SSet.yonedaEquiv_symm_zero _), (SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm he), hc, ht⟩
    · intro c α ht ha'
      let e := Edge.mk (SSet.yonedaEquiv α) (x₁ := g.app (op ⦋0⦌) c)
        (x₀ := NA.δ 1 (SSet.yonedaEquiv α)) rfl (by
          erw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const]
          rfl)
      have he : SSet.yonedaEquiv.symm e.edge = α := Equiv.symm_apply_apply _ _
      obtain ⟨y, l, h, hc⟩ := ha c _ e (by rw [he]; exact ha')
      exact ⟨SSet.yonedaEquiv.symm l.edge, l.δ_zero_yonedaEquiv_symm.trans
        (SSet.yonedaEquiv_symm_zero _), (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h).trans he), hc⟩
  refine ⟨F, hF, ?_⟩
  intro C hC hp
  -- Apply 2.4.2.11 to the labeled replacement, retaining precomposition by F.
  have res := monoidsOfWeakApproximation _ _ _ _ hop hw unaryCut _
    (nerveMap.{u,u} incl.{u}) (nerveMap.{u,u} proj.{u}) factorCut inclEquiv projFib C (allProducts hp)
  have hA := taggedProjections.{u} rhoA (fun _ _ ↦ rfl)
  have hD := deltaProjections.{u}
  let span {X : SSet.{u}} (P : (X ⟶ C) → Prop) := fullSubcategory ((ihom X).obj C) fun v ↦
    P ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv v))
  let source := span (Tests (nerveMap.{u,u} forgetTag.{u})
    (HASpec.Ch04S05S01.isInertEdge (nerveMap forgetTag)))
  let eligible (e : (Δ[1] : SSet.{u}) ⟶ ND) :=
    IsLocallyCocartesianEdge (nerveMap proj.{u} ≫ nerveMap forgetTag) (e ≫ nerveMap incl)
  let target := span (Tests (nerveMap F.{u} ≫ nerveMap forgetTag) eligible)
  -- Equality of the spanning predicates identifies the subcomplexes in every degree.
  have src : source = MonA C := by
    apply congrArg (@span NA)
    funext M
    exact propext (hA.tests (inertTagged hop hA) M)
  have dst : target = Mon C := by
    apply congrArg (@span ND)
    funext X
    rw [nerveComposition]
    have eq : edgeIncl = inc.{u} := by
      funext n j
      apply congrArg (fun f : ⦋1⦌ ⟶ ⦋n⦌ ↦ (AsSmall.up.map f).op)
      apply SimplexCategory.Hom.ext
      ext k
      change Fin 2 at k
      fin_cases k <;> rfl
    unfold mon
    rw [eq]
    exact propext (hD.tests (P := eligible) localInc X)
  change ∃ θ : (source : SSet.{u}) ⟶ (target : SSet.{u}),
    θ ≫ target.ι = source.ι ≫ (pre (nerveMap F.{u})).app C ∧ IsCategoricalEquivalence θ at res
  rw [src, dst] at res
  exact res

end

end HABook
