module

public import HigherAlgebra.Localization.OvercategoryCriterion
public import HigherAlgebra.SimplicialCategory.NerveStrictCones
public import HigherAlgebra.SimplicialSet.PresheafElementsEquivalences
import HigherAlgebra.SimplicialSet.OvercategorySimplices
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

/-!
# The simplicial nerve as a localization

Let `C` be a simplicial category whose mapping spaces are Kan complexes, and let `φ` be a functor
from a small category `C₀` to the underlying category of `C`. We give a criterion for the map from
the nerve of `C₀` to the simplicial nerve of `C` to be a localization.

Let `y` be an object of `C₀`. The mapping spaces to the image of `y` form a simplicial presheaf on
`C₀`. We compare the diagonal of its elements with the base change of the overcategory of `y` in the
nerve of `C`. A chain of elements is a chain of `C₀` with a simplex of the mapping space at its last
object, and it gives the simplex of the module `HigherAlgebra.SimplicialCategory.NerveStrictCones`.
This comparison is a weak homotopy equivalence on the fibers over the vertices of the nerve of `C₀`.

If the mapping spaces to `y` are weakly equivalent to a simplicial presheaf that is represented in
every degree, by the targets of morphisms from `y` in `W`, then the overcategory of `y` is generated
by `y` after inverting `W`. So the criterion for localizations by overcategories applies.
-/

public section

open CategoryTheory Limits Opposite
open HigherToposTheory hiding rightMappingSpace
open HigherToposTheory.BisimplicialDiagonal
open HigherAlgebra.Localization HigherAlgebra.Overcategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

variable {C₀ C : Type u} [SmallCategory C₀] [SmallCategory C] [SimplicialCategory C]

/-- The functor from the nerve of `C₀` to the simplicial nerve of `C` that belongs to a functor
`φ`. -/
noncomputable abbrev toSimplicialNerve (φ : C₀ ⥤ C) : nerve C₀ ⟶ SimplicialNerve C :=
  nerveMap φ ≫ ordinaryToSimplicialNerve C

/-- The mapping spaces from the values of a functor `φ` to an object `y` as a simplicial presheaf on
the source of `φ`. -/
abbrev mapPresheaf (φ : C₀ ⥤ C) (y : C) : C₀ᵒᵖ ⥤ SSet.{u} :=
  φ.op ⋙ (eHomFunctor SSet.{u} C).flip.obj y

variable (φ : C₀ ⥤ C) (y : C₀)

/-- The vertex of the nerve of `C₀` at `y`. -/
private abbrev base (y : C₀) : (nerve C₀) _⦋0⦌ := nerveEquiv.symm y

/-- The vertex of the simplicial nerve at the image of `y`. -/
private noncomputable abbrev vertexAt : (SimplicialNerve C) _⦋0⦌ :=
  (toSimplicialNerve φ).app (op ⦋0⦌) (base y)

private theorem vertexAt_eq : vertexAt φ y = nerveVertex (φ.obj y) :=
  congrArg ((ordinaryToSimplicialNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The overcategory of the vertex at `y`. -/
private noncomputable abbrev overAt : SSet.{u} :=
  leftJoinExtensions (SSet.const (vertexAt φ y) : (Δ[0] : SSet.{u}) ⟶ SimplicialNerve C)

/-- The set of `n`-simplices of the diagonal of the elements of the mapping spaces to `y`. -/
private abbrev Elt (n : ℕ) : Type u :=
  ComposableArrows (mapPresheaf φ (φ.obj y) ⋙ (evaluation _ _).obj (op ⦋n⦌)).Elementsᵒᵖ n

variable {φ y}

/-- The simplex of the nerve that belongs to a chain of elements. -/
private noncomputable def coneOf {n : ℕ} (c : Elt φ y n) : (SimplicialNerve C) _⦋n + 1⦌ :=
  strictCone (c ⋙ (Functor.Elements.π _).leftOp ⋙ φ) (c.obj (Fin.last n)).unop.val

private theorem exists_toSimplex_eq {n : ℕ} (c : Elt φ y n) :
    ∃ s : (overAt φ y) _⦋n⦌, toSimplex s = coneOf c :=
  (exists_toSimplex_eq_iff _).2 ((last_strictCone _ _).trans (vertexAt_eq φ y).symm)

private theorem coneOf_map {n l : ℕ} (c : Elt φ y n) (α : ⦋l⦌ ⟶ ⦋n⦌) :
    (SimplicialNerve C).map
        (SimplexCategory.mkHom (RightMappingSpace.extendLast α.toOrderHom)).op (coneOf c) =
      coneOf (ComposableArrows.whiskerLeft (c ⋙ (NatTrans.mapElements (Functor.whiskerLeft
        (mapPresheaf φ (φ.obj y)) ((evaluation _ _).map α.op))).op)
          α.toOrderHom.monotone.functor) := by
  refine (strictCone_map α _ _).trans (congrArg (strictCone _) ?_)
  let g := (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last l))))).unop
  exact (NatTrans.naturality_apply ((mapPresheaf φ (φ.obj y)).map g.hom) α.op _).trans
    (congrArg (((mapPresheaf φ (φ.obj y)).obj _).map α.op) g.map_val)

variable (φ y)

/-- The simplex of the overcategory that belongs to a chain of elements. -/
private noncomputable def toOver :
    (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).left ⟶ overAt φ y where
  app n := ↾fun c ↦ (exists_toSimplex_eq (φ := φ) (y := y) (n := n.unop.len) c).choose
  naturality n l α := ConcreteCategory.hom_ext _ _ fun c ↦ by
    apply toSimplex_injective
    refine (exists_toSimplex_eq (φ := φ) (y := y) (n := l.unop.len) _).choose_spec.trans ?_
    refine Eq.trans ?_ (toSimplex_map α.unop _).symm
    refine Eq.trans ?_ (congrArg _
      (exists_toSimplex_eq (φ := φ) (y := y) (n := n.unop.len) c).choose_spec.symm)
    exact (coneOf_map (φ := φ) (y := y) (n := n.unop.len) (l := l.unop.len) c α.unop).symm

private theorem toSimplex_toOver {n : ℕ} (c : Elt φ y n) :
    toSimplex ((toOver φ y).app (op ⦋n⦌) c) = coneOf c :=
  (exists_toSimplex_eq c).choose_spec

private theorem toOver_projection : toOver φ y ≫ leftJoinExtensionsProjection _ =
    (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).hom ≫ toSimplicialNerve φ :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
    refine (δ_last_toSimplex _).symm.trans ?_
    refine (congrArg _ (toSimplex_toOver φ y (n := n.unop.len) c)).trans ?_
    exact δ_last_strictCone _ _

/-- The comparison of the elements of the mapping spaces with the overcategory. -/
private noncomputable def comparison : diagonalOver (elementsOver (mapPresheaf φ (φ.obj y))) ⟶
    overcategoryBaseChange (toSimplicialNerve φ) (base y) :=
  Over.homMk (pullback.lift (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).hom (toOver φ y)
    (toOver_projection φ y).symm) (pullback.lift_fst _ _ _)

/-- The inclusion of the mapping space from the image of `x` in the diagonal of the elements. -/
private noncomputable def fiberInclusion (x : C₀) : (φ.obj x ⟶[SSet.{u}] φ.obj y) ⟶
    (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).left where
  app n := ↾fun σ ↦ PresheafElements.chain (n := n.unop.len)
    (F := mapPresheaf φ (φ.obj y) ⋙ (evaluation _ _).obj n) (constChain x n.unop.len) σ
  naturality n l α := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    let P := mapPresheaf φ (φ.obj y)
    let c := PresheafElements.chain (n := n.unop.len) (F := P ⋙ (evaluation _ _).obj n)
      (constChain x n.unop.len) σ
    let d : ComposableArrows (P ⋙ (evaluation _ _).obj l).Elementsᵒᵖ l.unop.len :=
      ComposableArrows.whiskerLeft (c ⋙ (NatTrans.mapElements
        (Functor.whiskerLeft P ((evaluation _ _).map α))).op) α.unop.toOrderHom.monotone.functor
    have h : (P.obj (op x)).map α ((P.map (𝟙 (op x))).app n σ) = (P.obj (op x)).map α σ := by
      rw [P.map_id]
      rfl
    exact (congrArg (PresheafElements.chain (F := P ⋙ (evaluation _ _).obj l)
      (constChain x l.unop.len)) h).symm.trans (PresheafElements.chain_eq d)

private theorem isPullback_fiberInclusion (x : C₀) :
    IsPullback (fiberInclusion φ y x) (SSet.stdSimplex.isTerminalObj₀.from _)
      (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).hom (SSet.const (base x)) := by
  refine IsPullback.of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun σ σ' h ↦ PresheafElements.chain_injective _ h.1, fun c t h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := PresheafElements.exists_chain_eq (constChain x n.unop.len) (c := c) h
  exact ⟨σ, hσ, ConcreteCategory.congr_hom (congrArg (fun g : Δ[0] ⟶ Δ[0] ↦ g.app n)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]))) t⟩

/-- The inclusion of the mapping space in the fiber of the base change of the overcategory. -/
private noncomputable def toFiber (x : C₀) : (φ.obj x ⟶[SSet.{u}] φ.obj y) ⟶
    pullback (leftJoinExtensionsProjection
      (SSet.const (vertexAt φ y) : (Δ[0] : SSet.{u}) ⟶ SimplicialNerve C))
        (SSet.const (vertexAt φ x) : (Δ[0] : SSet.{u}) ⟶ SimplicialNerve C) :=
  pullback.lift (fiberInclusion φ y x ≫ toOver φ y) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, toOver_projection, ← Category.assoc, (isPullback_fiberInclusion φ y x).w,
      Category.assoc, SSet.const_comp])

private theorem weakEquivalence_toFiber [(SimplicialNerve C).Quasicategory] (x : C₀)
    [(φ.obj x ⟶[SSet.{u}] φ.obj y).KanComplex] :
    simplicialGeometricWeakEquivalences (toFiber φ y x) := by
  refine weakEquivalence_of_strictCone φ (vertexAt_eq φ x) (vertexAt_eq φ y) _ fun n σ ↦ ?_
  have h : toFiber φ y x ≫ pullback.fst _ _ = fiberInclusion φ y x ≫ toOver φ y :=
    pullback.lift_fst _ _ _
  refine (congrArg toSimplex (ConcreteCategory.congr_hom
    (congrArg (fun g : _ ⟶ overAt φ y ↦ g.app (op ⦋n⦌)) h) σ)).trans ?_
  refine (toSimplex_toOver φ y (n := n) _).trans (congrArg (strictCone (constChain x n ⋙ φ)) ?_)
  exact PresheafElements.chain_last (F := mapPresheaf φ (φ.obj y) ⋙ (evaluation _ _).obj (op ⦋n⦌))
    (constChain x n) σ

/-- The comparison with the overcategory is an equivalence after inverting any set of edges. -/
private theorem isEquivalenceAfterInverting_comparison [(SimplicialNerve C).Quasicategory]
    (hy : ∀ x, (φ.obj x ⟶[SSet.{u}] φ.obj y).KanComplex) (W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C₀)) :
    IsEquivalenceAfterInverting W (comparison φ y) := by
  refine isEquivalenceAfterInverting_of_fibers _ ?_ (fun x ↦
    simplicialGeometricWeakEquivalences_fiberToUndercategory_diagonalOver _
      (rightFibrations_elementsOver_hom _) x) fun x ↦ ?_
  · exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (rightFibrations_leftJoinExtensionsProjection _)
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    have := hy x
    let θ := toSimplicialNerve φ
    let r := leftJoinExtensionsProjection (SSet.const (vertexAt φ y) : (Δ[0] : SSet.{u}) ⟶ _)
    let v : (Δ[0] : SSet.{u}) ⟶ nerve C₀ := SSet.const (base x)
    have h₁ : IsPullback (pullback.fst (pullback.fst θ r) v ≫ pullback.snd θ r)
        (pullback.snd (pullback.fst θ r) v) r (SSet.const (vertexAt φ x)) := by
      have h := (IsPullback.of_hasPullback (pullback.fst θ r) v).paste_horiz
        (IsPullback.of_hasPullback θ r).flip
      rwa [SSet.const_comp] at h
    have h₂ := isPullback_fiberInclusion φ y x
    refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk h₂.isoPullback h₁.isoPullback.symm ?_)).1 (weakEquivalence_toFiber φ y x)
    let f := vertexFiberMap (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).hom
      (overcategoryBaseChange θ (base y)).hom (comparison φ y).left (Over.w (comparison φ y)) v
    change h₂.isoPullback.hom ≫ f = toFiber φ y x ≫ h₁.isoPullback.inv
    rw [Iso.eq_comp_inv]
    have f₁ : f ≫ pullback.fst (pullback.fst θ r) v = pullback.fst _ _ ≫ (comparison φ y).left :=
      pullback.lift_fst _ _ _
    have f₂ : (comparison φ y).left ≫ pullback.snd θ r = toOver φ y := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    rw [Category.assoc, Category.assoc, h₁.isoPullback_hom_fst, reassoc_of% f₁, f₂,
      h₂.isoPullback_hom_fst_assoc]

/-- The identity of the image of `y` in each degree of the mapping space, as an element of the
simplicial presheaf. -/
private noncomputable def unitMap : (Functor.const SimplexCategoryᵒᵖ).obj
    (Over.mk (SSet.const (base y) : (Δ[0] : SSet.{u}) ⟶ nerve C₀)) ⟶
      elementsOver (mapPresheaf φ (φ.obj y)) where
  app n := PresheafElements.vertexOver (op (Functor.elementsMk
    (mapPresheaf φ (φ.obj y) ⋙ (evaluation _ _).obj (op ⦋0⦌)) (op y) (homVertex (𝟙 (φ.obj y))))) ≫
      (elementsOver (mapPresheaf φ (φ.obj y))).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n l α := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((elementsOver (mapPresheaf φ (φ.obj y))).map_comp
      (SimplexCategory.const n.unop ⦋0⦌ 0).op α)

private theorem toDiagonalOver_comparison : toDiagonalOver (unitMap φ y) ≫ comparison φ y =
    toOvercategoryBaseChange (toSimplicialNerve φ) (base y) := by
  let a : (Δ[0] : SSet.{u}) ⟶ (diagonalOver (elementsOver (mapPresheaf φ (φ.obj y)))).left :=
    (toDiagonalOver (unitMap φ y)).left
  let c₀ : Elt φ y 0 := SSet.yonedaEquiv a
  have h : (toOver φ y).app (op ⦋0⦌) c₀ = pointOvercategoryIdentity (vertexAt φ y) := by
    apply toSimplex_injective
    rw [toSimplex_toOver, toSimplex_pointOvercategoryIdentity, vertexAt_eq]
    refine Eq.trans ?_ (strictCone_homVertex_id φ y)
    have h' : (φ.obj y ⟶[SSet.{u}] φ.obj y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (homVertex (𝟙 (φ.obj y))) = homVertex (𝟙 (φ.obj y)) := by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    exact congrArg (strictCone (constChain y 0 ⋙ φ)) h'
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (Over.w (toDiagonalOver (unitMap φ y) ≫ comparison φ y)).trans
      (Over.w (toOvercategoryBaseChange (toSimplicialNerve φ) (base y))).symm
  · refine Eq.trans (b := a ≫ toOver φ y) ?_ (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    · exact congrArg (a ≫ ·) (pullback.lift_snd _ _ _)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact h

/-- Suppose that the mapping spaces to the image of `y` are Kan complexes, and that they are weakly
equivalent to a simplicial presheaf `Q` on `C₀`. Suppose that every degree of `Q` is represented by
an object `z`, and that the image of the identity of `y` is given by a morphism `y ⟶ z` in `W`. Then
`y` is equivalent to the base change of the overcategory of its image after inverting `W`. -/
theorem isEquivalenceAfterInverting_toOvercategoryBaseChange [(SimplicialNerve C).Quasicategory]
    (hy : ∀ x, (φ.obj x ⟶[SSet.{u}] φ.obj y).KanComplex) {W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C₀)}
    {Q : C₀ᵒᵖ ⥤ SSet.{u}} (η : mapPresheaf φ (φ.obj y) ⟶ Q)
    (hη : ∀ x, simplicialGeometricWeakEquivalences (η.app x))
    (hQ : ∀ n : ℕ, ∃ (t : (Q ⋙ (evaluation _ _).obj (op ⦋n⦌)).Elementsᵒᵖ) (_ : IsTerminal t)
      (f : y ⟶ t.unop.obj.unop), (Q.map f.op).app (op ⦋n⦌) t.unop.val =
        (Q.obj (op y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          ((η.app (op y)).app (op ⦋0⦌) (homVertex (𝟙 (φ.obj y)))) ∧
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∈ W) :
    IsEquivalenceAfterInverting W
      (toOvercategoryBaseChange (toSimplicialNerve φ) (nerveEquiv.symm y)) := by
  change IsEquivalenceAfterInverting W (toOvercategoryBaseChange (toSimplicialNerve φ) (base y))
  rw [← toDiagonalOver_comparison]
  refine IsEquivalenceAfterInverting.comp ?_ (isEquivalenceAfterInverting_comparison φ y hy W)
  refine (isEquivalenceAfterInverting_diagonalOverMap_elementsOverMap η hη W).of_postcomp ?_
  have h : toDiagonalOver (unitMap φ y) ≫ diagonalOverMap (elementsOverMap η) =
      toDiagonalOver (unitMap φ y ≫ elementsOverMap η) := rfl
  rw [h]
  refine isEquivalenceAfterInverting_toDiagonalOver _ fun n ↦ ?_
  induction n using Opposite.rec with | op n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨t, ht, f, hf, hW⟩ := hQ n
  let G := Q ⋙ (evaluation _ _).obj (op ⦋n⦌)
  let s : G.Elementsᵒᵖ := op (Functor.elementsMk G (op y) ((η.app (op y)).app (op ⦋n⦌)
    ((φ.obj y ⟶[SSet.{u}] φ.obj y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (homVertex (𝟙 (φ.obj y))))))
  let g : s ⟶ t := (Functor.Elements.homMk f.op (hf.trans
    ((η.app (op y)).naturality_apply (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op _).symm)).op
  exact PresheafElements.isEquivalenceAfterInverting_vertexOver_of_hom g hW
    (PresheafElements.isEquivalenceAfterInverting_vertexOver ht W)

/-- Let `φ` be a functor from a small category `C₀` to a simplicial category `C` whose mapping
spaces are Kan complexes. Suppose that `φ` is surjective on objects and sends the morphisms in `W`
to equivalences. Suppose that, for every object `y` of `C₀`, the mapping spaces to the image of `y`
are weakly equivalent to a simplicial presheaf on `C₀` that is represented in every degree by the
target of a morphism `y ⟶ z` in `W`. Then the map from the nerve of `C₀` to the simplicial nerve of
`C` is the localization at `W`. -/
theorem isLocalizationAt_toSimplicialNerve [(SimplicialNerve C).Quasicategory]
    (hC : ∀ x y : C₀, (φ.obj x ⟶[SSet.{u}] φ.obj y).KanComplex) (hφ : Function.Surjective φ.obj)
    {W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C₀)}
    (hW : ∀ w ∈ W, IsEquivalenceEdge (w ≫ toSimplicialNerve φ))
    (h : ∀ y : C₀, ∃ (Q : C₀ᵒᵖ ⥤ SSet.{u}) (η : mapPresheaf φ (φ.obj y) ⟶ Q),
      (∀ x, simplicialGeometricWeakEquivalences (η.app x)) ∧
      ∀ n : ℕ, ∃ (t : (Q ⋙ (evaluation _ _).obj (op ⦋n⦌)).Elementsᵒᵖ) (_ : IsTerminal t)
        (f : y ⟶ t.unop.obj.unop), (Q.map f.op).app (op ⦋n⦌) t.unop.val =
          (Q.obj (op y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
            ((η.app (op y)).app (op ⦋0⦌) (homVertex (𝟙 (φ.obj y)))) ∧
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∈ W) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) (toSimplicialNerve φ) := by
  refine isLocalizationAt_of_isEquivalenceAfterInverting hW (fun m ↦ ?_) fun y ↦ ?_
  · obtain ⟨y, hy⟩ := hφ (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C) m)
    refine ⟨base y, (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C)).injective ?_⟩
    exact (congrArg (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C)) (vertexAt_eq φ y)).trans
      ((coherentNerveVertexEquiv_nerveVertex _).trans hy)
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨Q, η, hη, hQ⟩ := h y
    exact isEquivalenceAfterInverting_toOvercategoryBaseChange φ y (fun x ↦ hC x y) η hη hQ

end HigherAlgebra.SimplicialCategory
