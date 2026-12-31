module

public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence

/-!
# Functors between simplicial subcategories

Let `C` and `D` be simplicial categories, and consider the simplicial subcategories given by the
objects with a property `P` or `P'` and the vertices of the mapping spaces with a property `R` or
`R'`. A simplicial functor `F : C ⟶ D` that respects these properties restricts to a simplicial
functor between the subcategories (`restrictSimplicialFunctor`). We give a criterion for the map
between the subcategories of the nerves to be an equivalence
(`exists_categoricalEquivalences_nerveSubcategory`): the maps of mapping spaces are weak homotopy
equivalences, and every object with the property `P'` is equivalent, inside the subcategory, to the
value of `F` at an object with the property `P`.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra MonoidalCategory
  Opposite SSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {C D : SmallSimplicialCategory.{u}} {P : C → Prop}
  {R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop} {P' : D → Prop}
  {R' : ∀ x y : D, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop}

section

variable (h : IsSimplicialSubcategoryData P R) (h' : IsSimplicialSubcategoryData P' R')
  (F : C ⟶ D) (hP : ∀ x, P x → P' (F.obj x))
  (hR : ∀ x y, P x → P y → ∀ v, R x y v → R' (F.obj x) (F.obj y) ((F.map x y).app (op ⦋0⦌) v))

omit h h' in
include hR in
/-- A simplicial functor that respects the properties of maps respects the mapping spaces of the
subcategories. -/
theorem range_vertexSpannedSubcomplex_ι_comp_map_le (x y : C) (hx : P x) (hy : P y) :
    Subcomplex.range ((vertexSpannedSubcomplex (R x y)).ι ≫ F.map x y) ≤
      vertexSpannedSubcomplex (R' (F.obj x) (F.obj y)) :=
  (range_le_vertexSpannedSubcomplex_iff _ _).2 fun v ↦ hR _ _ hx hy v.1
    ((mem_vertexSpannedSubcomplex_zero_iff _ _).1 v.2)

/-- The restriction of a simplicial functor to simplicial subcategories. -/
@[expose] def restrictSimplicialFunctor : h.simplicialSubcategory ⟶ h'.simplicialSubcategory where
  obj x := ⟨F.obj x.1, hP x.1 x.2⟩
  map x y := Subcomplex.lift ((vertexSpannedSubcomplex (R x.1 y.1)).ι ≫ F.map x.1 y.1)
    (range_vertexSpannedSubcomplex_ι_comp_map_le F hR x.1 y.1 x.2 y.2)
  map_id x := by
    refine (cancel_mono (vertexSpannedSubcomplex (R' (F.obj x.1) (F.obj x.1))).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ F.map x.1 x.1) (h.simplicialSubcategoryInclusion.map_id x)).trans ?_
    exact (F.map_id x.1).trans (h'.simplicialSubcategoryInclusion.map_id ⟨F.obj x.1, _⟩).symm
  map_comp x y z := by
    refine (cancel_mono (vertexSpannedSubcomplex (R' (F.obj x.1) (F.obj z.1))).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ F.map x.1 z.1)
      (h.simplicialSubcategoryInclusion.map_comp x y z)).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (F.map_comp x.1 y.1 z.1)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (h'.simplicialSubcategoryInclusion.map_comp ⟨F.obj x.1, hP _ x.2⟩ ⟨F.obj y.1, hP _ y.2⟩
        ⟨F.obj z.1, hP _ z.2⟩)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ eComp SSet.{u} (F.obj x.1) (F.obj y.1) (F.obj z.1)) ?_
    refine (tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact congrArg₂ (· ⊗ₘ ·) (Subcomplex.lift_ι _ _).symm (Subcomplex.lift_ι _ _).symm

/-- The restriction is compatible with the inclusions. -/
theorem restrictSimplicialFunctor_comp_inclusion :
    restrictSimplicialFunctor h h' F hP hR ≫ h'.simplicialSubcategoryInclusion =
      h.simplicialSubcategoryInclusion ≫ F := by
  refine EnrichedFunctor.ext (V := SSet.{u}) (fun x ↦ (rfl : F.obj x.1 = F.obj x.1))
    fun x y ↦ ?_
  exact (Category.comp_id _).trans (Subcomplex.lift_ι _
    (range_vertexSpannedSubcomplex_ι_comp_map_le F hR x.1 y.1 x.2 y.2))

end

/-- Two vertices of a subcomplex spanned by vertices are in the same component if they are
joined by an edge of the simplicial set. -/
private theorem mk_eq_mk_of_edge {X : SSet.{u}} {Q : X _⦋0⦌ → Prop}
    {a b : (vertexSpannedSubcomplex Q : SSet.{u}) _⦋0⦌} (e : SSet.Edge a.1 b.1) :
    π₀.mk a = π₀.mk b := by
  have he : e.edge ∈ (vertexSpannedSubcomplex Q).obj (op ⦋1⦌) := by
    intro i
    obtain rfl | rfl : i = SimplexCategory.δ 1 ∨ i = SimplexCategory.δ 0 := by
      have h (j : Fin 2) (hj : i.toOrderHom 0 = j) : i = SimplexCategory.δ j.rev := by
        ext k
        fin_cases k
        subst hj
        change (i.toOrderHom 0).1 = (Fin.succAbove (i.toOrderHom 0).rev 0).1
        generalize i.toOrderHom 0 = l
        fin_cases l <;> rfl
      obtain hj | hj : i.toOrderHom 0 = 0 ∨ i.toOrderHom 0 = 1 := by
        generalize i.toOrderHom 0 = l
        fin_cases l <;> simp
      · exact Or.inl (h _ hj)
      · exact Or.inr (h _ hj)
    · exact cast (congrArg Q e.src_eq.symm) ((mem_vertexSpannedSubcomplex_zero_iff _ _).1 a.2)
    · exact cast (congrArg Q e.tgt_eq.symm) ((mem_vertexSpannedSubcomplex_zero_iff _ _).1 b.2)
  exact π₀.sound (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))

/-- **Equivalences between subcategories of nerves.** Let `F` be a simplicial functor between
simplicial categories whose mapping spaces are Kan complexes, and suppose that it respects the
properties of objects and of maps. If `F` is a weak homotopy equivalence on the mapping spaces
of the subcategories, and if every object with the property `P'` is equivalent to the value of `F`
at an object with the property `P`, then `F` gives an equivalence between the subcategories of the
nerves. -/
theorem exists_categoricalEquivalences_nerveSubcategory (h : IsSimplicialSubcategoryData P R)
    (h' : IsSimplicialSubcategoryData P' R') (F : C ⟶ D)
    [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex] [∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex]
    (hRe : ∀ (x y : C) (e : (x ⟶[SSet.{u}] y) _⦋1⦌), P x → P y →
      (R x y ((x ⟶[SSet.{u}] y).δ 1 e) ↔ R x y ((x ⟶[SSet.{u}] y).δ 0 e)))
    (hRe' : ∀ (x y : D) (e : (x ⟶[SSet.{u}] y) _⦋1⦌), P' x → P' y →
      (R' x y ((x ⟶[SSet.{u}] y).δ 1 e) ↔ R' x y ((x ⟶[SSet.{u}] y).δ 0 e)))
    (hP : ∀ x, P x → P' (F.obj x))
    (hF : ∀ x y, P x → P y → ∃ f : (vertexSpannedSubcomplex (R x y) : SSet.{u}) ⟶
      (vertexSpannedSubcomplex (R' (F.obj x) (F.obj y)) : SSet.{u}),
        f ≫ (vertexSpannedSubcomplex _).ι = (vertexSpannedSubcomplex _).ι ≫ F.map x y ∧
          simplicialGeometricWeakEquivalences f)
    (hS : ∀ y, P' y → ∃ (x : C) (f : (F.obj x ⟶[SSet.{u}] y) _⦋0⦌)
      (g : (y ⟶[SSet.{u}] F.obj x) _⦋0⦌), P x ∧ R' _ _ f ∧ R' _ _ g ∧
        Nonempty (SSet.Edge (compVertex f g) (idVertex (F.obj x))) ∧
          Nonempty (SSet.Edge (compVertex g f) (idVertex y))) :
    ∃ θ : (nerveSubcategory P R : SSet.{u}) ⟶ (nerveSubcategory P' R' : SSet.{u}),
      θ ≫ (nerveSubcategory P' R').ι = (nerveSubcategory P R).ι ≫ simplicialNerveFunctor.map F ∧
        categoricalEquivalences θ := by
  have hR (x y) (hx : P x) (hy : P y) (v) (hv : R x y v) :
      R' (F.obj x) (F.obj y) ((F.map x y).app (op ⦋0⦌) v) := by
    obtain ⟨f, hf, -⟩ := hF x y hx hy
    let v' : (vertexSpannedSubcomplex (R x y) : SSet.{u}) _⦋0⦌ :=
      ⟨v, (mem_vertexSpannedSubcomplex_zero_iff _ _).2 hv⟩
    have h₁ := ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hf (op ⦋0⦌)) v'
    have h₂ := (mem_vertexSpannedSubcomplex_zero_iff _ _).1 (f.app _ v').2
    exact cast (congrArg (R' _ _) h₁) h₂
  let G := restrictSimplicialFunctor h h' F hP hR
  have hK (x y : h.simplicialSubcategory) : (x ⟶[SSet.{u}] y).KanComplex :=
    CompactlyGeneratedEquivalence.kanComplex_vertexSpannedSubcomplex
      fun e ↦ hRe _ _ e x.2 y.2
  have hK' (x y : h'.simplicialSubcategory) : (x ⟶[SSet.{u}] y).KanComplex :=
    CompactlyGeneratedEquivalence.kanComplex_vertexSpannedSubcomplex
      fun e ↦ hRe' _ _ e x.2 y.2
  have hG : IsCategoricalEquivalence (simplicialNerveFunctor.map G) := by
    rw [← SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve]
    refine (SimplicialFunctor.isGeometricEquivalence_iff G).2 ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
    · obtain ⟨f, hf, hf'⟩ := hF x.1 y.1 x.2 y.2
      have : G.map x y = f :=
        (cancel_mono (vertexSpannedSubcomplex (R' (F.obj x.1) (F.obj y.1))).ι).1
          ((Subcomplex.lift_ι _
            (range_vertexSpannedSubcomplex_ι_comp_map_le F hR x.1 y.1 x.2 y.2)).trans hf.symm)
      refine cast (congrArg (fun k ↦ IsIso (simplicialGeometricWeakEquivalences.Q.map k))
        this.symm) ?_
      exact Localization.inverts _ _ _ hf'
    · let y' : h'.simplicialSubcategory := y
      obtain ⟨x, f, g, hx, hf, hg, ⟨e₁⟩, ⟨e₂⟩⟩ := hS y'.1 y'.2
      let x' : h.simplicialSubcategory := ⟨x, hx⟩
      let f' : (G.obj x' ⟶[SSet.{u}] y') _⦋0⦌ :=
        ⟨f, (mem_vertexSpannedSubcomplex_zero_iff _ _).2 hf⟩
      let g' : (y' ⟶[SSet.{u}] G.obj x') _⦋0⦌ :=
        ⟨g, (mem_vertexSpannedSubcomplex_zero_iff _ _).2 hg⟩
      refine ⟨SimplicialComponents.of x', ⟨{
        hom := SimplicialComponents.homMk (x := G.obj x') (y := y') f'
        inv := SimplicialComponents.homMk (x := y') (y := G.obj x') g'
        hom_inv_id := ?_
        inv_hom_id := ?_ }⟩⟩
      · refine (SimplicialComponents.homMk_comp (x := G.obj x') f' g').trans
          (Eq.trans ?_ (SimplicialComponents.homMk_id (G.obj x')))
        exact mk_eq_mk_of_edge e₁
      · refine (SimplicialComponents.homMk_comp (x := y') g' f').trans
          (Eq.trans ?_ (SimplicialComponents.homMk_id y'))
        exact mk_eq_mk_of_edge e₂
  let i := h.simplicialSubcategoryNerveIso
  let i' := h'.simplicialSubcategoryNerveIso
  refine ⟨i.inv ≫ simplicialNerveFunctor.map G ≫ i'.hom, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, h'.simplicialSubcategoryNerveIso_hom_ι,
      ← Functor.map_comp, restrictSimplicialFunctor_comp_inclusion, Functor.map_comp,
      ← h.simplicialSubcategoryNerveIso_hom_ι]
    simp [i]
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hG.categoricalEquivalences
        (categoricalEquivalences.of_isIso _))

end

end HigherAlgebra.Quasicategory
