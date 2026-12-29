module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposAdjointFunctors

/-!
# Kan extensions of diagrams on partially ordered sets

Let `P` be a partially ordered set and `Q` a subset. A functor on the opposite of `P` is a
pointwise left Kan extension of its restriction to `Q` if its value at every `w` is the colimit of
the values at the elements of `Q` above `w`.

If all elements of `Q` above `w` lie above `u` or above `v`, and if those above both lie above
some `t`, then this colimit is a pushout. This is the dual of the statement on binary covers in
the library HigherToposTheory, under weaker assumptions on `Q`.

The second part gives the existence of these colimits, and of the limits for right Kan extensions,
at an element of `Q`, at an element with nothing of `Q` above or below it, and in the case of a
pushout.
-/

public section

open CategoryTheory Opposite MonoidalCategory HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsInitial IsFinal IsColimitCocone)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {P : Type u} [PartialOrder P] {Q : P → Prop} {w x y t : P} {C : SSet.{u}}
  [C.Quasicategory]

/-! ### Colimits that are pushouts -/

/-- The elements `t ≥ x, y` of `Q` above `w` as a span. -/
private def spanAbove (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y) (hx : Q x)
    (hy : Q y) (ht : Q t) : SpanPoset.{u} ⥤ (posetSubAbove Q w)ᵒᵖ where
  obj p :=
    match hp : p.down.1 with
    | (0, 0) => op ⟨t, hwx.trans hxt, ht⟩
    | (1, 0) => op ⟨x, hwx, hx⟩
    | (0, 1) => op ⟨y, hwy, hy⟩
    | (1, 1) => (p.down.2 hp).elim
  map {p q} f := (homOfLE (by
    obtain ⟨⟨⟨a, b⟩, hp⟩⟩ := p
    obtain ⟨⟨⟨c, d⟩, hq⟩⟩ := q
    have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom f)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact (hp rfl).elim
      | exact (hq rfl).elim
      | exact le_rfl
      | exact hxt
      | exact hyt
      | (exfalso; exact absurd hle (by decide)))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem isCofinal_spanAbove (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y)
    (hx : Q x) (hy : Q y) (ht : Q t) (hcov : ∀ a, w ≤ a → Q a → x ≤ a ∨ y ≤ a)
    (hsup : ∀ a, Q a → x ≤ a → y ≤ a → t ≤ a) :
    IsCofinal (horn20IsoNerveSpan.{u}.hom ≫
      nerveMap (spanAbove hxt hyt hwx hwy hx hy ht)) := by
  refine (isCofinal_of_isIso _).comp ?_
  let G := spanAbove hxt hyt hwx hwy hx hy ht
  rw [isCofinal_nerveMap_iff]
  intro d
  let a := d.unop
  have key (p : SpanPoset.{u}) (h : (G.obj p).unop.1 ≤ a.1)
      (hm : ∀ q : SpanPoset.{u}, (G.obj q).unop.1 ≤ a.1 → p ≤ q) :
      IsWeaklyContractible (nerve (StructuredArrow d G)) :=
    isWeaklyContractible_nerve_of_isInitial
      (c := StructuredArrow.mk (Y := p) (homOfLE (x := (G.obj p).unop) (y := d.unop) h).op)
      (Limits.IsInitial.ofUniqueHom (fun s ↦ StructuredArrow.homMk
        (homOfLE (hm s.right (leOfHom s.hom.unop))) (Subsingleton.elim _ _))
        fun _ _ ↦ by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _)
  by_cases h₁ : x ≤ a.1
  · by_cases h₂ : y ≤ a.1
    · refine key ⟨⟨(0, 0), by decide⟩⟩ (hsup _ a.2.2 h₁ h₂) fun q _ => ?_
      rcases q with ⟨⟨⟨i, j⟩, _⟩⟩
      exact show (0, 0) ≤ (i, j) from ⟨Fin.zero_le _, Fin.zero_le _⟩
    · refine key ⟨⟨(1, 0), by decide⟩⟩ h₁ fun q hq => ?_
      rcases q with ⟨⟨⟨i, j⟩, hs⟩⟩
      change (1, 0) ≤ (i, j)
      fin_cases i <;> fin_cases j
      · exact absurd (hyt.trans hq) h₂
      · exact absurd hq h₂
      · exact le_rfl
      · exact (hs rfl).elim
  · have h₂ := (hcov _ a.2.1 a.2.2).resolve_left h₁
    refine key ⟨⟨(0, 1), by decide⟩⟩ h₂ fun q hq => ?_
    rcases q with ⟨⟨⟨i, j⟩, hs⟩⟩
    change (0, 1) ≤ (i, j)
    fin_cases i <;> fin_cases j
    · exact absurd (hxt.trans hq) h₁
    · exact le_rfl
    · exact absurd hq h₁
    · exact (hs rfl).elim

/-- Maps to the nerve of the opposite of a partially ordered set agree if they agree on
vertices. -/
private theorem hom_ext_of_vertices {K : SSet.{u}} {f g : K ⟶ nerve Pᵒᵖ}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := ConcreteCategory.congr_hom (f.naturality ι.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality ι.op) x
  exact congrArg (fun F : (nerve Pᵒᵖ) _⦋0⦌ => F.obj 0)
    (hf.symm.trans ((h (K.map ι.op x)).trans hg))

/-- The inclusion of the horn in the square, on vertices. -/
private theorem inl_horn20RightConeIsoSquare_app (z : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) z =
      squareShapeVertex ((horn20IsoNerveSpan.hom.app (op ⦋0⦌) z).obj 0).down.1.1
        ((horn20IsoNerveSpan.hom.app (op ⦋0⦌) z).obj 0).down.1.2 := by
  apply (squareIsoNerve.{u}.app (op ⦋0⦌)).toEquiv.injective
  refine (ConcreteCategory.congr_hom
    (congr_app horn20RightConeIsoSquare_hom_inl (op ⦋0⦌)) z).trans ?_
  exact ComposableArrows.ext₀ rfl

private theorem spanAbove_posetCocone (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y)
    (hx : Q x) (hy : Q y) (ht : Q t) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Pᵒᵖ}
    (h₀₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = posetOpVertex t)
    (h₁₀ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = posetOpVertex x)
    (h₀₁ : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = posetOpVertex y)
    (h₁₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = posetOpVertex w) :
    simplicialJoinBifunctor.map ((horn20IsoNerveSpan.{u}.hom ≫
      nerveMap (spanAbove hxt hyt hwx hwy hx hy ht)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ posetCocone Q w =
    horn20RightConeIsoSquare.hom ≫ σ := by
  let G := spanAbove hxt hyt hwx hwy hx hy ht
  refine hom_ext_of_vertices fun z => ?_
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := simplicialJoin_vertex_mem_range _ _ z
  · have h₁ : simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map
        ((horn20IsoNerveSpan.{u}.hom ≫ nerveMap G) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ posetCocone Q w =
        horn20IsoNerveSpan.{u}.hom ≫ nerveMap (G ⋙ posetSubAboveIncl Q w) := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, posetCocone_inl,
        Category.assoc]
      rfl
    refine (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) z).trans (Eq.trans ?_
      (congrArg (σ.app (op ⦋0⦌)) (inl_horn20RightConeIsoSquare_app z)).symm)
    have h : (nerveMap (G ⋙ posetSubAboveIncl Q w)).app (op ⦋0⦌)
        (horn20IsoNerveSpan.hom.app (op ⦋0⦌) z) = posetOpVertex
          (G.obj ((horn20IsoNerveSpan.hom.app (op ⦋0⦌) z).obj 0)).unop.1 :=
      ComposableArrows.ext₀ rfl
    refine h.trans ?_
    generalize (horn20IsoNerveSpan.hom.app (op ⦋0⦌) z).obj 0 = p
    rcases p with ⟨⟨⟨i, j⟩, hp⟩⟩
    fin_cases i <;> fin_cases j
    · exact h₀₀.symm
    · exact h₀₁.symm
    · exact h₁₀.symm
    · exact (hp rfl).elim
  · have h₁ : simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
        ((horn20IsoNerveSpan.{u}.hom ≫ nerveMap G) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ posetCocone Q w =
        SSet.const (posetOpVertex w) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, posetCocone_inr]
    refine (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) z).trans (h₁₁.symm.trans ?_)
    exact congrArg (σ.app (op ⦋0⦌)) (ConcreteCategory.congr_hom
      (congr_app SaturatedPushoutSquares.inr_horn20RightConeIsoSquare (op ⦋0⦌)) z).symm

/-- Let `σ` be a square in the opposite of `P` with the vertices `t`, `x`, `y` and `w`. Suppose
that every element of `Q` above `w` lies above `x` or above `y`, and that every element of `Q`
above both lies above `t`. Then `F(w)` is the colimit of `F` over the elements of `Q` above `w` if
and only if the image of `σ` is a pushout. -/
theorem isColimitDiagram_posetCocone_iff_isPushoutSquare (F : nerve Pᵒᵖ ⟶ C)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Pᵒᵖ}
    (h₀₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = posetOpVertex t)
    (h₁₀ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = posetOpVertex x)
    (h₀₁ : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = posetOpVertex y)
    (h₁₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = posetOpVertex w)
    (hxt : x ≤ t) (hyt : y ≤ t) (hwx : w ≤ x) (hwy : w ≤ y) (hx : Q x) (hy : Q y) (ht : Q t)
    (hcov : ∀ a, w ≤ a → Q a → x ≤ a ∨ y ≤ a) (hsup : ∀ a, Q a → x ≤ a → y ≤ a → t ≤ a) :
    IsColimitDiagram (posetCocone Q w ≫ F) ↔ IsPushoutSquare (σ ≫ F) := by
  rw [isColimitDiagram_restrict_iff (isCofinal_spanAbove hxt hyt hwx hwy hx hy ht hcov hsup),
    ← Category.assoc, spanAbove_posetCocone hxt hyt hwx hwy hx hy ht h₀₀ h₁₀ h₀₁ h₁₁,
    Category.assoc, IsPushoutSquare]

/-! ### Existence of the colimits and limits -/

/-- The diagram `F` on `Q` has a colimit over the elements of `Q` above `w`. This is the condition
for the existence of a left Kan extension at `w`. -/
@[expose] def HasColimitAbove (F : nerve (posetSub Q)ᵒᵖ ⟶ C) (w : P) : Prop :=
  ∃ q : simplicialJoin (commaLink (posetObjProp Q) (posetOpVertex w)) (Δ[0] : SSet.{u}) ⟶ C,
    simplicialJoinInl _ _ ≫ q = linkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
      (SSet.yonedaEquiv.symm (posetOpVertex w)) ≫ (posetFullIso Q).inv ≫ F ∧ IsColimitDiagram q

/-- The diagram `F` on `Q` has a limit over the elements of `Q` below `w`. This is the condition
for the existence of a right Kan extension at `w`. -/
@[expose] def HasLimitBelow (F : nerve (posetSub Q)ᵒᵖ ⟶ C) (w : P) : Prop :=
  ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (rightCommaLink (posetObjProp Q) (posetOpVertex w)) ⟶ C,
    simplicialJoinInr _ _ ≫ q = coLinkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
      (SSet.yonedaEquiv.symm (posetOpVertex w)) ≫ (posetFullIso Q).inv ≫ F ∧ IsLimitDiagram q

variable (Q w) in
private def aboveIncl : (posetSubAbove Q w)ᵒᵖ ⥤ (posetSub Q)ᵒᵖ where
  obj v := op ⟨v.unop.1, v.unop.2.2⟩
  map f := (homOfLE (leOfHom f.unop)).op

variable (Q w) in
private def belowIncl : (posetSubBelow Q w)ᵒᵖ ⥤ (posetSub Q)ᵒᵖ where
  obj v := op ⟨v.unop.1, v.unop.2.2⟩
  map f := (homOfLE (leOfHom f.unop)).op

private theorem posetCommaIso_hom_projection :
    (posetCommaIso Q w).hom ≫ linkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
      (SSet.yonedaEquiv.symm (posetOpVertex w)) ≫ (posetFullIso Q).inv =
      nerveMap (aboveIncl Q w) := by
  apply (cancel_mono (posetFullIso Q).hom).1
  apply (cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← linkEvaluation_inl, posetFullIso_hom_ι]
  have h := congrArg (simplicialJoinInl _ _ ≫ ·) (posetCommaIso_evaluation Q w)
  rw [← Category.assoc, simplicialJoinInl_naturality, posetCocone_inl, Category.assoc] at h
  exact h

private theorem posetRightCommaIso_hom_projection :
    (posetRightCommaIso Q w).hom ≫
      coLinkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
        (SSet.yonedaEquiv.symm (posetOpVertex w)) ≫ (posetFullIso Q).inv =
      nerveMap (belowIncl Q w) := by
  apply (cancel_mono (posetFullIso Q).hom).1
  apply (cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← coLinkEvaluation_inr, posetFullIso_hom_ι]
  have h := congrArg (simplicialJoinInr _ _ ≫ ·) (posetRightCommaIso_evaluation Q w)
  rw [← Category.assoc, simplicialJoinInr_naturality, posetCone_inr, Category.assoc] at h
  exact h

private theorem HasColimitAbove.mk {F : nerve (posetSub Q)ᵒᵖ ⟶ C} {L : SSet.{u}}
    {t : L ⟶ nerve (posetSubAbove Q w)ᵒᵖ} (ht : IsCofinal t)
    {q : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInl _ _ ≫ q = t ≫ nerveMap (aboveIncl Q w) ≫ F)
    (hc : IsColimitDiagram q) : HasColimitAbove F w := by
  refine exists_colimitDiagram_of_cofinal_restriction
    (ht.comp (isCofinal_of_isIso (posetCommaIso Q w).hom)) _ (hq.trans ?_) hc
  rw [← posetCommaIso_hom_projection]
  simp only [Category.assoc]

private theorem HasLimitBelow.mk {F : nerve (posetSub Q)ᵒᵖ ⟶ C} {L : SSet.{u}}
    {t : L ⟶ nerve (posetSubBelow Q w)ᵒᵖ} (ht : IsCofinal (SSet.opFunctor.map t))
    {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = t ≫ nerveMap (belowIncl Q w) ≫ F)
    (hc : IsLimitDiagram q) : HasLimitBelow F w := by
  have h : IsCofinal (SSet.opFunctor.map (t ≫ (posetRightCommaIso Q w).hom)) := by
    rw [Functor.map_comp]
    exact ht.comp (isCofinal_of_isIso _)
  refine exists_limitDiagram_of_op_cofinal_restriction h _ (hq.trans ?_) hc
  rw [← posetRightCommaIso_hom_projection]
  simp only [Category.assoc]

/-- The colimit over the elements of `Q` above an element of `Q` exists. -/
theorem HasColimitAbove.of_mem (F : nerve (posetSub Q)ᵒᵖ ⟶ C) (hw : Q w) :
    HasColimitAbove F w := by
  let g : posetSubAbove (fun _ : posetSub Q => True) ⟨w, hw⟩ → posetSubAbove Q w :=
    fun a => ⟨a.1.1, a.2.1, a.1.2⟩
  have hg : Monotone g := fun _ _ h => h
  refine .mk (isCofinal_nerveMap_op_of_directedOn hg fun b => ?_)
    (q := posetCocone _ (⟨w, hw⟩ : posetSub Q) ≫ F) ?_
    (isColimitDiagram_posetCocone_of_prop F trivial)
  · exact ⟨⟨⟨⟨b.1, b.2.2⟩, b.2.1, trivial⟩, le_rfl⟩, .inl fun x hx y hy =>
      ⟨⟨⟨b.1, b.2.2⟩, b.2.1, trivial⟩, le_rfl, hx, hy⟩⟩
  · rw [← Category.assoc, posetCocone_inl]
    rfl

/-- The limit over the elements of `Q` below an element of `Q` exists. -/
theorem HasLimitBelow.of_mem (F : nerve (posetSub Q)ᵒᵖ ⟶ C) (hw : Q w) :
    HasLimitBelow F w := by
  let g : posetSubBelow (fun _ : posetSub Q => True) ⟨w, hw⟩ → posetSubBelow Q w :=
    fun a => ⟨a.1.1, a.2.1, a.1.2⟩
  have hg : Monotone g := fun _ _ h => h
  refine .mk (isCofinal_op_nerveMap_op_of_directedOn hg fun b => ?_)
    (q := posetCone _ (⟨w, hw⟩ : posetSub Q) ≫ F) ?_ (isLimitDiagram_posetCone_of_prop F trivial)
  · exact ⟨⟨⟨⟨b.1, b.2.2⟩, b.2.1, trivial⟩, le_rfl⟩, .inr fun x hx y hy =>
      ⟨⟨⟨b.1, b.2.2⟩, b.2.1, trivial⟩, le_rfl, hx, hy⟩⟩
  · rw [← Category.assoc, posetCone_inr]
    rfl

/-- The colimit exists if it is a pushout as in `isColimitDiagram_posetCocone_iff_isPushoutSquare`
and `C` has pushouts. -/
theorem HasColimitAbove.of_span (F : nerve (posetSub Q)ᵒᵖ ⟶ C) (hxt : x ≤ t) (hyt : y ≤ t)
    (hwx : w ≤ x) (hwy : w ≤ y) (hx : Q x) (hy : Q y) (ht : Q t)
    (hcov : ∀ a, w ≤ a → Q a → x ≤ a ∨ y ≤ a) (hsup : ∀ a, Q a → x ≤ a → y ≤ a → t ≤ a)
    (hC : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c) : HasColimitAbove F w := by
  let p := (horn20IsoNerveSpan.{u}.hom ≫ nerveMap (spanAbove hxt hyt hwx hwy hx hy ht)) ≫
    nerveMap (aboveIncl Q w) ≫ F
  obtain ⟨c, hc⟩ := hC p
  obtain ⟨c, rfl⟩ :=
    ((simplicialUndercategoryIsoShared p).app (op ⦋0⦌)).toEquiv.surjective c
  have h : IsInfinityColimit p c := (isInfinityColimit_iff_isColimitCocone p c).2 hc
  exact .mk (isCofinal_spanAbove hxt hyt hwx hwy hx hy ht hcov hsup)
    (simplicialUndercategoryVertexEquiv p c).property
    ((isInfinityColimit_iff_isColimitDiagram p c).1 h)

private instance (A : Type u) [SmallCategory A] [IsEmpty A] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((nerve A).obj n) :=
  ⟨fun x : ComposableArrows A _ => IsEmpty.false (x.obj 0)⟩

private def isInitialNerve (A : Type u) [SmallCategory A] [IsEmpty A] :
    Limits.IsInitial (nerve A) :=
  .ofUniqueHom (fun _ ↦
      { app _ := ↾isEmptyElim
        naturality _ _ _ := by ext x; exact isEmptyElim x })
    fun _ _ ↦ by ext _ x; exact isEmptyElim x

private instance [h : IsEmpty (posetSubAbove Q w)] : IsEmpty (posetSubAbove Q w)ᵒᵖ :=
  ⟨fun x => h.false x.unop⟩

private instance [h : IsEmpty (posetSubBelow Q w)] : IsEmpty (posetSubBelow Q w)ᵒᵖ :=
  ⟨fun x => h.false x.unop⟩

omit [C.Quasicategory] in
/-- If no element of `Q` lies above `w`, then `F(w)` is the colimit over the elements of `Q` above
`w` if and only if it is an initial object. -/
theorem isColimitDiagram_posetCocone_iff_isInitial [IsEmpty (posetSubAbove Q w)]
    (F : nerve Pᵒᵖ ⟶ C) :
    IsColimitDiagram (posetCocone Q w ≫ F) ↔ IsInitial C (F.app _ (posetOpVertex w)) := by
  rw [isColimitDiagram_iff_isInitial_of_isInitial (isInitialNerve _), ← Category.assoc,
    posetCocone_inr, SSet.const_comp, SSet.yonedaEquiv_const]

/-- If no element of `Q` lies above `w`, then the colimit over these elements exists as soon as
`C` has an initial object. -/
theorem HasColimitAbove.of_isEmpty [IsEmpty (posetSubAbove Q w)] (F : nerve (posetSub Q)ᵒᵖ ⟶ C)
    {z : C _⦋0⦌} (hz : IsInitial C z) : HasColimitAbove F w := by
  refine .mk (isCofinal_of_isIso (𝟙 _)) (q := SSet.const z) ((isInitialNerve _).hom_ext _ _) ?_
  rw [isColimitDiagram_iff_isInitial_of_isInitial (isInitialNerve _), SSet.comp_const,
    SSet.yonedaEquiv_const]
  exact hz

omit [C.Quasicategory] in
private theorem const_app_zero {K : SSet.{u}} (z : C _⦋0⦌) (y : K _⦋0⦌) :
    (SSet.const z : K ⟶ C).app (op ⦋0⦌) y = z :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => C.map f.op z) (Subsingleton.elim _ (𝟙 _))).trans
    (C.map_id_apply (op ⦋0⦌) z)

private theorem isLimitDiagram_const {K : SSet.{u}} {z : C _⦋0⦌} (hz : IsFinal C z) :
    IsLimitDiagram (SSet.const z : simplicialLeftCone K ⟶ C) :=
  isLimitDiagram_of_forall_isFinal _ fun y => (const_app_zero z y).symm ▸ hz

/-- If no element of `Q` lies below `w`, then the limit over these elements exists as soon as `C`
has a final object. -/
theorem HasLimitBelow.of_isEmpty [IsEmpty (posetSubBelow Q w)] (F : nerve (posetSub Q)ᵒᵖ ⟶ C)
    {z : C _⦋0⦌} (hz : IsFinal C z) : HasLimitBelow F w :=
  .mk (t := 𝟙 _) (isCofinal_of_isIso _) (q := SSet.const z) ((isInitialNerve _).hom_ext _ _)
    (isLimitDiagram_const hz)

end HigherAlgebra.Limits
