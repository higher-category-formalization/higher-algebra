module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter6.StrictPushoutSquares
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# Squares in the nerve of a category

A commutative square in a category `D` gives a square in the nerve of `D`. If the first square is a
pushout in `D`, then the second one is a pushout square in the nerve as a quasicategory. The first
coordinate of a vertex goes along the top arrow.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

variable {D : Type u} [SmallCategory D] {W X Y Z : D} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z}
  {i : Y ⟶ Z}

/-- The square in the nerve of a category given by a commutative square. -/
@[expose] def nerveSquare (s : CommSq f g h i) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D :=
  squareIsoNerve.hom ≫ nerveMap (commSquareDiagram f g h i s.w)

/-- The vertex 00 of the square in the nerve. -/
theorem nerveSquare_app_zero_zero (s : CommSq f g h i) :
    (nerveSquare s).app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveEquiv.symm W :=
  ComposableArrows.ext₀ rfl

/-- The vertex 10 of the square in the nerve. -/
theorem nerveSquare_app_one_zero (s : CommSq f g h i) :
    (nerveSquare s).app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveEquiv.symm X :=
  ComposableArrows.ext₀ rfl

/-- The vertex 11 of the square in the nerve. -/
theorem nerveSquare_app_one_one (s : CommSq f g h i) :
    (nerveSquare s).app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveEquiv.symm Z :=
  ComposableArrows.ext₀ rfl

/-- The vertex 01 of the square in the nerve. -/
theorem nerveSquare_app_zero_one (s : CommSq f g h i) :
    (nerveSquare s).app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveEquiv.symm Y :=
  ComposableArrows.ext₀ rfl

/-- The top edge of the square in the nerve. -/
theorem ι₀_nerveSquare (s : CommSq f g h i) :
    SSet.ι₀ ≫ nerveSquare s = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (Category.comp_id f).trans ((Category.id_comp _).trans (Category.comp_id f)).symm

/-- The inclusion of the span in the square. -/
private abbrev spanInclusion : SpanPoset.{u} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down.1⟩
  map {x y} h :=
    homOfLE (show (⟨x.down.1⟩ : SquarePoset.{u}) ≤ ⟨y.down.1⟩ from
    have hxy : x ≤ y := leOfHom h
    hxy)

/-- The square is a cocone on the span with point 11. -/
private abbrev spanCocone : Cocone spanInclusion.{u} where
  pt := ⟨(1, 1)⟩
  ι := { app p :=
    homOfLE (show p.down.1 ≤ (1, 1) from ⟨Fin.le_last _, Fin.le_last _⟩) }

private theorem horn20RightConeIsoSquare_comp_squareIsoNerve :
    horn20RightConeIsoSquare.{u}.hom ≫ squareIsoNerve.hom =
      simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram spanCocone := by
  have ext {K : SSet.{u}} {a b : K ⟶ nerve SquarePoset.{u}}
      (h : ∀ x : K _⦋0⦌, a.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x) : a = b := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
    have ha := ConcreteCategory.congr_hom (a.naturality ι.op) x
    have hb := ConcreteCategory.congr_hom (b.naturality ι.op) x
    exact congrArg (fun F : (nerve SquarePoset.{u}) _⦋0⦌ => F.obj 0)
      (ha.symm.trans ((h (K.map ι.op x)).trans hb))
  have h₁ : simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.{u}.hom ≫ squareIsoNerve.hom =
      simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          nerveCoconeDiagram spanCocone := by
    rw [horn20RightConeIsoSquare_hom_inl, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, nerveCoconeDiagram_inl]
  have h₂ : simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.{u}.hom ≫ squareIsoNerve.hom =
      simplicialJoinInr _ _ ≫
        simplicialJoinBifunctor.map (horn20IsoNerveSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          nerveCoconeDiagram spanCocone := by
    rw [horn20RightConeIsoSquare_hom_inr, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, nerveCoconeDiagram_inr, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).trans
      ((ComposableArrows.ext₀ rfl).trans (Equiv.apply_symm_apply _ _).symm)
  refine ext fun x => ?_
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := simplicialJoin_vertex_mem_range _ _ x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) x

/-- **Pushouts in the nerve.** A pushout square in a category gives a pushout square in its
nerve. -/
theorem isPushoutSquare_nerveSquare (s : IsPushout f g h i) :
    IsPushoutSquare (nerveSquare s.toCommSq) := by
  let F := commSquareDiagram f g h i s.w
  let p (a b : Fin 2) (hab : (a, b) ≠ (1, 1)) : SpanPoset.{u} := ⟨⟨(a, b), hab⟩⟩
  let l₁ : p 0 0 (by decide) ⟶ p 1 0 (by decide) :=
    homOfLE (show ((_, _) : Fin 2 × Fin 2) ≤ (_, _) by decide)
  let l₂ : p 0 0 (by decide) ⟶ p 0 1 (by decide) :=
    homOfLE (show ((_, _) : Fin 2 × Fin 2) ≤ (_, _) by decide)
  have e₁ : F.map (spanInclusion.map l₁) = f := Category.comp_id _
  have e₂ : F.map (spanInclusion.map l₂) = g := Category.id_comp _
  have e₃ : F.map (spanCocone.ι.app (p 1 0 (by decide))) = h := Category.id_comp _
  have e₄ : F.map (spanCocone.ι.app (p 0 1 (by decide))) = i := Category.comp_id _
  have e₀ : F.map (spanCocone.ι.app (p 0 0 (by decide))) = f ≫ h := by
    rw [← e₁, ← e₃]
    exact F.map_comp _ _
  have hc : IsColimit (F.mapCocone spanCocone) := by
    refine IsColimit.ofExistsUnique fun c => ?_
    have h₁ : f ≫ c.ι.app (p 1 0 (by decide)) = c.ι.app (p 0 0 (by decide)) := by
      rw [← c.w l₁, ← e₁]; rfl
    have h₂ : g ≫ c.ι.app (p 0 1 (by decide)) = c.ι.app (p 0 0 (by decide)) := by
      rw [← c.w l₂, ← e₂]; rfl
    refine ⟨s.desc _ _ (h₁.trans h₂.symm), ?_, fun m hm => ?_⟩
    · have k₁ := s.inl_desc _ _ (h₁.trans h₂.symm)
      have k₂ := s.inr_desc _ _ (h₁.trans h₂.symm)
      rintro ⟨⟨⟨a, b⟩, hab⟩⟩
      fin_cases a <;> fin_cases b
      · exact (congrArg (· ≫ s.desc _ _ (h₁.trans h₂.symm)) e₀).trans
          ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) k₁).trans h₁))
      · exact (congrArg (· ≫ s.desc _ _ (h₁.trans h₂.symm)) e₄).trans k₂
      · exact (congrArg (· ≫ s.desc _ _ (h₁.trans h₂.symm)) e₃).trans k₁
      · exact (hab rfl).elim
    · refine s.hom_ext ?_ ?_
      · exact ((congrArg (· ≫ m) e₃.symm).trans (hm _)).trans (s.inl_desc _ _ _).symm
      · exact ((congrArg (· ≫ m) e₄.symm).trans (hm _)).trans (s.inr_desc _ _ _).symm
  rw [IsPushoutSquare, nerveSquare, ← Category.assoc, horn20RightConeIsoSquare_comp_squareIsoNerve,
    Category.assoc, WeakExponentialLimit.nerveCoconeDiagram_comp_nerveMap,
    ← isColimitDiagram_iff_of_iso]
  exact (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨hc⟩

end HigherAlgebra.Limits
