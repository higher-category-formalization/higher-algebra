module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter5.ConeMorphisms
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
-- For the private lemmas on the inverse of `simplicialJoinStdIso 0 1`.
import all HigherToposTheory.Chapter6.CoproductSubobjects

/-!
# Coproducts in the homotopy category

Let `C` be a quasicategory with coproducts indexed by a set `J`. A cocone over a family of objects
of `C` indexed by `J` is a coproduct cocone if and only if it gives a coproduct in the homotopy
category. One direction is `IsCoproductDiagram.nonempty_isColimit_cofan` in `HigherToposTheory`, and
the other one is `isColimitDiagram_of_isColimit_cofan`. For the second direction we take a map from
a coproduct cocone to the given one. The map of the cone points is an isomorphism in the homotopy
category.

Hence a functor to `C` preserves coproducts indexed by `J` as soon as the functor on homotopy
categories preserves them (`preservesColimitsOfShape_discrete_of_homotopyCategory`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {K C : SSet.{u}}

/-- Let `f` be the edge between the cone points of a morphism of cones from `c` to `c'`. Then the
leg of `c'` at a vertex is the leg of `c` followed by `f`, in the homotopy category. -/
theorem homMk_comp_homMk_of_isConeMorphism {c c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    {f : (Δ[1] : SSet.{u}) ⟶ C} (h : IsConeMorphism c c' f) (k : K _⦋0⦌) {x : C _⦋0⦌}
    (l : Edge x (colimitConeApex c)) (hl : l.edge = (colimitConeLeg c k).edge)
    (l' : Edge x (colimitConeApex c')) (hl' : l'.edge = (colimitConeLeg c' k).edge)
    (φ : Edge (colimitConeApex c) (colimitConeApex c')) (hφ : φ.edge = SSet.yonedaEquiv f) :
    homMk l ≫ homMk φ = homMk l' := by
  obtain ⟨T, rfl, rfl, rfl⟩ := h
  let t : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 0 1).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ T
  have ht (i : Fin 2) : C.δ i.succ (SSet.yonedaEquiv t) =
      (colimitConeLeg (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ i) ≫ T) k).edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, colimitConeLeg_edge]
    refine congrArg SSet.yonedaEquiv ?_
    have e : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ i) ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
          simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ i) := by
      rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp]
      simp only [Category.id_comp, Category.comp_id]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (δ_succ_comp_simplicialJoinStdIso_zero_one_inv i))).trans
      ((Category.assoc _ _ _).trans (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) e).trans (Category.assoc _ _ _)))))
  refine SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv t)
    ((ht 1).trans hl.symm) ?_ ((ht 0).trans hl'.symm))
  refine ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ ?_)).trans hφ.symm
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    δ_zero_comp_simplicialJoinStdIso_zero_one_inv)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T)
      ((simplicialJoinInr_naturality _ _).trans (Category.id_comp _))))

variable {J : Type u} [C.Quasicategory]
  {q : simplicialJoin (nerve (Discrete J)) (Δ[0] : SSet.{u}) ⟶ C}

private theorem nonempty_isColimit_of_diagram_eq (hq : IsColimitDiagram q)
    {p : nerve (Discrete J) ⟶ C} (hp : p = colimitConeDiagram q)
    (l : ∀ a : J, Edge (p.app (op ⦋0⦌) (discreteVertex a)) (colimitConeApex q))
    (hl : ∀ a, (l a).edge = (colimitConeLeg q (discreteVertex a)).edge) :
    Nonempty (IsColimit (Cofan.mk (f := fun a : J ↦ mk (p.app (op ⦋0⦌) (discreteVertex a)))
      (mk (colimitConeApex q)) fun a : J ↦ homMk (l a))) := by
  subst hp
  obtain rfl : l = fun a ↦ colimitConeLeg q (discreteVertex a) :=
    funext fun a ↦ Edge.ext (hl a)
  exact IsCoproductDiagram.nonempty_isColimit_cofan hq

/-- Let `C` be a quasicategory with coproducts indexed by `J`. A cocone over a family indexed by `J`
with legs `l'` is a coproduct cocone if the classes of `l'` are a coproduct in the homotopy
category. -/
theorem isColimitDiagram_of_isColimit_cofan (hC : HasColimitsOfShape (nerve (Discrete J)) C)
    (l' : ∀ a : J, Edge ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a))
      (colimitConeApex q)) (hl' : ∀ a, (l' a).edge = (colimitConeLeg q (discreteVertex a)).edge)
    (hq : Nonempty (IsColimit (Cofan.mk
      (f := fun a : J ↦ mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)))
        (mk (colimitConeApex q)) fun a : J ↦ homMk (l' a)))) : IsColimitDiagram q := by
  obtain ⟨ψ, hd, hψ⟩ := hC (simplicialJoinInl _ Δ[0] ≫ q)
  obtain ⟨f, hf⟩ := hψ.exists_isConeMorphism (c' := q) hd
  refine (hf.isColimitDiagram_iff hψ).2 ?_
  let φ : Edge (colimitConeApex ψ) (colimitConeApex q) := Edge.mk (SSet.yonedaEquiv f)
    ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ hf.source))
    ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ hf.target))
  have hl (a : J) : ∃ l : Edge ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a))
      (colimitConeApex ψ), l.edge = (colimitConeLeg ψ (discreteVertex a)).edge :=
    ⟨(colimitConeLeg ψ (discreteVertex a)).ofEq
      (congrArg (fun p : nerve (Discrete J) ⟶ C ↦ p.app (op ⦋0⦌) (discreteVertex a)) hd) rfl, rfl⟩
  choose l hl using hl
  obtain ⟨h₁⟩ := nonempty_isColimit_of_diagram_eq hψ hd.symm l hl
  obtain ⟨h₂⟩ := hq
  have : homMk φ = (h₁.coconePointUniqueUpToIso h₂).hom :=
    Cofan.IsColimit.hom_ext h₁ _ _ fun a ↦
      (homMk_comp_homMk_of_isConeMorphism hf _ _ (hl a) _ (hl' a) φ rfl).trans
        (h₁.comp_coconePointUniqueUpToIso_hom h₂ ⟨a⟩).symm
  exact isIso_homMk_of_edge_eq φ (Edge.mk' (SSet.yonedaEquiv f)) rfl (this ▸ inferInstance)

/-- **Preservation of coproducts, tested on the homotopy category.** Let `F : X ⟶ Y` be a functor
between quasicategories, and suppose that `Y` has coproducts indexed by `J`. If the functor between
the homotopy categories preserves coproducts indexed by `J`, then so does `F`. -/
theorem preservesColimitsOfShape_discrete_of_homotopyCategory {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {F : X ⟶ Y} (hY : HasColimitsOfShape (nerve (Discrete J)) Y)
    [CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J) (mapHomotopyCategory F)] :
    PreservesColimitsOfShape (nerve (Discrete J)) F := by
  intro c hc
  obtain ⟨h⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hc
  refine isColimitDiagram_of_isColimit_cofan hY
    (fun a ↦ (colimitConeLeg c (discreteVertex a)).map F) (fun a ↦ ?_)
    ⟨isColimitCofanMkObjOfIsColimit (mapHomotopyCategory F) _ _ h⟩
  exact (congrArg (F.app (op ⦋1⦌)) (colimitConeLeg_edge c _)).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (colimitConeLeg_edge (c ≫ F) _).symm)

end HigherAlgebra.Limits
