module

public import HigherAlgebra.Quasicategory.MapsOverEvaluation
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.DegenerateEdgeMaps

/-!
# Values of maps from a nerve at objects and morphisms

Let `L` be a category and `a : nerve L ⟶ S` and `q : X ⟶ S` maps of simplicial sets. For a map `F`
from the nerve of `L` to `X` over `S` we define the edge `valueMap F f` of `X` for a morphism `f` of
`L`. For an edge `α` from `F` to the restriction of a map `M` along a functor `i : P ⥤ L` we define
the edge `restrictedValue α x` from the value of `F` at `x` to the value of `M` at `i.obj x`. We
show that these edges are compatible with composition and natural.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (nerveEdge nerveVertex overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {L P : Type u} [SmallCategory L] [SmallCategory P] {S X : SSet.{u}}
  {a : nerve L ⟶ S} {q : X ⟶ S}

/-- The value of a map from the nerve of `L` at a morphism of `L`. -/
noncomputable def valueMap (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y : L}
    (f : x ⟶ y) : Edge ((overEvaluation a q (nerveVertex x)).app (op ⦋0⦌) F)
      ((overEvaluation a q (nerveVertex y)).app (op ⦋0⦌) F) :=
  ((nerve.edgeMk f).map (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F).left).ofEq
    (overEvaluation_app _ F).symm (overEvaluation_app _ F).symm

/-- The value of a map at a morphism as a map of simplicial sets. -/
theorem yonedaEquiv_symm_valueMap (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y : L}
    (f : x ⟶ y) : SSet.yonedaEquiv.symm (valueMap F f).edge =
      nerveEdge f ≫ (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F).left :=
  (SSet.yonedaEquiv_symm_comp _ _).symm

/-- The value of a map over `a` at a morphism lies over the image of the morphism. -/
theorem valueMap_over (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y : L}
    (f : x ⟶ y) : SSet.yonedaEquiv.symm (valueMap F f).edge ≫ q = nerveEdge f ≫ a := by
  rw [yonedaEquiv_symm_valueMap, Category.assoc]
  exact congrArg (_ ≫ ·) (Over.w (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F))

/-- The values of a map at morphisms are compatible with composition. -/
theorem homMk_valueMap_comp (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y z : L}
    (f : x ⟶ y) (g : y ⟶ z) :
    homMk (valueMap F (f ≫ g)) = homMk (valueMap F f) ≫ homMk (valueMap F g) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g _).2 rfl
  have h {x y : L} (f : x ⟶ y) : ((nerve.edgeMk f).map
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) F).left).edge = (valueMap F f).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_valueMap]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm
  exact (homMk_comp_homMk ((τ.map _).ofEq (h f) (h g) (h _))).symm

omit [SmallCategory P] in
/-- The edge of the nerve at an identity is constant. -/
theorem nerveEdge_id (x : L) : nerveEdge (𝟙 x) = SSet.const (nerveVertex x) := by
  rw [← HigherToposTheory.yonedaEquiv_symm_id_edge]
  exact congrArg SSet.yonedaEquiv.symm
    ((nerve.σ₀_mk₀_eq x).symm.trans (Edge.id_edge (X := nerve L) (nerveVertex x)).symm)

/-- The value of a map at an identity is an identity. -/
theorem homMk_valueMap_id (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) (x : L) :
    homMk (valueMap F (𝟙 x)) = 𝟙 _ := by
  rw [← homMk_id]
  congr 1
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_valueMap, HigherToposTheory.yonedaEquiv_symm_id_edge, overEvaluation_app,
    nerveEdge_id, SSet.const_comp]

/-- The value of a map at an isomorphism is an equivalence. -/
theorem isIso_homMk_valueMap (F : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y : L}
    (f : x ⟶ y) [IsIso f] : IsIso (homMk (valueMap F f)) :=
  ⟨homMk (valueMap F (inv f)), by rw [← homMk_valueMap_comp, IsIso.hom_inv_id, homMk_valueMap_id],
    by rw [← homMk_valueMap_comp, IsIso.inv_hom_id, homMk_valueMap_id]⟩

variable [X.Quasicategory]

/-- The values of an edge between two maps are natural. -/
theorem homMk_valueMap_naturality {F G : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌}
    (e : Edge F G) {x y : L} (f : x ⟶ y) :
    homMk (valueMap F f) ≫ homMk (e.map (overEvaluation a q (nerveVertex y))) =
      homMk (e.map (overEvaluation a q (nerveVertex x))) ≫ homMk (valueMap G f) :=
  homMk_overEvaluation_naturality e (nerve.edgeMk f) (yonedaEquiv_symm_valueMap F f)
    (yonedaEquiv_symm_valueMap G f)

section Restriction

variable {i : P ⥤ L} {b : nerve P ⟶ S}
  {c : overMappingSpace (Over.mk a) (Over.mk q) ⟶ overMappingSpace (Over.mk b) (Over.mk q)}
  (hc : c ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a) ≫ (pre (nerveMap i)).app X)

include hc

omit [X.Quasicategory] in
/-- The value of a restricted map at an object. -/
theorem overEvaluation_restriction (x : P) :
    c ≫ overEvaluation b q (nerveVertex x) = overEvaluation a q (nerveVertex (i.obj x)) := by
  rw [comp_overEvaluation hc]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

omit [X.Quasicategory] in
/-- The value of a restricted map at an object. -/
theorem overEvaluation_restriction_app (x : P)
    (M : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) :
    (overEvaluation b q (nerveVertex x)).app (op ⦋0⦌) (c.app (op ⦋0⦌) M) =
      (overEvaluation a q (nerveVertex (i.obj x))).app (op ⦋0⦌) M :=
  ConcreteCategory.congr_hom (congr_app (overEvaluation_restriction hc x) (op ⦋0⦌)) M

/-- The value at an object `x` of an edge from `F` to the restriction of `M`. -/
noncomputable def restrictedValue {F : (overMappingSpace (Over.mk b) (Over.mk q)) _⦋0⦌}
    {M : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌} (α : Edge F (c.app (op ⦋0⦌) M)) (x : P) :
    Edge ((overEvaluation b q (nerveVertex x)).app (op ⦋0⦌) F)
      ((overEvaluation a q (nerveVertex (i.obj x))).app (op ⦋0⦌) M) :=
  (α.map (overEvaluation b q (nerveVertex x))).ofEq rfl (overEvaluation_restriction_app hc x M)

omit [X.Quasicategory] in
/-- The value of an edge from `F` to a restriction as a map of simplicial sets. -/
theorem yonedaEquiv_symm_restrictedValue {F : (overMappingSpace (Over.mk b) (Over.mk q)) _⦋0⦌}
    {M : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌} (α : Edge F (c.app (op ⦋0⦌) M)) (x : P) :
    SSet.yonedaEquiv.symm (restrictedValue hc α x).edge =
      SSet.yonedaEquiv.symm α.edge ≫ overEvaluation b q (nerveVertex x) := by
  have h : (restrictedValue hc α x).edge =
    (overEvaluation b q (nerveVertex x)).app (op ⦋1⦌) α.edge := rfl
  rw [h, SSet.yonedaEquiv_symm_comp]

omit [X.Quasicategory] in
/-- The values of a restricted map at morphisms. -/
theorem valueMap_restriction_edge (M : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) {x y : P}
    (f : x ⟶ y) : (valueMap (c.app (op ⦋0⦌) M) f).edge = (valueMap M (i.map f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_valueMap, yonedaEquiv_symm_valueMap, overMappingSpaceVertexEquiv_left_app hc,
    ← Category.assoc, nerveEdge_comp_nerveMap]

/-- The values of an edge from `F` to the restriction of `M` are natural. -/
theorem homMk_restrictedValue_naturality {F : (overMappingSpace (Over.mk b) (Over.mk q)) _⦋0⦌}
    {M : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌} (α : Edge F (c.app (op ⦋0⦌) M)) {x y : P}
    (f : x ⟶ y) :
    homMk (valueMap F f) ≫ homMk (restrictedValue hc α y) =
      homMk (restrictedValue hc α x) ≫ homMk (valueMap M (i.map f)) := by
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct (valueMap F f)
    (α.map (overEvaluation b q (nerveVertex y)))
  obtain ⟨τ'⟩ := nonempty_compStruct_iff.2
    ((homMk_valueMap_naturality α f).symm.trans (homMk_comp_homMk τ))
  let d' := d.ofEq rfl (overEvaluation_restriction_app hc y M)
  have h (z : P) : (α.map (overEvaluation b q (nerveVertex z))).edge =
      (restrictedValue hc α z).edge := rfl
  have τ₁ : Edge.CompStruct (valueMap F f) (restrictedValue hc α y) d' := τ.ofEq rfl (h y) rfl
  have τ₂ : Edge.CompStruct (restrictedValue hc α x) (valueMap M (i.map f)) d' :=
    τ'.ofEq (h x) (valueMap_restriction_edge hc M f) rfl
  exact (homMk_comp_homMk τ₁).trans (homMk_comp_homMk τ₂).symm

omit [X.Quasicategory] in
/-- The values of a composite of an edge to a restriction with a restricted edge. -/
theorem homMk_restrictedValue_comp {F : (overMappingSpace (Over.mk b) (Over.mk q)) _⦋0⦌}
    {M M' : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌} {α : Edge F (c.app (op ⦋0⦌) M)}
    {e : Edge M M'} {β : Edge F (c.app (op ⦋0⦌) M')} (τ : Edge.CompStruct α (e.map c) β) (x : P) :
    homMk (restrictedValue hc α x) ≫ homMk (e.map (overEvaluation a q (nerveVertex (i.obj x)))) =
      homMk (restrictedValue hc β x) :=
  homMk_comp_homMk ((τ.map (overEvaluation b q (nerveVertex x))).ofEq rfl
    (ConcreteCategory.congr_hom (congr_app (overEvaluation_restriction hc x) (op ⦋1⦌)) e.edge) rfl)

end Restriction

end HigherAlgebra.Nerve
