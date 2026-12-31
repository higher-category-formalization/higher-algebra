module

public import HigherAlgebra.RelativeSlices.Defs
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Fibers of relative slices

Higher Algebra, Remark 2.2.2.2, p. 201. Over a vertex, a family of cones is an
extension in the strict fiber of the ambient simplicial set. Over a point the
classification reduces to a fiber of restriction between functor simplicial sets.

Both statements use the test families of Definition 2.2.2.1. In particular, a
test object multiplies the whole cone. The comparison is an isomorphism of
simplicial sets before any fibrancy hypotheses enter.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory BraidedCategory
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

noncomputable section

variable {S X K B Y Z : SSet.{u}}

/-- The parameter projection to the terminal simplicial set. -/
public abbrev pt (Y : SSet.{u}) := stdSimplex.isTerminalObj₀.from Y

/-- The restriction value specified by the original diagram. -/
public def diagramPoint (f : K ⟶ X) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X :=
  curry (fst K (Δ[0] : SSet.{u}) ≫ f)

/-- The strict fiber of restriction of functor simplicial sets over the diagram `d`.
Take `i` to be the given inclusion of the diagram in its right or left cone. -/
public abbrev coneExtensions (i : K ⟶ B) (d : K ⟶ X) : SSet.{u} :=
  pullback ((pre i).app X) (diagramPoint d)

private theorem constant_restriction (i : K ⟶ B) (d : K ⟶ X) (m : Y ⟶ (ihom B).obj X) :
    m ≫ (pre i).app X = pt Y ≫ diagramPoint d ↔
      Y ◁ i ≫ (β_ Y B).hom ≫ uncurry m = snd _ _ ≫ d := by
  rw [diagramPoint, ← curry_natural_left, ← curry_uncurry m, curry_pre_app, uncurry_curry,
    curry_injective.eq_iff, whiskerLeft_fst_assoc]
  rw [braiding_naturality_right_assoc]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply (cancel_epi (β_ Y K).hom).mp
    simpa using h

/-- A test family in the ordinary extension object fixes the whole diagram, in every degree. -/
public def coneExtensionsHomEquiv (i : K ⟶ B) (d : K ⟶ X) (Y : SSet.{u}) :
    (Y ⟶ coneExtensions i d) ≃ {f : Y ⊗ B ⟶ X // Y ◁ i ≫ f = snd Y K ≫ d} where
  toFun m := ⟨(β_ Y B).hom ≫ uncurry (m ≫ pullback.fst ((pre i).app X) (diagramPoint d)), by
    apply (constant_restriction i d _).mp
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun a ↦ a ≫ diagramPoint d) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  invFun f := pullback.lift (curry ((β_ Y B).inv ≫ f.val)) (pt Y) (by
    apply (constant_restriction i d _).mpr
    rw [uncurry_curry, Iso.hom_inv_id_assoc, f.property])
  left_inv m := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Iso.inv_hom_id_assoc, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    simp only [pullback.lift_fst, uncurry_curry, Iso.hom_inv_id_assoc]

/-- Change of the parameter acts by precomposition with its product with the cone. -/
public theorem coneExtensionsHomEquiv_precomp (i : K ⟶ B) (d : K ⟶ X) (g : Z ⟶ Y)
    (m : Y ⟶ coneExtensions i d) :
    (coneExtensionsHomEquiv i d Z (g ≫ m)).val = g ▷ B ≫ (coneExtensionsHomEquiv i d Y m).val := by
  change (β_ Z B).hom ≫ uncurry ((g ≫ m) ≫ pullback.fst _ _) =
    g ▷ B ≫ (β_ Y B).hom ≫ uncurry (m ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left, braiding_naturality_left_assoc]

variable {q : X ⟶ S} {p : Over.mk (fst S K) ⟶ Over.mk q}

/-- Restrict a family to a vertex and retain the triangle defining the strict fiber. -/
public def fiberDiagram (p : Over.mk (fst S K) ⟶ Over.mk q) (s : Δ[0] ⟶ S) :
    K ⟶ pullback q s :=
  pullback.lift (lift (pt K ≫ s) (𝟙 K) ≫ p.left) (pt K) (by
    rw [Category.assoc, show p.left ≫ q = fst S K from Over.w p, lift_fst])

/-- Projection to the original total space evaluates the base variable at the chosen vertex. -/
public theorem fiberDiagram_fst (p : Over.mk (fst S K) ⟶ Over.mk q) (s : Δ[0] ⟶ S) :
    fiberDiagram p s ≫ pullback.fst q s = lift (stdSimplex.isTerminalObj₀.from K ≫ s) (𝟙 K) ≫ p.left :=
  pullback.lift_fst _ _ _

private theorem parameter (s : Δ[0] ⟶ S) (Y K : SSet.{u}) :
    (pt Y ≫ s) ▷ K = snd Y K ≫ lift (pt K ≫ s) (𝟙 K) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t ↦ t ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp

private abbrev family (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (y : Y ⟶ S) :=
  {f : Y ⊗ B ⟶ X // f ≫ q = fst Y B ≫ y ∧ Y ◁ i ≫ f = y ▷ K ≫ p.left}

private def familyEquiv (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B)
    (s : Δ[0] ⟶ S) (Y : SSet.{u}) :
    family p i (pt Y ≫ s) ≃
      {f : Y ⊗ B ⟶ pullback q s // Y ◁ i ≫ f = snd Y K ≫ fiberDiagram p s} where
  toFun f := ⟨pullback.lift f.val (fst Y B ≫ pt Y) (by rw [Category.assoc]; exact f.property.1), by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, f.property.2, parameter, Category.assoc]
      simp only [fiberDiagram, Category.assoc, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  invFun g := ⟨g.val ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t ↦ t ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _), by
    rw [← Category.assoc, g.property, parameter]
    simp only [fiberDiagram, Category.assoc, pullback.lift_fst]⟩
  left_inv f := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv g := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem familyEquiv_first (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (s : Δ[0] ⟶ S)
    (Y : SSet.{u}) (d : family p i (pt Y ≫ s)) :
    (familyEquiv p i s Y d).val ≫ pullback.fst _ _ = d.val :=
  pullback.lift_fst _ _ _

/-- A map into the strict fiber gives a map over the constant family at the vertex. -/
public def onFiber (U : Over S) (s : Δ[0] ⟶ S) (Y : SSet.{u}) :
    (Y ⟶ pullback U.hom s) ≃ (Over.mk (pt Y ≫ s) ⟶ U) where
  toFun a := Over.homMk (a ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun f ↦ f ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  invFun a := pullback.lift a.left (pt Y) (Over.w a)
  left_inv _ := pullback.hom_ext (pullback.lift_fst _ _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  right_inv _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

private def overPoint (U : Over (Δ[0] : SSet.{u})) (Y : SSet.{u}) :
    (Y ⟶ U.left) ≃ (Over.mk (pt Y) ⟶ U) where
  toFun a := Over.homMk a (stdSimplex.isTerminalObj₀.hom_ext _ _)
  invFun a := a.left
  left_inv _ := rfl
  right_inv _ := Over.OverMorphism.ext rfl

/-- An inverse pair of family classifications determines an isomorphism, by naturality
for the two classifiers of the identity families. -/
private def isoOfTests {A D : SSet.{u}} (e : ∀ Y : SSet.{u}, (Y ⟶ A) ≃ (Y ⟶ D))
    (nat : ∀ {Y Z : SSet.{u}} (g : Z ⟶ Y) (a : Y ⟶ A), e Z (g ≫ a) = g ≫ e Y a) :
    A ≅ D where
  hom := e A (𝟙 A)
  inv := (e D).symm (𝟙 D)
  hom_inv_id := by
    apply (e A).injective
    rw [nat, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← nat, Category.comp_id, Equiv.apply_symm_apply]

variable {i : K ⟶ B} {U : Over S}

private def fiberEquiv (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (s : Δ[0] ⟶ S)
    (e : ∀ Y : SSet.{u}, (Over.mk (pt Y ≫ s) ⟶ U) ≃ family p i (pt Y ≫ s)) (Y : SSet.{u}) :
    (Y ⟶ pullback U.hom s) ≃ (Y ⟶ coneExtensions i (fiberDiagram p s)) :=
  (onFiber U s Y).trans ((e Y).trans ((familyEquiv p i s Y).trans
    (coneExtensionsHomEquiv i (fiberDiagram p s) Y).symm))

private theorem fiberEquiv_naturality (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (s : Δ[0] ⟶ S)
    (e : ∀ Y : SSet.{u}, (Over.mk (pt Y ≫ s) ⟶ U) ≃ family p i (pt Y ≫ s))
    (nat : ∀ {Y Z : SSet.{u}} (g : Over.mk (pt Z ≫ s) ⟶ Over.mk (pt Y ≫ s)) (a),
      (e Z (g ≫ a)).val = g.left ▷ B ≫ (e Y a).val)
    (g : Z ⟶ Y) (a : Y ⟶ pullback U.hom s) :
    fiberEquiv p i s e Z (g ≫ a) = g ≫ fiberEquiv p i s e Y a := by
  let k : Over.mk (pt Z ≫ s) ⟶ Over.mk (pt Y ≫ s) :=
    Over.homMk g (by
      change g ≫ pt Y ≫ s = pt Z ≫ s
      rw [← Category.assoc]
      exact congrArg (fun r ↦ r ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have ha : onFiber U s Z (g ≫ a) = k ≫ onFiber U s Y a := by
    apply Over.OverMorphism.ext
    exact Category.assoc g a _
  apply (coneExtensionsHomEquiv i (fiberDiagram p s) Z).injective
  apply Subtype.ext
  rw [coneExtensionsHomEquiv_precomp]
  simp only [fiberEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, ha]
  apply pullback.hom_ext
  · rw [familyEquiv_first, Category.assoc, familyEquiv_first, nat]
    rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Over a vertex the classification reduces to ordinary extension into the fiber. -/
private def overVertex (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (s : Δ[0] ⟶ S)
    (e : ∀ V : Over S, (V ⟶ U) ≃ family p i V.hom)
    (nat : ∀ {V W : Over S} (g : V ⟶ W) (a), (e V (g ≫ a)).val = g.left ▷ B ≫ (e W a).val) :
    pullback U.hom s ≅ coneExtensions i (fiberDiagram p s) :=
  isoOfTests (fiberEquiv p i s (fun Y ↦ e (Over.mk (pt Y ≫ s))))
    (fiberEquiv_naturality p i s _ (fun g a ↦ nat g a))

/-- The fiber of the relative undercategory is the simplicial set of right-cone extensions. -/
public def underFiberIso (h : (underDiagrams q p).RepresentableBy U) (s : Δ[0] ⟶ S) :
    pullback U.hom s ≅ coneExtensions (simplicialJoinInl K Δ[0]) (fiberDiagram p s) :=
  overVertex p _ s (fun _ ↦ h.homEquiv) (fun g a ↦ congrArg Subtype.val (h.homEquiv_comp g a))

/-- The fiber of the relative overcategory is the simplicial set of left-cone extensions. -/
public def overFiberIso (h : (overDiagrams q p).RepresentableBy U) (s : Δ[0] ⟶ S) :
    pullback U.hom s ≅ coneExtensions (simplicialJoinInr Δ[0] K) (fiberDiagram p s) :=
  overVertex p _ s (fun _ ↦ h.homEquiv) (fun g a ↦ congrArg Subtype.val (h.homEquiv_comp g a))

private theorem test_vertex (p : Over.mk (fst S K) ⟶ Over.mk q) (i : K ⟶ B) (s : Δ[0] ⟶ S)
    (e : ∀ V : Over S, (V ⟶ U) ≃ family p i V.hom)
    (nat : ∀ {V W : Over S} (g : V ⟶ W) (a), (e V (g ≫ a)).val = g.left ▷ B ≫ (e W a).val)
    (a : Y ⟶ pullback U.hom s) :
    (coneExtensionsHomEquiv i (fiberDiagram p s) Y (a ≫ (overVertex p i s e nat).hom)).val ≫
        pullback.fst q s = (e _ (onFiber U s Y a)).val := by
  let h := fun T ↦ e (Over.mk (pt T ≫ s))
  change (coneExtensionsHomEquiv _ _ _ (a ≫ fiberEquiv p i s h _ (𝟙 _))).val ≫ _ = _
  rw [← fiberEquiv_naturality p i s h (fun g z ↦ nat g z), Category.comp_id]
  simp only [fiberEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, familyEquiv_first]
  rfl

/-- A test family in the fiber gives exactly its classified right-cone extension in `X`. -/
public theorem underFiberIso_apply (h : (underDiagrams q p).RepresentableBy U) (s : Δ[0] ⟶ S)
    (a : Y ⟶ pullback U.hom s) :
    (coneExtensionsHomEquiv (simplicialJoinInl K Δ[0]) (fiberDiagram p s) Y
      (a ≫ (underFiberIso h s).hom)).val ≫ pullback.fst q s =
      (h.homEquiv (onFiber U s Y a)).val :=
  test_vertex p _ s (fun _ ↦ h.homEquiv)
    (fun g z ↦ congrArg Subtype.val (h.homEquiv_comp g z)) a

/-- A test family in the fiber gives exactly its classified left-cone extension in `X`. -/
public theorem overFiberIso_apply (h : (overDiagrams q p).RepresentableBy U) (s : Δ[0] ⟶ S)
    (a : Y ⟶ pullback U.hom s) :
    (coneExtensionsHomEquiv (simplicialJoinInr Δ[0] K) (fiberDiagram p s) Y
      (a ≫ (overFiberIso h s).hom)).val ≫ pullback.fst q s =
      (h.homEquiv (onFiber U s Y a)).val :=
  test_vertex p _ s (fun _ ↦ h.homEquiv)
    (fun g z ↦ congrArg Subtype.val (h.homEquiv_comp g z)) a

variable {r : X ⟶ (Δ[0] : SSet.{u})} {V : Over (Δ[0] : SSet.{u})}

/-- Over a point, the original diagram is obtained by dropping the terminal factor. -/
public def pointDiagram (p : Over.mk (fst Δ[0] K) ⟶ Over.mk r) : K ⟶ X :=
  lift (pt K) (𝟙 K) ≫ p.left

private theorem point_parameter (Y K : SSet.{u}) :
    pt Y ▷ K = snd Y K ≫ lift (pt K) (𝟙 K) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp

/-- A family over a point is the pullback of its diagram on the shape. -/
public theorem pointDiagram_eq (p : Over.mk (fst Δ[0] K) ⟶ Over.mk r) :
    snd (Δ[0] : SSet.{u}) K ≫ pointDiagram p = p.left := by
  unfold pointDiagram
  rw [← Category.assoc]
  have h : snd (Δ[0] : SSet.{u}) K ≫ lift (pt K) (𝟙 K) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [h, Category.id_comp]

private def pointFamily (p : Over.mk (fst Δ[0] K) ⟶ Over.mk r) (i : K ⟶ B) (Y : SSet.{u}) :
    family p i (pt Y) ≃
      {f : Y ⊗ B ⟶ X // Y ◁ i ≫ f = snd Y K ≫ pointDiagram p} where
  toFun f := ⟨f.val, by
    rw [f.property.2, point_parameter, Category.assoc]
    rfl⟩
  invFun g := ⟨g.val, stdSimplex.isTerminalObj₀.hom_ext _ _, by
    rw [g.property, point_parameter, Category.assoc]
    rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pointIso (p : Over.mk (fst Δ[0] K) ⟶ Over.mk r) (i : K ⟶ B)
    (e : ∀ W : Over (Δ[0] : SSet.{u}), (W ⟶ V) ≃ family p i W.hom)
    (nat : ∀ {W W' : Over (Δ[0] : SSet.{u})} (g : W ⟶ W') (a),
      (e W (g ≫ a)).val = g.left ▷ B ≫ (e W' a).val) :
    V.left ≅ coneExtensions i (pointDiagram p) := by
  let familyAt (Y : SSet.{u}) :=
    (overPoint V Y).trans ((e (Over.mk (pt Y))).trans ((pointFamily p i Y).trans
      (coneExtensionsHomEquiv i (pointDiagram p) Y).symm))
  apply isoOfTests familyAt
  intro Y Z g a
  let k : Over.mk (pt Z) ⟶ Over.mk (pt Y) :=
    Over.homMk g (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have ha : overPoint V Z (g ≫ a) = k ≫ overPoint V Y a := Over.OverMorphism.ext rfl
  apply (coneExtensionsHomEquiv i (pointDiagram p) Z).injective
  apply Subtype.ext
  rw [coneExtensionsHomEquiv_precomp]
  simp only [familyAt, Equiv.trans_apply, Equiv.apply_symm_apply, ha]
  exact nat k _

/-- The right cone over a point recovers ordinary extensions under the diagram. -/
public def underPointIso {p : Over.mk (fst Δ[0] K) ⟶ Over.mk r}
    (h : (underDiagrams r p).RepresentableBy V) :
    V.left ≅ coneExtensions (simplicialJoinInl K Δ[0]) (pointDiagram p) :=
  pointIso p _ (fun _ ↦ h.homEquiv) (fun g a ↦ congrArg Subtype.val (h.homEquiv_comp g a))

/-- The left cone over a point recovers ordinary extensions over the diagram. -/
public def overPointIso {p : Over.mk (fst Δ[0] K) ⟶ Over.mk r}
    (h : (overDiagrams r p).RepresentableBy V) :
    V.left ≅ coneExtensions (simplicialJoinInr Δ[0] K) (pointDiagram p) :=
  pointIso p _ (fun _ ↦ h.homEquiv) (fun g a ↦ congrArg Subtype.val (h.homEquiv_comp g a))

end

end HigherAlgebra.RelativeSlices
