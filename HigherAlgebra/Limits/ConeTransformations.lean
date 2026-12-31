module

public import HigherAlgebra.Nerve.Cones
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Limits.ColimitCones
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Transformations out of a colimit cone that are determined at one object

Let `E` be a category with an object `w` such that every map to `w` is the identity of `w`. Let `c`
be a colimit cone on the nerve of `E` with values in a quasicategory, and let `d` be another cone
whose values at all objects of `E` other than `w` are final. We prove that evaluation at `w` is a
bijection from the maps `c ⟶ d` in the homotopy category of cones to the maps from the value of `c`
at `w` to the value of `d` at `w`
(`bijective_mapHomotopyCategory_evalAtVertex_of_isColimitDiagram`).

There are two steps. A colimit cone is a left Kan extension of its base, so restriction to the base
is a bijection. The base of `d` is a right Kan extension of its value at `w`, so evaluation at `w`
is a bijection too.

As a consequence, every map between the values at `w` is the component at `w` of a transformation of
cones, and it determines the components of this transformation at all other objects
(`exists_homotopy_component_eq` and `exists_forall_component_eq`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Nerve
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  quasicategory_simplicialJoin)
open SSet (functionSpaceVertexEquiv mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open CartesianMonoidalCategory (fst snd)
open MonoidalClosed (curry uncurry_eq uncurry_curry uncurry_injective
  uncurry_id_eq_ev uncurry_natural_left pre)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K C : SSet.{u}}

/-! ### Bijections on maps in homotopy categories -/

private theorem bijective_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {a b : X _⦋0⦌}
    (hf : Function.Bijective ((mapHomotopyCategory f).map (X := mk a) (Y := mk b)))
    (hg : Function.Bijective
      ((mapHomotopyCategory g).map (X := mk (f.app _ a)) (Y := mk (f.app _ b)))) :
    Function.Bijective ((mapHomotopyCategory h).map (X := mk a) (Y := mk b)) := by
  subst e
  have key (G : X.HomotopyCategory ⥤ Z.HomotopyCategory)
      (hG : G = mapHomotopyCategory f ⋙ mapHomotopyCategory g) :
      Function.Bijective (G.map (X := mk a) (Y := mk b)) := by
    subst hG
    exact hg.comp hf
  exact key _ (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g))

private theorem bijective_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory f).map (X := mk a) (Y := mk b)) := by
  have : (mapHomotopyCategory f).IsEquivalence :=
    (Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso f))).isEquivalence_functor
  exact ⟨(mapHomotopyCategory f).map_injective, (mapHomotopyCategory f).map_surjective⟩

private theorem isIso_of_bijective {A B : Type*} [Category A] [Category B] (G : A ⥤ B) {x y : A}
    (h₁ : Function.Surjective (G.map (X := y) (Y := x)))
    (h₂ : Function.Injective (G.map (X := x) (Y := x)))
    (h₃ : Function.Injective (G.map (X := y) (Y := y))) (f : x ⟶ y) (hf : IsIso (G.map f)) :
    IsIso f := by
  obtain ⟨g, hg⟩ := h₁ (inv (G.map f))
  exact ⟨g, h₂ (by simp [hg]), h₃ (by simp [hg])⟩

/-- Evaluation at the vertex of a final simplicial set is an isomorphism. -/
private theorem isIso_evalAtVertex (hK : Limits.IsTerminal K) (k : K _⦋0⦌) :
    IsIso (evalAtVertex k C) := by
  refine ⟨curry (snd K C), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      uncurry_id_eq_ev, comp_evalAtVertex, uncurry_eq, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp,
      hK.hom_ext (SSet.const k) (fst K ((ihom K).obj C)), CartesianMonoidalCategory.lift_fst_snd]
    exact Category.id_comp _
  · rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-! ### Evaluation at an object without other incoming maps -/

variable {E : Type u} [SmallCategory E] {w : E}

private theorem ι_eq_const (hw : Subsingleton (w ⟶ w)) :
    (fullSubcategory (nerve E) (· = mk (nerveVertex w))).ι = SSet.const (nerveVertex w) := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let y : ComposableArrows E d.unop.len := x.1
  have h (i) : y.obj i = w :=
    congrArg (fun q : ComposableArrows E 0 ↦ q.obj 0) (SSet.HomotopyCategory.objEquiv.symm.injective
      ((mem_fullSubcategory_obj _ _).1 x.2 (SimplexCategory.const _ _ i)))
  have key (a b : E) (ha : a = w) (hb : b = w) : Subsingleton (a ⟶ b) := by
    subst ha hb
    exact hw
  exact CategoryTheory.Functor.ext h fun i j f ↦ (key _ _ (h i) (h j)).elim _ _

/-- Let `w` be an object of `E` such that every map to `w` is the identity of `w`. Let `g` be a
diagram on the nerve of `E` whose values at all other objects are final. Then evaluation at `w`
is a bijection on the maps from any diagram to `g`. -/
theorem bijective_mapHomotopyCategory_evalAtVertex_of_isFinal [C.Quasicategory]
    (hw : ∀ e, (e ⟶ w) → e = w) (hw' : Subsingleton (w ⟶ w)) (f g : nerve E ⟶ C)
    (hg : ∀ e, e ≠ w → IsFinal C (g.app _ (nerveVertex e))) :
    Function.Bijective ((mapHomotopyCategory (evalAtVertex (nerveVertex w) C)).map
      (X := mk (functionSpaceVertexEquiv _ C f)) (Y := mk (functionSpaceVertexEquiv _ C g))) := by
  let P : ObjectProperty (nerve E).HomotopyCategory := (· = mk (nerveVertex w))
  have hP {x : (nerve E) _⦋0⦌} : P (mk x) ↔ x = nerveVertex w :=
    SSet.HomotopyCategory.objEquiv.injective.eq_iff.symm
  have hι := ι_eq_const hw'
  let w' : (fullSubcategory (nerve E) P : SSet.{u}) _⦋0⦌ :=
    ⟨nerveVertex w, (mem_fullSubcategory_obj_zero P _).2 rfl⟩
  have hT : Limits.IsTerminal (fullSubcategory (nerve E) P : SSet.{u}) :=
    Limits.IsTerminal.ofUniqueHom (fun Z ↦ SSet.const w') fun Z q ↦
      (cancel_mono (fullSubcategory (nerve E) P).ι).1 (by
        rw [hι, SSet.const_comp, SSet.comp_const]
        exact congrArg _ (ComposableArrows.ext₀ rfl))
  have := isIso_evalAtVertex (C := C) hT w'
  refine bijective_comp (pre_app_comp_evalAtVertex (fullSubcategory (nerve E) P).ι w' C)
    (bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan P f g
      (isPointwiseRightKan_of_isFinal P g (fun {x y} e hy ↦ ?_) fun x hx ↦ ?_))
    (bijective_of_isIso _ _ _)
  · obtain ⟨x, rfl⟩ := nerveVertex_surjective x
    obtain ⟨y, rfl⟩ := nerveVertex_surjective y
    obtain rfl : y = w := congrArg (fun q : ComposableArrows E 0 ↦ q.obj 0) (hP.1 hy)
    exact hP.2 (congrArg nerveVertex (hw x (nerve.homEquiv e)))
  · obtain ⟨x, rfl⟩ := nerveVertex_surjective x
    exact hg x fun h ↦ hx (h ▸ rfl)

private theorem pre_comp_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pre (f ≫ g)).app C = (pre g).app C ≫ (pre f).app C :=
  congrArg (fun q ↦ q.app C) (MonoidalClosed.pre_map f g)

private theorem pre_id_app (X : SSet.{u}) : (pre (𝟙 X)).app C = 𝟙 _ :=
  congrArg (fun q ↦ q.app C) (MonoidalClosed.pre_id X)

/-- Restriction to the base is a bijection on the maps out of a colimit cone. -/
theorem bijective_mapHomotopyCategory_pre_simplicialJoinInl [K.Quasicategory] [C.Quasicategory]
    {c : simplicialJoin K Δ[0] ⟶ C} (hc : IsColimitDiagram c) (d : simplicialJoin K Δ[0] ⟶ C) :
    Function.Bijective ((mapHomotopyCategory ((pre (simplicialJoinInl K Δ[0])).app C)).map
      (X := mk (functionSpaceVertexEquiv _ C c)) (Y := mk (functionSpaceVertexEquiv _ C d))) := by
  have : (simplicialJoin K Δ[0]).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  have : IsIso ((pre (rightConeBaseIso K).hom).app C) :=
    ⟨(pre (rightConeBaseIso K).inv).app C, by rw [← pre_comp_app, Iso.inv_hom_id, pre_id_app],
      by rw [← pre_comp_app, Iso.hom_inv_id, pre_id_app]⟩
  refine bijective_comp (f := (pre (fullSubcategory _ (rightConeBaseObjects K)).ι).app C)
    (g := (pre (rightConeBaseIso K).hom).app C) ?_
    (CompactGlobalSectionsMate.bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan _ c d
      ((isPointwiseLeftKan_iff_isColimitDiagram (K := K) c).2 hc)) (bijective_of_isIso _ _ _)
  rw [← pre_comp_app, rightConeBaseIso_hom_ι]

/-- Let `c` be a colimit cone on the nerve of `E`, and let `w` be an object such that every map to
`w` is the identity of `w`. Let `d` be a cone whose values at all other objects of `E` are final.
Then evaluation at `w` is a bijection on the maps from `c` to `d`. -/
theorem bijective_mapHomotopyCategory_evalAtVertex_of_isColimitDiagram [C.Quasicategory]
    (hw : ∀ e, (e ⟶ w) → e = w) (hw' : Subsingleton (w ⟶ w))
    {c d : simplicialJoin (nerve E) Δ[0] ⟶ C} (hc : IsColimitDiagram c)
    (hd : ∀ e, e ≠ w → IsFinal C ((simplicialJoinInl (nerve E) Δ[0] ≫ d).app _ (nerveVertex e))) :
    Function.Bijective ((mapHomotopyCategory
      (evalAtVertex ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) C)).map
      (X := mk (functionSpaceVertexEquiv _ C c)) (Y := mk (functionSpaceVertexEquiv _ C d))) := by
  refine bijective_comp (pre_app_comp_evalAtVertex (simplicialJoinInl (nerve E) Δ[0]) _ C)
    (bijective_mapHomotopyCategory_pre_simplicialJoinInl hc d) ?_
  have h (q : simplicialJoin (nerve E) Δ[0] ⟶ C) := SSet.functionSpaceVertexEquiv_pre
    (simplicialJoinInl (nerve E) Δ[0]) q
  rw [h c, h d]
  exact bijective_mapHomotopyCategory_evalAtVertex_of_isFinal hw hw' _ _ hd

/-! ### Components of transformations -/

/-- The component of a transformation at a vertex, as a simplex of dimension one. It is the edge of
`HigherToposTheory.SliceClassification.homEdge`, but not by definition. -/
@[expose] noncomputable def component {f g : K ⟶ C} (α : SSet.Homotopy f g) (v : K _⦋0⦌) : C _⦋1⦌ :=
  α.h.app (op ⦋1⦌) (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))

private theorem component_eq {f g : K ⟶ C} (α : SSet.Homotopy f g) (v : K _⦋0⦌) :
    component α v = (evalAtVertex v C).app _ (SSet.yonedaEquiv (curry α.h)) := by
  rw [← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry]
  refine congrArg (fun x ↦ α.h.app (op ⦋1⦌) (x, SSet.yonedaEquiv (𝟙 Δ[1]))) ?_
  exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map q.op v) (Subsingleton.elim _ _)

/-- A transformation of functors is an edge in the simplicial set of functors. -/
private theorem exists_edge {f g : K ⟶ C} (α : SSet.Homotopy f g) :
    ∃ e : SSet.Edge (functionSpaceVertexEquiv K C f) (functionSpaceVertexEquiv K C g),
      e.edge = SSet.yonedaEquiv (curry α.h) :=
  ⟨(functorSimplicialSetEdgeEquiv f g).symm α, rfl⟩

private theorem exists_homotopy {f g : K ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv K C f) (functionSpaceVertexEquiv K C g)) :
    ∃ α : SSet.Homotopy f g, e.edge = SSet.yonedaEquiv (curry α.h) :=
  ⟨functorSimplicialSetEdgeEquiv f g e,
    ((functorSimplicialSetSimplexEquiv K C ⦋1⦌).symm_apply_apply e.edge).symm⟩

/-- The value of an edge between functors at a vertex. -/
private noncomputable def value {f g : K ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv K C f) (functionSpaceVertexEquiv K C g))
    (v : K _⦋0⦌) : SSet.Edge (f.app _ v) (g.app _ v) :=
  (e.map (evalAtVertex v C)).ofEq (evalAtVertex_functionSpaceVertexEquiv f v)
    (evalAtVertex_functionSpaceVertexEquiv g v)

private theorem homMk_ofEq_iff {x y x' y' : C _⦋0⦌} {e e' : SSet.Edge x y} (hx : x = x')
    (hy : y = y') : homMk (e.ofEq hx hy) = homMk (e'.ofEq hx hy) ↔ homMk e = homMk e' := by
  subst hx hy
  exact Iff.rfl

private theorem isIso_homMk_ofEq_iff {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y} (hx : x = x')
    (hy : y = y') : IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx hy
  exact Iff.rfl

variable [C.Quasicategory] {c d : simplicialJoin (nerve E) Δ[0] ⟶ C}

private theorem exists_edge_value_eq (hw : ∀ e, (e ⟶ w) → e = w) (hw' : Subsingleton (w ⟶ w))
    (hc : IsColimitDiagram c)
    (hd : ∀ e, e ≠ w → IsFinal C ((simplicialJoinInl (nerve E) Δ[0] ≫ d).app _ (nerveVertex e)))
    (g : mk (c.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w))) ⟶
      mk (d.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)))) :
    ∃ e : SSet.Edge (functionSpaceVertexEquiv _ C c) (functionSpaceVertexEquiv _ C d),
      ∀ e', homMk (value e' _) = g ↔ homMk e' = homMk e := by
  have hb := bijective_mapHomotopyCategory_evalAtVertex_of_isColimitDiagram hw hw' hc hd
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  let g' := g.ofEq (evalAtVertex_functionSpaceVertexEquiv c _).symm
    (evalAtVertex_functionSpaceVertexEquiv d _).symm
  obtain ⟨G, hG⟩ := hb.2 (homMk g')
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom G
  refine ⟨e, fun e' ↦ (homMk_ofEq_iff (e' := g') _ _).trans
    ⟨fun h ↦ hb.1 (h.trans hG.symm), fun h ↦ (congrArg (mapHomotopyCategory _).map h).trans hG⟩⟩

/-- Let `c` be a colimit cone on the nerve of `E`, and let `w` be an object such that every map to
`w` is the identity of `w`. Let `d` be a cone whose values at all other objects of `E` are final.
Then every map `g` in the homotopy category from the value of `c` at `w` to the value of `d` at `w`
is the component at `w` of a transformation from `c` to `d`. -/
theorem exists_homotopy_component_eq (hw : ∀ e, (e ⟶ w) → e = w) (hw' : Subsingleton (w ⟶ w))
    (hc : IsColimitDiagram c)
    (hd : ∀ e, e ≠ w → IsFinal C ((simplicialJoinInl (nerve E) Δ[0] ≫ d).app _ (nerveVertex e)))
    {x y : C _⦋0⦌} (hx : c.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) = x)
    (hy : d.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) = y)
    (g : mk x ⟶ mk y) :
    ∃ (α : SSet.Homotopy c d) (a : SSet.Edge x y),
      a.edge = component α ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) ∧
        homMk a = g := by
  subst hx hy
  obtain ⟨e, he⟩ := exists_edge_value_eq hw hw' hc hd g
  obtain ⟨α, hα⟩ := exists_homotopy e
  exact ⟨α, value e _, by rw [component_eq, ← hα]; rfl, (he e).2 rfl⟩

/-- In the situation of `exists_homotopy_component_eq`, all transformations from `c` to `d` with
component `g` at `w` have the same component `θ` at any other vertex `z`. If `d` is a colimit cone,
the values of `c` at the objects other than `w` are final, and `g` is an isomorphism, then `θ` is an
isomorphism. -/
theorem exists_forall_component_eq (hw : ∀ e, (e ⟶ w) → e = w) (hw' : Subsingleton (w ⟶ w))
    (hc : IsColimitDiagram c)
    (hd : ∀ e, e ≠ w → IsFinal C ((simplicialJoinInl (nerve E) Δ[0] ≫ d).app _ (nerveVertex e)))
    {x y : C _⦋0⦌} (hx : c.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) = x)
    (hy : d.app _ ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) = y) (g : mk x ⟶ mk y)
    (z : (simplicialJoin (nerve E) Δ[0]) _⦋0⦌) {x' y' : C _⦋0⦌} (hx' : c.app _ z = x')
    (hy' : d.app _ z = y') :
    ∃ θ : mk x' ⟶ mk y',
      (∀ α : SSet.Homotopy c d, (∃ a : SSet.Edge x y,
        a.edge = component α ((simplicialJoinInl (nerve E) Δ[0]).app _ (nerveVertex w)) ∧
          homMk a = g) →
          ∃ b : SSet.Edge x' y', b.edge = component α z ∧ homMk b = θ) ∧
      (IsColimitDiagram d →
        (∀ e, e ≠ w → IsFinal C ((simplicialJoinInl (nerve E) Δ[0] ≫ c).app _ (nerveVertex e))) →
          IsIso g → IsIso θ) := by
  subst hx hy hx' hy'
  obtain ⟨e, he⟩ := exists_edge_value_eq hw hw' hc hd g
  refine ⟨homMk (value e z), ?_, fun hd' hc' hg ↦ ?_⟩
  · rintro α ⟨a, ha, rfl⟩
    obtain ⟨e', he'⟩ := exists_edge α
    refine ⟨value e' z, by rw [component_eq, ← he']; rfl, (homMk_ofEq_iff _ _).2 ?_⟩
    refine congrArg (mapHomotopyCategory (evalAtVertex z C)).map ((he e').1 (congrArg homMk ?_))
    exact SSet.Edge.ext (ha.trans (by rw [component_eq, ← he']; rfl)).symm
  · have h {q r : simplicialJoin (nerve E) Δ[0] ⟶ C} (hq : IsColimitDiagram q) :=
      bijective_mapHomotopyCategory_evalAtVertex_of_isColimitDiagram (d := r) hw hw' hq
    have : IsIso (homMk e) := isIso_of_bijective _ (h hd' hc').2 (h hc hc').1 (h hd' hd).1 _
      ((isIso_homMk_ofEq_iff _ _).1 (((he e).2 rfl).symm ▸ hg : IsIso (homMk (value e _))))
    exact (isIso_homMk_ofEq_iff _ _).2
      (inferInstanceAs (IsIso ((mapHomotopyCategory (evalAtVertex z C)).map (homMk e))))

end HigherAlgebra.Limits
