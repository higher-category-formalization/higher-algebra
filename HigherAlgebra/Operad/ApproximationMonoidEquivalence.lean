module

public import HigherAlgebra.Operad.ApproximationMonoids
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Fiber
-- Use inert_iso and ρ_injective for the action of automorphisms on projections.
import all HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.OperadMap
import all HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.LocallyCocartesianArrow
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter4.WeakExponentialLimit.LimitTransport
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Monoid categories under replacement of the source

For the reduction in [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295),
precompose by the first map of a replacement. A quasi-inverse need only preserve
the arity map up to equivalence. On a projection cone this can permute the
inputs at its apex. After reindexing the legs, the product test in the original
source applies. The resulting equivalence commutes strictly with the inclusions
in the ambient functor categories.
-/

open CategoryTheory MonoidalClosed SSet Opposite HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y C : SSet.{u}} {i : X ⟶ Y} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- Equivalent diagrams give equivalent cones for each fixed family of projections. -/
public theorem isApproximationMonoid_iff_of_isoClass [C.Quasicategory] {M M' : X ⟶ C}
    (h : functionSpaceIsoClass M = functionSpaceIsoClass M') :
    IsApproximationMonoid i q M ↔ IsApproximationMonoid i q M' := by
  unfold IsApproximationMonoid
  refine forall_congr' fun N ↦ forall_congr' fun s ↦ forall_congr' fun hs ↦
    forall_congr' fun c ↦ forall_congr' fun hc ↦ forall_congr' fun he ↦ forall_congr' fun hp ↦ ?_
  apply WeakExponentialLimit.isLimitDiagram_iff_of_coneEquivalence
  exact (pre_functionSpaceIsoClass c M).symm.trans
    ((congrArg (fun x ↦ (hoFunctor ⋙ isomorphismClasses).map ((pre c).app C) x) h).trans
      (pre_functionSpaceIsoClass c M'))

/-- Sending a projection cone into the replacement preserves its projection
labels and, by definition, its eligibility for the product test. -/
public theorem isApproximationMonoid_precomp (i : X ⟶ Y) {M : Y ⟶ C}
    (h : IsApproximationMonoid (𝟙 Y) q M) : IsApproximationMonoid i q (i ≫ M) := by
  intro N s hs c hc he hp
  refine (congrArg IsLimitDiagram (Category.assoc c i M)).mp ?_
  refine h N (i.app (op ⦋0⦌) s) (by rw [Category.id_comp]; exact hs) (c ≫ i)
    (by rw [← Category.assoc, hc, SSet.const_comp]) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [Category.comp_id, ← Category.assoc]
    exact he j
  · rw [Category.id_comp, Category.assoc]
    exact hp j

open FinitePointed (ρ)

private theorem arity_eq_of_iso {M N : FinitePointed.{u}} (e : M ≅ N) : M = N := by
  let d : Option (ULift.{u} (Fin M.arity)) ≃ Option (ULift.{u} (Fin N.arity)) :=
    ⟨e.hom.toFun, e.inv.toFun,
      fun x ↦ congrArg (fun k : M ⟶ M ↦ k.toFun x) e.hom_inv_id,
      fun y ↦ congrArg (fun k : N ⟶ N ↦ k.toFun y) e.inv_hom_id⟩
  have h : M.arity = N.arity := by simpa using Fintype.card_congr d
  exact congrArg FinitePointed.obj h

private theorem perm_of_iso (N : FinitePointed.{u}) {A B : FinitePointed.{u}}
    (e : A ≅ B) (hb : B = N) :
    A = N ∧ ∃ p : Equiv.Perm (ULift.{u} (Fin N.arity)),
      ∀ j {X Y : FinitePointed.{u}} (r : X ≅ Y) (f : A ⟶ X) (g : B ⟶ Y),
        f ≫ r.hom = e.hom ≫ g → ComposableArrows.mk₁ g = ComposableArrows.mk₁ (ρ N j) →
        ComposableArrows.mk₁ f = ComposableArrows.mk₁ (ρ N (p j)) := by
  subst B
  have ha := arity_eq_of_iso e
  subst A
  choose p hp using exists_comp_ρ_eq (inert_iso e)
  have hinj : Function.Injective p := fun i j h ↦
    ρ_injective N ((cancel_epi e.hom).mp ((hp i).trans ((congrArg (ρ N) h).trans (hp j).symm)))
  refine ⟨rfl, Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro j X Y r f g h hg
  have hy : Y = FinitePointed.obj 1 := congrArg (fun k ↦ k.obj 1) hg
  subst Y
  have hx := arity_eq_of_iso r
  subst X
  have hr : r.hom = 𝟙 _ := (FinitePointed.eq_toOne (FinitePointed.active_iso _ _ r)).trans
    (FinitePointed.eq_toOne (FinitePointed.preimage_none_of_eq_id rfl)).symm
  have hg' : g = ρ N j := Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective hg)
  rw [hr, Category.comp_id, hg', hp] at h
  exact congrArg ComposableArrows.mk₁ h

private abbrev toFinitePointed {X : SSet.{u}} (a : X ⟶ FinitePointed.nerve.{u}) :
    X.HomotopyCategory ⥤ FinitePointed.{u} :=
  mapHomotopyCategory a ⋙ homotopyCategoryToBase (𝟙 FinitePointed.nerve.{u})

private theorem toFinitePointed_edge {X : SSet.{u}} (a : X ⟶ FinitePointed.nerve.{u})
    {x y : X _⦋0⦌} (e : Edge x y) :
    ComposableArrows.mk₁ ((toFinitePointed a).map (HomotopyCategory.homMk e)) =
      a.app (op ⦋1⦌) e.edge := by
  have h : (toFinitePointed a).map (HomotopyCategory.homMk e) = nerve.homEquiv (e.map a) := by
    exact (congrArg (homotopyCategoryToBase (𝟙 FinitePointed.nerve.{u})).map
      (mapHomotopyCategory_map_homMk a e)).trans
        (Truncated.HomotopyCategory.descOfTruncation_map_homMk
          ((truncation 2).map (𝟙 FinitePointed.nerve.{u})) (e.map a))
  exact (congrArg ComposableArrows.mk₁ h).trans
    ((nerve.mk₁_homEquiv_apply (e.map a)).trans (ComposableArrows.mk₁_hom _))

private theorem toFinitePointed_obj {X : SSet.{u}} (a : X ⟶ FinitePointed.nerve.{u})
    (x : (Δ[0] : SSet.{u}) ⟶ X) (N : FinitePointed.{u}) :
    (toFinitePointed a).obj (HomotopyCategory.mk (SSet.yonedaEquiv x)) = N ↔
      x ≫ a = SSet.const (ComposableArrows.mk₀ N) := by
  rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]
  exact homotopyCategoryToBase_obj_eq_iff (p := a)

/-- The apex isomorphism permutes the labels. Every unary output
isomorphism is the identity, so no other change of labels occurs. -/
private theorem projection_perm_of_isoClass (N : FinitePointed.{u})
    {a b : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u}}
    (h : functionSpaceIsoClass a = functionSpaceIsoClass b)
    (hb : simplicialLeftConePoint.app _ ≫ b = SSet.const (ComposableArrows.mk₀ N))
    (hg : ∀ j, discreteConeLeg j ≫ b = nerveEdge (ρ N j)) :
    simplicialLeftConePoint.app _ ≫ a = SSet.const (ComposableArrows.mk₀ N) ∧
      ∃ p : Equiv.Perm (ULift.{u} (Fin N.arity)),
        ∀ j, discreteConeLeg (p j) ≫ a = nerveEdge (ρ N j) := by
  obtain ⟨i⟩ :=
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h).nonempty_mapHomotopyCategory_iso
  let e : toFinitePointed a ≅ toFinitePointed b :=
    Functor.isoWhiskerRight i (homotopyCategoryToBase (𝟙 FinitePointed.nerve.{u}))
  let x := simplicialLeftConePoint.app (nerve (Discrete (ULift.{u} (Fin N.arity))))
  obtain ⟨ha, p, hp⟩ := perm_of_iso N (e.app (HomotopyCategory.mk (SSet.yonedaEquiv x)))
    ((toFinitePointed_obj b x N).2 hb)
  refine ⟨(toFinitePointed_obj a x N).1 ha, p.symm, fun j ↦ ?_⟩
  let l := discreteConeLeg (p.symm j)
  let E : Edge (SSet.yonedaEquiv x) (_ : (simplicialLeftCone _ : SSet.{u}) _⦋0⦌) :=
    Edge.mk (SSet.yonedaEquiv l)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_discreteConeLeg]) rfl
  have hv := hp (p.symm j) (e.app (HomotopyCategory.mk _)) _ _
    (e.hom.naturality (HomotopyCategory.homMk E)) (by
      rw [toFinitePointed_edge]
      exact (SSet.yonedaEquiv_comp l b).symm.trans ((congrArg SSet.yonedaEquiv (hg _)).trans
        (SSet.yonedaEquiv.apply_symm_apply _)))
  rw [toFinitePointed_edge, Equiv.apply_symm_apply] at hv
  exact SSet.yonedaEquiv.eq_symm_apply.mpr ((SSet.yonedaEquiv_comp l a).trans hv)

private theorem reindex_cone {J : Type u} (e : Equiv.Perm J) :
    ∃ g : nerve (Discrete J) ≅ nerve (Discrete J),
      ∀ j, discreteConeLeg j ≫ simplicialLeftConeFunctor.map g.hom =
        discreteConeLeg (e j) := by
  let F := Discrete.functor fun j ↦ Discrete.mk (e j)
  let G := Discrete.functor fun j ↦ Discrete.mk (e.symm j)
  have hF : F ⋙ G = 𝟭 _ := Discrete.functor_ext fun j ↦ congrArg Discrete.mk (e.symm_apply_apply j)
  have hG : G ⋙ F = 𝟭 _ := Discrete.functor_ext fun j ↦ congrArg Discrete.mk (e.apply_symm_apply j)
  let g : nerve (Discrete J) ≅ nerve (Discrete J) :=
    ⟨nerveMap F, nerveMap G, congrArg nerveMap hF, congrArg nerveMap hG⟩
  refine ⟨g, fun j ↦ ?_⟩
  have h : discreteVertex j ≫ g.hom = discreteVertex (e j) := by
    exact SSet.const_comp (Y := nerve (Discrete J))
      (ComposableArrows.mk₀ (Discrete.mk j)) g.hom
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((simplicialLeftConeFunctor.map_comp (discreteVertex j) g.hom).symm.trans
      (congrArg simplicialLeftConeFunctor.map h)))

variable {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
  {j : A ⟶ B} {r : B ⟶ FinitePointed.nerve.{u}}

/-- Reflect the product test along the first map of a replacement, even
when the arity map of the original source is not a categorical fibration. -/
public theorem isApproximationMonoid_of_precomp (hj : categoricalEquivalences j)
    (hr : categoricalFibrations r) {M : B ⟶ D} (h : IsApproximationMonoid j r (j ≫ M)) :
    IsApproximationMonoid (𝟙 B) r M := by
  intro N s hs c hc he hp
  simp only [Category.id_comp, Category.comp_id] at hs he hp
  let L := nerve (Discrete (ULift.{u} (Fin N.arity)))
  obtain ⟨k, -, hk⟩ := (categoricalEquivalences_iff_exists_inverse j).mp hj
  -- Pull the whole cone back without requiring a strict inverse over the base.
  let d := c ≫ k
  have hd : functionSpaceIsoClass (d ≫ j) = functionSpaceIsoClass c := by
    unfold d
    rw [Category.assoc, ← pre_functionSpaceIsoClass, hk, pre_functionSpaceIsoClass,
      Category.comp_id]
  have hp' : functionSpaceIsoClass (d ≫ j ≫ r) = functionSpaceIsoClass (c ≫ r) := by
    rw [← Category.assoc, ← post_functionSpaceIsoClass, hd, post_functionSpaceIsoClass]
  obtain ⟨ha, e, he'⟩ := projection_perm_of_isoClass N hp' (by
    rw [← Category.assoc, hc, SSet.const_comp, hs]) hp
  -- Reindex by the input permutation before applying the original test.
  obtain ⟨g, hg⟩ := reindex_cone e
  let f := simplicialLeftConeFunctor.map g.hom
  have hf : simplicialLeftConePoint.app L ≫ f = simplicialLeftConePoint.app L :=
    (simplicialLeftConePoint.naturality g.hom).symm.trans (Category.id_comp _)
  have hm : functionSpaceIsoClass (d ≫ j ≫ M) = functionSpaceIsoClass (c ≫ M) := by
    rw [← Category.assoc, ← post_functionSpaceIsoClass, hd, post_functionSpaceIsoClass]
  refine (WeakExponentialLimit.isLimitDiagram_iff_of_coneEquivalence _ _ hm).mp ?_
  refine (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map g.hom)) _).mpr ?_
  let t := SSet.yonedaEquiv (simplicialLeftConePoint.app L ≫ d)
  have ht : simplicialLeftConePoint.app L ≫ d = SSet.const t :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have ht' : (j ≫ r).app (op ⦋0⦌) t = ComposableArrows.mk₀ N := by
    rw [← Category.assoc, ht, SSet.const_comp] at ha
    exact ((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv ha)).trans
      (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _)
  refine (congrArg IsLimitDiagram (Category.assoc f d (j ≫ M))).mp ?_
  refine h N t ht' (f ≫ d) (by rw [← Category.assoc, hf, ht]) (fun l ↦ ?_) (fun l ↦ ?_)
  · have eq : functionSpaceIsoClass (discreteConeLeg (e l) ≫ d ≫ j) =
        functionSpaceIsoClass (discreteConeLeg (e l) ≫ c) := by
      rw [← pre_functionSpaceIsoClass, hd, pre_functionSpaceIsoClass]
    rw [← Category.assoc, show discreteConeLeg l ≫ f = _ from hg l, Category.assoc]
    exact (isLocallyCocartesianEdge_iff_of_functionSpaceIsoClass_eq hr eq).mpr (he (e l))
  · rw [Category.assoc, ← Category.assoc, show discreteConeLeg l ≫ f = _ from hg l]
    exact he' l

/-- Precomposition by the first map of a replacement induces an equivalence
of monoid categories, strictly over the precomposition of functor categories. -/
public theorem approximationMonoidEquivalence [X.Quasicategory] [Y.Quasicategory]
    (C : SSet.{u}) [C.Quasicategory] (hi : categoricalEquivalences i)
    (hq : categoricalFibrations q) :
    ∃ r : (approximationMonoidSubcomplex (𝟙 Y) q C : SSet.{u}) ⟶
        (approximationMonoidSubcomplex i q C : SSet.{u}),
      r ≫ (approximationMonoidSubcomplex i q C).ι =
        (approximationMonoidSubcomplex (𝟙 Y) q C).ι ≫ (pre i).app C ∧
      categoricalEquivalences r := by
  let : ((ihom X).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom Y).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let P : ObjectProperty ((ihom Y).obj C).HomotopyCategory := fun v ↦
    IsApproximationMonoid (𝟙 Y) q ((functionSpaceVertexEquiv Y C).symm
      (HomotopyCategory.objEquiv v))
  let Q : ObjectProperty ((ihom X).obj C).HomotopyCategory := fun v ↦
    IsApproximationMonoid i q ((functionSpaceVertexEquiv X C).symm
      (HomotopyCategory.objEquiv v))
  have iff (x : ((ihom Y).obj C) _⦋0⦌) : P (HomotopyCategory.mk x) ↔
      Q (HomotopyCategory.mk (((pre i).app C).app (op ⦋0⦌) x)) := by
    obtain ⟨M, rfl⟩ := (functionSpaceVertexEquiv Y C).surjective x
    simp only [P, Q, HomotopyCategory.objEquiv, functionSpaceVertexEquiv_pre]
    exact ⟨isApproximationMonoid_precomp i, isApproximationMonoid_of_precomp hi hq⟩
  refine ⟨_, Subcomplex.lift_ι _ _,
    AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff P Q _
      ((categoricalEquivalences_iff_pre i).mp hi C) iff ?_⟩
  intro v w h
  apply isApproximationMonoid_iff_of_isoClass
  change functionSpaceIsoClass ((functionSpaceVertexEquiv X C).symm v) =
    functionSpaceIsoClass ((functionSpaceVertexEquiv X C).symm w)
  simp only [functionSpaceIsoClass, Equiv.apply_symm_apply]
  exact Quotient.sound h

end HigherAlgebra.Operad
