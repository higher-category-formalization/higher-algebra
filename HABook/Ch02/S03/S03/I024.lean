module

public import HASpec.Ch02.S03.S03.I024
import HigherAlgebra.Operad.FiberProducts
import all HigherAlgebra.Operad.ApproximationMonoids
import HigherAlgebra.Operad.ApproximationMonoidReplacement
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import all HigherAlgebra.Operad.Assembly
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HABook.Ch02.S03.S03.I023
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.CoherentHomotopyFibers
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory SimplicialMap HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.WeakApproximationOperad
noncomputable section

variable {C D Y : SSet.{u}} {r : C ⟶ FinitePointed.nerve.{u}}
  {b : D ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

private abbrev Maps (r : C ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) :=
  overMappingSpace (Over.mk r) (Over.mk q)

private abbrev readMap (x : (Maps r q) _⦋0⦌) : C ⟶ Y :=
  (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) x).left

private theorem over (x : (Maps r q) _⦋0⦌) : readMap x ≫ q = r :=
  Over.w (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) x)

private theorem read_inj : Function.Injective (readMap (r := r) (q := q)) :=
  fun _ _ h ↦ (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q)).injective (Over.OverMorphism.ext h)

private abbrev vertex {A : C ⟶ Y} (w : A ≫ q = r) : (Maps r q) _⦋0⦌ :=
  (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q)).symm (Over.homMk A w)

private theorem read_vertex {A : C ⟶ Y} (w : A ≫ q = r) : readMap (vertex w) = A := by
  rw [readMap, vertex, Equiv.apply_symm_apply]
  rfl

private theorem read_pre {i : C ⟶ D} (w : i ≫ b = r) (x : (Maps b q) _⦋0⦌) :
    readMap (r := r) (q := q) ((sectionSpaceRestrictTo q i w).app (op ⦋0⦌) x) = i ≫ readMap x := by
  rw [readMap, overMappingSpaceVertexEquiv_left, ← NatTrans.comp_app_apply,
    sectionSpaceRestrictTo_fst, NatTrans.comp_app_apply, readMap, overMappingSpaceVertexEquiv_left]
  apply (functionSpaceVertexEquiv C Y).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]

private theorem post_iso {x y : (Maps r b) _⦋0⦌}
    (h : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) {A : D ⟶ Y} (w : A ≫ q = b)
    {z t : (Maps r q) _⦋0⦌} (hz : readMap z = readMap x ≫ A) (ht : readMap t = readMap y ≫ A) :
    Nonempty (HomotopyCategory.mk z ≅ HomotopyCategory.mk t) := by
  let F : pullback ((ihom C).map b) (functionSpaceDiagramPoint r) ⟶
      pullback ((ihom C).map q) (functionSpaceDiagramPoint r) :=
    pullback.lift (pullback.fst ((ihom C).map b) (functionSpaceDiagramPoint r) ≫ (ihom C).map A)
      (pullback.snd _ _) (by rw [Category.assoc, ← Functor.map_comp, w, pullback.condition])
  have H (v : (Maps r b) _⦋0⦌) : readMap (r := r) (q := q) (F.app (op ⦋0⦌) v) = readMap v ≫ A := by
    rw [readMap, overMappingSpaceVertexEquiv_left, ← NatTrans.comp_app_apply,
      show F ≫ pullback.fst ((ihom C).map q) (functionSpaceDiagramPoint r) = _ from
        pullback.lift_fst _ _ _, NatTrans.comp_app_apply, readMap, overMappingSpaceVertexEquiv_left]
    apply (functionSpaceVertexEquiv C Y).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  rw [read_inj (hz.trans (H x).symm), read_inj (ht.trans (H y).symm)]
  exact ⟨(mapHomotopyCategory F).mapIso h⟩

private theorem forget_iso {x y : (Maps r q) _⦋0⦌}
    (h : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    functionSpaceIsoClass (readMap x) = functionSpaceIsoClass (readMap y) := by
  rw [readMap, readMap, overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left,
    functionSpaceIsoClass, functionSpaceIsoClass, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Quotient.sound ⟨(mapHomotopyCategory
    (pullback.fst ((ihom C).map q) (functionSpaceDiagramPoint r))).mapIso h⟩

private abbrev Test (r : C ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) (A : C ⟶ Y) : Prop :=
  A ≫ q = r ∧ ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
    r.app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
    ∀ (j : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ C),
      stdSimplex.δ 1 ≫ e = SSet.const c → e ≫ r = nerveEdge (FinitePointed.ρ N j) →
      IsLocallyCocartesianEdge r e → IsInertEdge q (e ≫ A)

private theorem restrict_test {i : C ⟶ D} (w : i ≫ b = r)
    (hr : categoricalFibrations r) (hb : categoricalFibrations b) (hi : categoricalEquivalences i)
    {A : D ⟶ Y} (h : Test b q A) : Test r q (i ≫ A) := by
  refine ⟨by rw [Category.assoc, h.1, w], ?_⟩
  intro c N hc j e hs he hl
  rw [← Category.assoc]
  exact h.2 (i.app _ c) N (by rw [← w] at hc; exact hc) j _
    (by rw [← Category.assoc, hs, SSet.const_comp]) (by rw [Category.assoc, w, he])
    ((isLocallyCocartesianEdge_iff_of_equivalence_over w hr hb hi e).1 hl)

private theorem test_iff [C.Quasicategory] [Y.Quasicategory] (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad q) {A : C ⟶ Y} : Test r q A ↔ IsOperadMap r q A := by
  constructor
  · intro h
    refine ⟨h.1, (forall_isInertEdge_iff_forall_ρ hr.1 hq.1 hq.2.1 h.1).2 ?_⟩
    intro N j e he hi
    obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
      SSet.yonedaEquiv.symm.surjective e
    have hsrc := ((symm_edge_comp_eq_nerveEdge_iff (Edge.mk' d) _).1 he).source
    refine h.2 _ N hsrc j _ ?_ he hi.2.isLocallyCocartesianEdge
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact (Edge.mk' d).src_eq
  · intro h
    exact ⟨h.1, fun _ N _ j e _ he hl ↦ h.2 e
      ⟨⟨_, _, _, he, FinitePointed.isInert_ρ N j⟩, projection_cocartesian hr N j e he hl⟩⟩

/-- The replacement used in Theorem 2.3.3.23 gives exactly the usual algebras.
For essential surjectivity extend the identity over the base, then postcompose. -/
private theorem image_eq [C.Quasicategory] [Y.Quasicategory]
    (hr : IsInfinityOperad r) (hq : IsInfinityOperad q) {i : C ⟶ D}
    (w : i ≫ b = r) (hb : categoricalFibrations b) (hi : IsCategoricalEquivalence i) :
    essentialImageSubcategory ((mapsOverSubcomplex b q (Test b q)).ι ≫
      sectionSpaceRestrictTo q i w) = algebraSubcomplex r q := by
  apply congrArg (fullSubcategory (Maps r q))
  funext x
  apply propext
  induction x using HomotopyCategory.rec with
  | mk x =>
    constructor
    · rintro ⟨y, ⟨e⟩⟩
      induction y using HomotopyCategory.rec with
      | mk y =>
        refine (operadMapProperty r q).prop_iff_of_iso e |>.mp ?_
        change IsOperadMap r q (readMap (r := r) (q := q)
          ((sectionSpaceRestrictTo q i w).app (op ⦋0⦌) y.val))
        rw [read_pre]
        exact (test_iff hr hq).mp (restrict_test w hr.categoricalFibrations hb
          hi.categoricalEquivalences ((mem_fullSubcategory_obj_zero _ _).mp y.property))
    · intro hx
      change IsOperadMap r q (readMap x) at hx
      let v := vertex (Category.id_comp r)
      obtain ⟨y, ⟨e⟩⟩ := exists_vertex_of_equivalence
        (isCategoricalEquivalence_sectionSpaceRestrictTo hr.categoricalFibrations w hi) v
      have he := forget_iso (r := r) (q := r) e
      rw [read_pre, read_vertex] at he
      have hy : IsCategoricalEquivalence (readMap y) :=
        IsCategoricalEquivalence.of_precomp hi (.of_categoricalEquivalences _
          (categoricalEquivalences_of_isoClass_eq he.symm (categoricalEquivalences.id_mem _)))
      let z := vertex (show (readMap y ≫ readMap x) ≫ q = b by
        rw [Category.assoc, over, over])
      have hz : Test b q (readMap z) := by
        rw [read_vertex]
        exact restrict_test (over y) hb hr.categoricalFibrations hy.categoricalEquivalences
          ((test_iff hr hq).mpr hx)
      refine ⟨HomotopyCategory.mk (X := (mapsOverSubcomplex b q (Test b q) : SSet.{u}))
        ⟨z, (mem_fullSubcategory_obj_zero _ _).mpr hz⟩, ?_⟩
      exact post_iso e (over x) (z := (sectionSpaceRestrictTo q i w).app (op ⦋0⦌) z) (t := x)
        (by rw [read_pre, read_pre, read_vertex, Category.assoc])
        (by rw [read_vertex, Category.id_comp])

variable {O : SSet.{u}} {p : O ⟶ FinitePointed.nerve.{u}} {f : C ⟶ O}

private abbrev Restricts (r : C ⟶ FinitePointed.nerve.{u}) (p : O ⟶ FinitePointed.nerve.{u})
    (f : C ⟶ O) (q : Y ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∃ θ : (algebraSubcomplex p q : SSet.{u}) ⟶ (algebraSubcomplex r q : SSet.{u}),
    θ ≫ (algebraSubcomplex r q).ι ≫ pullback.fst _ _ =
      (algebraSubcomplex p q).ι ≫ pullback.fst _ _ ≫ (pre f).app Y ∧
    IsCategoricalEquivalence θ

private abbrev Weak (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (g : D ⟶ O),
    i ≫ g = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration g ∧
      HasProjectionLifts p g ∧ HasContractibleInertFactorizations p g

private theorem restriction [C.Quasicategory] [O.Quasicategory] [Y.Quasicategory]
    (hr : IsInfinityOperad r) (hp : IsInfinityOperad p) (hf : IsOperadMap r p f)
    (hw : Weak p f) (h₁ : IsCategoricalEquivalence (nerveFiberMap f hf.1 (FinitePointed.obj 1)))
    (hq : IsInfinityOperad q) : Restricts r p f q := by
  obtain ⟨D, hD, i, g, w, hi, hg, hl, hc⟩ := hw
  have h := hf.1
  subst r
  have hb : categoricalFibrations (g ≫ p) := categoricalFibrations.comp_mem _ _
    ((isCategoricalFibration_iff_categoricalFibrations g).mp hg) hp.categoricalFibrations
  have eq := image_eq hr hq ((Category.assoc i g p).symm.trans (congrArg (· ≫ p) w)) hb hi
  obtain ⟨θ, ht, he, -⟩ := HABook.weakApproximationAlgebraEquivalence.2
    O Y p q hp hq C f D i g w hi hg hl hc
  unfold Restricts
  rw [← eq]
  exact ⟨θ, ht, he h₁⟩

/-- Test against C for the inverse and against O for the second inverse law. -/
private theorem yoneda (hf : IsOperadMap r p f)
    (hC : Restricts r p f r) (hO : Restricts r p f p) :
    ∃ g : O ⟶ C, functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass (𝟙 C) ∧
      functionSpaceIsoClass (g ≫ f) = functionSpaceIsoClass (𝟙 O) := by
  have convertRestriction {Z : SSet.{u}} {s : Z ⟶ FinitePointed.nerve.{u}} (h : Restricts r p f s) :
      RestrictionEquivalence r p s f := by
    obtain ⟨θ, ht, he⟩ := h
    exact ⟨θ, ht.trans (Category.assoc _ _ _).symm, he⟩
  obtain ⟨g, hg, a⟩ := lift_algebra (convertRestriction hC) (IsOperadMap.id r)
  refine ⟨g,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp a.homotopic, ?_⟩
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp
  apply cancel_restriction (convertRestriction hO) (hg.comp hf) (IsOperadMap.id p)
  rw [Category.comp_id, ← Category.assoc]
  have h := a.post hf
  rw [Category.id_comp] at h
  exact h


end
end HABook.WeakApproximationOperad

namespace HABook
open WeakApproximationOperad

/-- Higher Algebra, Corollary 2.3.3.24. A weak approximation of operads
which is an equivalence on unary fibers is an equivalence of operads. -/
public theorem weakApproximationOperadEquivalence :
    HASpec.weakApproximationOperadEquivalence.{u} := by
  intro C O hC hO r p hr hp f hf hw one C₁ O₁ f₁ h₁
  have H (Y : SSet.{u}) [Y.Quasicategory] (q : Y ⟶ FinitePointed.nerve.{u})
      (hq : IsInfinityOperad q) : Restricts r p f q :=
    restriction hr hp hf hw h₁ hq
  exact ⟨IsCategoricalEquivalence.of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse f).mpr
      (WeakApproximationOperad.yoneda hf (H C r hr) (H O p hp))), H⟩

end HABook
