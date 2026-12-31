module

public import HigherAlgebra.Operad.MonoidalSubcategory
public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.ColocalizingEdgeComponents
import HigherAlgebra.Quasicategory.ColocalizingEdgeFiber
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Colocalizations compatible with the operations of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, `p : X ⟶ O` a coCartesian fibration of ∞-operads, and `D` a
class of objects over `⟨1⟩` that is stable under the operations of `p`. Suppose that every object
`x` over `⟨1⟩` is the target of a colocalizing edge `d ⟶ x` in its fiber with `d` in `D`
(`HasFiberColocalizations r p D`). This holds if, in each fiber over an object over `⟨1⟩`, the
inclusion of the full subcategory on the objects of `D` has a right adjoint
(`IsStableUnderOperations.hasFiberColocalizations`).

Then every object of `X` is the target of a colocalizing edge from a direct sum of objects of `D`.
This edge is constructed from colocalizing edges into the components of the object, and its image in
`O` is invertible. Hence the inclusion of the full subcategory on the direct sums has a right
adjoint. The right adjoint `L` and the counit can be replaced by a functor and a natural
transformation over `O` (`IsStableUnderOperations.exists_colocalization`). Every such `L` is a map
of ∞-operads (`HasFiberColocalizations.isOperadMap`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open CartesianMonoidalCategory (fst)
open HigherAlgebra.FinitePointed (IsInert isInert_ρ ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsQuasicategoryLeftAdjoint
  fullSubcategory mem_fullSubcategory_obj_zero)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (areHomotopic_of_homotopy homEdge
  homEdge_homotopyPostcomp homEdge_naturality homEdge_yoneda homotopyPostcomp)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
  {p : X ⟶ O} {D : X _⦋0⦌ → Prop}

/-- Every object of `X` over `⟨1⟩` is the target of an edge in its fiber over `O` whose source
belongs to `D` and that is colocalizing for the direct sums of objects of `D`. -/
def HasFiberColocalizations (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (D : X _⦋0⦌ → Prop) :
    Prop :=
  ∀ x : X _⦋0⦌, (p ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    ∃ (d : X _⦋0⦌) (k : Edge d x), D d ∧ IsColocalizing (directSums (p ≫ r) D) k ∧
      p.app (op ⦋1⦌) k.edge = O.σ 0 (p.app (op ⦋0⦌) d)

/-- If, in each fiber over an object over `⟨1⟩`, the inclusion of the full subcategory on the
objects of `D` has a right adjoint, then there are colocalizing edges in these fibers. -/
theorem IsStableUnderOperations.hasFiberColocalizations (h : IsStableUnderOperations r p D)
    (hp : IsCocartesianFibration p) (hr : HasInertLifts r) (hD : IsRepleteClass (p ≫ r) D)
    (hR : ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ R, IsQuasicategoryLeftAdjoint (fullSubcategory (strictFiber p T) fun c ↦
        D ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) (HomotopyCategory.objEquiv c))).ι R) :
    HasFiberColocalizations r p D := by
  intro x hx
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨T, hT⟩ : ∃ T, p.app (op ⦋0⦌) x = T := ⟨_, rfl⟩
  have hT' : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) := hT ▸ hx
  have : (strictFiber p T).Quasicategory := quasicategory_strictFiber T
  let i : strictFiber p T ⟶ X := pullback.fst p (SSet.const T)
  obtain ⟨x, rfl⟩ : ∃ x', i.app (op ⦋0⦌) x' = x :=
    ⟨_, HigherToposTheory.strictFiberVertex_fst p x hT⟩
  obtain ⟨R, hR⟩ := hR T hT'
  obtain ⟨ε, hε⟩ := exists_homotopy_isColocalizing hR
  have ov (c : (strictFiber p T) _⦋0⦌) :
      (p ≫ r).app (op ⦋0⦌) (i.app (op ⦋0⦌) c) = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    (congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT'
  have hd : D (i.app (op ⦋0⦌) (R.app (op ⦋0⦌) x).val) := prop_fullSubcategory (R.app (op ⦋0⦌) x)
  refine ⟨_, (homEdge ε x).map i, hd, IsColocalizing.map_strictFiber hp
    (h.directSums_of_isCocartesianEdge hp hr hD) ((hD.directSums_iff_of_one (ov _)).2 hd)
      fun z hz ↦ hε x z ((hD.directSums_iff_of_one (ov z)).1 hz), ?_⟩
  exact (strictFiber_edge_over _).trans (congrArg (O.σ 0) (strictFiber_over _).symm)

private theorem isIso_homMk_of_edge_eq_σ {S : SSet.{u}} {x y : S _⦋0⦌} {k : Edge x y}
    (hk : k.edge = S.σ 0 x) : IsIso (homMk k) := by
  obtain rfl : x = y := ((Edge.id x).tgt_eq).symm.trans ((congrArg (S.δ 0) hk).symm.trans k.tgt_eq)
  obtain rfl : k = Edge.id x := Edge.ext hk
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- An object with chosen components is the target of a colocalizing edge from a direct sum of
objects of `D`. The edge is given on the components by colocalizing edges, and its image in `O` is
invertible. -/
private theorem HasFiberColocalizations.exists_edge (H : HasFiberColocalizations r p D)
    (hp : IsCocartesianFibration p) (hr : IsInfinityOperad r) (hq : IsInfinityOperad (p ≫ r))
    (hD : IsRepleteClass (p ≫ r) D) {N : FinitePointed.{u}} {x : X _⦋0⦌}
    {x' : ULift.{u} (Fin N.arity) → X _⦋0⦌} {b : ∀ i, Edge x (x' i)}
    (hb : IsDirectSum (p ≫ r) x' x b) :
    ∃ (d : X _⦋0⦌) (e : Edge d x) (d' : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (a : ∀ i, Edge d (d' i)) (k : ∀ i, Edge (d' i) (x' i)),
      IsDirectSum (p ≫ r) d' d a ∧ (∀ i, D (d' i)) ∧ IsColocalizing (directSums (p ≫ r) D) e ∧
      IsIso (homMk (e.map p)) ∧ (∀ i, IsColocalizing (directSums (p ≫ r) D) (k i)) ∧
      ∀ i, homMk e ≫ homMk (b i) = homMk (a i) ≫ homMk (k i) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  choose d' k hd hk hk' using fun i ↦ H (x' i) (hb.2 i).1.target
  have hk₁ (i) : EdgeOver (p ≫ r) (k i) (𝟙 (FinitePointed.obj 1)) := by
    refine (congrArg (r.app (op ⦋1⦌)) (hk' i)).trans (Eq.trans ?_ (EdgeOver.id (hD.over (hd i))))
    exact congrArg (r.app (op ⦋1⦌)) (SSet.σ_naturality_apply p 0 (d' i)).symm
  obtain ⟨d, a, hdN, ha⟩ := hq.2.2 N d' fun i ↦ hD.over (hd i)
  choose w τ using fun i ↦ exists_compStruct (a i) (k i)
  have hw (i) : EdgeOver (p ≫ r) (w i) (ρ N i) := by simpa using (ha i).1.comp (τ i).some (hk₁ i)
  obtain ⟨e, he, σ⟩ := (hq.2.1 N N (𝟙 N) d x hdN hb.1 x' b hb.2).exists_edge w fun i ↦ by
    rw [Category.id_comp]; exact hw i
  have sq (i) : homMk e ≫ homMk (b i) = homMk (a i) ≫ homMk (k i) :=
    (nonempty_compStruct_iff.1 (σ i)).trans (nonempty_compStruct_iff.1 (τ i)).symm
  refine ⟨d, e, d', a, k, ⟨hdN, ha⟩, hd, isColocalizing_of_components he (fun i ↦ (ha i).1)
    (fun i ↦ (hb.2 i).1) hk₁ (fun f z hz ↦ hq.2.1 _ _ f z d hz hdN d' a ha)
      (fun f z hz ↦ hq.2.1 _ _ f z x hz hb.1 x' b hb.2) sq hk, ?_, hk, sq⟩
  -- The images in `O` of `d` and `x` are direct sums of the same objects.
  have hb' (i) := hr.1.isCocartesianLift_map hp (isInert_ρ N i) (hb.2 i)
  have ha' (i) := hr.1.isCocartesianLift_map hp (isInert_ρ N i) (ha i)
  have hw' (i) : IsCocartesianLift r ((w i).map p) (ρ N i) := by
    have : IsIso (homMk ((k i).map p)) := isIso_homMk_of_edge_eq_σ (hk' i)
    exact ⟨hw i, (isCocartesianEdge_iff_of_compStruct ((τ i).some.map p) (ha' i).1.2).1
      (isCocartesianEdge_of_isIso_homMk r _)⟩
  obtain ⟨g, hg, -, -, hg'⟩ := IsDirectSum.exists_invStruct hr.2.1
    (e := fun i ↦ (w i).map p) (e' := fun i ↦ (b i).map p) ⟨hdN, hw'⟩ ⟨hb.1, fun i ↦ (hb' i).1⟩
  have hg := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  have := nonempty_compStruct_iff.1 (hg' (e.map p) fun i ↦ (σ i).map fun s ↦ s.map p)
  rw [HomotopyCategory.homMk_id, Category.comp_id] at this
  exact this ▸ hg

private theorem isIso_homMk_homotopyPostcomp {K Y Z : SSet.{u}} (i : Y ⟶ Z) {F G : K ⟶ Y}
    (B : SSet.Homotopy F G) (hB : ∀ x, IsIso (homMk (homEdge B x))) (x : K _⦋0⦌) :
    IsIso (homMk (homEdge (homotopyPostcomp i B) x)) := by
  have := hB x
  rw [homEdge_homotopyPostcomp]
  exact Functor.map_isIso (mapHomotopyCategory i) (homMk (homEdge B x))

/-- Suppose that `D` is stable under the operations of `p` and that there are colocalizing edges in
the fibers over the objects over `⟨1⟩`. Then the inclusion of the full subcategory on the direct
sums of objects of `D` has a right adjoint `L` over `O`, and there is a natural transformation over
`O` from `L` to the identity whose components are colocalizing edges. -/
theorem IsStableUnderOperations.exists_colocalization (h : IsStableUnderOperations r p D)
    (H : HasFiberColocalizations r p D) (hp : IsCocartesianFibration p) (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad (p ≫ r)) (hD : IsRepleteClass (p ≫ r) D) :
    ∃ (L : X ⟶ (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u}))
      (α : SSet.Homotopy (L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι) (𝟙 X)),
      L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p = p ∧
      IsQuasicategoryLeftAdjoint (fullSubcategory X (directSums (p ≫ r) D)).ι L ∧
      (∀ x, IsColocalizing (directSums (p ≫ r) D) (homEdge α x)) ∧ α.h ≫ p = fst _ _ ≫ p := by
  let P := directSums (p ≫ r) D
  let i := (fullSubcategory X P).ι
  have ip := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hp' : IsCocartesianFibration (i ≫ p) := h.isCocartesianFibration hp hr.1 hD
  have ip' : InnerFibration (i ≫ p) := innerFibration_fullSubcategory_ι_comp
  have ex (x : X _⦋0⦌) : ∃ (d : X _⦋0⦌) (e : Edge d x), P (HomotopyCategory.mk d) ∧
      IsColocalizing P e ∧ IsIso (homMk (e.map p)) := by
    obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective ((p ≫ r).app (op ⦋0⦌) x)
    obtain ⟨z, c, -, hc⟩ := hq.1.exists_isDirectSum hN
    obtain ⟨d, e, d', a, k, ha, hd, he, he', -⟩ := H.exists_edge hp hr hq hD hc
    exact ⟨d, e, (hD.directSums_iff ha).2 hd, he, he'⟩
  -- A right adjoint `L₀` and its counit `α₀`. The components of `α₀` are invertible in `O`.
  obtain ⟨L₀, hL₀⟩ := exists_isQuasicategoryLeftAdjoint_fullSubcategory_ι fun x ↦
    (ex x).imp fun _ ⟨e, hd, he, _⟩ ↦ ⟨e, hd, he⟩
  obtain ⟨α₀, hα₀⟩ := exists_homotopy_isColocalizing hL₀
  have inv (x : X _⦋0⦌) : IsIso (homMk ((homEdge α₀ x).map p)) := by
    obtain ⟨d, e, hd, he, he'⟩ := ex x
    obtain ⟨g, hg, w⟩ := (hα₀ x).exists_isIso he (prop_fullSubcategory (L₀.app _ x)) hd
    have : (mapHomotopyCategory p).map g ≫ homMk (e.map p) = homMk ((homEdge α₀ x).map p) :=
      ((mapHomotopyCategory p).map_comp g (homMk e)).symm.trans
        (congrArg (mapHomotopyCategory p).map w)
    rw [← this]
    exact IsIso.comp_isIso' (Functor.map_isIso (mapHomotopyCategory p) g) he'
  -- Replace `L₀` by a functor `L` over `O`.
  obtain ⟨L, B, hBp, hB⟩ := exists_homotopy_isCocartesianEdge hp' L₀ (α₀.h ≫ p) (by
    rw [← Category.assoc ι₀, α₀.h₀, ← Category.assoc])
  have hB' (x : X _⦋0⦌) : IsIso (homMk (homEdge B x)) := by
    refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_isCocartesianEdge (p := i ≫ p) _ (hB x) ?_)
    refine ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 (inv x)).map
      fun J ↦ J.ofEq ?_
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      homEdge_yoneda, homEdge_yoneda, Category.assoc, Category.assoc, hBp]
  have hL : L ≫ i ≫ p = p := by
    have h₁ : ι₁ ≫ B.h = L := B.h₁
    have h₂ : ι₁ ≫ α₀.h = 𝟙 X := α₀.h₁
    rw [← h₁, Category.assoc, hBp, ← Category.assoc, h₂, Category.id_comp]
  have hBi := isIso_homMk_homotopyPostcomp i B hB'
  obtain ⟨α, hα, hα'⟩ := exists_homotopy_over_of_isCocartesianEdge hp α₀ (homotopyPostcomp i B)
    (hBp.symm.trans (Category.assoc _ _ _).symm) fun x ↦ by
      have := hBi x
      exact isCocartesianEdge_of_isIso_homMk p _
  refine ⟨L, α, hL, hL₀.of_areHomotopic_right (areHomotopic_of_homotopy B hB'), fun x ↦ ?_,
    hα.trans (by rw [Category.id_comp])⟩
  obtain ⟨J⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 (hBi x)
  have : IsIso (homMk J.inv) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    ⟨Edge.InvStruct.invStructInv J⟩
  have hJ : homMk J.inv ≫ homMk (homEdge (homotopyPostcomp i B) x) = 𝟙 _ := by
    rw [← HomotopyCategory.homMk_id]
    exact nonempty_compStruct_iff.1 ⟨J.invHomId⟩
  refine ((hα₀ x).comp_iff (f := J.inv) ?_).1 (isColocalizing_of_isIso_homMk J.inv)
  rw [← hα', ← Category.assoc, hJ, Category.id_comp]

private theorem isCocartesianEdge_comp {S : SSet.{u}} [S.Quasicategory] (q : X ⟶ S)
    [InnerFibration q] {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {k : Edge x z}
    (hf : IsCocartesianEdge q (SSet.yonedaEquiv.symm f.edge))
    (hg : IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge))
    (w : homMk f ≫ homMk g = homMk k) : IsCocartesianEdge q (SSet.yonedaEquiv.symm k.edge) :=
  (isCocartesianEdge_iff_of_compStruct (nonempty_compStruct_iff.2 w).some hf).1 hg

/-- Suppose that there are colocalizing edges in the fibers over the objects over `⟨1⟩`. Let `L` be
a functor over `O` from `X` to the full subcategory on the direct sums of objects of `D`, and let
`α` be a natural transformation from `L` to the identity whose components are colocalizing edges.
Then `L` is a map of ∞-operads. -/
theorem HasFiberColocalizations.isOperadMap (H : HasFiberColocalizations r p D)
    (hp : IsCocartesianFibration p) (hr : IsInfinityOperad r) (hq : IsInfinityOperad (p ≫ r))
    (hD : IsRepleteClass (p ≫ r) D)
    {L : X ⟶ (fullSubcategory X (directSums (p ≫ r) D) : SSet.{u})}
    (hL : L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p = p)
    (α : SSet.Homotopy (L ≫ (fullSubcategory X (directSums (p ≫ r) D)).ι) (𝟙 X))
    (hα : ∀ x, IsColocalizing (directSums (p ≫ r) D) (homEdge α x)) :
    IsOperadMap (p ≫ r) ((fullSubcategory X (directSums (p ≫ r) D)).ι ≫ p ≫ r) L := by
  let P := directSums (p ≫ r) D
  let i := (fullSubcategory X P).ι
  let l := L ≫ i
  have hl (y : X _⦋0⦌) : P (HomotopyCategory.mk (l.app (op ⦋0⦌) y)) :=
    prop_fullSubcategory (L.app _ y)
  have : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (p ≫ r)).2 ‹_›
  have hP := hD.isInfinityOperad hq
  have hL' : L ≫ i ≫ p ≫ r = p ≫ r := by rw [← Category.assoc i, ← Category.assoc L, hL]
  refine ⟨hL', (forall_isInertEdge_iff_forall_ρ hq.1 hP.1 hP.2.1 hL').2 fun N j e he hi ↦ ?_⟩
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  obtain ⟨x, y, e, rfl⟩ : ∃ (x y : X _⦋0⦌) (e' : Edge x y), e'.edge = e := ⟨_, _, Edge.mk' e, rfl⟩
  have he : EdgeOver (p ≫ r) e (ρ N j) := (symm_edge_comp_eq_nerveEdge_iff e _).1 he
  obtain ⟨z, b, -, hb⟩ := hq.1.exists_isDirectSum he.source
  obtain ⟨d, e', d', a, k, ha, hd, he', -, hk, w⟩ := H.exists_edge hp hr hq hD hb
  -- The value of `l` on the component `b j` is `a j` up to isomorphisms.
  have key : IsCocartesianEdge (p ≫ r) (SSet.yonedaEquiv.symm ((b j).map l).edge) := by
    obtain ⟨u, hu, hu'⟩ := (hα x).exists_isIso he' (hl x) ((hD.directSums_iff ha).2 hd)
    obtain ⟨v, hv, hv'⟩ := (hk j).exists_isIso (hα (z j))
      ((hD.directSums_iff_of_one (ha.2 j).1.target).2 (hd j)) (hl _)
    obtain ⟨u, rfl⟩ : ∃ u' : Edge (l.app (op ⦋0⦌) x) d, homMk u' = u :=
      exists_edge_of_homotopyCategory_hom u
    obtain ⟨v, rfl⟩ : ∃ v' : Edge (d' j) (l.app (op ⦋0⦌) (z j)), homMk v' = v :=
      exists_edge_of_homotopyCategory_hom v
    obtain ⟨m, ⟨τ⟩⟩ := exists_compStruct u (a j)
    have hm := nonempty_compStruct_iff.1 ⟨τ⟩
    refine isCocartesianEdge_comp (p ≫ r) (isCocartesianEdge_comp (p ≫ r)
      (isCocartesianEdge_of_isIso_homMk (p ≫ r) u) (ha.2 j).2 hm)
        (isCocartesianEdge_of_isIso_homMk (p ≫ r) v)
          (((hα (z j)).bijective_comp_homMk (hl x)).1 ?_)
    refine Eq.trans ?_ (homEdge_naturality α (b j)).symm
    change (homMk m ≫ homMk v) ≫ homMk (homEdge α (z j)) = homMk (homEdge α x) ≫ homMk (b j)
    rw [Category.assoc, hv', ← hm, Category.assoc, ← w, ← Category.assoc, hu']
  -- The edge `e` is another choice of this component.
  obtain ⟨g, ⟨I⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (b j) e (hb.2 j).2 hi.2
    ((hb.2 j).1.trans he.symm)
  have hg : IsIso (homMk (g.map l)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map l⟩
  have hel := isCocartesianEdge_comp (p ≫ r) key (isCocartesianEdge_of_isIso_homMk (p ≫ r) _)
    (nonempty_compStruct_iff.1 ⟨τ.map l⟩)
  have heL : EdgeOver (i ≫ p ≫ r) (e.map L) (ρ N j) :=
    Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hL' (op ⦋1⦌)) e.edge) he
  rw [SSet.yonedaEquiv_symm_comp]
  exact (isInertEdge_iff (e := e.map L)).2
    ⟨N, _, ρ N j, isInert_ρ N j, heL, isCocartesianEdge_fullSubcategory_ι_comp hel⟩

end HigherAlgebra.Operad
