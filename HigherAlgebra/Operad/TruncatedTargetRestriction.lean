module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianPrecomposition
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.SkeletalDiagramRepresentability
import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter5.TruncatedObjects
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

/-!
# Restriction into truncated targets

For HA 5.1.1.7, we detect equivalence of the homotopy (n)-categories
by lifting boundaries through dimension (n+1).
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

private theorem trivialKanFibrations_skeletalFactor {A B : SSet.{u}}
    [A.Quasicategory] {n : ℕ} (hn : 0 < n) (hB : IsNCategory (n : ℤ) B)
    {p : A ⟶ B} {r : skeletalHomotopyCategory n A ⟶ B}
    (hr : skeletalHomotopyUnit n A ≫ r = p)
    (hp : ∀ m ≤ n + 1, HasLiftingProperty (boundary m).ι p) :
    trivialKanFibrations r := by
  refine (trivialKanFibrations_iff r).2 fun m ↦ ⟨fun {f g} sq ↦ ?_⟩
  by_cases hm : m ≤ n + 1
  · let K : SSet.{u} := ∂Δ[m]
    let : K.HasDimensionLT (n + 2) := K.hasDimensionLT_of_le m (n + 2) (by omega)
    let c := (skeletalDiagramClassesEquiv hn).symm f
    obtain ⟨a, ha⟩ := exists_map_of_extendibleSkeletalDiagram c.out
    have haf : a ≫ skeletalHomotopyUnit n A = f := by
      rw [comp_skeletalHomotopyUnit, skeletalDiagramUnit_eq, ha]
      change skeletalClassMap (Quotient.mk _ c.out) = f
      rw [Quotient.out_eq, ← skeletalDiagramClassesEquiv_apply hn, Equiv.apply_symm_apply]
    have s : CommSq a (boundary m).ι p g := ⟨by
      rw [← hr, ← Category.assoc, haf]
      exact sq.w⟩
    let := hp m hm
    exact ⟨⟨s.lift ≫ skeletalHomotopyUnit n A, by rw [← Category.assoc, s.fac_left, haf],
      by rw [Category.assoc, hr, s.fac_right]⟩⟩
  · have hA := isNCategory_skeletalHomotopyCategory hn A
    obtain ⟨a, ha⟩ := (hA.bijective_boundary_ι_comp (m := m) (by omega)).2 f
    change (boundary m).ι ≫ a = f at ha
    refine ⟨⟨a, ha, hB.eq_of_boundary_eq m (by omega) _ _ ?_⟩⟩
    rw [← Category.assoc, ha, sq.w]

/-- If the codomain is an (n)-category and the map lifts standard boundaries
through dimension (n+1), restriction into every target with ((n-1))-truncated
right mapping spaces is a categorical equivalence. -/
public theorem categoricalEquivalences_pre_of_boundary_lifts {A B X : SSet.{u}}
    [A.Quasicategory] [X.Quasicategory] {n : ℕ} (hn : 0 < n) (hB : IsNCategory (n : ℤ) B)
    (p : A ⟶ B) (hp : ∀ m ≤ n + 1, HasLiftingProperty (boundary m).ι p)
    (hX : ∀ x y : X _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y)) :
    categoricalEquivalences ((pre p).app X) := by
  let θ := skeletalHomotopyUnit n A
  obtain ⟨r, hr⟩ := (bijective_comp_skeletalHomotopyUnit (C := A) hn hB).2 p
  change θ ≫ r = p at hr
  have ht := trivialKanFibrations_skeletalFactor hn hB hr hp
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have he := SSet.categoricalEquivalence_of_rlp_monomorphisms ht
  obtain ⟨D, e, hD, heD⟩ := ((tfae_categoricalEquivalence_isNCategory (C := X)
    (n := (n : ℤ)) (by omega)).out 3 2).1 hX
  let : D.Quasicategory := hD.quasicategory
  let : IsIso ((pre θ).app D) := isIso_pre_skeletalHomotopyUnit hn hD
  have hpre : categoricalEquivalences ((pre p).app D) := by
    rw [← hr, pre_map, NatTrans.comp_app]
    exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_iff_pre r).1 he D)
      (categoricalEquivalences.of_isIso _)
  have hePost (K : SSet.{u}) : SimplicialMap.IsCategoricalEquivalence ((ihom K).map e) :=
    have h : ∀ K : SSet.{u}, SimplicialMap.IsCategoricalEquivalence ((ihom K).map e) :=
      ((categoricalEquivalence_functorSpaces_tfae e).out 1 2).1 heD
    h K
  apply categoricalEquivalences.of_precomp _ _ (hePost B).categoricalEquivalences
  rw [← pre_comm_ihom_map]
  exact categoricalEquivalences.comp_mem _ _ hpre (hePost A).categoricalEquivalences

section Target

open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceVertexEquiv)
open HigherToposTheory.StrictCompositeObstruction (vertexEquiv_map)
open scoped SSet.modelCategoryQuillen

local notation "MapR" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "mapR" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem isHomotopyTruncated_nerveMappingSpace {C : Type u} [SmallCategory C]
    (x y : (nerve C) _⦋0⦌) {n : ℕ} (hn : 0 < n) :
    IsHomotopyTruncated ((n : ℤ) - 1) (MapR x y) := by
  let B := nerve C
  have hB : IsNCategory (n : ℤ) B := (isNCategory_one_nerve C).of_le (by omega)
  have h : ∀ a b : B _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1)
      (HigherToposTheory.rightMappingSpace a b) :=
    ((tfae_categoricalEquivalence_isNCategory (C := B) (n := (n : ℤ)) (by omega)).out 2 3).1
      (show ∃ (D : SSet.{u}) (f : D ⟶ B), IsNCategory (n : ℤ) D ∧
          SimplicialMap.IsCategoricalEquivalence f from
        ⟨B, 𝟙 B, hB, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) _).1 (h x y)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def mappingSpaceFiberIso {C : Type u} [SmallCategory C]
    {X : SSet.{u}} (q : X ⟶ nerve C) {x y : X _⦋0⦌} {M N : C} (f : M ⟶ N)
    (v : (Δ[0] : SSet.{u}) ⟶ MapR (q.app _ x) (q.app _ y))
    (hf : (rightMappingSpaceVertexEquiv (q.app _ x) (q.app _ y)
      (SSet.yonedaEquiv v)).edge = ComposableArrows.mk₁ f) :
    pullback (mapR q x y) v ≅ (mappingSpaceOver q x y f : SSet.{u}) := by
  let r := mapR q x y
  let W := mappingSpaceOver q x y f
  let a := pullback.fst r v
  let t := pullback.snd r v
  have hv (s : (Δ[0] : SSet.{u}) _⦋0⦌) : v.app _ s = SSet.yonedaEquiv v := by
    have hs : s = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hs, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have ha : Subcomplex.range a ≤ W := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    change EdgeOver q (rightMappingSpaceVertexEquiv x y (a.app _ z)) f
    change ((rightMappingSpaceVertexEquiv x y (a.app _ z)).map q).edge = _
    rw [← vertexEquiv_map]
    change (rightMappingSpaceVertexEquiv _ _ ((a ≫ r).app _ z)).edge = _
    rw [pullback.condition]
    exact (congrArg (fun w ↦ (rightMappingSpaceVertexEquiv _ _ w).edge) (hv (t.app _ z))).trans hf
  let l : pullback r v ⟶ W := Subcomplex.lift a ha
  have hl : l ≫ W.ι = a := Subcomplex.lift_ι _ _
  have hw : W.ι ≫ r = stdSimplex.isTerminalObj₀.from _ ≫ v := by
    ext d s
    let j : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
    have hj : Function.Injective ((MapR (q.app _ x) (q.app _ y)).map j.op) := by
      intro b c hc
      have h (z : (MapR (q.app _ x) (q.app _ y)).obj d) :
          (MapR (q.app _ x) (q.app _ y)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            ((MapR (q.app _ x) (q.app _ y)).map j.op z) = z := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact (rightMappingSpace_nerve_map_eq _ (𝟙 _) z).trans (by simp)
      rw [← h b, hc, h c]
    apply hj
    have nat (u : (W : SSet.{u}) ⟶ MapR (q.app _ x) (q.app _ y)) :
        (MapR (q.app _ x) (q.app _ y)).map j.op (u.app d s) =
          u.app (op ⦋0⦌) ((W : SSet.{u}).map j.op s) :=
      ConcreteCategory.congr_hom (u.naturality j.op).symm s
    refine (nat (W.ι ≫ r)).trans (Eq.trans ?_
      (nat (stdSimplex.isTerminalObj₀.from _ ≫ v)).symm)
    apply (rightMappingSpaceVertexEquiv _ _).injective
    apply Edge.ext
    change (rightMappingSpaceVertexEquiv _ _ (r.app _ ((MapR x y).map j.op s.val))).edge =
      (rightMappingSpaceVertexEquiv _ _ (v.app _ _)).edge
    rw [vertexEquiv_map, hv, hf]
    exact s.property j
  let k : (W : SSet.{u}) ⟶ pullback r v :=
    pullback.lift W.ι (stdSimplex.isTerminalObj₀.from _) hw
  have hk : k ≫ a = W.ι := pullback.lift_fst _ _ _
  refine ⟨l, k, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hk, hl, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (cancel_mono W.ι).1
    rw [Category.assoc, hl, hk, Category.id_comp]

/-- In a symmetric monoidal infinity-category, truncation of the unary fiber's
mapping spaces implies the same truncation for the total category's mapping spaces. -/
public theorem isHomotopyTruncated_mappingSpace_of_unary {X : SSet.{u}} [X.Quasicategory]
    (q : X ⟶ FinitePointed.nerve.{u}) (hq : IsCocartesianFibration q) (ho : IsInfinityOperad q)
    {n : ℕ} (hn : 0 < n)
    (h : ∀ x y : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌,
      IsHomotopyTruncated ((n : ℤ) - 1) (MapR x y)) (x y : X _⦋0⦌) :
    IsHomotopyTruncated ((n : ℤ) - 1) (MapR x y) := by
  let k : ℤ := (n : ℤ) - 1
  have part {M N : FinitePointed.{u}} (f : M ⟶ N)
      (hx : q.app _ x = ComposableArrows.mk₀ M) (hy : q.app _ y = ComposableArrows.mk₀ N) :
      IsHomotopyTruncated k (mappingSpaceOver q x y f) := by
    choose z e he using fun i ↦
      ho.1 N _ (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) y hy
    let S (i : ULift.{u} (Fin N.arity)) : SSet.{u} :=
      mappingSpaceOver q x (z i) (f ≫ FinitePointed.ρ N i)
    let : ∀ i, (S i).KanComplex := fun _ ↦ kanComplex_mappingSpaceOver _ _ _
    let : (∏ᶜ S).KanComplex := LeanFormalizations.Quasicategories.kanComplex_pi _ inferInstance
    obtain ⟨φ, -, hφ⟩ := ho.2.1 M N f x y hx hy z e he
    change HasSimplicialHomotopyInverse (show (mappingSpaceOver q x y f : SSet.{u}) ⟶ ∏ᶜ S from φ) at hφ
    apply (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hφ k).2
    apply isHomotopyTruncated_pi S
    intro i
    let g := f ≫ FinitePointed.ρ N i
    obtain ⟨w, d, hd, hdc⟩ := exists_cocartesian_edge hq (nerve.edgeMk g) hx
    have hd' : IsCocartesianLift q d g := ⟨hd, hdc⟩
    obtain ⟨_, hψ⟩ := hd'.exists_hasSimplicialHomotopyInverse
      (𝟙 (FinitePointed.obj 1)) (he i).1.target
    have hUnary : IsHomotopyTruncated k (mappingSpaceOver q w (z i) (𝟙 (FinitePointed.obj 1))) := by
      obtain ⟨a, ha⟩ := exists_nerveFiber_vertex hd'.1.target
      obtain ⟨b, hb⟩ := exists_nerveFiber_vertex (he i).1.target
      obtain ⟨l, -, hl⟩ := exists_isIso_mappingSpaceOver_nerveFiber a b
      have hh := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso l) k).1 (h a b)
      exact (congrArg₂ (fun a b : X _⦋0⦌ ↦
        IsHomotopyTruncated k (mappingSpaceOver q a b (𝟙 (FinitePointed.obj 1)))) ha hb).mp hh
    simpa only [Category.comp_id] using
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hψ k).1 hUnary
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let r := mapR q x y
  let : Fibration r := LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap q x y
  let : (MapR (q.app _ x) (q.app _ y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  apply isHomotopyTruncated_of_fibration_of_truncated_vertexFibers r
    (isHomotopyTruncated_nerveMappingSpace _ _ hn)
  intro v
  obtain ⟨M, hx⟩ := nerveEquiv.symm.surjective (q.app (op ⦋0⦌) x)
  obtain ⟨N, hy⟩ := nerveEquiv.symm.surjective (q.app (op ⦋0⦌) y)
  obtain ⟨f, hf⟩ := exists_edgeOver (p := 𝟙 (FinitePointed.nerve.{u}))
    (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv v)) hx.symm hy.symm
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (mappingSpaceFiberIso q f v hf).hom) k).2
      (part f hx.symm hy.symm)

end Target

end HigherAlgebra.Operad
