module

public import HigherAlgebra.Localization.EquivalenceAfterInverting
public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal

/-!
# Equivalences on fibers and diagonals

Let `K` be a quasicategory. A map `j : S ⟶ T` over `K` to a right fibration is an equivalence after
inverting any set of edges if it is a weak homotopy equivalence on the fibers over all vertices `x`
and if, for every `x`, the fiber of `S` is weakly equivalent to the base change of `S` to the
undercategory of `x`.

The last condition holds for right fibrations. It also holds for the diagonal of a simplicial object
in the category of right fibrations over `K`, which is not a right fibration in general.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal
open LeanFormalizations.Quasicategories HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {K : SSet.{u}} {W : Set ((Δ[1] : SSet.{u}) ⟶ K)}

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A right anodyne map over `K` is an equivalence after inverting any set of edges. -/
theorem isEquivalenceAfterInverting_of_rightAnodyneExtensions {S T : Over K} (j : S ⟶ T)
    (hj : rightAnodyneExtensions j.left) : IsEquivalenceAfterInverting W j := fun _ _ L _ _ p hp ↦
  simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne
    (isPullback_overPullbackMap p ((Over.map L).map j))
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback (T.hom ≫ L) p).flip hp) hj

/-! ### Maps on fibers -/

/-- The inclusion of the fiber at `x` in the base change to the undercategory of `x`, at the
identity of `x`. -/
@[expose] noncomputable def fiberToUndercategory {S : SSet.{u}} (q : S ⟶ K) (x : K _⦋0⦌) :
    pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ⟶
      pullback q (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ SSet.const (pointUndercategoryIdentity x)) (by
      rw [Category.assoc, pointUndercategoryIdentity_comp_projection, pullback.condition])

/-- For a right fibration the inclusion of the fiber is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_fiberToUndercategory [K.Quasicategory] {S : SSet.{u}}
    {q : S ⟶ K} (hq : rightFibrations q) (x : K _⦋0⦌) :
    simplicialGeometricWeakEquivalences (fiberToUndercategory q x) :=
  simplicialGeometricWeakEquivalences_fiber_undercategory hq x (IsPullback.of_hasPullback _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- A map to a right fibration is an equivalence after inverting any set of edges if it is a weak
homotopy equivalence on all fibers and if the fibers of the source are weakly equivalent to the base
changes to the undercategories. -/
theorem isEquivalenceAfterInverting_of_fibers [K.Quasicategory] {S T : Over K} (j : S ⟶ T)
    (hT : rightFibrations T.hom)
    (hS : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences (fiberToUndercategory S.hom x))
    (h : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap S.hom T.hom j.left (Over.w j) (SSet.const x))) :
    IsEquivalenceAfterInverting W j := by
  let F := factorizationData rightAnodyneExtensions rightFibrations j.left
  let R : Over K := Over.mk (F.p ≫ T.hom)
  let i : S ⟶ R := Over.homMk F.i (by
    change F.i ≫ F.p ≫ T.hom = _
    rw [← Category.assoc, F.fac]; exact Over.w j)
  let q : R ⟶ T := Over.homMk F.p rfl
  have hR : rightFibrations R.hom := rightFibrations.comp_mem _ _ F.hp hT
  have hiL : i.left ≫ F.p ≫ T.hom = S.hom := Over.w i
  have hfib (x : K _⦋0⦌) : simplicialGeometricWeakEquivalences
      (vertexFiberMap S.hom R.hom i.left hiL (SSet.const x)) := by
    let p := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
    let k : pullback S.hom p ⟶ pullback R.hom p :=
      pullback.lift (pullback.fst _ _ ≫ i.left) (pullback.snd _ _) (by
        rw [Category.assoc]
        exact (congrArg (pullback.fst S.hom p ≫ ·) hiL).trans pullback.condition)
    have sq : IsPullback k (pullback.fst S.hom p) (pullback.fst R.hom p) i.left := by
      refine IsPullback.of_right (h₁₂ := pullback.snd R.hom p) (h₂₂ := R.hom) (v₁₃ := p) ?_
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback R.hom p).flip
      have h₁ : IsPullback (pullback.snd S.hom p) (pullback.fst _ _) p (i.left ≫ R.hom) := by
        rw [Over.w i]
        exact (IsPullback.of_hasPullback S.hom p).flip
      exact Eq.mpr (congrArg (fun k ↦ IsPullback k _ p _) (pullback.lift_snd _ _ _)) h₁
    have hk : simplicialGeometricWeakEquivalences k :=
      simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne sq
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback R.hom p).flip
          (leftFibrations_joinExtensionsProjection _)) F.hi
    have hc : vertexFiberMap S.hom R.hom i.left hiL (SSet.const x) ≫ fiberToUndercategory R.hom x =
        fiberToUndercategory S.hom x ≫ k := by
      have h₁ : fiberToUndercategory R.hom x ≫ pullback.fst R.hom p = pullback.fst _ _ :=
        pullback.lift_fst _ _ _
      have h₂ : fiberToUndercategory R.hom x ≫ pullback.snd R.hom p =
        pullback.snd _ _ ≫ SSet.const (pointUndercategoryIdentity x) := pullback.lift_snd _ _ _
      have h₃ : fiberToUndercategory S.hom x ≫ pullback.fst S.hom p = pullback.fst _ _ :=
        pullback.lift_fst _ _ _
      have h₄ : fiberToUndercategory S.hom x ≫ pullback.snd S.hom p =
        pullback.snd _ _ ≫ SSet.const (pointUndercategoryIdentity x) := pullback.lift_snd _ _ _
      have h₅ : k ≫ pullback.fst R.hom p = pullback.fst S.hom p ≫ i.left := pullback.lift_fst _ _ _
      have h₆ : k ≫ pullback.snd R.hom p = pullback.snd S.hom p := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, h₁, h₅, reassoc_of% h₃]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, Category.assoc, h₂, h₆, h₄]
        rw [← Category.assoc]
        exact congrArg (· ≫ SSet.const (pointUndercategoryIdentity x)) (pullback.lift_snd _ _ _)
    refine simplicialGeometricWeakEquivalences.of_postcomp _ _
      (simplicialGeometricWeakEquivalences_fiberToUndercategory hR x) ?_
    rw [hc]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hS x) hk
  have hq (x : K _⦋0⦌) : simplicialGeometricWeakEquivalences
      (vertexFiberMap (F.p ≫ T.hom) T.hom F.p rfl (SSet.const x)) := by
    refine simplicialGeometricWeakEquivalences.of_precomp _ _ (hfib x) ?_
    rw [show vertexFiberMap S.hom R.hom i.left hiL (SSet.const x) ≫
        vertexFiberMap (F.p ≫ T.hom) T.hom F.p rfl (SSet.const x) =
          vertexFiberMap S.hom T.hom j.left (Over.w j) (SSet.const x) from
      (vertexFiberMap_comp _ _ _ _ _ hiL rfl _).trans (by congr 1; exact F.fac)]
    exact h x
  have htriv : (monomorphisms SSet.{u}).rlp F.p := by
    refine rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap (F.p ≫ T.hom) T.hom F.p
      rfl F.hp fun w ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : K _⦋0⦌, SSet.const x = w :=
      ⟨SSet.yonedaEquiv w, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have := kanComplex_pullback_of_rightFibrations T.hom hT (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
    have := kanComplex_pullback_of_rightFibrations (F.p ≫ T.hom) hR
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
    have := fibration_of_rightFibrations_of_kanComplex _ (rightFibrations.of_isPullback
      (isPullback_vertexFiberMap (F.p ≫ T.hom) T.hom F.p rfl (SSet.const x)) F.hp)
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences _ (hq x)
  have hj : j = i ≫ q := by ext1; exact F.fac.symm
  rw [hj]
  refine (isEquivalenceAfterInverting_of_rightAnodyneExtensions i F.hi).comp ?_
  intro D _ L _ A p _
  refine simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    ((MorphismProperty.ext_iff.1 SSet.rlp_monomorphisms.{u} _).1 ?_)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_overPullbackMap p ((Over.map L).map q)).flip htriv

/-! ### Diagonals -/

/-- The diagonal of a simplicial object in the category of simplicial sets over `K`. -/
@[expose] def diagonalOver (B : SimplexCategoryᵒᵖ ⥤ Over K) : Over K :=
  Over.mk (Y := diagonal.obj (B ⋙ Over.forget K))
    { app n := (B.obj n).hom.app n
      naturality m n a := ConcreteCategory.hom_ext _ _ fun s ↦
        (ConcreteCategory.congr_hom ((B.obj n).hom.naturality a) ((B.map a).left.app m s)).trans
          (congrArg (K.map a) (ConcreteCategory.congr_hom
            (congrArg (fun f ↦ f.app m) (Over.w (B.map a))) s)) }

/-- The diagonal of a natural transformation over `K`. -/
@[expose] def diagonalOverMap {B B' : SimplexCategoryᵒᵖ ⥤ Over K} (f : B ⟶ B') :
    diagonalOver B ⟶ diagonalOver B' :=
  Over.homMk (diagonal.map (Functor.whiskerRight f (Over.forget K)))
    (SSet.hom_ext fun n ↦ congrArg (fun g ↦ g.app n) (Over.w (f.app n)))

/-- A map of bisimplicial sets that is a weak homotopy equivalence in every degree gives a weak
homotopy equivalence of the diagonals. -/
private theorem weakEquivalence_diagonal {X Y : Diagram.{u}} (f : X ⟶ Y)
    (hf : ∀ n, simplicialGeometricWeakEquivalences (f.app n)) :
    simplicialGeometricWeakEquivalences (diagonal.map f) := by
  let := kanQuillenModelCategory.{u}
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence f
      fun m ↦ (HomotopicalAlgebra.weakEquivalence_iff _).2 (hf m))

/-- The projections from the base changes of a simplicial object over `K`. -/
private noncomputable def baseChangeProjection (B : SimplexCategoryᵒᵖ ⥤ Over K) {D A : SSet.{u}}
    (L : K ⟶ D) (p : A ⟶ D) :
    (B ⋙ Over.map L ⋙ Over.pullback p) ⋙ Over.forget A ⟶ B ⋙ Over.forget K where
  app n := pullback.fst ((B.obj n).hom ≫ L) p
  naturality _ _ f := (isPullback_overPullbackMap p ((Over.map L).map (B.map f))).w

/-- The base change of a diagonal is the diagonal of the base changes. -/
private theorem isPullback_diagonal (B : SimplexCategoryᵒᵖ ⥤ Over K) {D A : SSet.{u}} (L : K ⟶ D)
    (p : A ⟶ D) : IsPullback (diagonal.map (baseChangeProjection B L p))
      (diagonalOver (B ⋙ Over.map L ⋙ Over.pullback p)).hom ((diagonalOver B).hom ≫ L) p :=
  IsPullback.of_forall_isPullback_app fun n ↦
    (IsPullback.of_hasPullback ((B.obj n).hom ≫ L) p).app n

/-- A map of simplicial objects over `K` that is an equivalence after inverting `W` in every degree
gives an equivalence after inverting `W` of the diagonals. -/
theorem isEquivalenceAfterInverting_diagonalOverMap {B B' : SimplexCategoryᵒᵖ ⥤ Over K}
    (f : B ⟶ B') (hf : ∀ n, IsEquivalenceAfterInverting W (f.app n)) :
    IsEquivalenceAfterInverting W (diagonalOverMap f) := by
  refine isEquivalenceAfterInverting_of_isPullback fun D _ L hL A p hp ↦ ?_
  let Φ := Over.map L ⋙ Over.pullback p
  let g : B ⋙ Φ ⟶ B' ⋙ Φ := Functor.whiskerRight f Φ
  refine ⟨_, _, _, _, _, _, (diagonalOverMap g).left, isPullback_diagonal B L p,
    isPullback_diagonal B' L p, ?_, Over.w (diagonalOverMap g),
    weakEquivalence_diagonal _ fun n ↦ hf n L hL p hp⟩
  refine ((diagonal.map_comp _ _).symm.trans (congrArg diagonal.map ?_)).trans
    (diagonal.map_comp _ _)
  ext1 n
  exact (isPullback_overPullbackMap p ((Over.map L).map (f.app n))).w

/-- A constant simplicial object is isomorphic to its diagonal. -/
@[expose] def isoDiagonalOverConst (S : Over K) :
    S ≅ diagonalOver ((Functor.const SimplexCategoryᵒᵖ).obj S) :=
  Over.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl) rfl

/-- The map to the diagonal of a simplicial object `B` from an object `S` that maps to all degrees
of `B`. -/
@[expose] def toDiagonalOver {S : Over K} {B : SimplexCategoryᵒᵖ ⥤ Over K}
    (f : (Functor.const _).obj S ⟶ B) : S ⟶ diagonalOver B :=
  (isoDiagonalOverConst S).hom ≫ diagonalOverMap f

/-- If the maps from `S` to all degrees of `B` are equivalences after inverting `W`, then the map
from `S` to the diagonal of `B` is one. -/
theorem isEquivalenceAfterInverting_toDiagonalOver {S : Over K} {B : SimplexCategoryᵒᵖ ⥤ Over K}
    (f : (Functor.const _).obj S ⟶ B) (hf : ∀ n, IsEquivalenceAfterInverting W (f.app n)) :
    IsEquivalenceAfterInverting W (toDiagonalOver f) :=
  (IsEquivalenceAfterInverting.of_isIso _).comp (isEquivalenceAfterInverting_diagonalOverMap f hf)

/-- For the diagonal of a simplicial object in right fibrations over `K` the inclusion of the fiber
in the base change to the undercategory is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_fiberToUndercategory_diagonalOver [K.Quasicategory]
    (B : SimplexCategoryᵒᵖ ⥤ Over K) (hB : ∀ n, rightFibrations (B.obj n).hom) (x : K _⦋0⦌) :
    simplicialGeometricWeakEquivalences (fiberToUndercategory (diagonalOver B).hom x) := by
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  let p := joinExtensionsProjection v
  let c : (Δ[0] : SSet.{u}) ⟶ joinExtensions v := SSet.const (pointUndercategoryIdentity x)
  have hc : c ≫ p = v := pointUndercategoryIdentity_comp_projection x
  let k (n : SimplexCategoryᵒᵖ) :
      pullback ((B.obj n).hom ≫ 𝟙 K) v ⟶ pullback ((B.obj n).hom ≫ 𝟙 K) p :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by
      rw [Category.assoc, hc]; exact pullback.condition)
  have k₁ (n) : k n ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have k₂ (n) : k n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c := pullback.lift_snd _ _ _
  let g : (B ⋙ Over.map (𝟙 K) ⋙ Over.pullback v) ⋙ Over.forget _ ⟶
      (B ⋙ Over.map (𝟙 K) ⋙ Over.pullback p) ⋙ Over.forget _ :=
    { app n := k n
      naturality m n f := by
        have h₁ := (isPullback_overPullbackMap v ((Over.map (𝟙 K)).map (B.map f))).w
        have h₂ := (isPullback_overPullbackMap p ((Over.map (𝟙 K)).map (B.map f))).w
        have h₃ := Over.w ((Over.map (𝟙 K) ⋙ Over.pullback v).map (B.map f))
        have h₄ := Over.w ((Over.map (𝟙 K) ⋙ Over.pullback p).map (B.map f))
        change ((Over.map (𝟙 K) ⋙ Over.pullback v).map (B.map f)).left ≫ k n =
          k m ≫ ((Over.map (𝟙 K) ⋙ Over.pullback p).map (B.map f)).left
        refine pullback.hom_ext ((Category.assoc _ _ _).trans ?_) ((Category.assoc _ _ _).trans ?_)
        · refine ((congrArg (_ ≫ ·) (k₁ n)).trans h₁).trans
            (Eq.trans ?_ (Category.assoc _ _ _).symm)
          exact ((congrArg (· ≫ _) (k₁ m).symm).trans (Category.assoc _ _ _)).trans
            (congrArg (k m ≫ ·) h₂.symm)
        · refine ((congrArg (_ ≫ ·) (k₂ n)).trans ?_).trans (Category.assoc _ _ _).symm
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) h₃)).trans
            ((k₂ m).symm.trans (congrArg (k m ≫ ·) h₄.symm)) }
  have hg : simplicialGeometricWeakEquivalences (diagonal.map g) := by
    refine weakEquivalence_diagonal _ fun n ↦ ?_
    have hn : rightFibrations ((B.obj n).hom ≫ 𝟙 K) := by rw [Category.comp_id]; exact hB n
    exact simplicialGeometricWeakEquivalences_fiber_undercategory hn x
      (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have key {A : SSet.{u}} (w : A ⟶ K) : IsPullback (diagonal.map (baseChangeProjection B (𝟙 K) w))
      (diagonalOver (B ⋙ Over.map (𝟙 K) ⋙ Over.pullback w)).hom (diagonalOver B).hom w :=
    Eq.mp (congrArg (fun k ↦ IsPullback _ _ k w) (Category.comp_id (diagonalOver B).hom))
      (isPullback_diagonal B (𝟙 K) w)
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (key v).isoPullback (key p).isoPullback ?_)).1 hg
  change (key v).isoPullback.hom ≫ fiberToUndercategory (diagonalOver B).hom x =
    diagonal.map g ≫ (key p).isoPullback.hom
  have e₁ : (key v).isoPullback.hom ≫ fiberToUndercategory (diagonalOver B).hom x ≫
      pullback.fst (diagonalOver B).hom p = diagonal.map (baseChangeProjection B (𝟙 K) v) :=
    (congrArg ((key v).isoPullback.hom ≫ ·) (pullback.lift_fst _ _ _)).trans
      (key v).isoPullback_hom_fst
  have e₂ : (key v).isoPullback.hom ≫ fiberToUndercategory (diagonalOver B).hom x ≫
      pullback.snd (diagonalOver B).hom p =
        (diagonalOver (B ⋙ Over.map (𝟙 K) ⋙ Over.pullback v)).hom ≫ c :=
    (congrArg ((key v).isoPullback.hom ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (key v).isoPullback_hom_snd))
  refine pullback.hom_ext ((Category.assoc _ _ _).trans (e₁.trans ?_))
    ((Category.assoc _ _ _).trans (e₂.trans ?_))
  · refine Eq.trans ?_ ((congrArg (diagonal.map g ≫ ·) (key p).isoPullback_hom_fst).symm.trans
      (Category.assoc _ _ _).symm)
    refine (congrArg diagonal.map ?_).trans (diagonal.map_comp _ _)
    ext1 n
    exact (k₁ n).symm
  · refine Eq.trans ?_ ((congrArg (diagonal.map g ≫ ·) (key p).isoPullback_hom_snd).symm.trans
      (Category.assoc _ _ _).symm)
    exact SSet.hom_ext fun n ↦ congrArg (fun k ↦ k.app n) (k₂ n).symm

end HigherAlgebra.Localization
