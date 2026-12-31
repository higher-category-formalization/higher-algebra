module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherAlgebra.Adjunction.RelativeUnit
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter6.CartesianSectionDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
-- `import all` unfolds `simplicialHomotopyOfCylinder` so its cylinder map `.h` is definitionally
-- the supplied map.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
# Existence criterion for relative left adjoints

[Higher Algebra, Proposition 7.3.2.6](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1291)
characterizes when a functor `G : D ⟶ C` over `E` between locally Cartesian categorical
fibrations admits a left adjoint relative to `E`:
1. for every vertex `e ∈ E`, the induced functor on fibers `G_e : D_e ⟶ C_e` admits a left
   adjoint;
2. `G` sends locally `p`-Cartesian morphisms in `D` to locally `q`-Cartesian morphisms in `C`.

We also establish base change of relative left adjoints
([Higher Algebra, Proposition 7.3.2.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1290))
as `exists_unit_pullback`. Both directions of Proposition 7.3.2.6 share the same strictification
of the mapping-space comparison over the base mapping space (`exists_strictVerticalComparison`),
built from the degeneracy section `σ₀` on the over-edge fiber in the opposite quasicategory.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open HigherToposTheory.GerbeCohomologyClassification
  (rightFibrations_of_fibration simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse isIso_toKanHomotopyCategory_map_iff_of_kan
    rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Adjunction

noncomputable section

/-! ### Section 1: Elementary helpers on opposite fibrations and Kan fibrations -/

private theorem innerFibration_op {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    InnerFibration (opFunctor.map p) :=
  (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))

private theorem categoricalFibrations_of_isCategoricalFibration {X S : SSet.{u}}
    [S.Quasicategory] {p : X ⟶ S} (hp : IsCategoricalFibration p) :
    categoricalFibrations p := by
  obtain ⟨hi, hl⟩ :=
    (lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges p).1 hp
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).2 ⟨hi, ?_⟩
  intro a e ha he
  have he' : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 he
  obtain ⟨l, hl₀, hlp, hlIso⟩ := hl a e ha he'
  exact ⟨l, hl₀, hlp, (isIso_homMk_iff_nonempty_invStruct _).1 hlIso⟩

private theorem isIso_geometricMap_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toSimplicialGeometricHomotopyCategory.map f) ↔ IsIso (toKanHomotopyCategory.map f) := by
  let L₁ := toSimplicialGeometricHomotopyCategory.{u}
  let L₂ := toKanHomotopyCategory.{u}
  let W := simplicialGeometricWeakEquivalences.{u}
  exact (isIso_iff_of_reflects_iso (L₁.map f) (Localization.uniq L₁ L₂ W).functor).symm.trans
    (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ W) f)

private theorem isIso_toKanHomotopyCategory_of_simplicialGeometricWeakEquivalences
    {A B : SSet.{u}} {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (toKanHomotopyCategory.map f) :=
  Localization.inverts toKanHomotopyCategory simplicialGeometricWeakEquivalences f hf

private theorem rightMappingSpaceMap_eq_id_of_eq {X : SSet.{u}} {f : X ⟶ X} (hf : f = 𝟙 X)
    (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y ≫
      eqToHom (by rw [hf]; rfl) = 𝟙 _ := by
  subst hf
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ x y).injective
  apply Subtype.ext
  rw [eqToHom_refl, Category.comp_id,
    ← Category.id_comp (LeanFormalizations.Quasicategories.rightMappingSpaceMap (𝟙 X) x y)]
  exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv (𝟙 X) x y (𝟙 _)).trans
    (Category.comp_id _)

/-- An isomorphism of simplicial sets induces an isomorphism on shared right mapping spaces. -/
private def rightMappingSpaceIsoOfIso {X Y : SSet.{u}} (e : X ≅ Y) (x y : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace x y ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) where
  hom := LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y
  inv := LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv
      (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) ≫
    eqToHom (by
      have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
      have hy : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
      rw [hx, hy])
  hom_inv_id := by
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact rightMappingSpaceMap_eq_id_of_eq e.hom_inv_id x y
  inv_hom_id := by
    have hnat : ∀ {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b'),
        eqToHom (by rw [ha, hb]) ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a' b' =
          LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b ≫
            eqToHom (by rw [ha, hb]) := by
      intro a b a' b' ha hb; subst ha hb; simp
    have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
    have hy : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
    rw [Category.assoc, hnat hx hy, ← Category.assoc,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact rightMappingSpaceMap_eq_id_of_eq e.inv_hom_id
      (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)

/-- A simplicial homotopy equivalence between Kan fibrations over a Kan complex induces
simplicial homotopy equivalences on all strict vertex fibers. -/
private theorem hasSimplicialHomotopyInverse_vertexFiberMap_of_fibration
    {X Y B : SSet.{u}} [B.KanComplex] {pX : X ⟶ B} {pY : Y ⟶ B}
    [Fibration pX] [Fibration pY] {ψ : X ⟶ Y} (hψ : ψ ≫ pY = pX)
    (hψEq : HasSimplicialHomotopyInverse ψ) (v : (Δ[0] : SSet.{u}) ⟶ B) :
    HasSimplicialHomotopyInverse
      (pullback.lift (pullback.fst pX v ≫ ψ) (pullback.snd pX v)
        (by rw [Category.assoc, hψ, pullback.condition]) :
        pullback pX v ⟶ pullback pY v) := by
  have : X.KanComplex := isFibrant_of_fibration pX
  have : Y.KanComplex := isFibrant_of_fibration pY
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : Fibration (pullback.snd pX v) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd pX v
  have : (pullback pX v).KanComplex := isFibrant_of_fibration (pullback.snd pX v)
  have hHC : IsHomotopyCartesian (pullback.fst pX v) (pullback.snd pX v) pX v :=
    isHomotopyCartesian_of_isPullback (IsPullback.of_hasPullback pX v)
  have hCospan := (isHomotopyCartesian_iff_of_kanCospan
    (IsPullback.of_hasPullback pX v).toCommSq (f' := pY) (g' := v)
    ψ (𝟙 (Δ[0] : SSet.{u})) (𝟙 B)
    (by rw [hψ, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
    hψEq (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)).1 hHC
  simpa only [Category.comp_id] using hCospan

/-- A map between Kan fibrations over a Kan complex is a simplicial homotopy equivalence if it
induces simplicial homotopy equivalences on all strict vertex fibers. -/
private theorem hasSimplicialHomotopyInverse_of_fibration_vertexFibers
    {X Y B : SSet.{u}} [B.KanComplex] {pX : X ⟶ B} {pY : Y ⟶ B}
    [Fibration pX] [Fibration pY] {ψ : X ⟶ Y} (hψ : ψ ≫ pY = pX)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ B,
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst pX v ≫ ψ) (pullback.snd pX v)
          (by rw [Category.assoc, hψ, pullback.condition]) :
          pullback pX v ⟶ pullback pY v)) :
    HasSimplicialHomotopyInverse ψ := by
  have : X.KanComplex := isFibrant_of_fibration pX
  have : Y.KanComplex := isFibrant_of_fibration pY
  have hW : simplicialGeometricWeakEquivalences ψ :=
    simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise
      (Over.homMk ψ hψ : Over.mk pX ⟶ Over.mk pY)
      (rightFibrations_of_fibration pX) (rightFibrations_of_fibration pY) hfib
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan ψ).1
    (isIso_toKanHomotopyCategory_of_simplicialGeometricWeakEquivalences hW)

/-- Pulling back a simplicial homotopy equivalence between Kan fibrations along any map of
Kan complexes yields a simplicial homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_baseChange_of_fibration
    {X' X Y' Y B' B : SSet.{u}} [B'.KanComplex] [B.KanComplex]
    {pX : X ⟶ B} {pY : Y ⟶ B} [Fibration pX] [Fibration pY]
    {πX : X' ⟶ X} {pX' : X' ⟶ B'} {πY : Y' ⟶ Y} {pY' : Y' ⟶ B'} {g : B' ⟶ B}
    (pbX : IsPullback πX pX' pX g) (pbY : IsPullback πY pY' pY g)
    {ψ : X ⟶ Y} (hψ : ψ ≫ pY = pX) (hψEq : HasSimplicialHomotopyInverse ψ)
    {ψ' : X' ⟶ Y'} (hψ'Top : ψ' ≫ πY = πX ≫ ψ) (hψ'Bot : ψ' ≫ pY' = pX') :
    HasSimplicialHomotopyInverse ψ' := by
  have : Fibration pX' :=
    (fibration_iff pX').2 ((SSet.modelCategoryQuillen.J.rlp).of_isPullback pbX ((fibration_iff pX).1 ‹_›))
  have : Fibration pY' :=
    (fibration_iff pY').2 ((SSet.modelCategoryQuillen.J.rlp).of_isPullback pbY ((fibration_iff pY).1 ‹_›))
  refine hasSimplicialHomotopyInverse_of_fibration_vertexFibers hψ'Bot fun v ↦ ?_
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : Fibration (pullback.snd pX' v) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd pX' v
  have : Fibration (pullback.snd pY' v) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd pY' v
  have : Fibration (pullback.snd pX (v ≫ g)) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd pX (v ≫ g)
  have : Fibration (pullback.snd pY (v ≫ g)) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd pY (v ≫ g)
  have : (pullback pX' v).KanComplex := isFibrant_of_fibration (pullback.snd pX' v)
  have : (pullback pY' v).KanComplex := isFibrant_of_fibration (pullback.snd pY' v)
  have : (pullback pX (v ≫ g)).KanComplex := isFibrant_of_fibration (pullback.snd pX (v ≫ g))
  have : (pullback pY (v ≫ g)).KanComplex := isFibrant_of_fibration (pullback.snd pY (v ≫ g))
  let eX : pullback pX' v ≅ pullback pX (v ≫ g) :=
    ((IsPullback.of_hasPullback pX' v).paste_horiz pbX).isoPullback
  let eY : pullback pY' v ≅ pullback pY (v ≫ g) :=
    ((IsPullback.of_hasPullback pY' v).paste_horiz pbY).isoPullback
  have hsq : (pullback.lift (pullback.fst pX' v ≫ ψ') (pullback.snd pX' v)
        (by rw [Category.assoc, hψ'Bot, pullback.condition])) ≫ eY.hom =
      eX.hom ≫ (pullback.lift (pullback.fst pX (v ≫ g) ≫ ψ) (pullback.snd pX (v ≫ g))
        (by rw [Category.assoc, hψ, pullback.condition])) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
        Category.assoc eX.hom, pullback.lift_fst, ← Category.assoc eX.hom,
        IsPullback.isoPullback_hom_fst, Category.assoc, hψ'Top, Category.assoc]
    · simp only [Category.assoc, eX, eY, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
  have hbase := hasSimplicialHomotopyInverse_vertexFiberMap_of_fibration hψ hψEq (v ≫ g)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hbase ⊢
  have hcomm := congrArg toKanHomotopyCategory.map hsq
  simp only [Functor.map_comp] at hcomm
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map eY.hom), hcomm]
  infer_instance

/-! ### Section 2: Strict overcategory fibers and pullbacks -/

private theorem simplicialOvercategoryFiberHomEquiv_comp_congr_hom
    {K C T A : SSet.{u}} {r r' : K ⟶ C} {z z' : (Δ[0] : SSet.{u}) ⟶ C}
    (hr : r = r') (hz : z = z') (f : T ⟶ A) (g : A ⟶ simplicialOvercategoryFiber r z) :
    (simplicialOvercategoryFiberHomEquiv r' z' T
        (f ≫ g ≫ (simplicialOvercategoryFiberCongr hr hz).hom)).val =
      (simplicialOvercategoryFiberHomEquiv r z T (f ≫ g)).val := by
  rw [← Category.assoc f g, simplicialOvercategoryFiberHomEquiv_congr_hom]

private theorem simplicialOvercategoryFiberHomEquiv_self_congr_hom
    {K C : SSet.{u}} {r r' : K ⟶ C} {z z' : (Δ[0] : SSet.{u}) ⟶ C}
    (hr : r = r') (hz : z = z') :
    (simplicialOvercategoryFiberHomEquiv r' z' (simplicialOvercategoryFiber r z)
        (simplicialOvercategoryFiberCongr hr hz).hom).val =
      (simplicialOvercategoryFiberHomEquiv r z (simplicialOvercategoryFiber r z) (𝟙 _)).val := by
  rw [← Category.id_comp (simplicialOvercategoryFiberCongr hr hz).hom,
    simplicialOvercategoryFiberHomEquiv_congr_hom]

private theorem simplicialOvercategoryFiberHomEquiv_self_change
    {A K C D : SSet.{u}} (p : K ⟶ C) {r : A ⟶ D} (i : A ⟶ K) (q : C ⟶ D)
    (h : i ≫ p ≫ q = r) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialOvercategoryFiberHomEquiv r (x ≫ q) (simplicialOvercategoryFiber p x)
        (simplicialOvercategoryFiberChange p i q h x)).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x (simplicialOvercategoryFiber p x) (𝟙 _)).val ≫ q := by
  rw [← Category.id_comp (simplicialOvercategoryFiberChange p i q h x),
    simplicialOvercategoryFiberHomEquiv_change]

private theorem simplicialOvercategoryFiberHomEquiv_self_restrict
    {A K C : SSet.{u}} {p : K ⟶ C} {r : A ⟶ C} (i : A ⟶ K) (hi : i ≫ p = r)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialOvercategoryFiberHomEquiv r x (simplicialOvercategoryFiber p x)
        (simplicialOvercategoryFiberRestrict i hi x)).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x (simplicialOvercategoryFiber p x) (𝟙 _)).val := by
  rw [← Category.id_comp (simplicialOvercategoryFiberRestrict i hi x),
    simplicialOvercategoryFiberHomEquiv_restrict]

private theorem simplicialJoinBifunctor_map_id_id (T K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ 𝟙 K) = 𝟙 _ :=
  simplicialJoinBifunctor.map_id (T, K)

private theorem simplicialJoinBifunctor_map_id_id_comp {T K X : SSet.{u}}
    (g : simplicialJoin T K ⟶ X) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ 𝟙 K) ≫ g = g := by
  rw [simplicialJoinBifunctor_map_id_id, Category.id_comp]

private theorem simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap
    {C D T : SSet.{u}} (q : C ⟶ D) (x y : C _⦋0⦌)
    (f : T ⟶ HigherToposTheory.rightMappingSpace x y) :
    (simplicialOvercategoryFiberHomEquiv
        (SSet.const (q.app (op ⦋0⦌) y)) (SSet.const (q.app (op ⦋0⦌) x)) T
        (f ≫ HigherToposTheory.rightMappingSpaceMap q x y)).val =
      (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) T f).val ≫ q := by
  simpa only [HigherToposTheory.rightMappingSpaceHomEquiv_val] using
    HigherToposTheory.rightMappingSpaceMap_homEquiv q x y f

private theorem simplicialOvercategoryFiberHomEquiv_self_rightMappingSpaceMap
    {C D : SSet.{u}} (q : C ⟶ D) (x y : C _⦋0⦌) :
    (simplicialOvercategoryFiberHomEquiv
        (SSet.const (q.app (op ⦋0⦌) y)) (SSet.const (q.app (op ⦋0⦌) x))
        (HigherToposTheory.rightMappingSpace x y)
        (HigherToposTheory.rightMappingSpaceMap q x y)).val =
      (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x)
        (HigherToposTheory.rightMappingSpace x y) (𝟙 _)).val ≫ q := by
  rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMap q x y),
    simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap]

private theorem simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr
    {C D T : SSet.{u}} (q : C ⟶ D) (x y : C _⦋0⦌)
    {r' z' : (Δ[0] : SSet.{u}) ⟶ D}
    (hr : SSet.const (q.app (op ⦋0⦌) y) = r') (hz : SSet.const (q.app (op ⦋0⦌) x) = z')
    (f : T ⟶ HigherToposTheory.rightMappingSpace x y) :
    (simplicialOvercategoryFiberHomEquiv r' z' T
        (f ≫ HigherToposTheory.rightMappingSpaceMap q x y ≫
          (simplicialOvercategoryFiberCongr hr hz).hom)).val =
      (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) T f).val ≫ q := by
  rw [← Category.assoc f, simplicialOvercategoryFiberHomEquiv_congr_hom,
    simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap]

private theorem simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr
    {C D : SSet.{u}} (q : C ⟶ D) (x y : C _⦋0⦌)
    {r' z' : (Δ[0] : SSet.{u}) ⟶ D}
    (hr : SSet.const (q.app (op ⦋0⦌) y) = r') (hz : SSet.const (q.app (op ⦋0⦌) x) = z') :
    (simplicialOvercategoryFiberHomEquiv r' z' (HigherToposTheory.rightMappingSpace x y)
        (HigherToposTheory.rightMappingSpaceMap q x y ≫
          (simplicialOvercategoryFiberCongr hr hz).hom)).val =
      (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x)
        (HigherToposTheory.rightMappingSpace x y) (𝟙 _)).val ≫ q := by
  rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMap q x y ≫ _),
    simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr]

private theorem simplicialOvercategoryFiberHomEquiv_comp_restrict
    {A K C T : SSet.{u}} {p : K ⟶ C} {r : A ⟶ C} (i : A ⟶ K) (hi : i ≫ p = r)
    (x : (Δ[0] : SSet.{u}) ⟶ C) {X : SSet.{u}} (f : T ⟶ X)
    (g : X ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv r x T
        (f ≫ g ≫ simplicialOvercategoryFiberRestrict i hi x)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x T (f ≫ g)).val := by
  rw [← Category.assoc f g, simplicialOvercategoryFiberHomEquiv_restrict]

/-- Strict overcategory fibers preserve pullback squares of simplicial sets. -/
private theorem isPullback_simplicialOvercategoryFiber_of_isPullback
    {K X' X S' S : SSet.{u}} {π : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (pb : IsPullback π p' p b) (r' : K ⟶ X') (z' : (Δ[0] : SSet.{u}) ⟶ X') :
    IsPullback
      (simplicialOvercategoryFiberChange r' (𝟙 K) π (by rw [Category.id_comp]) z')
      (simplicialOvercategoryFiberChange r' (𝟙 K) p' (by rw [Category.id_comp]) z')
      (simplicialOvercategoryFiberChange (r' ≫ π) (𝟙 K) p (by rw [Category.id_comp]) (z' ≫ π))
      (simplicialOvercategoryFiberChange (r' ≫ p') (𝟙 K) b
        (by rw [Category.id_comp, Category.assoc, ← pb.w, ← Category.assoc]) (z' ≫ p') ≫
        (simplicialOvercategoryFiberCongr rfl
          (by rw [Category.assoc, ← pb.w, ← Category.assoc])).hom) := by
  have hw : simplicialOvercategoryFiberChange r' (𝟙 K) π (by rw [Category.id_comp]) z' ≫
        simplicialOvercategoryFiberChange (r' ≫ π) (𝟙 K) p (by rw [Category.id_comp]) (z' ≫ π) =
      simplicialOvercategoryFiberChange r' (𝟙 K) p' (by rw [Category.id_comp]) z' ≫
        (simplicialOvercategoryFiberChange (r' ≫ p') (𝟙 K) b
          (by rw [Category.id_comp, Category.assoc, ← pb.w, ← Category.assoc]) (z' ≫ p') ≫
          (simplicialOvercategoryFiberCongr rfl
            (by rw [Category.assoc, ← pb.w, ← Category.assoc])).hom) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change, simplicialOvercategoryFiberHomEquiv_change,
      simplicialOvercategoryFiberHomEquiv_self_change, simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialJoinBifunctor_map_id_id_comp, simplicialJoinBifunctor_map_id_id_comp,
      simplicialJoinBifunctor_map_id_id_comp, simplicialJoinBifunctor_map_id_id_comp,
      Category.assoc, Category.assoc, pb.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hw) fun s ↦ ?_)
  have hjoin : (simplicialOvercategoryFiberHomEquiv (r' ≫ π) (z' ≫ π) s.pt s.fst).val ≫ p =
      (simplicialOvercategoryFiberHomEquiv (r' ≫ p') (z' ≫ p') s.pt s.snd).val ≫ b := by
    have hs := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv
      ((r' ≫ π) ≫ p) ((z' ≫ π) ≫ p) s.pt k).val) s.condition
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change, simplicialOvercategoryFiberHomEquiv_change,
      simplicialJoinBifunctor_map_id_id_comp, simplicialJoinBifunctor_map_id_id_comp] at hs
    exact hs
  let a : simplicialJoin s.pt K ⟶ X' :=
    pb.lift _ _ hjoin
  have ha_inl : simplicialJoinInl s.pt K ≫ a =
      SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ z' := by
    apply pb.hom_ext
    · rw [Category.assoc (simplicialJoinInl s.pt K) a π]
      dsimp only [a]
      rw [pb.lift_fst]
      exact (simplicialOvercategoryFiberHomEquiv (r' ≫ π) (z' ≫ π) s.pt s.fst).property.1.trans
        (Category.assoc _ _ _).symm
    · rw [Category.assoc (simplicialJoinInl s.pt K) a p']
      dsimp only [a]
      rw [pb.lift_snd]
      exact (simplicialOvercategoryFiberHomEquiv (r' ≫ p') (z' ≫ p') s.pt s.snd).property.1.trans
        (Category.assoc _ _ _).symm
  have ha_inr : simplicialJoinInr s.pt K ≫ a = r' := by
    apply pb.hom_ext
    · rw [Category.assoc (simplicialJoinInr s.pt K) a π]
      dsimp only [a]
      rw [pb.lift_fst]
      exact (simplicialOvercategoryFiberHomEquiv (r' ≫ π) (z' ≫ π) s.pt s.fst).property.2
    · rw [Category.assoc (simplicialJoinInr s.pt K) a p']
      dsimp only [a]
      rw [pb.lift_snd]
      exact (simplicialOvercategoryFiberHomEquiv (r' ≫ p') (z' ≫ p') s.pt s.snd).property.2
  let l : s.pt ⟶ simplicialOvercategoryFiber r' z' :=
    (simplicialOvercategoryFiberHomEquiv r' z' s.pt).symm ⟨a, ha_inl, ha_inr⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · apply simplicialOvercategoryFiber_hom_ext
    dsimp only [PullbackCone.mk_fst]
    rw [simplicialOvercategoryFiberHomEquiv_change, simplicialJoinBifunctor_map_id_id_comp]
    simpa only [l, Equiv.apply_symm_apply, a] using pb.lift_fst _ _ hjoin
  · apply simplicialOvercategoryFiber_hom_ext
    dsimp only [PullbackCone.mk_snd]
    rw [simplicialOvercategoryFiberHomEquiv_change, simplicialJoinBifunctor_map_id_id_comp]
    simpa only [l, Equiv.apply_symm_apply, a] using pb.lift_snd _ _ hjoin
  · intro m hm₁ hm₂
    dsimp only [PullbackCone.mk_fst] at hm₁
    dsimp only [PullbackCone.mk_snd] at hm₂
    apply simplicialOvercategoryFiber_hom_ext
    simp only [l, Equiv.apply_symm_apply]
    apply pb.hom_ext
    · dsimp only [a]
      rw [pb.lift_fst]
      have h1 := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv
        (r' ≫ π) (z' ≫ π) s.pt k).val) hm₁
      rw [simplicialOvercategoryFiberHomEquiv_change, simplicialJoinBifunctor_map_id_id_comp] at h1
      exact h1
    · dsimp only [a]
      rw [pb.lift_snd]
      have h2 := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv
        (r' ≫ p') (z' ≫ p') s.pt k).val) hm₂
      rw [simplicialOvercategoryFiberHomEquiv_change, simplicialJoinBifunctor_map_id_id_comp] at h2
      exact h2

/-! ### Section 3: Strictification of `UniversalMappingMap` over the base mapping space -/

private theorem isPullback_opFunctor {X' X S' S : SSet.{u}}
    {π : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (pb : IsPullback π p' p b) :
    IsPullback (opFunctor.map π) (opFunctor.map p') (opFunctor.map p) (opFunctor.map b) := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  exact pb.map opFunctor

private theorem opFunctor_const {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) ≫ opFunctor.map f =
      SSet.const (opObjEquiv.symm (f.app (op ⦋0⦌) x)) := by
  rw [SSet.const_comp]
  rfl

private theorem opConstEq {X Y : SSet.{u}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : f.app (op ⦋0⦌) x = y) :
    (SSet.const ((opFunctor.map f).app (op ⦋0⦌) (opObjEquiv.symm x)) : (Δ[0] : SSet.{u}) ⟶ Y.op) =
      SSet.const (opObjEquiv.symm y) :=
  congrArg (fun z ↦ (SSet.const (opObjEquiv.symm z) : (Δ[0] : SSet.{u}) ⟶ Y.op)) h

private theorem yonedaEquiv_const_one {E : SSet.{u}} (e : E _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const e : (Δ[1] : SSet.{u}) ⟶ E) = E.σ 0 e := by
  rw [show (SSet.const e : (Δ[1] : SSet.{u}) ⟶ E) = stdSimplex.σ (0 : Fin 1) ≫ SSet.const e from
    (SSet.comp_const _ _).symm, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

private theorem opEdge_comp_opFunctor_eq_σ {C E : SSet.{u}} (q : C ⟶ E)
    {c c' : C _⦋0⦌} (u : Edge c c') (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c)) :
    SSet.yonedaEquiv.symm (opEdge u).edge ≫ opFunctor.map q =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) c)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]
  change opObjEquiv.symm (q.app (op ⦋1⦌) u.edge) = E.op.σ 0 (opObjEquiv.symm (q.app (op ⦋0⦌) c))
  rw [hu]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ E.map φ.op (q.app (op ⦋0⦌) c))
    (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Subsingleton.elim (α := Fin 1) _ _)

private theorem tgt_eq_of_degenerate {C E : SSet.{u}} (q : C ⟶ E)
    {c c' : C _⦋0⦌} (u : Edge c c') (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c)) :
    q.app (op ⦋0⦌) c' = q.app (op ⦋0⦌) c := by
  have h := SSet.δ_naturality_apply q 0 u.edge
  rw [u.tgt_eq, hu] at h
  exact h.trans (SSet.δ_comp_σ_self_apply (n := 0) (i := 0) _)

private theorem p_d_eq_of_degenerate {C D E : SSet.{u}} {q : C ⟶ E} {p : D ⟶ E}
    {G : D ⟶ C} (hGq : G ≫ q = p) {c : C _⦋0⦌} {d : D _⦋0⦌}
    (u : Edge c (G.app (op ⦋0⦌) d)) (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c)) :
    p.app (op ⦋0⦌) d = q.app (op ⦋0⦌) c := by
  have h1 : p.app (op ⦋0⦌) d = q.app (op ⦋0⦌) (G.app (op ⦋0⦌) d) := by
    rw [← hGq]; rfl
  exact h1.trans (tgt_eq_of_degenerate q u hu)

private theorem δ₁_opEdge {C : SSet.{u}} {c c' : C _⦋0⦌} (u : Edge c c') :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge =
      SSet.const (opObjEquiv.symm c') :=
  (opEdge u).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem δ₀_opEdge {C : SSet.{u}} {c c' : C _⦋0⦌} (u : Edge c c') :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge =
      SSet.const (opObjEquiv.symm c) :=
  (opEdge u).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem δ₁_opEdge_q {C E : SSet.{u}} (q : C ⟶ E) {c c' : C _⦋0⦌} (u : Edge c c')
    (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c)) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge ≫ opFunctor.map q =
      SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) c)) := by
  rw [← Category.assoc, δ₁_opEdge, opFunctor_const, tgt_eq_of_degenerate q u hu]

private theorem δ₀_opEdge_q {C E : SSet.{u}} (q : C ⟶ E) {c c' : C _⦋0⦌} (u : Edge c c') :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge ≫ opFunctor.map q =
      SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) c)) := by
  rw [← Category.assoc, δ₀_opEdge, opFunctor_const]

set_option backward.isDefEq.respectTransparency false in
/-- Any section of the source restriction on the Book over-edge fiber, composed with target
restriction and precomposed with `rightMappingSpaceMap (op G)`, agrees with
`UniversalMappingMap G` in `KanHomotopyCategory`. -/
private theorem toKanHomotopyCategory_map_section_comp_target
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) (c : C _⦋0⦌) (d d' : D _⦋0⦌) (u : Edge c (G.app (op ⦋0⦌) d))
    (σ : simplicialOvercategoryFiber
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) ⟶
      simplicialOvercategoryFiber
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))))
    (hσ : σ ≫ restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) = 𝟙 _) :
    letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    let fu := SSet.yonedaEquiv.symm (opEdge u).edge
    let xC : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))
    let gX : HigherToposTheory.rightMappingSpace (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d) ⟶
        simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu) xC :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
        (simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom
    let tC : simplicialOvercategoryFiber fu xC ⟶
        HigherToposTheory.rightMappingSpace (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌) (opObjEquiv.symm c) :=
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u) xC
    toKanHomotopyCategory.map (gX ≫ σ ≫ tC) ≫
        toKanHomotopyCategory.map (rightMappingSpaceIso
          (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌) (opObjEquiv.symm c)).hom =
      toKanHomotopyCategory.map (rightMappingSpaceIso
          (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)).hom ≫
        toKanHomotopyCategory.map (UniversalMappingMap G c d d' u) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  intro fu xC gX tC
  let K := toKanHomotopyCategory.{u}
  let a := simplicialOvercategoryPullbackIsoShared fu xC
  let r0 := simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) (δ₁_opEdge u) xC
  let sC := restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) fu xC
  have hsC_r0 : sC ≫ (simplicialOvercategoryFiberCongr (δ₁_opEdge u) rfl).hom = r0 := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
      ← Category.id_comp sC, ← Category.id_comp r0,
      simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict]
  have hc0 : r0 ≫ (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
        (opObjEquiv.symm (G.app (op ⦋0⦌) d))).hom =
      a.hom ≫ LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
        (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u) := by
    rw [rightMappingSpaceIso_eq_fiberIso]
    have hsrc : LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u) =
        LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
          (δ₁_opEdge u) _ := by
      unfold LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
        LeanFormalizations.Quasicategories.restrictOverVertex
      apply pullback.hom_ext
      · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst]; exact pullback.lift_fst _ _ _
      · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd]; exact pullback.lift_snd _ _ _
    rw [hsrc]
    exact overcategoryFiberRestrict_comp_isoShared _ (δ₁_opEdge u) _
  have hc1 : tC ≫ (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
        (opObjEquiv.symm c)).hom =
      a.hom ≫ LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u) := by
    rw [rightMappingSpaceIso_eq_fiberIso,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact overcategoryFiberRestrict_comp_isoShared _ (δ₀_opEdge u) _
  have hsec : ((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ) ≫ r0 = 𝟙 _ := by
    rw [← hsC_r0, Category.assoc, ← Category.assoc σ sC, hσ, Category.id_comp]
    simp [simplicialOvercategoryFiberCongr]
  have hS_iso : IsIso (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
      (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u))) :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource _ _))
  have hpost : K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
        (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) ≫
      K.map (rightMappingSpacePostcompose (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) =
    K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
        (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
    have hsec2 : K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) ≫
        K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) = 𝟙 _ := by
      rw [← Functor.map_comp,
        LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp, K.map_id]
    have hsec3 : K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) ≫
        K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) = 𝟙 _ := by
      apply (cancel_mono (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)))).1
      rw [Category.assoc, hsec2, Category.comp_id, Category.id_comp]
    unfold rightMappingSpacePostcompose
    rw [Functor.map_comp, ← Category.assoc, hsec3, Category.id_comp]
  have hcomp_post : K.map ((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ ≫ tC) ≫
        K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
          (opObjEquiv.symm c)).hom =
      K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
          (opObjEquiv.symm (G.app (op ⦋0⦌) d))).hom ≫
        K.map (rightMappingSpacePostcompose (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
    calc
      K.map ((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ ≫ tC) ≫
          K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
            (opObjEquiv.symm c)).hom =
        K.map (((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ) ≫
            (tC ≫ (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
              (opObjEquiv.symm c)).hom)) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = K.map (((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ) ≫ a.hom) ≫
            K.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
              (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
        rw [hc1, ← Category.assoc, Functor.map_comp]
      _ = K.map (((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ) ≫ a.hom ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource
              (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) ≫
            K.map (rightMappingSpacePostcompose
              (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
        rw [← hpost, ← Category.assoc, ← Functor.map_comp, Category.assoc]
      _ = K.map ((((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ) ≫ r0) ≫
            (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
              (opObjEquiv.symm (G.app (op ⦋0⦌) d))).hom) ≫
            K.map (rightMappingSpacePostcompose
              (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
        rw [← hc0, ← Category.assoc]
      _ = _ := by rw [hsec, Category.id_comp]
  have h1 := rightMappingSpaceIso_naturality (opFunctor.map G) (opObjEquiv.symm d') (opObjEquiv.symm d)
  dsimp only [gX, UniversalMappingMap]
  calc
    K.map ((HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d')
          (opObjEquiv.symm d) ≫ (simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom) ≫
          σ ≫ tC) ≫ K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
            (opObjEquiv.symm c)).hom =
      K.map (HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d')
          (opObjEquiv.symm d)) ≫
        (K.map ((simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom ≫ σ ≫ tC) ≫
          K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
            (opObjEquiv.symm c)).hom) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = K.map (HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d')
          (opObjEquiv.symm d)) ≫
        K.map (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
          (opObjEquiv.symm (G.app (op ⦋0⦌) d))).hom ≫
        K.map (rightMappingSpacePostcompose
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
      rw [hcomp_post]
    _ = K.map (HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d')
          (opObjEquiv.symm d) ≫
          (rightMappingSpaceIso (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
            (opObjEquiv.symm (G.app (op ⦋0⦌) d))).hom) ≫
        K.map (rightMappingSpacePostcompose
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
      rw [← Category.assoc, ← Functor.map_comp]
    _ = K.map ((rightMappingSpaceIso (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)).hom ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map G)
            (opObjEquiv.symm d') (opObjEquiv.symm d)) ≫
        K.map (rightMappingSpacePostcompose
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u)) := by
      exact congrArg (K.map · ≫ K.map (rightMappingSpacePostcompose
        (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opEdge u))) h1
    _ = _ := by simp only [Functor.map_comp, Category.assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_opRightMappingSpace_of_isPullback
    {X' X S' S : SSet.{u}} {π : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (pb : IsPullback π p' p b)
    (x' y' : X' _⦋0⦌) {x y : X _⦋0⦌} {sx' sy' : S' _⦋0⦌} {sx sy : S _⦋0⦌}
    (hx : π.app (op ⦋0⦌) x' = x) (hy : π.app (op ⦋0⦌) y' = y)
    (hsx' : p'.app (op ⦋0⦌) x' = sx') (hsy' : p'.app (op ⦋0⦌) y' = sy')
    (hsx : p.app (op ⦋0⦌) x = sx) (hsy : p.app (op ⦋0⦌) y = sy)
    {hrπ : SSet.const ((opFunctor.map π).app (op ⦋0⦌) (opObjEquiv.symm y')) =
      SSet.const (opObjEquiv.symm y)}
    {hzπ : SSet.const ((opFunctor.map π).app (op ⦋0⦌) (opObjEquiv.symm x')) =
      SSet.const (opObjEquiv.symm x)}
    {hrp' : SSet.const ((opFunctor.map p').app (op ⦋0⦌) (opObjEquiv.symm y')) =
      SSet.const (opObjEquiv.symm sy')}
    {hzp' : SSet.const ((opFunctor.map p').app (op ⦋0⦌) (opObjEquiv.symm x')) =
      SSet.const (opObjEquiv.symm sx')}
    {hrp : SSet.const ((opFunctor.map p).app (op ⦋0⦌) (opObjEquiv.symm y)) =
      SSet.const (opObjEquiv.symm sy)}
    {hzp : SSet.const ((opFunctor.map p).app (op ⦋0⦌) (opObjEquiv.symm x)) =
      SSet.const (opObjEquiv.symm sx)}
    {hrb : SSet.const ((opFunctor.map b).app (op ⦋0⦌) (opObjEquiv.symm sy')) =
      SSet.const (opObjEquiv.symm sy)}
    {hzb : SSet.const ((opFunctor.map b).app (op ⦋0⦌) (opObjEquiv.symm sx')) =
      SSet.const (opObjEquiv.symm sx)} :
    IsPullback
      (HigherToposTheory.rightMappingSpaceMap (opFunctor.map π)
          (opObjEquiv.symm x') (opObjEquiv.symm y') ≫
        (simplicialOvercategoryFiberCongr hrπ hzπ).hom)
      (HigherToposTheory.rightMappingSpaceMap (opFunctor.map p')
          (opObjEquiv.symm x') (opObjEquiv.symm y') ≫
        (simplicialOvercategoryFiberCongr hrp' hzp').hom)
      (HigherToposTheory.rightMappingSpaceMap (opFunctor.map p)
          (opObjEquiv.symm x) (opObjEquiv.symm y) ≫
        (simplicialOvercategoryFiberCongr hrp hzp).hom)
      (HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
          (opObjEquiv.symm sx') (opObjEquiv.symm sy') ≫
        (simplicialOvercategoryFiberCongr hrb hzb).hom) := by
  have hraw := isPullback_simplicialOvercategoryFiber_of_isPullback (isPullback_opFunctor pb)
    (SSet.const (opObjEquiv.symm y') : (Δ[0] : SSet.{u}) ⟶ _)
    (SSet.const (opObjEquiv.symm x') : (Δ[0] : SSet.{u}) ⟶ _)
  refine hraw.of_iso (Iso.refl _)
    (simplicialOvercategoryFiberCongr (by rw [opFunctor_const, hy]) (by rw [opFunctor_const, hx]))
    (simplicialOvercategoryFiberCongr (by rw [opFunctor_const, hsy']) (by rw [opFunctor_const, hsx']))
    (simplicialOvercategoryFiberCongr
      (by rw [opFunctor_const, opFunctor_const, hy, hsy])
      (by rw [opFunctor_const, opFunctor_const, hx, hsx])) ?_ ?_ ?_ ?_
  · apply simplicialOvercategoryFiber_hom_ext
    rw [Iso.refl_hom, Category.id_comp (HigherToposTheory.rightMappingSpaceMap _ _ _ ≫ _),
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialJoinBifunctor_map_id_id_comp]
  · apply simplicialOvercategoryFiber_hom_ext
    rw [Iso.refl_hom, Category.id_comp (HigherToposTheory.rightMappingSpaceMap _ _ _ ≫ _),
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialJoinBifunctor_map_id_id_comp]
  · apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_self_congr_hom,
      simplicialJoinBifunctor_map_id_id_comp]
  · apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_self_congr_hom,
      simplicialJoinBifunctor_map_id_id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Lifted section `σ' : R' ⟶ WC'` for base-change of the strict vertical comparison. -/
private theorem strictVerticalComparison_baseChange_lift
    {C E C' E' : SSet.{u}}
    (q : C ⟶ E) {b : E' ⟶ E} {πC : C' ⟶ C} {q' : C' ⟶ E'}
    (pbCRaw : IsPullback πC q' q b)
    {c tgt gd : C _⦋0⦌} {e1 : E _⦋0⦌}
    (u : Edge c tgt) (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c))
    {c' tgt' gd' : C' _⦋0⦌} {e1' : E' _⦋0⦌}
    (hc' : πC.app (op ⦋0⦌) c' = c) (hgd' : πC.app (op ⦋0⦌) gd' = gd)
    (hq'gd' : q'.app (op ⦋0⦌) gd' = e1') (hbe1' : b.app (op ⦋0⦌) e1' = e1)
    (u' : Edge c' tgt')
    (hu'snd : q'.app (op ⦋1⦌) u'.edge = E'.σ 0 (q'.app (op ⦋0⦌) c'))
    (hxE : SSet.const (opObjEquiv.symm gd) ≫ opFunctor.map q = SSet.const (opObjEquiv.symm e1))
    (τ : simplicialOvercategoryFiber
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm gd)) ⟶
      simplicialOvercategoryFiber
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm gd)))
    (hτ_sC : τ ≫ restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm gd)) = 𝟙 _)
    (hτ_fW : τ ≫ restrictionFiberSquareLeft (opFunctor.map q)
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm gd)) =
      restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) (opFunctor.map q)
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm gd)) ≫
        (simplicialOvercategoryFiberCongr (δ₁_opEdge_q q u hu) hxE).hom ≫
        (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
          (opEdge_comp_opFunctor_eq_σ q u hu).symm
          (SSet.const (opObjEquiv.symm gd) ≫ opFunctor.map q))
    (hfu'_fst : SSet.yonedaEquiv.symm (opEdge u').edge ≫ opFunctor.map πC =
      SSet.yonedaEquiv.symm (opEdge u).edge)
    (hxC'_fst : SSet.const (opObjEquiv.symm gd') ≫ opFunctor.map πC =
      SSet.const (opObjEquiv.symm gd)) :
    let e0' := q'.app (op ⦋0⦌) c'
    let fu : (Δ[1] : SSet.{u}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge u).edge
    let fu' : (Δ[1] : SSet.{u}) ⟶ C'.op := SSet.yonedaEquiv.symm (opEdge u').edge
    let xC : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (opObjEquiv.symm gd)
    let xC' : (Δ[0] : SSet.{u}) ⟶ C'.op := SSet.const (opObjEquiv.symm gd')
    let WC := simplicialOvercategoryFiber fu xC
    let WC' := simplicialOvercategoryFiber fu' xC'
    let R := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu) xC
    let R' := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu') xC'
    let B' := HigherToposTheory.rightMappingSpace (opObjEquiv.symm e1' : E'.op _⦋0⦌) (opObjEquiv.symm e0')
    let Y := HigherToposTheory.rightMappingSpace (opObjEquiv.symm gd : C.op _⦋0⦌) (opObjEquiv.symm c)
    let Y' := HigherToposTheory.rightMappingSpace (opObjEquiv.symm gd' : C'.op _⦋0⦌) (opObjEquiv.symm c')
    let πR : R' ⟶ R :=
      simplicialOvercategoryFiberChange (stdSimplex.δ (1 : Fin 2) ≫ fu') (𝟙 _)
          (opFunctor.map πC)
          (by rw [Category.id_comp, Category.assoc, hfu'_fst]) xC' ≫
        (simplicialOvercategoryFiberCongr rfl hxC'_fst).hom
    let pR' : R' ⟶ B' :=
      (simplicialOvercategoryFiberCongr (δ₁_opEdge u') rfl).hom ≫
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map q') _ _ ≫
        (simplicialOvercategoryFiberCongr
          (opConstEq q' (tgt_eq_of_degenerate q' u' hu'snd))
          (opConstEq q' hq'gd')).hom
    let tC : WC ⟶ Y :=
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u) xC
    let tC' : WC' ⟶ Y' :=
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u') xC'
    let πY : Y' ⟶ Y :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map πC)
          (opObjEquiv.symm gd') (opObjEquiv.symm c') ≫
        (simplicialOvercategoryFiberCongr (opConstEq πC hc') (opConstEq πC hgd')).hom
    let pY' : Y' ⟶ B' :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map q')
          (opObjEquiv.symm gd') (opObjEquiv.symm c') ≫
        (simplicialOvercategoryFiberCongr (opConstEq q' rfl) (opConstEq q' hq'gd')).hom
    ∃ σ' : R' ⟶ WC',
      σ' ≫ restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) fu' xC' = 𝟙 R' ∧
      (σ' ≫ tC') ≫ πY = πR ≫ (τ ≫ tC) ∧
      (σ' ≫ tC') ≫ pY' = pR' := by
  intro e0' fu fu' xC xC' WC WC' R R' B' Y Y' πR pR' tC tC' πY pY'
  let e0 := q.app (op ⦋0⦌) c
  let B := HigherToposTheory.rightMappingSpace (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)
  let xE : (Δ[0] : SSet.{u}) ⟶ E.op := xC ≫ opFunctor.map q
  let xE' : (Δ[0] : SSet.{u}) ⟶ E'.op := xC' ≫ opFunctor.map q'
  have hxE' : xE' = SSet.const (opObjEquiv.symm e1') := by
    dsimp only [xE', xC']; rw [opFunctor_const]; congr 2
  let WE := simplicialOvercategoryFiber (fu ≫ opFunctor.map q) xE
  let WE' := simplicialOvercategoryFiber (fu' ≫ opFunctor.map q') xE'
  let R_E := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu ≫ opFunctor.map q) xE
  let fW : WC ⟶ WE := restrictionFiberSquareLeft (opFunctor.map q) fu xC
  let fW' : WC' ⟶ WE' := restrictionFiberSquareLeft (opFunctor.map q') fu' xC'
  let sC : WC ⟶ R := restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) fu xC
  let f0 : R ⟶ R_E := restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) (opFunctor.map q) fu xC
  let hB_RE : R_E ≅ B := simplicialOvercategoryFiberCongr (δ₁_opEdge_q q u hu) hxE
  let dE : B ⟶ WE :=
    (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
      simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
        (opEdge_comp_opFunctor_eq_σ q u hu).symm xE
  let dE' : B' ⟶ WE' :=
    (simplicialOvercategoryFiberCongr rfl hxE'.symm).hom ≫
      simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
        (opEdge_comp_opFunctor_eq_σ q' u' hu'snd).symm xE'
  let πWC : WC' ⟶ WC :=
    simplicialOvercategoryFiberChange fu' (𝟙 _) (opFunctor.map πC)
        (by rw [Category.id_comp, hfu'_fst]) xC' ≫
      (simplicialOvercategoryFiberCongr rfl hxC'_fst).hom
  let pbC := isPullback_opFunctor pbCRaw
  let πB : B' ⟶ B :=
    HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
        (opObjEquiv.symm e1') (opObjEquiv.symm e0') ≫
      (simplicialOvercategoryFiberCongr
        (opConstEq b (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app pbCRaw.w (op ⦋0⦌)) c'
          exact h.symm.trans (congrArg (q.app (op ⦋0⦌)) hc')))
        (opConstEq b hbe1')).hom
  let πWE : WE' ⟶ WE :=
    simplicialOvercategoryFiberChange (fu' ≫ opFunctor.map q') (𝟙 _)
        (opFunctor.map b) (by rw [Category.id_comp, Category.assoc, ← pbC.w, ← Category.assoc,
          hfu'_fst]) xE' ≫
      (simplicialOvercategoryFiberCongr rfl (by
        dsimp only [xE', xE]; rw [Category.assoc, ← pbC.w, ← Category.assoc, hxC'_fst])).hom
  have hpbWC : IsPullback πWC fW' fW πWE := by
    have hraw := isPullback_simplicialOvercategoryFiber_of_isPullback pbC fu' xC'
    refine hraw.of_iso (Iso.refl _)
      (simplicialOvercategoryFiberCongr hfu'_fst hxC'_fst) (Iso.refl _)
      (simplicialOvercategoryFiberCongr
        (by rw [hfu'_fst])
        (by dsimp only [xE]; rw [hxC'_fst]))
      ?_ ?_ ?_ ?_
    · apply simplicialOvercategoryFiber_hom_ext
      rw [Iso.refl_hom, show 𝟙 WC' ≫ πWC = πWC from Category.id_comp πWC]
      dsimp only [πWC]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_self_change]
    · apply simplicialOvercategoryFiber_hom_ext
      rw [Iso.refl_hom, Iso.refl_hom, show _ ≫ 𝟙 WE' = _ from Category.comp_id _,
        show 𝟙 WC' ≫ fW' = fW' from Category.id_comp fW']
    · apply simplicialOvercategoryFiber_hom_ext
      dsimp only [fW, restrictionFiberSquareLeft]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_change,
        simplicialOvercategoryFiberHomEquiv_self_congr_hom]
    · apply simplicialOvercategoryFiber_hom_ext
      rw [Iso.refl_hom, show 𝟙 WE' ≫ πWE = πWE from Category.id_comp πWE]
      dsimp only [πWE]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change]
  have hdE_nat : dE' ≫ πWE = πB ≫ dE := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [dE', πWE, πB, dE]
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change,
      simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_self_congr_hom,
      simplicialOvercategoryFiberHomEquiv_comp_restrict,
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_rightMappingSpaceMap,
      simplicialJoinBifunctor_map_id_id, Category.id_comp, Category.assoc]
  have hπR_f0 : πR ≫ f0 ≫ hB_RE.hom = pR' ≫ πB := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [πR, f0, hB_RE, pR', πB, restrictionFiberSquareRight]
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change,
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_self_congr_hom,
      simplicialJoinBifunctor_map_id_id_comp, simplicialJoinBifunctor_map_id_id_comp,
      Category.assoc, Category.assoc, pbC.w]
  have hτ_fW' : τ ≫ fW = (f0 ≫ hB_RE.hom) ≫ dE := by
    calc τ ≫ fW = f0 ≫ hB_RE.hom ≫ dE := hτ_fW
      _ = (f0 ≫ hB_RE.hom) ≫ dE := (Category.assoc f0 hB_RE.hom dE).symm
  let σ' : R' ⟶ WC' :=
    hpbWC.lift (πR ≫ τ) (pR' ≫ dE') (by
      calc (πR ≫ τ) ≫ fW = πR ≫ (τ ≫ fW) := Category.assoc πR τ fW
        _ = πR ≫ (f0 ≫ hB_RE.hom) ≫ dE := congrArg (πR ≫ ·) hτ_fW'
        _ = (πR ≫ f0 ≫ hB_RE.hom) ≫ dE := (Category.assoc πR (f0 ≫ hB_RE.hom) dE).symm
        _ = (pR' ≫ πB) ≫ dE := congrArg (· ≫ dE) hπR_f0
        _ = pR' ≫ (πB ≫ dE) := Category.assoc pR' πB dE
        _ = pR' ≫ (dE' ≫ πWE) := congrArg (pR' ≫ ·) hdE_nat.symm
        _ = (pR' ≫ dE') ≫ πWE := (Category.assoc pR' dE' πWE).symm)
  let sC' : WC' ⟶ R' := restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) fu' xC'
  have hpbR : IsPullback πR pR' (f0 ≫ hB_RE.hom) πB := by
    have hraw := isPullback_simplicialOvercategoryFiber_of_isPullback pbC
      (stdSimplex.δ (1 : Fin 2) ≫ fu') xC'
    refine hraw.of_iso (Iso.refl _)
      (simplicialOvercategoryFiberCongr (by rw [Category.assoc, hfu'_fst]) hxC'_fst)
      (simplicialOvercategoryFiberCongr (δ₁_opEdge_q q' u' hu'snd) hxE')
      (simplicialOvercategoryFiberCongr
        (by
          calc (stdSimplex.δ (1 : Fin 2) ≫ fu') ≫ opFunctor.map πC ≫ opFunctor.map q
              = stdSimplex.δ (1 : Fin 2) ≫ (fu' ≫ opFunctor.map πC) ≫ opFunctor.map q := by
                simp only [Category.assoc]
            _ = stdSimplex.δ (1 : Fin 2) ≫ fu ≫ opFunctor.map q := by rw [hfu'_fst]
            _ = SSet.const (opObjEquiv.symm e0) := δ₁_opEdge_q q u hu)
        (by rw [hxC'_fst]; exact hxE))
      ?_ ?_ ?_ ?_
    · apply simplicialOvercategoryFiber_hom_ext
      rw [Iso.refl_hom, show 𝟙 R' ≫ πR = πR from Category.id_comp πR]
      dsimp only [πR]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_self_change]
    · apply simplicialOvercategoryFiber_hom_ext
      rw [Iso.refl_hom, show 𝟙 R' ≫ pR' = pR' from Category.id_comp pR']
      dsimp only [pR']
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
        simplicialOvercategoryFiberHomEquiv_self_congr_hom,
        simplicialJoinBifunctor_map_id_id_comp]
    · apply simplicialOvercategoryFiber_hom_ext
      dsimp only [f0, hB_RE, restrictionFiberSquareRight]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
        simplicialOvercategoryFiberHomEquiv_change,
        simplicialOvercategoryFiberHomEquiv_self_congr_hom]
    · apply simplicialOvercategoryFiber_hom_ext
      dsimp only [πB]
      rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
        simplicialOvercategoryFiberHomEquiv_self_congr_hom,
        simplicialJoinBifunctor_map_id_id_comp]
  have hσ'_sC' : σ' ≫ sC' = 𝟙 R' := by
    apply hpbR.hom_ext
    · have hsC_nat : sC' ≫ πR = πWC ≫ sC := by
        apply simplicialOvercategoryFiber_hom_ext
        dsimp only [sC', πR, πWC, sC, restrictionFiberSquareTop]
        rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
          simplicialOvercategoryFiberHomEquiv_change,
          simplicialOvercategoryFiberHomEquiv_self_restrict,
          simplicialOvercategoryFiberHomEquiv_restrict,
          simplicialOvercategoryFiberHomEquiv_congr_hom,
          simplicialOvercategoryFiberHomEquiv_self_change,
          simplicialJoinBifunctor_map_id_id_comp, simplicialJoinBifunctor_map_id_id_comp,
          Category.assoc]
      calc (σ' ≫ sC') ≫ πR = σ' ≫ (sC' ≫ πR) := Category.assoc _ _ _
        _ = σ' ≫ (πWC ≫ sC) := congrArg (σ' ≫ ·) hsC_nat
        _ = (σ' ≫ πWC) ≫ sC := (Category.assoc _ _ _).symm
        _ = (πR ≫ τ) ≫ sC := congrArg (· ≫ sC) (hpbWC.lift_fst _ _ _)
        _ = πR ≫ (τ ≫ sC) := Category.assoc πR τ sC
        _ = πR ≫ 𝟙 R := congrArg (πR ≫ ·) hτ_sC
        _ = 𝟙 R' ≫ πR := by rw [Category.comp_id, Category.id_comp]
    · have hsC_pR' : sC' ≫ pR' = fW' ≫
          simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
            (δ₁_opEdge_q q' u' hu'snd) xE' ≫
          (simplicialOvercategoryFiberCongr rfl hxE').hom := by
        apply simplicialOvercategoryFiber_hom_ext
        dsimp only [pR']
        rw [← Category.assoc sC' (simplicialOvercategoryFiberCongr (δ₁_opEdge u') rfl).hom]
        dsimp only [sC', fW', restrictionFiberSquareTop, restrictionFiberSquareLeft]
        rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
          simplicialOvercategoryFiberHomEquiv_congr_hom,
          simplicialOvercategoryFiberHomEquiv_self_restrict,
          simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
          simplicialOvercategoryFiberHomEquiv_restrict,
          simplicialOvercategoryFiberHomEquiv_self_change,
          simplicialJoinBifunctor_map_id_id_comp, Category.assoc]
      have hdE'_sE' : dE' ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
            (δ₁_opEdge_q q' u' hu'snd) xE' ≫
            (simplicialOvercategoryFiberCongr rfl hxE').hom = 𝟙 B' := by
        apply simplicialOvercategoryFiber_hom_ext
        rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
          simplicialOvercategoryFiberHomEquiv_restrict,
          show dE' = (simplicialOvercategoryFiberCongr rfl hxE'.symm).hom ≫
            simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
              (opEdge_comp_opFunctor_eq_σ q' u' hu'snd).symm xE' from rfl,
          simplicialOvercategoryFiberHomEquiv_restrict,
          simplicialOvercategoryFiberHomEquiv_self_congr_hom]
        rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
            stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      calc (σ' ≫ sC') ≫ pR' = σ' ≫ (sC' ≫ pR') := Category.assoc _ _ _
        _ = σ' ≫ fW' ≫
              (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
                (δ₁_opEdge_q q' u' hu'snd) xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
            congrArg (σ' ≫ ·) hsC_pR'
        _ = (σ' ≫ fW') ≫
              (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
                (δ₁_opEdge_q q' u' hu'snd) xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
            (Category.assoc _ _ _).symm
        _ = (pR' ≫ dE') ≫
              (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
                (δ₁_opEdge_q q' u' hu'snd) xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
            congrArg (· ≫ _) (hpbWC.lift_snd _ _ _)
        _ = pR' ≫ (dE' ≫
              simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
                (δ₁_opEdge_q q' u' hu'snd) xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
            Category.assoc pR' dE' _
        _ = 𝟙 R' ≫ pR' := by rw [hdE'_sE', Category.comp_id, Category.id_comp]
  have hσ'_top : (σ' ≫ tC') ≫ πY = πR ≫ (τ ≫ tC) := by
    have htC_nat : tC' ≫ πY = πWC ≫ tC := by
      apply simplicialOvercategoryFiber_hom_ext
      dsimp only [tC', πY, πWC, tC]
      rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
        simplicialOvercategoryFiberHomEquiv_self_restrict,
        simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialJoinBifunctor_map_id_id_comp, Category.assoc]
    calc (σ' ≫ tC') ≫ πY = σ' ≫ (tC' ≫ πY) := Category.assoc σ' tC' πY
      _ = σ' ≫ (πWC ≫ tC) := congrArg (σ' ≫ ·) htC_nat
      _ = (σ' ≫ πWC) ≫ tC := (Category.assoc σ' πWC tC).symm
      _ = (πR ≫ τ) ≫ tC := congrArg (· ≫ tC) (hpbWC.lift_fst _ _ _)
      _ = πR ≫ (τ ≫ tC) := Category.assoc πR τ tC
  have hσ'_bot : (σ' ≫ tC') ≫ pY' = pR' := by
    have htC_pY' : tC' ≫ pY' = fW' ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
          (δ₀_opEdge_q q' u') xE' ≫
        (simplicialOvercategoryFiberCongr rfl hxE').hom := by
      apply simplicialOvercategoryFiber_hom_ext
      dsimp only [tC', pY', fW', restrictionFiberSquareLeft]
      rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
        simplicialOvercategoryFiberHomEquiv_self_restrict,
        simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_self_change,
        simplicialJoinBifunctor_map_id_id_comp, Category.assoc]
    have hdE'_tE' : dE' ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
          (δ₀_opEdge_q q' u') xE' ≫
          (simplicialOvercategoryFiberCongr rfl hxE').hom = 𝟙 B' := by
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
        simplicialOvercategoryFiberHomEquiv_restrict,
        show dE' = (simplicialOvercategoryFiberCongr rfl hxE'.symm).hom ≫
          simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
            (opEdge_comp_opFunctor_eq_σ q' u' hu'snd).symm xE' from rfl,
        simplicialOvercategoryFiberHomEquiv_restrict,
        simplicialOvercategoryFiberHomEquiv_self_congr_hom]
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
          stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    calc (σ' ≫ tC') ≫ pY' = σ' ≫ (tC' ≫ pY') := Category.assoc σ' tC' pY'
      _ = σ' ≫ fW' ≫
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q' u') xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
          congrArg (σ' ≫ ·) htC_pY'
      _ = (σ' ≫ fW') ≫
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q' u') xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
          (Category.assoc _ _ _).symm
      _ = (pR' ≫ dE') ≫
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q' u') xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
          congrArg (· ≫ _) (hpbWC.lift_snd _ _ _)
      _ = pR' ≫ (dE' ≫
            simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q' u') xE' ≫ (simplicialOvercategoryFiberCongr rfl hxE').hom) :=
          Category.assoc pR' dE' _
      _ = pR' := by rw [hdE'_tE', Category.comp_id]
  exact ⟨σ', hσ'_sC', hσ'_top, hσ'_bot⟩

private theorem app_comp_zero {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (x : X _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = h.app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x

/-- Base-change stability for the strict vertical comparison map constructed from a section `τ`. -/
private theorem strictVerticalComparison_baseChange
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) [InnerFibration q] [InnerFibration p]
    (G : D ⟶ C) (hGq : G ≫ q = p)
    (c : C _⦋0⦌) (d d' : D _⦋0⦌) (u : Edge c (G.app (op ⦋0⦌) d))
    (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c))
    (hxE : SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d')) ≫ opFunctor.map q =
      SSet.const (opObjEquiv.symm (p.app (op ⦋0⦌) d')))
    (τ : simplicialOvercategoryFiber
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) ⟶
      simplicialOvercategoryFiber
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))))
    (hτ_sC : τ ≫ restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) = 𝟙 _)
    (hτ_fW : τ ≫ restrictionFiberSquareLeft (opFunctor.map q)
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) =
      restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) (opFunctor.map q)
        (SSet.yonedaEquiv.symm (opEdge u).edge)
        (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))) ≫
        (simplicialOvercategoryFiberCongr (δ₁_opEdge_q q u hu) hxE).hom ≫
        (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1))
          (opEdge_comp_opFunctor_eq_σ q u hu).symm
          (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d')) ≫ opFunctor.map q)) :
    let e0 := q.app (op ⦋0⦌) c
    let e1 := p.app (op ⦋0⦌) d'
    let B := HigherToposTheory.rightMappingSpace (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)
    let X := HigherToposTheory.rightMappingSpace (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)
    let Y := HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌) (opObjEquiv.symm c)
    let pX : X ⟶ B :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
        (simplicialOvercategoryFiberCongr
          (opConstEq p (p_d_eq_of_degenerate hGq u hu)) (opConstEq p rfl)).hom
    let pY : Y ⟶ B :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map q)
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c) ≫
        (simplicialOvercategoryFiberCongr (opConstEq q rfl)
          (opConstEq q (app_comp_zero hGq d'))).hom
    let ψ : X ⟶ Y :=
      (HigherToposTheory.rightMappingSpaceMap (opFunctor.map G)
            (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
          (simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom) ≫
        τ ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u)
          (SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d')))
    ∀ {C' D' E' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory] [E'.Quasicategory]
      {b : E' ⟶ E} {πC : C' ⟶ C} {q' : C' ⟶ E'} {πD : D' ⟶ D} {p' : D' ⟶ E'}
      (_ : IsPullback πC q' q b) (_ : IsPullback πD p' p b)
      (c' : C' _⦋0⦌) (d'0 d'1 : D' _⦋0⦌)
      (hc' : πC.app (op ⦋0⦌) c' = c)
      (hd'0 : πD.app (op ⦋0⦌) d'0 = d)
      (hd'1 : πD.app (op ⦋0⦌) d'1 = d')
      (G' : D' ⟶ C') (hG'fst : G' ≫ πC = πD ≫ G) (hG'snd : G' ≫ q' = p')
      (u' : Edge c' (G'.app (op ⦋0⦌) d'0))
      (_ : πC.app (op ⦋1⦌) u'.edge = u.edge)
      (hu'snd : q'.app (op ⦋1⦌) u'.edge = E'.σ 0 (q'.app (op ⦋0⦌) c')),
      let e0' := q'.app (op ⦋0⦌) c'
      let e1' := p'.app (op ⦋0⦌) d'1
      let B' := HigherToposTheory.rightMappingSpace
        (opObjEquiv.symm e1' : E'.op _⦋0⦌) (opObjEquiv.symm e0')
      let X' := HigherToposTheory.rightMappingSpace
        (opObjEquiv.symm d'1 : D'.op _⦋0⦌) (opObjEquiv.symm d'0)
      let Y' := HigherToposTheory.rightMappingSpace
        (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1) : C'.op _⦋0⦌) (opObjEquiv.symm c')
      let pX' : X' ⟶ B' :=
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map p')
            (opObjEquiv.symm d'1) (opObjEquiv.symm d'0) ≫
          (simplicialOvercategoryFiberCongr
            (opConstEq p' (p_d_eq_of_degenerate hG'snd u' hu'snd)) (opConstEq p' rfl)).hom
      let pY' : Y' ⟶ B' :=
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map q')
            (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1)) (opObjEquiv.symm c') ≫
          (simplicialOvercategoryFiberCongr (opConstEq q' rfl)
            (opConstEq q' (app_comp_zero hG'snd d'1))).hom
      let πX : X' ⟶ X :=
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map πD)
            (opObjEquiv.symm d'1) (opObjEquiv.symm d'0) ≫
          (simplicialOvercategoryFiberCongr (opConstEq πD hd'0) (opConstEq πD hd'1)).hom
      let πY : Y' ⟶ Y :=
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map πC)
            (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1)) (opObjEquiv.symm c') ≫
          (simplicialOvercategoryFiberCongr (opConstEq πC hc')
            (opConstEq πC ((app_comp_zero hG'fst d'1).trans
              (congrArg (G.app (op ⦋0⦌)) hd'1)))).hom
      let πB : B' ⟶ B :=
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
            (opObjEquiv.symm e1') (opObjEquiv.symm e0') ≫
          (simplicialOvercategoryFiberCongr
            (opConstEq b (by
              have h := ConcreteCategory.congr_hom
                (NatTrans.congr_app ‹IsPullback πC q' q b›.w (op ⦋0⦌)) c'
              exact h.symm.trans (congrArg (q.app (op ⦋0⦌)) hc')))
            (opConstEq b (by
              have h := ConcreteCategory.congr_hom
                (NatTrans.congr_app ‹IsPullback πD p' p b›.w (op ⦋0⦌)) d'1
              exact h.symm.trans (congrArg (p.app (op ⦋0⦌)) hd'1)))).hom
      ∃ ψ' : X' ⟶ Y',
        ψ' ≫ pY' = pX' ∧ ψ' ≫ πY = πX ≫ ψ ∧
        IsPullback πX pX' pX πB ∧ IsPullback πY pY' pY πB ∧
        toKanHomotopyCategory.map ψ' ≫
            toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom =
          toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom ≫
            toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'1 u') := by
  intro e0 e1 B X Y pX pY ψ C' D' E' _ _ _ b πC q' πD p' pbCRaw pbDRaw c' d'0 d'1 hc' hd'0 hd'1
    G' hG'fst hG'snd u' hu'fst hu'snd e0' e1' B' X' Y' pX' pY' πX πY πB
  have hpbX : IsPullback πX pX' pX πB :=
    isPullback_opRightMappingSpace_of_isPullback pbDRaw d'1 d'0 hd'1 hd'0 rfl
      (p_d_eq_of_degenerate hG'snd u' hu'snd) rfl (p_d_eq_of_degenerate hGq u hu)
  have hpbY : IsPullback πY pY' pY πB :=
    isPullback_opRightMappingSpace_of_isPullback pbCRaw (G'.app (op ⦋0⦌) d'1) c'
      ((app_comp_zero hG'fst d'1).trans (congrArg (G.app (op ⦋0⦌)) hd'1)) hc'
      (app_comp_zero hG'snd d'1) rfl (app_comp_zero hGq d') rfl
  let fu : (Δ[1] : SSet.{u}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge u).edge
  let xC : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))
  let WC := simplicialOvercategoryFiber fu xC
  let R := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu) xC
  let gX : X ⟶ R :=
    HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
      (simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom
  let tC : WC ⟶ Y :=
    simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u) xC
  let fu' : (Δ[1] : SSet.{u}) ⟶ C'.op := SSet.yonedaEquiv.symm (opEdge u').edge
  have hfu'_fst : fu' ≫ opFunctor.map πC = fu := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg opObjEquiv.symm hu'fst
  let xC' : (Δ[0] : SSet.{u}) ⟶ C'.op := SSet.const (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1))
  have hgd' : πC.app (op ⦋0⦌) (G'.app (op ⦋0⦌) d'1) = G.app (op ⦋0⦌) d' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG'fst (op ⦋0⦌)) d'1).trans
      (congrArg (G.app (op ⦋0⦌)) hd'1)
  have hq'gd' : q'.app (op ⦋0⦌) (G'.app (op ⦋0⦌) d'1) = e1' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hG'snd (op ⦋0⦌)) d'1
  have hbe1' : b.app (op ⦋0⦌) e1' = e1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app pbDRaw.w (op ⦋0⦌)) d'1
    exact h.symm.trans (congrArg (p.app (op ⦋0⦌)) hd'1)
  have hxC'_fst : xC' ≫ opFunctor.map πC = xC := by
    dsimp only [xC', xC]; rw [opFunctor_const]; congr 2
  let WC' := simplicialOvercategoryFiber fu' xC'
  let R' := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu') xC'
  let πR : R' ⟶ R :=
    simplicialOvercategoryFiberChange (stdSimplex.δ (1 : Fin 2) ≫ fu') (𝟙 _)
        (opFunctor.map πC)
        (by rw [Category.id_comp, Category.assoc, hfu'_fst]) xC' ≫
      (simplicialOvercategoryFiberCongr rfl hxC'_fst).hom
  let pR' : R' ⟶ B' :=
    (simplicialOvercategoryFiberCongr (δ₁_opEdge u') rfl).hom ≫
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map q') _ _ ≫
      (simplicialOvercategoryFiberCongr
        (opConstEq q' (tgt_eq_of_degenerate q' u' hu'snd))
        (opConstEq q' hq'gd')).hom
  obtain ⟨σ', hσ'_sC', hσ'_top, hσ'_bot⟩ :=
    strictVerticalComparison_baseChange_lift q pbCRaw u hu hc' hgd' hq'gd' hbe1'
      u' hu'snd hxE τ hτ_sC hτ_fW hfu'_fst hxC'_fst
  let gX' : X' ⟶ R' :=
    HigherToposTheory.rightMappingSpaceMap (opFunctor.map G') (opObjEquiv.symm d'1) (opObjEquiv.symm d'0) ≫
      (simplicialOvercategoryFiberCongr (δ₁_opEdge u').symm rfl).hom
  let tC' : WC' ⟶ Y' := simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u') xC'
  set_option backward.isDefEq.respectTransparency false in
  have hgX_nat : gX' ≫ πR = πX ≫ gX := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [gX', πR, πX, gX]
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialJoinBifunctor_map_id_id_comp, Category.assoc, Category.assoc,
      ← opFunctor.map_comp, ← opFunctor.map_comp, hG'fst]
  set_option backward.isDefEq.respectTransparency false in
  have hgX'_pR' : gX' ≫ pR' = pX' := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [pR']
    rw [← Category.assoc gX' (simplicialOvercategoryFiberCongr (δ₁_opEdge u') rfl).hom]
    dsimp only [gX', pX']
    rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      Category.assoc, ← opFunctor.map_comp, hG'snd]
  let ψ' : X' ⟶ Y' := gX' ≫ σ' ≫ tC'
  have hψ'Bot : ψ' ≫ pY' = pX' := by
    calc (gX' ≫ σ' ≫ tC') ≫ pY' = gX' ≫ ((σ' ≫ tC') ≫ pY') := Category.assoc gX' (σ' ≫ tC') pY'
      _ = gX' ≫ pR' := congrArg (gX' ≫ ·) hσ'_bot
      _ = pX' := hgX'_pR'
  have hψ'Top : ψ' ≫ πY = πX ≫ ψ := by
    calc (gX' ≫ σ' ≫ tC') ≫ πY = gX' ≫ ((σ' ≫ tC') ≫ πY) := Category.assoc gX' (σ' ≫ tC') πY
      _ = gX' ≫ (πR ≫ (τ ≫ tC)) := congrArg (gX' ≫ ·) hσ'_top
      _ = (gX' ≫ πR) ≫ (τ ≫ tC) := (Category.assoc gX' πR (τ ≫ tC)).symm
      _ = (πX ≫ gX) ≫ (τ ≫ tC) := congrArg (· ≫ τ ≫ tC) hgX_nat
      _ = πX ≫ ψ := Category.assoc πX gX (τ ≫ tC)
  have hψ'_kan : toKanHomotopyCategory.map ψ' ≫
        toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom =
      toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom ≫
        toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'1 u') :=
    toKanHomotopyCategory_map_section_comp_target G' c' d'0 d'1 u' σ' hσ'_sC'
  exact ⟨ψ', hψ'Bot, hψ'Top, hpbX, hpbY, hψ'_kan⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given `q : C ⟶ E`, `p : D ⟶ E` inner fibrations, `G : D ⟶ C` with `G ≫ q = p`, and a
vertical edge `u : c ⟶ G(d)` over `q(c)`, there exists a map
`ψ : Hom^R_{D^op}(d'^op, d^op) ⟶ Hom^R_{C^op}(G(d')^op, c^op)` (in the Book model)
that:
1. commutes strictly over `Hom^R_{E^op}(p(d')^op, q(c)^op)`;
2. coincides in `KanHomotopyCategory` with `UniversalMappingMap G c d d' u`;
3. pulls back strictly along ANY pullback squares along `b : E' ⟶ E` to a map with the same
   property for the base-changed diagram. -/
private theorem exists_strictVerticalComparison
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) [InnerFibration q] [InnerFibration p]
    (G : D ⟶ C) (hGq : G ≫ q = p)
    (c : C _⦋0⦌) (d d' : D _⦋0⦌) (u : Edge c (G.app (op ⦋0⦌) d))
    (hu : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c)) :
    let e0 := q.app (op ⦋0⦌) c
    let e1 := p.app (op ⦋0⦌) d'
    let B := HigherToposTheory.rightMappingSpace (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)
    let X := HigherToposTheory.rightMappingSpace (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)
    let Y := HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌) (opObjEquiv.symm c)
    let pX : X ⟶ B :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
        (simplicialOvercategoryFiberCongr
          (opConstEq p (p_d_eq_of_degenerate hGq u hu)) rfl).hom
    let pY : Y ⟶ B :=
      HigherToposTheory.rightMappingSpaceMap (opFunctor.map q)
          (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c) ≫
        (simplicialOvercategoryFiberCongr rfl
          (opConstEq q (by
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app hGq (op ⦋0⦌)) d'
            exact h))).hom
    ∃ ψ : X ⟶ Y, ψ ≫ pY = pX ∧
      toKanHomotopyCategory.map ψ ≫
          toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom =
        toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom ≫
          toKanHomotopyCategory.map (UniversalMappingMap G c d d' u) ∧
      ∀ {C' D' E' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory] [E'.Quasicategory]
        {b : E' ⟶ E} {πC : C' ⟶ C} {q' : C' ⟶ E'} {πD : D' ⟶ D} {p' : D' ⟶ E'}
        (_ : IsPullback πC q' q b) (_ : IsPullback πD p' p b)
        (c' : C' _⦋0⦌) (d'0 d'1 : D' _⦋0⦌)
        (hc' : πC.app (op ⦋0⦌) c' = c)
        (hd'0 : πD.app (op ⦋0⦌) d'0 = d)
        (hd'1 : πD.app (op ⦋0⦌) d'1 = d')
        (G' : D' ⟶ C')
        (hG'fst : G' ≫ πC = πD ≫ G)
        (hG'snd : G' ≫ q' = p')
        (u' : Edge c' (G'.app (op ⦋0⦌) d'0))
        (_ : πC.app (op ⦋1⦌) u'.edge = u.edge)
        (hu'snd : q'.app (op ⦋1⦌) u'.edge = E'.σ 0 (q'.app (op ⦋0⦌) c')),
        let e0' := q'.app (op ⦋0⦌) c'
        let e1' := p'.app (op ⦋0⦌) d'1
        let B' := HigherToposTheory.rightMappingSpace
          (opObjEquiv.symm e1' : E'.op _⦋0⦌) (opObjEquiv.symm e0')
        let X' := HigherToposTheory.rightMappingSpace
          (opObjEquiv.symm d'1 : D'.op _⦋0⦌) (opObjEquiv.symm d'0)
        let Y' := HigherToposTheory.rightMappingSpace
          (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1) : C'.op _⦋0⦌) (opObjEquiv.symm c')
        let pX' : X' ⟶ B' :=
          HigherToposTheory.rightMappingSpaceMap (opFunctor.map p')
              (opObjEquiv.symm d'1) (opObjEquiv.symm d'0) ≫
            (simplicialOvercategoryFiberCongr
              (opConstEq p' (p_d_eq_of_degenerate hG'snd u' hu'snd)) (opConstEq p' rfl)).hom
        let pY' : Y' ⟶ B' :=
          HigherToposTheory.rightMappingSpaceMap (opFunctor.map q')
              (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1)) (opObjEquiv.symm c') ≫
            (simplicialOvercategoryFiberCongr (opConstEq q' rfl)
              (opConstEq q' (app_comp_zero hG'snd d'1))).hom
        let πX : X' ⟶ X :=
          HigherToposTheory.rightMappingSpaceMap (opFunctor.map πD)
              (opObjEquiv.symm d'1) (opObjEquiv.symm d'0) ≫
            (simplicialOvercategoryFiberCongr (opConstEq πD hd'0) (opConstEq πD hd'1)).hom
        let πY : Y' ⟶ Y :=
          HigherToposTheory.rightMappingSpaceMap (opFunctor.map πC)
              (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1)) (opObjEquiv.symm c') ≫
            (simplicialOvercategoryFiberCongr (opConstEq πC hc')
              (opConstEq πC ((app_comp_zero hG'fst d'1).trans
                (congrArg (G.app (op ⦋0⦌)) hd'1)))).hom
        let πB : B' ⟶ B :=
          HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
              (opObjEquiv.symm e1') (opObjEquiv.symm e0') ≫
            (simplicialOvercategoryFiberCongr
              (opConstEq b (by
                have h := ConcreteCategory.congr_hom
                  (NatTrans.congr_app ‹IsPullback πC q' q b›.w (op ⦋0⦌)) c'
                exact h.symm.trans (congrArg (q.app (op ⦋0⦌)) hc')))
              (opConstEq b (by
                have h := ConcreteCategory.congr_hom
                  (NatTrans.congr_app ‹IsPullback πD p' p b›.w (op ⦋0⦌)) d'1
                exact h.symm.trans (congrArg (p.app (op ⦋0⦌)) hd'1)))).hom
        ∃ ψ' : X' ⟶ Y',
          ψ' ≫ pY' = pX' ∧ ψ' ≫ πY = πX ≫ ψ ∧
          IsPullback πX pX' pX πB ∧ IsPullback πY pY' pY πB ∧
          toKanHomotopyCategory.map ψ' ≫
              toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom =
            toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom ≫
              toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'1 u') := by
  intro e0 e1 B X Y pX pY
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : InnerFibration (opFunctor.map q) := innerFibration_op q
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  let fu : (Δ[1] : SSet.{u}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge u).edge
  let xC : (Δ[0] : SSet.{u}) ⟶ C.op := SSet.const (opObjEquiv.symm (G.app (op ⦋0⦌) d'))
  let xE : (Δ[0] : SSet.{u}) ⟶ E.op := xC ≫ opFunctor.map q
  have hxE : xE = SSet.const (opObjEquiv.symm e1) := by
    dsimp only [xE, xC, e1]; rw [opFunctor_const]; congr 2
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGq (op ⦋0⦌)) d'
  let yE : (Δ[0] : SSet.{u}) ⟶ E.op := SSet.const (opObjEquiv.symm e0)
  have hfuq : fu ≫ opFunctor.map q = stdSimplex.σ (0 : Fin 1) ≫ yE :=
    opEdge_comp_opFunctor_eq_σ q u hu
  let WC := simplicialOvercategoryFiber fu xC
  let WE := simplicialOvercategoryFiber (fu ≫ opFunctor.map q) xE
  let R := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu) xC
  let R_E := simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ fu ≫ opFunctor.map q) xE
  let fW : WC ⟶ WE := restrictionFiberSquareLeft (opFunctor.map q) fu xC
  let sC : WC ⟶ R := restrictionFiberSquareTop (stdSimplex.δ (1 : Fin 2)) fu xC
  let f0 : R ⟶ R_E := restrictionFiberSquareRight (stdSimplex.δ (1 : Fin 2)) (opFunctor.map q) fu xC
  let sE : WE ⟶ R_E := restrictionFiberSquareBottom (stdSimplex.δ (1 : Fin 2)) (opFunctor.map q) fu xC
  let hB_RE : R_E ≅ B :=
    simplicialOvercategoryFiberCongr (δ₁_opEdge_q q u hu) hxE
  let dE : B ⟶ WE :=
    (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
      simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1)) hfuq.symm xE
  have hdE_sE : dE ≫ sE ≫ hB_RE.hom = 𝟙 B := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_restrict,
      show dE = (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1)) hfuq.symm xE from rfl,
      simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberCongr rfl hxE.symm).hom,
      simplicialOvercategoryFiberHomEquiv_congr_hom]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hdE_tE : dE ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
      (δ₀_opEdge_q q u) xE ≫ (simplicialOvercategoryFiberCongr rfl hxE).hom = 𝟙 B := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_restrict,
      show dE = (simplicialOvercategoryFiberCongr rfl hxE.symm).hom ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.σ (0 : Fin 1)) hfuq.symm xE from rfl,
      simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberCongr rfl hxE.symm).hom,
      simplicialOvercategoryFiberHomEquiv_congr_hom]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  -- Pull back `fW : WC ⟶ WE` along `dE : B ⟶ WE` to get `N`.
  let N := pullback fW dE
  let iN : N ⟶ WC := pullback.fst fW dE
  let πN : N ⟶ B := pullback.snd fW dE
  let sN : N ⟶ R := iN ≫ sC
  let gap : WC ⟶ pullback f0 sE :=
    pullback.lift sC fW (restrictionFiberSquare_commSq (stdSimplex.δ (1 : Fin 2))
      (opFunctor.map q) fu xC).w
  have hGap : trivialKanFibrations gap :=
    trivialKanFibrations_restrictionFiberSquare_gap
      (trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
        (stdSimplex.δ (1 : Fin 2)) isLeftAnodyne_stdSimplex_δ_one fu (opFunctor.map q)) xC
  let jR : R ⟶ pullback f0 sE :=
    pullback.lift (𝟙 R) (f0 ≫ hB_RE.hom ≫ dE) (by
      rw [Category.id_comp]
      apply (cancel_mono hB_RE.hom).1
      rw [Category.assoc, Category.assoc, Category.assoc, hdE_sE, Category.comp_id])
  have hπN : πN = sN ≫ f0 ≫ hB_RE.hom := by
    have hsq := (restrictionFiberSquare_commSq (stdSimplex.δ (1 : Fin 2))
      (opFunctor.map q) fu xC).w
    calc πN = πN ≫ (dE ≫ sE ≫ hB_RE.hom) := by rw [hdE_sE, Category.comp_id]
      _ = (πN ≫ dE) ≫ sE ≫ hB_RE.hom := by simp only [Category.assoc]
      _ = (iN ≫ fW) ≫ sE ≫ hB_RE.hom := by rw [← pullback.condition]
      _ = iN ≫ (fW ≫ sE) ≫ hB_RE.hom := by simp only [Category.assoc]
      _ = iN ≫ (sC ≫ f0) ≫ hB_RE.hom := by rw [← hsq]
      _ = sN ≫ f0 ≫ hB_RE.hom := by simp only [sN, Category.assoc]
  have hpbN : IsPullback iN sN gap jR := by
    have hw : iN ≫ gap = sN ≫ jR := by
      apply pullback.hom_ext
      · simp [gap, jR, sN]
      · simp only [Category.assoc, gap, jR, pullback.lift_snd]
        calc iN ≫ fW = πN ≫ dE := pullback.condition
          _ = (sN ≫ f0 ≫ hB_RE.hom) ≫ dE := congrArg (· ≫ dE) hπN
          _ = sN ≫ f0 ≫ hB_RE.hom ≫ dE := by simp only [Category.assoc]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk iN sN hw) fun s ↦ ?_)
    have h1 : s.fst ≫ sC = s.snd := by
      simpa [gap, jR] using s.condition =≫ pullback.fst f0 sE
    have h2 : s.fst ≫ fW = (s.snd ≫ f0 ≫ hB_RE.hom) ≫ dE := by
      simpa [gap, jR, Category.assoc] using s.condition =≫ pullback.snd f0 sE
    refine ⟨pullback.lift s.fst (s.snd ≫ f0 ≫ hB_RE.hom) h2, by simp [iN], by simp [sN, iN, h1],
      fun {m} hm1 hm2 ↦ ?_⟩
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd, N] at m hm1 hm2 ⊢
    apply pullback.hom_ext
    · simpa [iN] using hm1
    · rw [pullback.lift_snd]
      change m ≫ πN = s.snd ≫ f0 ≫ hB_RE.hom
      rw [hπN, ← Category.assoc, hm2]
  have hsN : trivialKanFibrations sN := trivialKanFibrations.of_isPullback hpbN hGap
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations hsN
  let gX : X ⟶ R :=
    HigherToposTheory.rightMappingSpaceMap (opFunctor.map G) (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
      (simplicialOvercategoryFiberCongr (δ₁_opEdge u).symm rfl).hom
  let tC : WC ⟶ Y :=
    simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (δ₀_opEdge u) xC
  let ψ : X ⟶ Y := gX ≫ (σ ≫ iN) ≫ tC
  have hσπ : σ ≫ πN = f0 ≫ hB_RE.hom := by
    rw [hπN, ← Category.assoc, hσ, Category.id_comp]
  have htC_pY : tC ≫ pY = fW ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
      (δ₀_opEdge_q q u) xE ≫ (simplicialOvercategoryFiberCongr rfl hxE).hom := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [pY, tC, fW, restrictionFiberSquareLeft]
    rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_self_restrict,
      simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_self_change,
      simplicialJoinBifunctor_map_id_id_comp, Category.assoc]
  have hgX_f0 : gX ≫ f0 ≫ hB_RE.hom = pX := by
    apply simplicialOvercategoryFiber_hom_ext
    dsimp only [gX, f0, hB_RE, pX, restrictionFiberSquareRight]
    rw [simplicialOvercategoryFiberHomEquiv_comp_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialOvercategoryFiberHomEquiv_rightMappingSpaceMap_congr,
      simplicialJoinBifunctor_map_id_id_comp, Category.assoc,
      ← opFunctor.map_comp, hGq]
  have hψ_over : ψ ≫ pY = pX := by
    calc ψ ≫ pY
        = gX ≫ (σ ≫ iN) ≫ (tC ≫ pY) := by
          dsimp only [ψ]
          rw [Category.assoc gX ((σ ≫ iN) ≫ tC) pY, Category.assoc (σ ≫ iN) tC pY]
      _ = gX ≫ σ ≫ (iN ≫ fW) ≫
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q u) xE ≫ (simplicialOvercategoryFiberCongr rfl hxE).hom) := by
          rw [htC_pY, Category.assoc σ iN, Category.assoc iN fW]
      _ = gX ≫ σ ≫ (πN ≫ dE) ≫
            (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q u) xE ≫ (simplicialOvercategoryFiberCongr rfl hxE).hom) := by
          rw [show iN ≫ fW = πN ≫ dE from pullback.condition]
      _ = gX ≫ (σ ≫ πN) ≫ (dE ≫
            simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
              (δ₀_opEdge_q q u) xE ≫ (simplicialOvercategoryFiberCongr rfl hxE).hom) := by
          rw [Category.assoc πN dE, ← Category.assoc σ πN]
      _ = gX ≫ (f0 ≫ hB_RE.hom) ≫ 𝟙 B := by rw [hσπ, hdE_tE]
      _ = pX := by rw [Category.comp_id, hgX_f0]
  have hψ_kan : toKanHomotopyCategory.map ψ ≫
        toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom =
      toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom ≫
        toKanHomotopyCategory.map (UniversalMappingMap G c d d' u) :=
    toKanHomotopyCategory_map_section_comp_target G c d d' u (σ ≫ iN) (by
      rw [Category.assoc]; exact hσ)
  have hτ_sC : (σ ≫ iN) ≫ sC = 𝟙 R := by
    rw [Category.assoc]; exact hσ
  have hτ_fW : (σ ≫ iN) ≫ fW = f0 ≫ hB_RE.hom ≫ dE := by
    calc (σ ≫ iN) ≫ fW = σ ≫ (iN ≫ fW) := Category.assoc σ iN fW
      _ = σ ≫ (πN ≫ dE) := congrArg (σ ≫ ·) pullback.condition
      _ = (σ ≫ πN) ≫ dE := (Category.assoc σ πN dE).symm
      _ = (f0 ≫ hB_RE.hom) ≫ dE := congrArg (· ≫ dE) hσπ
      _ = f0 ≫ hB_RE.hom ≫ dE := Category.assoc f0 hB_RE.hom dE
  exact ⟨ψ, hψ_over, hψ_kan,
    strictVerticalComparison_baseChange q p G hGq c d d' u hu hxE (σ ≫ iN) hτ_sC hτ_fW⟩

/-! ### Section 4: Naturality square for `UniversalMappingMap` and postcomposition -/

private theorem universalMappingMap_postcompose_square {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (c : C _⦋0⦌) (d d₀ d₁ : D _⦋0⦌)
    (u : Edge c (G.app (op ⦋0⦌) d)) (e : Edge d₀ d₁) :
    let postD := homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex D d)
      (homotopyEnrichmentEdge e)
    let postC := homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C c)
      (homotopyEnrichmentEdge (e.map G))
    let M (z : D _⦋0⦌) :=
      homotopyHomMap G (x := d) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) z))
    postD ≫ M d₁ = M d₀ ≫ postC := by
  intro postD postC M
  let H := SimplicialGeometricHomotopyCategory.{u}
  let postC_gd := homotopyHomPostcompose
    (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) d))
    (homotopyEnrichmentEdge (e.map G))
  have hnat_G : postD ≫ homotopyHomMap G (x := d) (y := d₁) rfl rfl =
      homotopyHomMap G (x := d) (y := d₀) rfl rfl ≫ postC_gd := by
    dsimp only [postD, postC_gd]
    rw [homotopyHomMap_normalize, homotopyHomMap_normalize]
    have h1 := normalizedHomPostcompose_naturality (SimplicialMap.homotopyEnrichedFunctor G)
      (a := SimplicialMap.homotopyEnrichmentVertex D d)
      (b := SimplicialMap.homotopyEnrichmentVertex D d₀)
      (c := SimplicialMap.homotopyEnrichmentVertex D d₁)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso G d)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso G d₀)
      (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso G d₁)
      (homotopyEnrichmentEdge e)
    have hedge : (homotopyEnrichmentEdge e ≫
        (SimplicialMap.homotopyEnrichedFunctor G).map
          (SimplicialMap.homotopyEnrichmentVertex D d₀)
          (SimplicialMap.homotopyEnrichmentVertex D d₁)) ≫
        eqToHom (congrArg₂ (fun l r : SimplicialMap.homotopyEnrichment C ↦ l ⟶[H] r)
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso G d₀)
          (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
            coherentRealization coherentRealizationObjectsIso G d₁)) =
        homotopyEnrichmentEdge (e.map G) := by
      rw [Category.assoc, ← homotopyHomMap_normalize G rfl rfl,
        homotopyEnrichmentEdge_formula, homotopyEnrichmentEdge_formula]
      exact geometricIntervalEdgePoint_comp (SSet.yonedaEquiv.symm e.edge) G
        (SSet.yonedaEquiv.symm (e.map G).edge) (by rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp])
        (edgeYoneda_source e) (edgeYoneda_target e) rfl rfl
        (edgeYoneda_source (e.map G)) (edgeYoneda_target (e.map G))
    rw [hedge] at h1
    exact h1
  have hexch : postC_gd ≫ homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) d₁)) =
      homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) d₀)) ≫ postC := by
    dsimp only [postC_gd, postC, homotopyHomPostcompose, homotopyHomPrecompose]
    exact eHom_whisker_exchange H (ForgetEnrichment.homOf H (homotopyEnrichmentEdge u))
      (ForgetEnrichment.homOf H (homotopyEnrichmentEdge (e.map G)))
  dsimp only [M]
  rw [← Category.assoc, hnat_G, Category.assoc, hexch, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_universalMappingMap_iff_geometric_enriched {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (c : C _⦋0⦌) (d z : D _⦋0⦌)
    (u : Edge c (G.app (op ⦋0⦌) d)) :
    letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d z u)) ↔
      IsIso (homotopyHomMap G (x := d) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) z))) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  rw [← isIso_geometricMap_iff]
  let yp : D.op _⦋0⦌ := opObjEquiv.symm z
  let dp : D.op _⦋0⦌ := opObjEquiv.symm d
  let gyp : C.op _⦋0⦌ := opObjEquiv.symm (G.app (op ⦋0⦌) z)
  let gdp : C.op _⦋0⦌ := opObjEquiv.symm (G.app (op ⦋0⦌) d)
  let cp : C.op _⦋0⦌ := opObjEquiv.symm c
  let iL := (rightMappingSpaceHomotopyIso yp dp).hom ≫ (geometricHomOppositeIso d z).hom
  let iR := (rightMappingSpaceHomotopyIso gyp cp).hom ≫
    (geometricHomOppositeIso c (G.app (op ⦋0⦌) z)).hom
  have hm : toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map G) yp dp) ≫
        (rightMappingSpaceHomotopyIso gyp gdp).hom =
      (rightMappingSpaceHomotopyIso yp dp).hom ≫
        homotopyHomMap (opFunctor.map G) (x := yp) (y := dp) (x' := gyp) (y' := gdp) rfl rfl :=
    rightMappingSpaceHomotopyIso_naturality (opFunctor.map G) yp dp
  have hop := geometricHomOppositeIso_naturality G d z
  have heq : toSimplicialGeometricHomotopyCategory.map (UniversalMappingMap G c d z u) ≫ iR =
      iL ≫ homotopyHomMap G (x := d) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) z)) := by
    change toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map G) yp dp ≫
          rightMappingSpacePostcompose gyp (opEdge u)) ≫
        (rightMappingSpaceHomotopyIso gyp cp).hom ≫
        (geometricHomOppositeIso c (G.app (op ⦋0⦌) z)).hom = _
    rw [Functor.map_comp, Category.assoc, rightMappingSpaceHomotopyIso_postcompose_assoc]
    change toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map G) yp dp) ≫
        (rightMappingSpaceHomotopyIso gyp gdp).hom ≫
        homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C.op gyp)
          (homotopyEnrichmentEdge (opEdge u)) ≫
        (geometricHomOppositeIso c (G.app (op ⦋0⦌) z)).hom = _
    rw [reassoc_of% hm, geometricHomOppositeIso_postcompose, geometricHomOppositeIso_edge,
      reassoc_of% hop]
    dsimp only [iL]
    simp only [Category.assoc]
  rw [← isIso_comp_right_iff _ iR, heq, isIso_comp_left_iff]

private theorem isIso_rightMappingSpacePostcompose_iff_geometric {X : SSet.{u}}
    [X.Quasicategory] (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) ↔
      IsIso (homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex X x)
        (homotopyEnrichmentEdge e)) := by
  rw [← isIso_geometricMap_iff, ← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso x z).hom,
    rightMappingSpaceHomotopyIso_postcompose, isIso_comp_left_iff]

private theorem isIso_postcompose_iff_of_universalMappingMap {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (c : C _⦋0⦌) (d d₀ d₁ : D _⦋0⦌)
    (u : Edge c (G.app (op ⦋0⦌) d)) (e : Edge d₀ d₁)
    (h₀ : letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d d₀ u)))
    (h₁ : letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d d₁ u))) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose d e)) ↔
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose c (e.map G))) := by
  have hm₀ := (isIso_universalMappingMap_iff_geometric_enriched G c d d₀ u).1 h₀
  have hm₁ := (isIso_universalMappingMap_iff_geometric_enriched G c d d₁ u).1 h₁
  rw [isIso_rightMappingSpacePostcompose_iff_geometric,
    isIso_rightMappingSpacePostcompose_iff_geometric]
  have hsq := universalMappingMap_postcompose_square G c d d₀ d₁ u e
  rw [← isIso_comp_right_iff _ (homotopyHomMap G (x := d) (y := d₁) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge u)
        (SimplicialMap.homotopyEnrichmentVertex C (G.app (op ⦋0⦌) d₁))),
    hsq, isIso_comp_left_iff]

private theorem isIso_universalMappingMap_iff_of_postcompose {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (c : C _⦋0⦌) (d d₀ d₁ : D _⦋0⦌)
    (u : Edge c (G.app (op ⦋0⦌) d)) (e : Edge d₀ d₁)
    (hD : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose d e)))
    (hC : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose c (e.map G)))) :
    letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d d₀ u)) ↔
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d d₁ u)) := by
  have hpD := (isIso_rightMappingSpacePostcompose_iff_geometric d e).1 hD
  have hpC := (isIso_rightMappingSpacePostcompose_iff_geometric c (e.map G)).1 hC
  rw [isIso_universalMappingMap_iff_geometric_enriched,
    isIso_universalMappingMap_iff_geometric_enriched]
  have hsq := universalMappingMap_postcompose_square G c d d₀ d₁ u e
  rw [← isIso_comp_right_iff _ (homotopyHomPostcompose
      (SimplicialMap.homotopyEnrichmentVertex C c) (homotopyEnrichmentEdge (e.map G))),
    ← hsq, isIso_comp_left_iff]

/-! ### Section 5: Base change of relative left adjoints (HA Proposition 7.3.2.5) -/

/-- Higher Algebra, Proposition 7.3.2.5. Given a relative left adjoint `F ⊣ G` over `E` between
inner fibrations `q : C ⟶ E` and `p : D ⟶ E` and any functor `b : E' ⟶ E` of quasicategories,
the induced functors on pullbacks `C ×_E E'` and `D ×_E E'` form a relative left adjoint
over `E'`. -/
public theorem exists_unit_pullback
    {C D E E' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] [E'.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} [InnerFibration q] [InnerFibration p]
    {G : D ⟶ C} (hGq : G ≫ q = p)
    {F : C ⟶ D} (u : AdjunctionUnitTransformation F G)
    (hu : u.IsUnit) (huq : u.h ≫ q = fst C Δ[1] ≫ q) (hFp : F ≫ p = q)
    (b : E' ⟶ E) :
    let C' := pullback q b
    let D' := pullback p b
    let G' : D' ⟶ C' := pullback.lift (pullback.fst p b ≫ G) (pullback.snd p b)
      (by rw [Category.assoc, hGq, pullback.condition])
    let F' : C' ⟶ D' := pullback.lift (pullback.fst q b ≫ F) (pullback.snd q b)
      (by rw [Category.assoc, hFp, pullback.condition])
    letI : C'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
    ∃ u' : AdjunctionUnitTransformation F' G',
      u'.IsUnit ∧ u'.h ≫ pullback.snd q b = fst C' Δ[1] ≫ pullback.snd q b ∧
      F' ≫ pullback.snd p b = pullback.snd q b := by
  intro C' D' G' F'
  let : C'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  let : D'.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  let uh' : C' ⊗ (Δ[1] : SSet.{u}) ⟶ C' :=
    pullback.lift ((pullback.fst q b ▷ (Δ[1] : SSet.{u})) ≫ u.h)
      (fst C' Δ[1] ≫ pullback.snd q b) (by
        rw [Category.assoc, huq, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          Category.assoc, pullback.condition])
  have huh'₀ : SSet.ι₀ ≫ uh' = 𝟙 C' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, SSet.ι₀_comp_assoc, u.h₀,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, SSet.ι₀_fst_assoc]
  have huh'₁ : SSet.ι₁ ≫ uh' = F' ≫ G' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, u.h₁,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, SSet.ι₁_fst_assoc,
        Category.assoc, pullback.lift_snd, pullback.lift_snd]
  let u' : AdjunctionUnitTransformation F' G' :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder uh' huh'₀ huh'₁
  refine ⟨u', ?_, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _⟩
  intro c' d'1
  let c := (pullback.fst q b).app (op ⦋0⦌) c'
  let d'0 := F'.app (op ⦋0⦌) c'
  let d := F.app (op ⦋0⦌) c
  let d' := (pullback.fst p b).app (op ⦋0⦌) d'1
  have hd'0 : (pullback.fst p b).app (op ⦋0⦌) d'0 = d := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst (pullback.fst q b ≫ F) (pullback.snd q b)
        (by rw [Category.assoc, hFp, pullback.condition])) (op ⦋0⦌)) c'
    exact h
  have hu_vert : q.app (op ⦋1⦌) (u.component c).edge = E.σ 0 (q.app (op ⦋0⦌) c) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, u.component_yoneda, Category.assoc, huq,
      ← Category.assoc, IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_fst,
      SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact yonedaEquiv_const_one _
  have hu'_vert : (pullback.snd q b).app (op ⦋1⦌) (u'.component c').edge =
      E'.σ 0 ((pullback.snd q b).app (op ⦋0⦌) c') := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, u'.component_yoneda, Category.assoc,
      show u'.h = uh' from rfl, pullback.lift_snd, ← Category.assoc,
      IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact yonedaEquiv_const_one _
  have hu'_fst : (pullback.fst q b).app (op ⦋1⦌) (u'.component c').edge = (u.component c).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, u'.component_yoneda, u.component_yoneda, Category.assoc,
      show u'.h = uh' from rfl, pullback.lift_fst, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, c, SSet.const_comp]
    · simp [IntervalCorrespondence.intervalEdge]
  obtain ⟨ψ, hψ_over, hψ_kan, hbc⟩ :=
    exists_strictVerticalComparison q p G hGq c d d' (u.component c) hu_vert
  obtain ⟨ψ', hψ'Bot, hψ'Top, hpbX, hpbY, hψ'_kan⟩ :=
    hbc (IsPullback.of_hasPullback q b) (IsPullback.of_hasPullback p b)
      c' d'0 d'1 rfl hd'0 rfl G' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (u'.component c') hu'_fst hu'_vert
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D'.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E'.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : InnerFibration (opFunctor.map q) := innerFibration_op q
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm (p.app (op ⦋0⦌) d') : E.op _⦋0⦌)
      (opObjEquiv.symm (q.app (op ⦋0⦌) c))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm ((pullback.snd p b).app (op ⦋0⦌) d'1) : E'.op _⦋0⦌)
      (opObjEquiv.symm ((pullback.snd q b).app (op ⦋0⦌) c'))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌)
      (opObjEquiv.symm c)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm d'1 : D'.op _⦋0⦌) (opObjEquiv.symm d'0)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (HigherToposTheory.rightMappingSpace (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1) : C'.op _⦋0⦌)
      (opObjEquiv.symm c')).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hFibX : Fibration (HigherToposTheory.rightMappingSpaceMap (opFunctor.map p)
      (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
      (simplicialOvercategoryFiberCongr
        (opConstEq p (p_d_eq_of_degenerate hGq (u.component c) hu_vert)) (opConstEq p rfl)).hom) := by
    have := fibration_rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm d') (opObjEquiv.symm d)
    exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _ ((fibration_iff _).1 ‹_›)
      (MorphismProperty.of_isIso _ _))
  have hFibY : Fibration (HigherToposTheory.rightMappingSpaceMap (opFunctor.map q)
      (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c) ≫
      (simplicialOvercategoryFiberCongr (opConstEq q rfl)
        (opConstEq q (app_comp_zero hGq d'))).hom) := by
    have := fibration_rightMappingSpaceMap (opFunctor.map q)
      (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c)
    exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _ ((fibration_iff _).1 ‹_›)
      (MorphismProperty.of_isIso _ _))
  have hψ_iso : IsIso (toKanHomotopyCategory.map ψ) := by
    have hU : IsIso (toKanHomotopyCategory.map (UniversalMappingMap G c d d' (u.component c))) :=
      hu c d'
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom),
      hψ_kan]
    infer_instance
  have hψ_heq : HasSimplicialHomotopyInverse ψ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan ψ).1 hψ_iso
  have hψ'_heq : HasSimplicialHomotopyInverse ψ' :=
    @hasSimplicialHomotopyInverse_baseChange_of_fibration _ _ _ _ _ _
      (rightMappingSpace_kanComplex _ _) (rightMappingSpace_kanComplex _ _) _ _ hFibX hFibY
      _ _ _ _ _ hpbX hpbY ψ hψ_over hψ_heq ψ' hψ'Top hψ'Bot
  have hψ'_iso : IsIso (toKanHomotopyCategory.map ψ') :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan ψ').2 hψ'_heq
  change IsIso (toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'1 (u'.component c')))
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom), ← hψ'_kan]
  infer_instance

/-! ### Section 6: Direction (→) of Proposition 7.3.2.6 -/

private theorem relativeLeftAdjoint_imp_conditions
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} [InnerFibration q] [InnerFibration p]
    {G : D ⟶ C} (hGq : G ≫ q = p)
    {F : C ⟶ D} (u : AdjunctionUnitTransformation F G)
    (hu : u.IsUnit) (huq : u.h ≫ q = fst C Δ[1] ≫ q) (hFp : F ≫ p = q) :
    (∀ e : E _⦋0⦌,
      let DE : SSet.{u} := pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
      let CE : SSet.{u} := pullback q (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
      let Ge : DE ⟶ CE :=
        pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
          (by rw [Category.assoc, hGq, pullback.condition])
      ∃ Fe : CE ⟶ DE, IsQuasicategoryLeftAdjoint Fe Ge) ∧
    ∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsLocallyCartesianEdge p f → IsLocallyCartesianEdge q (f ≫ G) := by
  constructor
  · intro e
    let DE := pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
    let CE := pullback q (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
    let Ge : DE ⟶ CE := pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
      (by rw [Category.assoc, hGq, pullback.condition])
    let Fe : CE ⟶ DE := pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, hFp, pullback.condition])
    have : CE.Quasicategory := quasicategory_of_innerFibration (pullback.snd q (SSet.const e))
    have : DE.Quasicategory := quasicategory_of_innerFibration (pullback.snd p (SSet.const e))
    obtain ⟨u', hu', _, _⟩ :=
      exists_unit_pullback hGq u hu huq hFp (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
    exact ⟨Fe, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Fe Ge).2 ⟨u', hu'⟩⟩
  · intro f hf
    let b : (Δ[1] : SSet.{u}) ⟶ E := f ≫ p
    let C' := pullback q b
    let D' := pullback p b
    let q' : C' ⟶ Δ[1] := pullback.snd q b
    let p' : D' ⟶ Δ[1] := pullback.snd p b
    let G' : D' ⟶ C' := pullback.lift (pullback.fst p b ≫ G) p'
      (by rw [Category.assoc, hGq, pullback.condition])
    let F' : C' ⟶ D' := pullback.lift (pullback.fst q b ≫ F) q'
      (by rw [Category.assoc, hFp, pullback.condition])
    have : C'.Quasicategory := quasicategory_of_innerFibration q'
    have : D'.Quasicategory := quasicategory_of_innerFibration p'
    obtain ⟨u', hu', _, hF'p'⟩ := exists_unit_pullback hGq u hu huq hFp b
    let f' : (Δ[1] : SSet.{u}) ⟶ D' := pullback.lift f (𝟙 Δ[1]) (by rw [Category.id_comp])
    have hf'p' : f' ≫ p' = 𝟙 Δ[1] := pullback.lift_snd _ _ _
    have hf'G'fst : (f' ≫ G') ≫ pullback.fst q b = f ≫ G := by
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    have hf'G'q' : (f' ≫ G') ≫ q' = 𝟙 Δ[1] := by
      rw [Category.assoc, pullback.lift_snd]; exact hf'p'
    have hf'Loc : IsLocallyCartesianEdge p' f' :=
      (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b) f').2
        (by rwa [pullback.lift_fst])
    have hf'Cart : IsCartesianEdge p' f' :=
      isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id p' f' hf'p' hf'Loc
    let eD : Edge (f'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (f'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
      Edge.mk (SSet.yonedaEquiv f')
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
            SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
            SSet.yonedaEquiv_const])
    have heD : SSet.yonedaEquiv.symm eD.edge = f' := Equiv.symm_apply_apply _ _
    have heD_G' : SSet.yonedaEquiv.symm (eD.map G').edge = f' ≫ G' := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, heD]
    have hCartG' : IsCartesianEdge q' (f' ≫ G') := by
      rw [← heD_G']
      refine (isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose q' (eD.map G')
        (heD_G'.symm ▸ hf'G'q')).2 fun c' hc' ↦ ?_
      have hFc' : p'.app (op ⦋0⦌) (F'.app (op ⦋0⦌) c') = stdSimplex.obj₀Equiv.symm 0 := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hF'p' (op ⦋0⦌)) c'
        exact h.trans hc'
      have hpostD : IsIso (toKanHomotopyCategory.map
          (rightMappingSpacePostcompose (F'.app (op ⦋0⦌) c') eD)) :=
        ((isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p' eD
          (heD.symm ▸ hf'p')).1 (heD.symm ▸ hf'Cart)) (F'.app (op ⦋0⦌) c') hFc'
      exact (isIso_postcompose_iff_of_universalMappingMap G' c' (F'.app (op ⦋0⦌) c') _ _
        (u'.component c') eD (hu' c' _) (hu' c' _)).1 hpostD
    rw [← hf'G'fst]
    exact (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q b) (f' ≫ G')).1
      hCartG'.isLocallyCartesianEdge

/-! ### Section 7: Direction (←) of Proposition 7.3.2.6 -/

/-- The mapping space `Hom^R_{Δ[1].op}(op 1, op 0)` is terminal. -/
private def isTerminal_rightMappingSpace_op_interval_one_zero :
    IsTerminal (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
  let i := stdSimplex.opIso.{u} ⦋1⦌
  have h1 : i.hom.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
    apply stdSimplex.obj₀Equiv.injective; decide
  have h0 : i.hom.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    apply stdSimplex.obj₀Equiv.injective; decide
  let e : HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    (HigherToposTheory.rightMappingSpaceIso _ _) ≪≫
      rightMappingSpaceIsoOfIso i _ _ ≪≫
      eqToIso (by rw [h1, h0])
  exact (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
    (by decide : (0 : Fin 2) ≤ 1)).ofIso e.symm

/-- The mapping space `Hom^R_{Δ[1].op}(op 0, op 0)` is terminal. -/
private def isTerminal_rightMappingSpace_op_interval_zero_zero :
    IsTerminal (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := by
  let i := stdSimplex.opIso.{u} ⦋1⦌
  have h0 : i.hom.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    apply stdSimplex.obj₀Equiv.injective; decide
  let e : HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    (HigherToposTheory.rightMappingSpaceIso _ _) ≪≫
      rightMappingSpaceIsoOfIso i _ _ ≪≫
      eqToIso (by rw [h0])
  exact (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
    (le_refl (1 : Fin 2))).ofIso e.symm

/-- The mapping space `Hom^R_{Δ[0].op}(op 0, op 0)` is terminal. -/
private def isTerminal_rightMappingSpace_op_point :
    IsTerminal (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) := by
  let i := stdSimplex.opIso.{u} ⦋0⦌
  have h0 : i.hom.app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
      stdSimplex.obj₀Equiv.symm (0 : Fin 1) := by
    apply stdSimplex.obj₀Equiv.injective; decide
  let e : HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
    (HigherToposTheory.rightMappingSpaceIso _ _) ≪≫
      rightMappingSpaceIsoOfIso i _ _ ≪≫
      eqToIso (by rw [h0])
  exact (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
    (le_refl (0 : Fin 1))).ofIso e.symm

private theorem congr_comp_rightMappingSpaceIso {X : SSet.{u}} {x x' y y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y')
    (hr : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) = SSet.const y')
    (hz : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = SSet.const x') :
    (simplicialOvercategoryFiberCongr hr hz).hom ≫
      (HigherToposTheory.rightMappingSpaceIso x' y').hom =
    (HigherToposTheory.rightMappingSpaceIso x y).hom ≫
      eqToHom (by rw [hx, hy]) := by
  subst hx hy
  simp [simplicialOvercategoryFiberCongr]

/-- Every vertex of `HigherToposTheory.rightMappingSpace (op e1) (op e0)` in `E.op` is the image
of the unique vertex of `Hom^R_{Δ[1].op}(op 1, op 0)` under `opFunctor.map b` for an edge
`b : Δ[1] ⟶ E` from `e0` to `e1`. -/
private theorem exists_edge_for_opRightMappingSpace_vertex {E : SSet.{u}} {e0 e1 : E _⦋0⦌}
    (v : (Δ[0] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)) :
    ∃ (b : (Δ[1] : SSet.{u}) ⟶ E)
      (hb0 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = e0)
      (hb1 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = e1),
      (isTerminal_rightMappingSpace_op_interval_one_zero.from (Δ[0] : SSet.{u})) ≫
        HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
          (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        (simplicialOvercategoryFiberCongr (opConstEq b hb0) (opConstEq b hb1)).hom = v := by
  let vS : (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)) _⦋0⦌ :=
    SSet.yonedaEquiv (v ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)
  let eOp : Edge (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0) :=
    LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ vS
  let eE : Edge e0 e1 := Edge.mk (opObjEquiv eOp.edge)
    (by simp [SSet.δ_opObjEquiv, eOp.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, eOp.src_eq])
  let b : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm eE.edge
  have hb0 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = e0 := by
    have h := congrArg SSet.yonedaEquiv eE.δ_one_yonedaEquiv_symm
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h
  have hb1 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = e1 := by
    have h := congrArg SSet.yonedaEquiv eE.δ_zero_yonedaEquiv_symm
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h
  refine ⟨b, hb0, hb1, ?_⟩
  apply (cancel_mono (HigherToposTheory.rightMappingSpaceIso _ _).hom).1
  apply SSet.yonedaEquiv.injective
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).injective
  apply Edge.ext
  let pt : (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) _⦋0⦌ :=
    SSet.yonedaEquiv (isTerminal_rightMappingSpace_op_interval_one_zero.from (Δ[0] : SSet.{u}))
  let ptS := (HigherToposTheory.rightMappingSpaceIso _ _).hom.app (op ⦋0⦌) pt
  have hpt_edge : (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ ptS).edge =
      opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    let eΔ : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
      Edge.mk (opObjEquiv (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ ptS).edge)
        (by simp [SSet.δ_opObjEquiv, (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ ptS).tgt_eq])
        (by simp [SSet.δ_opObjEquiv, (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ ptS).src_eq])
    change eΔ.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))
    apply stdSimplex.ext
    intro k
    fin_cases k
    · exact congrArg (fun x ↦ stdSimplex.obj₀Equiv x) eΔ.src_eq
    · exact congrArg (fun x ↦ stdSimplex.obj₀Equiv x) eΔ.tgt_eq
  have hnat := HigherToposTheory.rightMappingSpaceIso_naturality (opFunctor.map b)
    (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  have hx : (opFunctor.map b).app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      opObjEquiv.symm e1 := congrArg opObjEquiv.symm hb1
  have hy : (opFunctor.map b).app (op ⦋0⦌) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      opObjEquiv.symm e0 := congrArg opObjEquiv.symm hb0
  have hcongr := congr_comp_rightMappingSpaceIso hx hy (opConstEq b hb0) (opConstEq b hb1)
  rw [Category.assoc, Category.assoc, hcongr, ← Category.assoc, ← Category.assoc,
    Category.assoc (isTerminal_rightMappingSpace_op_interval_one_zero.from _), hnat]
  have hEdgeEq : ∀ {a a' b0 b0' : E.op _⦋0⦌} (ha : a = a') (hb' : b0 = b0')
      (s : (LeanFormalizations.Quasicategories.rightMappingSpace a b0) _⦋0⦌),
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv a' b0'
        ((eqToHom (by rw [ha, hb'] :
          LeanFormalizations.Quasicategories.rightMappingSpace a b0 =
            LeanFormalizations.Quasicategories.rightMappingSpace a' b0')).app (op ⦋0⦌) s)).edge =
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv a b0 s).edge := by
    intro a a' b0 b0' ha hb' s; subst ha hb'; rfl
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  change (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _
      ((eqToHom (by rw [hx, hy] :
        LeanFormalizations.Quasicategories.rightMappingSpace _ _ =
          LeanFormalizations.Quasicategories.rightMappingSpace
            (opObjEquiv.symm e1) (opObjEquiv.symm e0))).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map b) _ _).app (op ⦋0⦌)
          ptS))).edge = eOp.edge
  rw [hEdgeEq hx hy]
  have hMapEdge : (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _
        ((LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map b) _ _).app
          (op ⦋0⦌) ptS)).edge =
      (opFunctor.map b).app (op ⦋1⦌)
        (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ ptS).edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
    rw [← LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val,
      ← SSet.yonedaEquiv_symm_comp,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
      LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
  rw [hMapEdge, hpt_edge]
  change opObjEquiv.symm (b.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) = eOp.edge
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact Equiv.symm_apply_apply _ _

/-- Over `Δ[1]`, if `c'`, `d'0`, `d''` all lie over `0` and `u' : c' ⟶ G'(d'0)` is vertical over
`0`, then `UniversalMappingMap G' c' d'0 d'' u'` is an equivalence as soon as its restriction to
the strict fiber over `e0 = b(0)` is. -/
private theorem isIso_universalMappingMap_over_interval_zero
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} [InnerFibration q] [InnerFibration p]
    {G : D ⟶ C} (hGq : G ≫ q = p)
    (b : (Δ[1] : SSet.{u}) ⟶ E) (e0 : E _⦋0⦌)
    (hb0 : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = e0)
    (c' : (pullback q b) _⦋0⦌) (d'0 d'' : (pullback p b) _⦋0⦌)
    (hc'0 : (pullback.snd q b).app (op ⦋0⦌) c' = stdSimplex.obj₀Equiv.symm 0)
    (hd'0 : (pullback.snd p b).app (op ⦋0⦌) d'0 = stdSimplex.obj₀Equiv.symm 0)
    (hd''0 : (pullback.snd p b).app (op ⦋0⦌) d'' = stdSimplex.obj₀Equiv.symm 0)
    (u' : Edge c' ((pullback.lift (pullback.fst p b ≫ G) (pullback.snd p b)
      (by rw [Category.assoc, hGq, pullback.condition])).app (op ⦋0⦌) d'0))
    (hu'0 : (pullback.snd q b).app (op ⦋1⦌) u'.edge =
      (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :
    let C' := pullback q b
    let D' := pullback p b
    let G' : D' ⟶ C' := pullback.lift (pullback.fst p b ≫ G) (pullback.snd p b)
      (by rw [Category.assoc, hGq, pullback.condition])
    let CE := pullback q (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ E)
    let DE := pullback p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ E)
    let Ge : DE ⟶ CE := pullback.lift (pullback.fst p _ ≫ G) (pullback.snd p _)
      (by rw [Category.assoc, hGq, pullback.condition])
    letI : C'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
    letI : D'.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
    letI : CE.Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
    letI : DE.Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let cE : CE _⦋0⦌ := strictFiberVertex q ((pullback.fst q b).app (op ⦋0⦌) c') (by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := q) (g := b)) (op ⦋0⦌)) c'
      change q.app (op ⦋0⦌) ((pullback.fst q b).app (op ⦋0⦌) c') =
        b.app (op ⦋0⦌) ((pullback.snd q b).app (op ⦋0⦌) c') at h
      rw [hc'0, hb0] at h
      exact h)
    let d0E : DE _⦋0⦌ := strictFiberVertex p ((pullback.fst p b).app (op ⦋0⦌) d'0) (by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := p) (g := b)) (op ⦋0⦌)) d'0
      change p.app (op ⦋0⦌) ((pullback.fst p b).app (op ⦋0⦌) d'0) =
        b.app (op ⦋0⦌) ((pullback.snd p b).app (op ⦋0⦌) d'0) at h
      rw [hd'0, hb0] at h
      exact h)
    let d''E : DE _⦋0⦌ := strictFiberVertex p ((pullback.fst p b).app (op ⦋0⦌) d'') (by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := p) (g := b)) (op ⦋0⦌)) d''
      change p.app (op ⦋0⦌) ((pullback.fst p b).app (op ⦋0⦌) d'') =
        b.app (op ⦋0⦌) ((pullback.snd p b).app (op ⦋0⦌) d'') at h
      rw [hd''0, hb0] at h
      exact h)
    ∀ uE : Edge cE (Ge.app (op ⦋0⦌) d0E),
      (pullback.fst q (SSet.const e0)).app (op ⦋1⦌) uE.edge =
        (pullback.fst q b).app (op ⦋1⦌) u'.edge →
      letI : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
      letI : CE.op.Quasicategory := HigherToposTheory.quasicategory_op
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap Ge cE d0E d''E uE)) →
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'' u')) := by
  intro C' D' G' CE DE Ge cE d0E d''E uE huE hIsoE
  let : C'.Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  let : D'.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  let : CE.Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  let : DE.Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : CE.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hδ₁b : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const e0 := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hb0]
  -- Realize `CE` and `DE` directly as pullbacks of `C' ⟶ Δ[1]` and `D' ⟶ Δ[1]` along `δ 1`.
  let iC : CE ⟶ C' := pullback.lift (pullback.fst q (SSet.const e0))
    (pullback.snd q (SSet.const e0) ≫ stdSimplex.δ (1 : Fin 2)) (by
      rw [Category.assoc, hδ₁b]; exact pullback.condition)
  let iD : DE ⟶ D' := pullback.lift (pullback.fst p (SSet.const e0))
    (pullback.snd p (SSet.const e0) ≫ stdSimplex.δ (1 : Fin 2)) (by
      rw [Category.assoc, hδ₁b]; exact pullback.condition)
  have hpbCE : IsPullback iC (pullback.snd q (SSet.const e0)) (pullback.snd q b) (stdSimplex.δ (1 : Fin 2)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    rw [pullback.lift_fst, hδ₁b]
    exact IsPullback.of_hasPullback q (SSet.const e0)
  have hpbDE : IsPullback iD (pullback.snd p (SSet.const e0)) (pullback.snd p b) (stdSimplex.δ (1 : Fin 2)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p b)
    rw [pullback.lift_fst, hδ₁b]
    exact IsPullback.of_hasPullback p (SSet.const e0)
  have hiCG : Ge ≫ iC = iD ≫ G' := by
    apply pullback.hom_ext
    · simp [iC, iD, Ge, G']
    · simp [iC, iD, Ge, G']
  have hcE_iC : iC.app (op ⦋0⦌) cE = c' := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst, ← SSet.yonedaEquiv_symm_comp]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd, ← Category.assoc,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hc'0.symm
  have hd0E_iD : iD.app (op ⦋0⦌) d0E = d'0 := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst, ← SSet.yonedaEquiv_symm_comp]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd, ← Category.assoc,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hd'0.symm
  have hd''E_iD : iD.app (op ⦋0⦌) d''E = d'' := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst, ← SSet.yonedaEquiv_symm_comp]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd, ← Category.assoc,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hd''0.symm
  have huE_iC : iC.app (op ⦋1⦌) uE.edge = u'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, huE, ← SSet.yonedaEquiv_symm_comp]
    · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.lift_snd, ← Category.assoc,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_const_one, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hu'0]
  have huE_snd : (pullback.snd q (SSet.const e0)).app (op ⦋1⦌) uE.edge =
      (Δ[0] : SSet.{u}).σ 0 ((pullback.snd q (SSet.const e0)).app (op ⦋0⦌) cE) := by
    apply stdSimplex.ext; intro k; exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  -- Apply `exists_strictVerticalComparison` to `C' ⟶ Δ[1]`, `D' ⟶ Δ[1]` and base-change along `δ 1`.
  obtain ⟨ψ', _, hψ'_kan, hbc⟩ :=
    exists_strictVerticalComparison (pullback.snd q b) (pullback.snd p b) G'
      (pullback.lift_snd _ _ _) c' d'0 d'' u' (by rw [hc'0]; exact hu'0)
  obtain ⟨ψE, _, hψETop, hpbXE, hpbYE, hψE_kan⟩ :=
    hbc hpbCE hpbDE cE d0E d''E hcE_iC hd0E_iD hd''E_iD Ge hiCG (pullback.lift_snd _ _ _)
      uE huE_iC huE_snd
  -- Both base mapping spaces are terminal, so `πB`, `πX`, `πY` are isomorphisms!
  have hB'_term : IsTerminal (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm ((pullback.snd p b).app (op ⦋0⦌) d'') : (Δ[1] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm ((pullback.snd q b).app (op ⦋0⦌) c'))) := by
    rw [hd''0, hc'0]
    exact isTerminal_rightMappingSpace_op_interval_zero_zero
  have hBE_term : IsTerminal (HigherToposTheory.rightMappingSpace
      (opObjEquiv.symm ((pullback.snd p (SSet.const e0)).app (op ⦋0⦌) d''E) :
        (Δ[0] : SSet.{u}).op _⦋0⦌)
      (opObjEquiv.symm ((pullback.snd q (SSet.const e0)).app (op ⦋0⦌) cE))) := by
    have h1 : (pullback.snd p (SSet.const e0)).app (op ⦋0⦌) d''E =
        stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    have h2 : (pullback.snd q (SSet.const e0)).app (op ⦋0⦌) cE =
        stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    rw [h1, h2]
    exact isTerminal_rightMappingSpace_op_point
  have hπX_iso := hpbXE.isIso_fst_of_isIso (isIso_of_isTerminal hBE_term hB'_term _)
  have hπY_iso := hpbYE.isIso_fst_of_isIso (isIso_of_isTerminal hBE_term hB'_term _)
  have hψE_iso : IsIso (toKanHomotopyCategory.map ψE) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom),
      hψE_kan]
    infer_instance
  have hψ'_iso : IsIso (toKanHomotopyCategory.map ψ') := by
    have h {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D} {h' : A ⟶ C} {k : C ⟶ D}
        (hc : f ≫ g = h' ≫ k) (hf : IsIso (toKanHomotopyCategory.map f))
        (hg : IsIso g) (hh' : IsIso h') :
        IsIso (toKanHomotopyCategory.map k) := by
      have hcomm : toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g =
          toKanHomotopyCategory.map h' ≫ toKanHomotopyCategory.map k := by
        rw [← Functor.map_comp, ← Functor.map_comp, hc]
      rw [← isIso_comp_left_iff (toKanHomotopyCategory.map h'), ← hcomm]
      infer_instance
    exact h hψETop hψE_iso hπY_iso hπX_iso
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom), ← hψ'_kan]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Given conditions (1) and (2) of Proposition 7.3.2.6, every object `c ∈ C` admits a vertical
universal arrow `u : c ⟶ G(d)` over `q(c)`. -/
private theorem exists_vertical_universalArrow
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} (hq : IsLocallyCartesianFibration q) (hp : IsLocallyCartesianFibration p)
    {G : D ⟶ C} (hGq : G ≫ q = p)
    (h1 : ∀ e : E _⦋0⦌,
      let DE : SSet.{u} := pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
      let CE : SSet.{u} := pullback q (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
      let Ge : DE ⟶ CE :=
        pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
          (by rw [Category.assoc, hGq, pullback.condition])
      ∃ Fe : CE ⟶ DE, IsQuasicategoryLeftAdjoint Fe Ge)
    (h2 : ∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsLocallyCartesianEdge p f → IsLocallyCartesianEdge q (f ≫ G))
    (c : C _⦋0⦌) :
    ∃ (d : D _⦋0⦌) (u : Edge c (G.app (op ⦋0⦌) d)),
      IsUniversalArrow G c d u ∧ q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c) := by
  have : InnerFibration q := hq.innerFibration
  have : InnerFibration p := hp.innerFibration
  let e0 := q.app (op ⦋0⦌) c
  let DE := pullback p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ E)
  let CE := pullback q (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ E)
  let Ge : DE ⟶ CE := pullback.lift (pullback.fst p _ ≫ G) (pullback.snd p _)
    (by rw [Category.assoc, hGq, pullback.condition])
  have : CE.Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  have : DE.Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  obtain ⟨Fe, hFe⟩ := h1 e0
  obtain ⟨ue, hue⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Fe Ge).1 hFe
  let cE : CE _⦋0⦌ := strictFiberVertex q c rfl
  let dE : DE _⦋0⦌ := Fe.app (op ⦋0⦌) cE
  let d : D _⦋0⦌ := (pullback.fst p (SSet.const e0)).app (op ⦋0⦌) dE
  have hGe_fst : (pullback.fst q (SSet.const e0)).app (op ⦋0⦌) (Ge.app (op ⦋0⦌) dE) =
      G.app (op ⦋0⦌) d :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst (pullback.fst p (SSet.const e0) ≫ G)
        (pullback.snd p (SSet.const e0)) (by rw [Category.assoc, hGq, pullback.condition]))
        (op ⦋0⦌)) dE
  let u : Edge c (G.app (op ⦋0⦌) d) :=
    ((ue.component cE).map (pullback.fst q (SSet.const e0))).ofEq
      (strictFiberVertex_fst q c rfl) hGe_fst
  have hu_vert : q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := q) (g := SSet.const e0)) (op ⦋1⦌))
      (ue.component cE).edge
    change (pullback.fst q (SSet.const e0) ≫ q).app (op ⦋1⦌) (ue.component cE).edge = _
    rw [h]
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ue.component cE).edge ≫
      pullback.snd q (SSet.const e0) ≫ SSet.const e0)) = E.σ 0 e0
    rw [SSet.comp_const, SSet.comp_const, yonedaEquiv_const_one]
  refine ⟨d, u, ?_, hu_vert⟩
  intro d'
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : InnerFibration (opFunctor.map q) := innerFibration_op q
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  obtain ⟨ψ, hψ_over, hψ_kan, hbc⟩ := exists_strictVerticalComparison q p G hGq c d d' u hu_vert
  let e1 := p.app (op ⦋0⦌) d'
  let B := HigherToposTheory.rightMappingSpace (opObjEquiv.symm e1 : E.op _⦋0⦌) (opObjEquiv.symm e0)
  let X := HigherToposTheory.rightMappingSpace (opObjEquiv.symm d' : D.op _⦋0⦌) (opObjEquiv.symm d)
  let Y := HigherToposTheory.rightMappingSpace
    (opObjEquiv.symm (G.app (op ⦋0⦌) d') : C.op _⦋0⦌) (opObjEquiv.symm c)
  let : B.KanComplex := rightMappingSpace_kanComplex _ _
  let : X.KanComplex := rightMappingSpace_kanComplex _ _
  let : Y.KanComplex := rightMappingSpace_kanComplex _ _
  let pX : X ⟶ B := HigherToposTheory.rightMappingSpaceMap (opFunctor.map p)
      (opObjEquiv.symm d') (opObjEquiv.symm d) ≫
    (simplicialOvercategoryFiberCongr
      (opConstEq p (p_d_eq_of_degenerate hGq u hu_vert)) (opConstEq p rfl)).hom
  let pY : Y ⟶ B := HigherToposTheory.rightMappingSpaceMap (opFunctor.map q)
      (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c) ≫
    (simplicialOvercategoryFiberCongr (opConstEq q rfl)
      (opConstEq q (app_comp_zero hGq d'))).hom
  have hFibX : Fibration pX := by
    have := fibration_rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm d') (opObjEquiv.symm d)
    exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _ ((fibration_iff _).1 ‹_›)
      (MorphismProperty.of_isIso _ _))
  have hFibY : Fibration pY := by
    have := fibration_rightMappingSpaceMap (opFunctor.map q)
      (opObjEquiv.symm (G.app (op ⦋0⦌) d')) (opObjEquiv.symm c)
    exact (fibration_iff _).2 (MorphismProperty.comp_mem _ _ _ ((fibration_iff _).1 ‹_›)
      (MorphismProperty.of_isIso _ _))
  have hψ_heq : HasSimplicialHomotopyInverse ψ := by
    refine @hasSimplicialHomotopyInverse_of_fibration_vertexFibers _ _ _
      (rightMappingSpace_kanComplex _ _) _ _ hFibX hFibY ψ hψ_over fun v ↦ ?_
    obtain ⟨b, hb0, hb1, hbv⟩ := exists_edge_for_opRightMappingSpace_vertex v
    let C' := pullback q b
    let D' := pullback p b
    let q' : C' ⟶ Δ[1] := pullback.snd q b
    let p' : D' ⟶ Δ[1] := pullback.snd p b
    let G' : D' ⟶ C' := pullback.lift (pullback.fst p b ≫ G) p'
      (by rw [Category.assoc, hGq, pullback.condition])
    have : C'.Quasicategory := quasicategory_of_innerFibration q'
    have : D'.Quasicategory := quasicategory_of_innerFibration p'
    have hδ₁b : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const e0 := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hb0]
    have hδ₀b : stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const e1 := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, hb1]
    let c' : C' _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const c) (stdSimplex.δ (1 : Fin 2))
      (by rw [SSet.const_comp, hδ₁b]))
    let d'0 : D' _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const d) (stdSimplex.δ (1 : Fin 2))
      (by rw [SSet.const_comp, hδ₁b, p_d_eq_of_degenerate hGq u hu_vert]))
    let d'1 : D' _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const d') (stdSimplex.δ (0 : Fin 2))
      (by rw [SSet.const_comp, hδ₀b]))
    have hc'_fst : (pullback.fst q b).app (op ⦋0⦌) c' = c := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst q b) = c
      rw [pullback.lift_fst, SSet.yonedaEquiv_const]
    have hc'_snd : q'.app (op ⦋0⦌) c' = stdSimplex.obj₀Equiv.symm 0 := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd q b) = _
      rw [pullback.lift_snd, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    have hd'0_fst : (pullback.fst p b).app (op ⦋0⦌) d'0 = d := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst p b) = d
      rw [pullback.lift_fst, SSet.yonedaEquiv_const]
    have hd'0_snd : p'.app (op ⦋0⦌) d'0 = stdSimplex.obj₀Equiv.symm 0 := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd p b) = _
      rw [pullback.lift_snd, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    have hd'1_fst : (pullback.fst p b).app (op ⦋0⦌) d'1 = d' := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst p b) = d'
      rw [pullback.lift_fst, SSet.yonedaEquiv_const]
    have hd'1_snd : p'.app (op ⦋0⦌) d'1 = stdSimplex.obj₀Equiv.symm 1 := by
      change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd p b) = _
      rw [pullback.lift_snd, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    let u'Map : (Δ[1] : SSet.{u}) ⟶ C' :=
      pullback.lift (SSet.yonedaEquiv.symm u.edge)
        (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) (by
          rw [Category.assoc, hδ₁b]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
            SSet.yonedaEquiv_const]
          exact hu_vert)
    let u' : Edge c' (G'.app (op ⦋0⦌) d'0) :=
      Edge.mk (SSet.yonedaEquiv u'Map)
        (by
          apply SSet.yonedaEquiv.symm.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, u.δ_one_yonedaEquiv_symm,
              SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp, hc'_fst,
              SSet.yonedaEquiv_symm_zero]
          · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
              show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
                stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp,
              SSet.yonedaEquiv_symm_comp, hc'_snd, stdSimplex.δ_one_eq_const,
              SSet.yonedaEquiv_symm_zero])
        (by
          apply SSet.yonedaEquiv.symm.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, u.δ_zero_yonedaEquiv_symm,
              SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp]
            have h := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.lift_fst (pullback.fst p b ≫ G) p'
                (by rw [Category.assoc, hGq, pullback.condition])) (op ⦋0⦌)) d'0
            rw [show (pullback.fst q b).app (op ⦋0⦌) (G'.app (op ⦋0⦌) d'0) = G.app (op ⦋0⦌) d by
              exact h.trans (congrArg (G.app (op ⦋0⦌)) hd'0_fst), SSet.yonedaEquiv_symm_zero]
          · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
              show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) from
                stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp,
              SSet.yonedaEquiv_symm_comp]
            have h := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.lift_snd (pullback.fst p b ≫ G) p'
                (by rw [Category.assoc, hGq, pullback.condition])) (op ⦋0⦌)) d'0
            rw [show q'.app (op ⦋0⦌) (G'.app (op ⦋0⦌) d'0) = stdSimplex.obj₀Equiv.symm 0 by
              exact h.trans hd'0_snd, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero])
    have hu'_fst : (pullback.fst q b).app (op ⦋1⦌) u'.edge = u.edge := by
      change SSet.yonedaEquiv (u'Map ≫ pullback.fst q b) = u.edge
      rw [pullback.lift_fst, Equiv.apply_symm_apply]
    have hu'_snd : q'.app (op ⦋1⦌) u'.edge = (Δ[1] : SSet.{u}).σ 0 (q'.app (op ⦋0⦌) c') := by
      change SSet.yonedaEquiv (u'Map ≫ pullback.snd q b) = _
      rw [pullback.lift_snd, stdSimplex.yonedaEquiv_σ_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const, hc'_snd]
    obtain ⟨ψ', hψ'Bot, hψ'Top, hpbX', hpbY', hψ'_kan⟩ :=
      hbc (IsPullback.of_hasPullback q b) (IsPullback.of_hasPullback p b)
        c' d'0 d'1 hc'_fst hd'0_fst hd'1_fst G'
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) u' hu'_fst hu'_snd
    have hp'Cart : IsCartesianFibration p' := hp.2 b
    obtain ⟨γ, hγ₀, hγ_proj, hγCart⟩ := hp'Cart.2 (𝟙 Δ[1]) (SSet.const d'1) (by
      rw [SSet.const_comp, hd'1_snd, Category.comp_id, stdSimplex.δ_zero_eq_const])
    let d'' : D' _⦋0⦌ := γ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hd''_snd : p'.app (op ⦋0⦌) d'' = stdSimplex.obj₀Equiv.symm 0 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hγ_proj (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      exact h
    let eγ : Edge d'' d'1 := Edge.mk (SSet.yonedaEquiv γ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₀, SSet.yonedaEquiv_const])
    have heγ : SSet.yonedaEquiv.symm eγ.edge = γ := Equiv.symm_apply_apply _ _
    have hγG'_cart : IsCartesianEdge q' (γ ≫ G') := by
      have hγ_loc : IsLocallyCartesianEdge p (γ ≫ pullback.fst p b) :=
        (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b) γ).1
          hγCart.isLocallyCartesianEdge
      have hγG_loc : IsLocallyCartesianEdge q ((γ ≫ G') ≫ pullback.fst q b) := by
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        exact h2 _ hγ_loc
      have hγG'_loc : IsLocallyCartesianEdge q' (γ ≫ G') :=
        (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q b) (γ ≫ G')).2 hγG_loc
      exact isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id q' (γ ≫ G')
        (by rw [Category.assoc, pullback.lift_snd]; exact hγ_proj) hγG'_loc
    have hpostD' : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose d'0 eγ)) :=
      ((isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p' eγ (heγ.symm ▸ hγ_proj)).1
        (heγ.symm ▸ hγCart)) d'0 hd'0_snd
    have heγ_G' : SSet.yonedaEquiv.symm (eγ.map G').edge = γ ≫ G' := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, heγ]
    have hpostC' : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose c' (eγ.map G'))) :=
      ((isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose q' (eγ.map G')
        (by rw [heγ_G', Category.assoc, pullback.lift_snd]; exact hγ_proj)).1
        (heγ_G'.symm ▸ hγG'_cart)) c' hc'_snd
    have hIso_d'' : letI : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
        IsIso (toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'' u')) := by
      let d''E : DE _⦋0⦌ := strictFiberVertex p ((pullback.fst p b).app (op ⦋0⦌) d'') (by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p) (g := b)) (op ⦋0⦌)) d''
        change p.app (op ⦋0⦌) ((pullback.fst p b).app (op ⦋0⦌) d'') =
          b.app (op ⦋0⦌) ((pullback.snd p b).app (op ⦋0⦌) d'') at h
        rw [hd''_snd, hb0] at h
        exact h)
      have hcE_eq : strictFiberVertex q ((pullback.fst q b).app (op ⦋0⦌) c') (by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := q) (g := b)) (op ⦋0⦌)) c'
          change q.app (op ⦋0⦌) ((pullback.fst q b).app (op ⦋0⦌) c') =
            b.app (op ⦋0⦌) ((pullback.snd q b).app (op ⦋0⦌) c') at h
          rw [hc'_snd, hb0] at h
          exact h) = cE := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst,
            strictFiberVertex_fst, hc'_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hd0E_eq : strictFiberVertex p ((pullback.fst p b).app (op ⦋0⦌) d'0) (by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := p) (g := b)) (op ⦋0⦌)) d'0
          change p.app (op ⦋0⦌) ((pullback.fst p b).app (op ⦋0⦌) d'0) =
            b.app (op ⦋0⦌) ((pullback.snd p b).app (op ⦋0⦌) d'0) at h
          rw [hd'0_snd, hb0] at h
          exact h) = dE := by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, strictFiberVertex_fst,
            hd'0_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      refine isIso_universalMappingMap_over_interval_zero hGq b e0 hb0 c' d'0 d''
        hc'_snd hd'0_snd hd''_snd u' (by rw [← hc'_snd]; exact hu'_snd)
        ((ue.component cE).ofEq hcE_eq.symm (congrArg (Ge.app (op ⦋0⦌)) hd0E_eq.symm)) ?_ ?_
      · change (pullback.fst q (SSet.const e0)).app (op ⦋1⦌) (ue.component cE).edge = _
        rw [hu'_fst]; rfl
      · generalize h1 : strictFiberVertex q ((pullback.fst q b).app (op ⦋0⦌) c') _ = cE' at hcE_eq ⊢
        generalize h2 : strictFiberVertex p ((pullback.fst p b).app (op ⦋0⦌) d'0) _ = d0E' at hd0E_eq ⊢
        subst hcE_eq hd0E_eq
        exact hue cE d''E
    have hIso_d'1 : letI : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
        IsIso (toKanHomotopyCategory.map (UniversalMappingMap G' c' d'0 d'1 u')) :=
      (isIso_universalMappingMap_iff_of_postcompose G' c' d'0 d'' d'1 u' eγ hpostD' hpostC').1 hIso_d''
    let : C'.op.Quasicategory := HigherToposTheory.quasicategory_op
    let : D'.op.Quasicategory := HigherToposTheory.quasicategory_op
    have hψ'_iso : IsIso (toKanHomotopyCategory.map ψ') := by
      rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom),
        hψ'_kan]
      infer_instance
    have hB'_term : IsTerminal (HigherToposTheory.rightMappingSpace
        (opObjEquiv.symm (p'.app (op ⦋0⦌) d'1) : (Δ[1] : SSet.{u}).op _⦋0⦌)
        (opObjEquiv.symm (q'.app (op ⦋0⦌) c'))) := by
      rw [hd'1_snd, hc'_snd]
      exact isTerminal_rightMappingSpace_op_interval_one_zero
    let eB' : (Δ[0] : SSet.{u}) ≅ HigherToposTheory.rightMappingSpace
        (opObjEquiv.symm (p'.app (op ⦋0⦌) d'1) : (Δ[1] : SSet.{u}).op _⦋0⦌)
        (opObjEquiv.symm (q'.app (op ⦋0⦌) c')) :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso hB'_term
    have heB'_eq : isTerminal_rightMappingSpace_op_interval_one_zero.from (Δ[0] : SSet.{u}) ≫
        (simplicialOvercategoryFiberCongr
          (by rw [hc'_snd] : SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
            SSet.const (opObjEquiv.symm (q'.app (op ⦋0⦌) c')))
          (by rw [hd'1_snd] : SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
            SSet.const (opObjEquiv.symm (p'.app (op ⦋0⦌) d'1)))).hom = eB'.hom :=
      hB'_term.hom_ext _ _
    have heB'_comp : ∀ (hr : SSet.const ((opFunctor.map b).app (op ⦋0⦌)
          (opObjEquiv.symm (q'.app (op ⦋0⦌) c'))) = SSet.const (opObjEquiv.symm e0))
        (hz : SSet.const ((opFunctor.map b).app (op ⦋0⦌)
          (opObjEquiv.symm (p'.app (op ⦋0⦌) d'1))) = SSet.const (opObjEquiv.symm e1)),
        eB'.hom ≫
          (HigherToposTheory.rightMappingSpaceMap (opFunctor.map b)
              (opObjEquiv.symm (p'.app (op ⦋0⦌) d'1)) (opObjEquiv.symm (q'.app (op ⦋0⦌) c')) ≫
            (simplicialOvercategoryFiberCongr hr hz).hom) = v := by
      intro hr hz
      rw [← hbv, ← heB'_eq]
      apply simplicialOvercategoryFiber_hom_ext
      rw [simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr,
        simplicialOvercategoryFiberHomEquiv_congr_hom,
        simplicialOvercategoryFiberHomEquiv_comp_rightMappingSpaceMap_congr]
    have hpb_iso {P X0 Y0 Z0 Z' : SSet.{u}} {fst : P ⟶ X0} {snd : P ⟶ Y0}
        {f0 : X0 ⟶ Z0} {g0 : Y0 ⟶ Z0} (pb : IsPullback fst snd f0 g0) (e : Z' ≅ Y0)
        {v0 : Z' ⟶ Z0} (hv : e.hom ≫ g0 = v0) : IsPullback fst (snd ≫ e.inv) f0 v0 :=
      pb.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [← hv])
    have hpbX_v := hpb_iso hpbX' eB' (heB'_comp _ _)
    have hpbY_v := hpb_iso hpbY' eB' (heB'_comp _ _)
    let eX' : HigherToposTheory.rightMappingSpace (opObjEquiv.symm d'1 : D'.op _⦋0⦌)
          (opObjEquiv.symm d'0) ≅ pullback pX v := hpbX_v.isoPullback
    let eY' : HigherToposTheory.rightMappingSpace (opObjEquiv.symm (G'.app (op ⦋0⦌) d'1) : C'.op _⦋0⦌)
          (opObjEquiv.symm c') ≅ pullback pY v := hpbY_v.isoPullback
    have hsq_fib : eX'.hom ≫ pullback.lift (pullback.fst pX v ≫ ψ) (pullback.snd pX v)
          (by rw [Category.assoc, hψ_over, pullback.condition]) = ψ' ≫ eY'.hom := by
      apply pullback.hom_ext
      · calc (eX'.hom ≫ pullback.lift (pullback.fst pX v ≫ ψ) (pullback.snd pX v) _) ≫
              pullback.fst pY v
            = eX'.hom ≫ (pullback.lift (pullback.fst pX v ≫ ψ) (pullback.snd pX v) _ ≫
                pullback.fst pY v) := Category.assoc _ _ _
          _ = (eX'.hom ≫ pullback.fst pX v) ≫ ψ := by rw [pullback.lift_fst, Category.assoc]
          _ = _ ≫ ψ := congrArg (· ≫ ψ) (IsPullback.isoPullback_hom_fst hpbX_v)
          _ = ψ' ≫ _ := hψ'Top.symm
          _ = ψ' ≫ (eY'.hom ≫ pullback.fst pY v) :=
              congrArg (ψ' ≫ ·) (IsPullback.isoPullback_hom_fst hpbY_v).symm
          _ = (ψ' ≫ eY'.hom) ≫ pullback.fst pY v := (Category.assoc _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    have : Fibration (pullback.snd pX v) :=
      LeanFormalizations.Quasicategories.kanFibration_pullback_snd pX v
    have : Fibration (pullback.snd pY v) :=
      LeanFormalizations.Quasicategories.kanFibration_pullback_snd pY v
    have : (pullback pX v).KanComplex := isFibrant_of_fibration (pullback.snd pX v)
    have : (pullback pY v).KanComplex := isFibrant_of_fibration (pullback.snd pY v)
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
    have hcomm := congrArg toKanHomotopyCategory.map hsq_fib
    simp only [Functor.map_comp] at hcomm
    rw [← isIso_comp_left_iff (toKanHomotopyCategory.map eX'.hom), hcomm]
    infer_instance
  have hψ_iso : IsIso (toKanHomotopyCategory.map ψ) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan ψ).2 hψ_heq
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (rightMappingSpaceIso _ _).hom), ← hψ_kan]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Proposition 7.3.2.6. Given locally Cartesian categorical fibrations
`q : C ⟶ E` and `p : D ⟶ E` and a functor `G : D ⟶ C` over `E`, `G` admits a left adjoint
relative to `E` if and only if every fiber functor `G_e : D_e ⟶ C_e` admits a left adjoint and
`G` carries locally `p`-Cartesian edges to locally `q`-Cartesian edges. -/
public theorem exists_relativeLeftAdjoint_iff
    {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (q : C ⟶ E) (p : D ⟶ E) (G : D ⟶ C)
    (hqLoc : IsLocallyCartesianFibration q) (hqCat : IsCategoricalFibration q)
    (hpLoc : IsLocallyCartesianFibration p) (hpCat : IsCategoricalFibration p)
    (hGq : G ≫ q = p) :
    (∃ (F : C ⟶ D) (u : AdjunctionUnitTransformation F G),
        u.IsUnit ∧ u.h ≫ q = fst C Δ[1] ≫ q ∧ F ≫ p = q) ↔
      (∀ e : E _⦋0⦌,
        let DE : SSet.{u} := pullback p (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
        let CE : SSet.{u} := pullback q (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
        let Ge : DE ⟶ CE :=
          pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
            (by rw [Category.assoc, hGq, pullback.condition])
        ∃ Fe : CE ⟶ DE, IsQuasicategoryLeftAdjoint Fe Ge) ∧
      ∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsLocallyCartesianEdge p f → IsLocallyCartesianEdge q (f ≫ G) := by
  have : InnerFibration q := hqLoc.innerFibration
  have : InnerFibration p := hpLoc.innerFibration
  constructor
  · rintro ⟨F, u, hu, huq, hFp⟩
    exact relativeLeftAdjoint_imp_conditions hGq u hu huq hFp
  · rintro ⟨h1, h2⟩
    have huniv : ∀ c : C _⦋0⦌, ∃ (d : D _⦋0⦌) (u : Edge c (G.app (op ⦋0⦌) d)),
        IsUniversalArrow G c d u ∧ q.app (op ⦋1⦌) u.edge = E.σ 0 (q.app (op ⦋0⦌) c) :=
      exists_vertical_universalArrow hqLoc hpLoc hGq h1 h2
    obtain ⟨F, hFG⟩ := exists_quasicategoryLeftAdjoint_of_universalArrows G fun c ↦
      let ⟨d, u, hu, _⟩ := huniv c
      ⟨d, u, hu⟩
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hFG
    have hη_vert : ∀ c : C _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk ((η.component c).map q)) := by
      intro c
      obtain ⟨d, u, hu, hu_vert⟩ := huniv c
      let φ₁ (z : D _⦋0⦌) :
          (HomotopyCategory.mk (F.app (op ⦋0⦌) c) ⟶ HomotopyCategory.mk z) ≃
            (HomotopyCategory.mk c ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) z)) :=
        Equiv.ofBijective _ (AdjunctionUnitTransformation.bijective_component_comp η hη c z)
      let φ₂ (z : D _⦋0⦌) :
          (HomotopyCategory.mk d ⟶ HomotopyCategory.mk z) ≃
            (HomotopyCategory.mk c ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) z)) :=
        Equiv.ofBijective _ (bijective_homMk_comp_map_of_universalArrow G u hu (HomotopyCategory.mk z))
      let α : HomotopyCategory.mk (F.app (op ⦋0⦌) c) ⟶ HomotopyCategory.mk d :=
        (φ₁ d).symm (HomotopyCategory.homMk u)
      let β : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌) c) :=
        (φ₂ (F.app (op ⦋0⦌) c)).symm (HomotopyCategory.homMk (η.component c))
      have hα : HomotopyCategory.homMk (η.component c) ≫ (mapHomotopyCategory G).map α =
          HomotopyCategory.homMk u := (φ₁ d).apply_symm_apply _
      have hβ : HomotopyCategory.homMk u ≫ (mapHomotopyCategory G).map β =
          HomotopyCategory.homMk (η.component c) := (φ₂ _).apply_symm_apply _
      have hαβ : α ≫ β = 𝟙 (HomotopyCategory.mk (F.app (op ⦋0⦌) c)) := by
        apply (φ₁ (F.app (op ⦋0⦌) c)).injective
        change HomotopyCategory.homMk (η.component c) ≫ (mapHomotopyCategory G).map (α ≫ β) =
          HomotopyCategory.homMk (η.component c) ≫
            (mapHomotopyCategory G).map (𝟙 (HomotopyCategory.mk (F.app (op ⦋0⦌) c)))
        rw [Functor.map_comp, ← Category.assoc, hα, hβ, CategoryTheory.Functor.map_id]
        exact (Category.comp_id (HomotopyCategory.homMk (η.component c))).symm
      have hβα : β ≫ α = 𝟙 (HomotopyCategory.mk d) := by
        apply (φ₂ d).injective
        change HomotopyCategory.homMk u ≫ (mapHomotopyCategory G).map (β ≫ α) =
          HomotopyCategory.homMk u ≫ (mapHomotopyCategory G).map (𝟙 (HomotopyCategory.mk d))
        rw [Functor.map_comp, ← Category.assoc, hβ, hα, CategoryTheory.Functor.map_id]
        exact (Category.comp_id (HomotopyCategory.homMk u)).symm
      have : IsIso α := ⟨β, hαβ, hβα⟩
      have hqα : (mapHomotopyCategory q).map (HomotopyCategory.homMk (η.component c)) ≫
            (mapHomotopyCategory q).map ((mapHomotopyCategory G).map α) =
          (mapHomotopyCategory q).map (HomotopyCategory.homMk u) := by
        rw [← CategoryTheory.Functor.map_comp, hα]
      have hu_iso : IsIso ((mapHomotopyCategory q).map (HomotopyCategory.homMk u)) := by
        have hq_edge : (u.map q).edge = (Edge.id (q.app (op ⦋0⦌) c)).edge := hu_vert
        exact isIso_homMk_of_edge_eq (Edge.id (q.app (op ⦋0⦌) c)) (u.map q) hq_edge.symm
          (by rw [HomotopyCategory.homMk_id]; infer_instance)
      have : IsIso ((mapHomotopyCategory q).map ((mapHomotopyCategory G).map α)) := inferInstance
      have : IsIso ((mapHomotopyCategory q).map (HomotopyCategory.homMk (η.component c)) ≫
          (mapHomotopyCategory q).map ((mapHomotopyCategory G).map α)) := by
        rw [hqα]; exact hu_iso
      change IsIso ((mapHomotopyCategory q).map (HomotopyCategory.homMk (η.component c)))
      exact IsIso.of_isIso_comp_right _ ((mapHomotopyCategory q).map ((mapHomotopyCategory G).map α))
    obtain ⟨F', hF'p, μ, hμ, hμq⟩ :=
      (exists_leftAdjoint_over_iff
        (categoricalFibrations_of_isCategoricalFibration hpCat)
        (categoricalFibrations_of_isCategoricalFibration hqCat) hGq).1 ⟨F, η, hη, hη_vert⟩
    exact ⟨F', μ, hμ, hμq, hF'p⟩

end

end HigherAlgebra.Adjunction
