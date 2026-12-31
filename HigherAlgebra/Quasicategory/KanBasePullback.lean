module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Homotopy pullbacks over a Kan base

A categorical fibration over a Kan complex need not be a Kan fibration.
To compute its pullback along a map of Kan complexes, first resolve the map
between Kan complexes. This change of base gives a categorical equivalence
by Cartesian base change. Resolving the other leg then gives a weak homotopy
equivalence by right properness of the Kan–Quillen model structure.
-/

open CategoryTheory Limits HigherToposTheory SSet HomotopicalAlgebra
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)

universe u

namespace HigherAlgebra.Quasicategory

attribute [local instance] kanQuillenModelCategory

/-- Pulling back a weak equivalence of Kan complexes along a Cartesian fibration
gives a weak homotopy equivalence. -/
private theorem weakEquivalence_of_cartesian_baseChange
    {P Y K X : SSet.{u}} [K.KanComplex] [X.KanComplex]
    {a : P ⟶ Y} {b : P ⟶ K} {p : Y ⟶ X} {q : K ⟶ X}
    (sq : IsPullback a b p q) (hp : IsCartesianFibration p) (hq : WeakEquivalence q) :
    WeakEquivalence a := by
  have he : categoricalEquivalences q :=
    (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso q).2
      ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map q).1
        ((weakEquivalence_iff q).1 hq)⟩
  have hc := isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q he)
  have : WeakEquivalence (pullback.fst p q) := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hc.categoricalEquivalences)
  rw [← sq.isoPullback_hom_fst]
  infer_instance

/-- Pullback of a categorical fibration along a map of Kan complexes computes
the Kan–Quillen homotopy pullback. Only the base and the domain of the
change-of-base map have to be Kan complexes. -/
public theorem isHomotopyPullback_of_categoricalFibration_of_kan
    {P Y K X : SSet.{u}} [K.KanComplex] [X.KanComplex]
    {a : P ⟶ Y} {b : P ⟶ K} {p : Y ⟶ X} {q : K ⟶ X}
    (sq : IsPullback a b p q) (hp : IsCategoricalFibration p) :
    IsHomotopyPullback sq.toCommSq := by
  have hc : IsCartesianFibration p := by
    apply isCartesianFibration_iff_categoricalFibrations_of_kanComplex.mpr
    intro A B i hi
    have : Mono i := hi.1
    exact hp i (.of_categoricalEquivalences _ hi.2)
  let F := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) p
  let G := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) q
  have hf : Fibration F.p := (fibration_iff _).2 F.hp
  have hg : Fibration G.p := (fibration_iff _).2 G.hp
  have hi : WeakEquivalence F.i := (weakEquivalence_iff _).2 F.hi.2
  have hj : WeakEquivalence G.i := (weakEquivalence_iff _).2 G.hi.2
  have : G.Z.KanComplex := isFibrant_of_fibration G.p
  let R : FibrantCospanResolution p q :=
    { base := X, left := F.Z, right := G.Z, f := F.p, g := G.p
      k := 𝟙 X, i := F.i, j := G.i
      i_f := F.fac.trans (Category.comp_id _).symm
      j_g := G.fac.trans (Category.comp_id _).symm
      fibrant_base := inferInstance
      fibration_f := hf, fibration_g := hg
      weakEquivalence_k := inferInstance
      weakEquivalence_i := hi, weakEquivalence_j := hj }
  -- First replace K over X. The map from the given pullback is over G.i.
  let r : P ⟶ pullback p G.p :=
    pullback.lift a (b ≫ G.i) (by rw [Category.assoc, G.fac, sq.w])
  have hr : IsPullback r b (pullback.snd p G.p) G.i := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p G.p)
    simpa only [r, pullback.lift_fst, G.fac] using sq
  have : WeakEquivalence r := weakEquivalence_of_cartesian_baseChange hr
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p G.p) hc) hj
  -- Now replace Y. Here the map of pullbacks is over F.i along a Kan fibration.
  let s : pullback p G.p ⟶ pullback F.p G.p :=
    pullback.lift (pullback.fst p G.p ≫ F.i) (pullback.snd p G.p)
      (by rw [Category.assoc, F.fac, pullback.condition])
  have hs : IsPullback (pullback.fst p G.p) s F.i (pullback.fst F.p G.p) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback F.p G.p)
    simpa only [s, pullback.lift_snd, F.fac] using IsPullback.of_hasPullback p G.p
  have : WeakEquivalence s := (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper
    hs inferInstance hi
  apply (isHomotopyPullback_iff _ R).2
  have hcomp : R.comparison sq.toCommSq = r ≫ s := by
    apply pullback.hom_ext
    · refine (R.comparison_fst sq.toCommSq).trans ?_
      change a ≫ F.i = (r ≫ s) ≫ pullback.fst F.p G.p
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · refine (R.comparison_snd sq.toCommSq).trans ?_
      change b ≫ G.i = (r ≫ s) ≫ pullback.snd F.p G.p
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [hcomp]
  infer_instance

end HigherAlgebra.Quasicategory
