module

public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

open CategoryTheory Limits SSet HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

/-- Base change along `t` induces a categorical equivalence from `L` to `R`
when the original square is a Joyal homotopy pullback and `b` and `p` are categorical fibrations. -/
public theorem categoricalEquivalences_of_joyalHomotopyPullback
    {P X B Y : SSet.{u}} [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    {sq : CommSq a b p q} (hsq : IsJoyalHomotopyPullback sq)
    (hb : categoricalFibrations b) (hp : categoricalFibrations p)
    {T L R : SSet.{u}} [T.Quasicategory] {t : T ⟶ B} {t' : T ⟶ Y} (ht : t ≫ q = t')
    {j : L ⟶ P} {uL : L ⟶ T} {k : R ⟶ X} {uR : R ⟶ T}
    (sL : IsPullback j uL b t) (sR : IsPullback k uR p t')
    {m : L ⟶ R} (hmX : m ≫ k = j ≫ a) (hmT : m ≫ uR = uL) :
    categoricalEquivalences m := by
  let F : P ⟶ pullback p q :=
    joyalPullbackGap sq (𝟙 X) (𝟙 B) (Category.id_comp p) (Category.id_comp q)
  have hF : categoricalEquivalences F :=
    (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq (p' := p) (q' := q)
      (𝟙 X) (𝟙 B) (Category.id_comp p) (Category.id_comp q) hp
      (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)).mp
      ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).mpr hsq)
  have hFX : F ≫ pullback.fst p q = a := by
    simp only [F, joyalPullbackGap_fst, Category.comp_id]
  have hFB : F ≫ pullback.snd p q = b := by
    simp only [F, joyalPullbackGap_snd, Category.comp_id]
  have sp : IsPullback (pullback.fst p q) (pullback.snd p q) p q :=
    IsPullback.of_hasPullback p q
  have hp' := (categoricalFibrations_iff_quasicategoryIsofibrations p).mp hp
  have hq' := (quasicategory_and_isofibration_of_isPullback sp hp').2
  let r : R ⟶ pullback p q := pullback.lift k (uR ≫ t) (by
    rw [Category.assoc, ht]
    exact sR.w)
  have hrX : r ≫ pullback.fst p q = k := by simp only [r, pullback.lift_fst]
  have hrB : r ≫ pullback.snd p q = uR ≫ t := by simp only [r, pullback.lift_snd]
  have sR' : IsPullback r uR (pullback.snd p q) t := by
    refine IsPullback.of_right ?_ hrB sp
    simpa only [hrX, ht] using sR
  refine categoricalEquivalences_of_isPullback
    ((categoricalFibrations_iff_quasicategoryIsofibrations b).mp hb) hq' hFB hF sL sR'
    hmT ?_
  apply pullback.hom_ext
  · simpa only [Category.assoc, hrX, hFX] using hmX
  · simp only [Category.assoc, hrB, hFB]
    rw [← Category.assoc, hmT, sL.w]

end HigherAlgebra.Quasicategory
