module

public import HigherAlgebra.Quasicategory.HomotopyPullbackFibers
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Strict lifts of homotopy pullback squares

Consider a homotopy pullback square of ∞-categories whose right side `p' : X' ⟶ Y'` is a
categorical fibration, and replace `p'` by an equivalent categorical fibration `p : X ⟶ Y`. The
top side then lifts to `X`. The lift can be chosen so that the new square commutes strictly, and so
that its comparison with the old top side is a homotopy over `Y'`. The new square is again a
homotopy pullback, and the comparison restricts to the fibers.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory.SliceClassification (homEdge)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Let `R` be the pullback of a categorical fibration `p : X ⟶ Y` along `t`. Two maps to `R` with
the same projection to `T` are homotopic if their projections to `X` are related by a homotopy over
`Y` whose components are equivalences. -/
theorem areHomotopic_of_isPullback {K R X T Y : SSet.{u}} [X.Quasicategory] [T.Quasicategory]
    [Y.Quasicategory] {k : R ⟶ X} {v : R ⟶ T} {p : X ⟶ Y} {t : T ⟶ Y} (s : IsPullback k v p t)
    (hp : categoricalFibrations p) {f g : K ⟶ R} (hv : f ≫ v = g ≫ v)
    {f' g' : K ⟶ X} (hf : f ≫ k = f') (hg : g ≫ k = g') (H : SSet.Homotopy f' g')
    (hH : H.h ≫ p = fst K Δ[1] ≫ f' ≫ p)
    (hi : ∀ x, IsIso (homMk (homEdge H x))) : AreHomotopic f g := by
  subst hf hg
  obtain ⟨_, hv'⟩ := SSet.quasicategory_and_isofibration_of_isPullback
    s ((categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp)
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    ((categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp)).1
  have : InnerFibration v := ((quasicategoryIsofibrations_iff v).1 hv').1
  have w : H.h ≫ p = (fst K Δ[1] ≫ f ≫ v) ≫ t := by
    rw [hH, Category.assoc, Category.assoc, Category.assoc, s.w]
  let G : SSet.Homotopy f g :=
    { h := s.lift H.h _ w
      h₀ := by
        refine s.hom_ext ?_ ?_
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (s.lift_fst _ _ w)).trans H.h₀)
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (s.lift_snd _ _ w)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f ≫ v) (ι₀_fst _))))
      h₁ := by
        refine s.hom_ext ?_ ?_
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (s.lift_fst _ _ w)).trans H.h₁)
        · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (s.lift_snd _ _ w)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f ≫ v) (ι₁_fst _)).trans hv)))
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine SliceClassification.areHomotopic_of_homotopy G fun x ↦ ?_
  refine (isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge (p := v) _ ?_ ?_)
  · refine isCocartesianEdge_of_isPullback s _ ?_
    have := isCocartesianEdge_of_isIso_homMk p (homEdge H x)
    rw [SliceClassification.homEdge_yoneda] at this ⊢
    rwa [Category.assoc, s.lift_fst]
  · refine ⟨(Edge.InvStruct.invStructId ((f ≫ v).app (op ⦋0⦌) x)).ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [← SliceClassification.homEdge_homotopyPostcomp, SliceClassification.homEdge_yoneda]
    have e : (SliceClassification.homotopyPostcomp v G).h = fst K Δ[1] ≫ f ≫ v := s.lift_snd _ _ w
    rw [e, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact HigherToposTheory.yonedaEquiv_symm_id_edge _

/-- Let `p : X ⟶ Y` and `p' : X' ⟶ Y'` be categorical fibrations of ∞-categories and let `l` be an
equivalence from `X` to `X'` over an equivalence `c` from `Y` to `Y'`. Then a map `a : P ⟶ X'` and a
map `b : P ⟶ Y` over `Y'` come from one map `F : P ⟶ X` over `Y`, up to a homotopy over `Y'` from
`F ≫ l` to `a`. -/
theorem exists_strictLift_of_categoricalEquivalences {P X Y X' Y' : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] [X'.Quasicategory] [Y'.Quasicategory] {p : X ⟶ Y} {p' : X' ⟶ Y'}
    {l : X ⟶ X'} {c : Y ⟶ Y'} (w : l ≫ p' = p ≫ c) (hp : categoricalFibrations p)
    (hp' : categoricalFibrations p') (hl : categoricalEquivalences l)
    (hc : categoricalEquivalences c) {a : P ⟶ X'} {b : P ⟶ Y} (h : a ≫ p' = b ≫ c) :
    ∃ F : P ⟶ X, F ≫ p = b ∧ ∃ H : SSet.Homotopy (F ≫ l) a,
      H.h ≫ p' = fst P Δ[1] ≫ b ≫ c ∧
        ∀ x, IsIso (homMk (homEdge H x)) := by
  let Q := pullback p' c
  have hQ := SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback p' c)
    ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp')
  have : Q.Quasicategory := hQ.1
  have hs := (categoricalFibrations_iff_quasicategoryIsofibrations (pullback.snd p' c)).2 hQ.2
  have hp₀ := (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp
  have hp₁ := (categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp'
  let e : X ⟶ Q := pullback.lift l p w
  have he : categoricalEquivalences e := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback p (𝟙 X) (𝟙 Y) p)
    (IsPullback.of_hasPullback p' c).flip hp₀ hp₁ (r := 𝟙 Y) (p := c) (q := l)
    rfl w.symm (categoricalEquivalences.id_mem _) hc hl
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
    ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_categoricalEquivalences_overMappingSpace_comp (a := b)
    (pullback.lift_snd l p w : e ≫ pullback.snd p' c = p) he hp hs
  have : InnerFibration (Over.mk p).hom := ((quasicategoryIsofibrations_iff p).1 hp₀).1
  have : InnerFibration (Over.mk (pullback.snd p' c)).hom :=
    ((quasicategoryIsofibrations_iff _).1 hQ.2).1
  have : (overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have : (overMappingSpace (Over.mk b) (Over.mk (pullback.snd p' c))).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ b
  have := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Φ).1 eΦ).1
  let m : Over.mk b ⟶ Over.mk (pullback.snd p' c) :=
    Over.homMk (pullback.lift a b h) (pullback.lift_snd _ _ _)
  let y := (overMappingSpaceVertexEquiv _ _).symm m
  let x := HomotopyCategory.objEquiv
    ((mapHomotopyCategory Φ).objPreimage (HomotopyCategory.mk y))
  have i : HomotopyCategory.mk (Φ.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y :=
    (mapHomotopyCategory Φ).objObjPreimageIso (HomotopyCategory.mk y)
  have : (Over.mk (pullback.snd p' c)).left.Quasicategory := hQ.1
  obtain ⟨H, hH, hi⟩ := exists_homotopy_of_iso i
  let F : P ⟶ X := (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) x).left
  have hF : F ≫ p = b := Over.w (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) x)
  have hx : (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk (pullback.snd p' c))
      (Φ.app (op ⦋0⦌) x)).left = F ≫ e := by
    have hF' : F = _ := overMappingSpaceVertexEquiv_left x
    rw [overMappingSpaceVertexEquiv_left, hF', Equiv.symm_apply_eq,
      ← functionSpaceVertexEquiv_post]
    refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hΦ (op ⦋0⦌)) x).trans ?_
    exact congrArg (((ihom P).map e).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm
  have hy : (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk (pullback.snd p' c)) y).left =
      pullback.lift a b h := congrArg (·.left) (Equiv.apply_symm_apply _ m)
  have key : ∀ {f g : P ⟶ Q} (G : SSet.Homotopy f g), f = F ≫ e → g = pullback.lift a b h →
      G.h ≫ pullback.snd p' c = fst P Δ[1] ≫ b → (∀ x, IsIso (homMk (homEdge G x))) →
      ∃ H : SSet.Homotopy (F ≫ l) a, H.h ≫ p' = fst P Δ[1] ≫ b ≫ c ∧
        ∀ x, IsIso (homMk (homEdge H x)) := by
    rintro _ _ G rfl rfl hG hi
    have h₀ : (F ≫ e) ≫ pullback.fst p' c = F ≫ l := by
      rw [Category.assoc, pullback.lift_fst]
    have h₁ : pullback.lift a b h ≫ pullback.fst p' c = a := pullback.lift_fst _ _ _
    have key' : ∀ {f g : P ⟶ X'} (K : SSet.Homotopy f g), f = F ≫ l → g = a →
        K.h ≫ p' = fst P Δ[1] ≫ b ≫ c → (∀ x, IsIso (homMk (homEdge K x))) →
        ∃ H : SSet.Homotopy (F ≫ l) a, H.h ≫ p' = fst P Δ[1] ≫ b ≫ c ∧
          ∀ x, IsIso (homMk (homEdge H x)) := by
      rintro _ _ K rfl rfl hK hi
      exact ⟨K, hK, hi⟩
    refine key' (SliceClassification.homotopyPostcomp (pullback.fst p' c) G) h₀ h₁ ?_ fun x ↦ ?_
    · change (G.h ≫ pullback.fst p' c) ≫ p' = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, hG, Category.assoc]
    · rw [SliceClassification.homEdge_homotopyPostcomp]
      have := hi x
      exact (inferInstance : IsIso ((mapHomotopyCategory (pullback.fst p' c)).map
        (homMk (homEdge G x))))
  exact ⟨F, hF, key H hx hy hH hi⟩

/-- Let the square of `a`, `b`, `p'` and `q ≫ c` be a homotopy pullback. Let `p` be a categorical
fibration that is equivalent to `p'` by `l` and `c`. Then there is a homotopy pullback square of
`F`, `b`, `p` and `q` such that `F ≫ l` is homotopic to `a`. On the base changes along a map
`t : T ⟶ B`, the map induced by `F`, followed by the map induced by `l`, is homotopic to the map
induced by `a`. -/
theorem exists_isJoyalHomotopyPullback_strictLift {P B X Y X' Y' : SSet.{u}} [P.Quasicategory]
    [B.Quasicategory] [X.Quasicategory] [Y.Quasicategory] [X'.Quasicategory] [Y'.Quasicategory]
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {l : X ⟶ X'} {c : Y ⟶ Y'} (w : l ≫ p' = p ≫ c)
    (hp : categoricalFibrations p) (hp' : categoricalFibrations p')
    (hl : categoricalEquivalences l) (hc : categoricalEquivalences c)
    {a : P ⟶ X'} {b : P ⟶ B} {q : B ⟶ Y} {sq : CommSq a b p' (q ≫ c)}
    (hsq : IsJoyalHomotopyPullback sq) :
    ∃ (F : P ⟶ X) (sq' : CommSq F b p q), IsJoyalHomotopyPullback sq' ∧ AreHomotopic (F ≫ l) a ∧
      ∀ {T L R R' : SSet.{u}} [T.Quasicategory] {t : T ⟶ B} {t₁ : T ⟶ Y} {t₂ : T ⟶ Y'}
        (_ : t ≫ q = t₁) (_ : t₁ ≫ c = t₂) {j : L ⟶ P} {k : R ⟶ X} {v : R ⟶ T} {k' : R' ⟶ X'}
        {v' : R' ⟶ T} (_ : IsPullback k v p t₁) (_ : IsPullback k' v' p' t₂) {m : L ⟶ R}
        {n : R ⟶ R'} {m' : L ⟶ R'} (_ : m ≫ k = j ≫ F) (_ : n ≫ k' = k ≫ l) (_ : n ≫ v' = v)
        (_ : m' ≫ k' = j ≫ a) (_ : m' ≫ v' = m ≫ v) (_ : (m ≫ v) ≫ t = j ≫ b),
        AreHomotopic (m ≫ n) m' := by
  have hsq' : a ≫ p' = (b ≫ q) ≫ c := by rw [sq.w, Category.assoc]
  obtain ⟨F, hF, H, hH, hi⟩ := exists_strictLift_of_categoricalEquivalences w hp hp' hl hc hsq'
  have hp₀ := (categoricalFibrations_iff_quasicategoryIsofibrations p).1 hp
  have hp₁ := (categoricalFibrations_iff_quasicategoryIsofibrations p').1 hp'
  have sq' : CommSq F b p q := ⟨hF⟩
  let G : P ⟶ pullback p q := pullback.lift F b hF
  let θ : pullback p q ⟶ pullback p' (q ≫ c) :=
    pullback.lift (pullback.fst p q ≫ l) (pullback.snd p q) (by
      rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc])
  have hθ : categoricalEquivalences θ := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback p q).flip (IsPullback.of_hasPullback p' (q ≫ c)).flip hp₀ hp₁
    (r := 𝟙 B) (p := c) (q := l) (Category.id_comp _).symm w.symm
    (categoricalEquivalences.id_mem _) hc hl
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) (pullback.lift_fst _ _ _)
  have hG₀ := (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq (𝟙 X') (𝟙 B)
    (Category.id_comp p') (Category.id_comp (q ≫ c)) hp' (MorphismProperty.id_mem _ _)
    (MorphismProperty.id_mem _ _)).1 ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 hsq)
  have := (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback p' (q ≫ c)) hp₁).1
  have hGθ : AreHomotopic (G ≫ θ) (joyalPullbackGap sq (𝟙 X') (𝟙 B) (Category.id_comp p')
      (Category.id_comp (q ≫ c))) := by
    refine areHomotopic_of_isPullback (IsPullback.of_hasPullback p' (q ≫ c)) hp' ?_ ?_ ?_ H ?_ hi
    · rw [joyalPullbackGap_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    · rw [joyalPullbackGap_fst, Category.comp_id]
    · rw [hH, Category.assoc F, w, ← Category.assoc F, hF]
  have hG : categoricalEquivalences G := categoricalEquivalences.of_postcomp G θ hθ
    ((PresheafToposCotensors.categoricalEquivalences_iff_of_areHomotopic' hGθ).2 hG₀)
  refine ⟨F, sq', ?_, SliceClassification.areHomotopic_of_homotopy H hi, ?_⟩
  · refine (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq').1
      ((isJoyalHomotopyCartesian_iff_of_fibrantCospan sq' (𝟙 X) (𝟙 B) (Category.id_comp p)
        (Category.id_comp q) hp (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)).2 ?_)
    convert hG using 1
    exact pullback.hom_ext (by simp [G]) (by simp [G])
  · intro T L R R' _ t t₁ t₂ ht ht' j k v k' v' s s' m n m' hm hn hnv hm' hv hb
    refine areHomotopic_of_isPullback s' hp' ?_ ?_ hm'
      (SliceClassification.homotopyPrecomp j H) ?_ fun x ↦ ?_
    · rw [hv, Category.assoc, hnv]
    · rw [Category.assoc, hn, ← Category.assoc, hm, Category.assoc]
    · change (j ▷ Δ[1] ≫ H.h) ≫ p' = _
      rw [Category.assoc, hH, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc j,
        Category.assoc F, w, ← Category.assoc F, hF]
    · rw [SliceClassification.homEdge_homotopyPrecomp]
      exact hi _

end HigherAlgebra.Quasicategory
