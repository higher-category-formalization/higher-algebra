module

public import HigherAlgebra.Operad.Corolla.Basic
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherAlgebra.Quasicategory.MapsOverSections
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FreeResolution
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Corolla.Restriction
import HigherAlgebra.Fibrations.SectionsOfInnerFibrations
import HigherAlgebra.Operad.Product
import HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherAlgebra.Quasicategory.MapsOverRestrictionFibers
import HigherAlgebra.Operad.OperadFibrationPullback
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.PresentableRightLimitSections

/-!
# Restriction of relative algebras

Let `q : Z ⟶ S` be a fibration of ∞-operads and `a : Q ⟶ S` a map of ∞-operads. The algebras over
`Q` are the maps of ∞-operads `Q ⟶ Z` over `S`. We show that they are determined by their
restriction to smaller simplicial sets in two cases.

* If `Q` lives over the trivial ∞-operad, we restrict to the objects over `⟨1⟩`
  (`categoricalEquivalences_restrictTo_unary`).
* If `Q` is coCartesian over the corolla operad, we restrict to the active edge and to the input
  colors (`exists_trivialKanFibrations_corolla`).

Both follow from the case `Q = S` by base change of `q` along `a`.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite
  SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open FinitePointed (atMostOnePreimage)
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint (isOperadMap_iff_precomp_iso)
open Corolla
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

public section

section BaseChange

variable {Q B S Z : SSet.{u}} {s : S ⟶ FinitePointed.nerve.{u}} {a : Q ⟶ S} {q : Z ⟶ S}

/-- Relative algebras in `Z` over `S` are relative algebras in the base change `Z ×_S Q` over
`Q`. -/
private theorem exists_relativeAlgebra_baseChange {m : Q ⟶ FinitePointed.nerve.{u}}
    (hm : a ≫ s = m) (hInert : ∀ e, IsInertEdge (pullback.snd q a ≫ m) e ↔
      IsInertEdge (q ≫ s) (e ≫ pullback.fst q a) ∧ IsInertEdge m (e ≫ pullback.snd q a))
    {i : B ⟶ Q} {b : B ⟶ S} (hb : i ≫ a = b) {n : B ⟶ FinitePointed.nerve.{u}} (hn : i ≫ m = n)
    (hi : IsOperadMap n m i) :
    ∃ l : (relativeAlgebraSubcomplex s b q : SSet.{u}) ⟶
        (mapsOverSubcomplex i (pullback.snd q a) (IsOperadMap n (pullback.snd q a ≫ m)) : SSet.{u}),
      IsIso l ∧ l ≫ (mapsOverSubcomplex i (pullback.snd q a) _).ι =
        (relativeAlgebraSubcomplex s b q).ι ≫ sectionSpaceBaseChange q a i b hb := by
  refine exists_mapsOverSubcomplex_isIso _ fun g x ↦ ?_
  have h₁ := sectionAt_baseChange_fst a hb g x
  have h₂ := sectionAt_comp (g ≫ sectionSpaceBaseChange q a i b hb) x
  have h₃ := sectionAt_comp g x
  generalize sectionAt g x = F at *
  generalize sectionAt (g ≫ sectionSpaceBaseChange q a i b hb) x = G at *
  have hbs : b ≫ s = n := by rw [← hb, Category.assoc, hm, hn]
  rw [hbs]
  refine and_congr (iff_of_true ?_ ?_) (forall₂_congr fun e he ↦ ?_)
  · rw [reassoc_of% h₃, hbs]
  · rw [reassoc_of% h₂, hn]
  · rw [hInert, Category.assoc, Category.assoc, h₁, h₂]
    exact (and_iff_left (hi.2 e he)).symm

/-- The members of a family of relative algebras are maps of ∞-operads. -/
theorem isOperadMap_sectionAt {K : SSet.{u}} (g : K ⟶ (relativeAlgebraSubcomplex s a q : SSet.{u}))
    (x : K _⦋0⦌) : IsOperadMap (a ≫ s) (q ≫ s)
      (sectionAt (g ≫ (relativeAlgebraSubcomplex s a q).ι) x) :=
  prop_sectionAt (P := IsOperadMap (a ≫ s) (q ≫ s)) g x

/-- A relative algebra is a vertex of the simplicial set of relative algebras. -/
theorem exists_relativeAlgebra_sectionAt_eq {F : Q ⟶ Z} (hF : F ≫ q = a)
    (h : IsOperadMap (a ≫ s) (q ≫ s) F) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ (relativeAlgebraSubcomplex s a q : SSet.{u}),
      ∀ x, sectionAt (v ≫ (relativeAlgebraSubcomplex s a q).ι) x = F := by
  obtain ⟨v, hv⟩ := exists_sectionAt_eq F hF
  obtain ⟨v, rfl⟩ := (exists_comp_mapsOverSubcomplex_ι_iff
    (P := IsOperadMap (a ≫ s) (q ≫ s)) v).2 fun x ↦ (hv x).symm ▸ h
  exact ⟨v, hv⟩

/-- A map of ∞-operads `k` restricts relative algebras. -/
theorem exists_relativeAlgebra_restrictTo {A : SSet.{u}} {b : A ⟶ S} (k : A ⟶ Q) (h : k ≫ a = b)
    (hk : IsOperadMap (b ≫ s) (a ≫ s) k) :
    ∃ l : (relativeAlgebraSubcomplex s a q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s b q : SSet.{u}),
      l ≫ (relativeAlgebraSubcomplex s b q).ι =
        (relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q k h :=
  exists_mapsOverSubcomplex_map _ fun g x hg ↦ by
    rw [sectionAt_restrictTo]
    exact hk.comp hg

/-- An isomorphism over `S` gives an isomorphism of relative algebras. -/
private theorem exists_relativeAlgebra_isIso {A : SSet.{u}} {b : A ⟶ S} (e : A ≅ Q)
    (h : e.hom ≫ a = b) :
    ∃ l : (relativeAlgebraSubcomplex s a q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s b q : SSet.{u}),
      IsIso l ∧ l ≫ (relativeAlgebraSubcomplex s b q).ι =
        (relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q e.hom h :=
  exists_mapsOverSubcomplex_isIso _ fun g x ↦ by
    rw [sectionAt_restrictTo]
    exact (isOperadMap_iff_precomp_iso _ _ _ e (by rw [← h, Category.assoc]) _).symm

private theorem trivialKanFibrations_of_iso {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (i : A ⟶ A') [IsIso i] (j : B ⟶ B') [IsIso j] (h : f ≫ j = i ≫ f')
    (hf : trivialKanFibrations f') : trivialKanFibrations f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf ⊢
  rw [(IsIso.eq_comp_inv j).2 h]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2
    ((MorphismProperty.cancel_left_of_respectsIso _ _ _).2 hf)

private theorem eq_ι_comp_restrictTo {A B X T : SSet.{u}} {b : B ⟶ T} {p : X ⟶ T}
    {P : (B ⟶ X) → Prop} {k : A ⟶ B} {a : A ⟶ T} (hk : k ≫ b = a)
    {f : (mapsOverSubcomplex b p P : SSet.{u}) ⟶ sectionSpace p a}
    (h : f ≫ pullback.fst _ _ = mapsOverInclusion b p P ≫ (pre k).app X) :
    f = (mapsOverSubcomplex b p P).ι ≫ sectionSpaceRestrictTo p k hk :=
  pullback.hom_ext (by rw [Category.assoc, sectionSpaceRestrictTo_fst]; exact h)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem restrictTo_baseChange_comm {B₀ B₁ C₀ C₁ : SSet.{u}} {j : C₀ ⟶ C₁} {k : B₀ ⟶ B₁}
    {e₀ : B₀ ⟶ C₀} {e₁ : B₁ ⟶ C₁} (h : e₀ ≫ j = k ≫ e₁) {i₀ : B₀ ⟶ Q} {i₁ : B₁ ⟶ Q}
    (hk : k ≫ i₁ = i₀) {b₀ : C₀ ⟶ S} {b₁ : C₁ ⟶ S} (hb : j ≫ b₁ = b₀) {c₀ : B₀ ⟶ S} {c₁ : B₁ ⟶ S}
    (h₀ : e₀ ≫ b₀ = c₀) (h₁ : e₁ ≫ b₁ = c₁) (hc₀ : i₀ ≫ a = c₀) (hc₁ : i₁ ≫ a = c₁) :
    sectionSpaceRestrictTo q j hb ≫ sectionSpaceRestrictTo q e₀ h₀ ≫
        sectionSpaceBaseChange q a i₀ _ hc₀ =
      (sectionSpaceRestrictTo q e₁ h₁ ≫ sectionSpaceBaseChange q a i₁ _ hc₁) ≫
        sectionSpaceRestrictTo (pullback.snd q a) k hk := by
  rw [Category.assoc, ← Fibrations.sectionSpaceRestrictTo_baseChange q a k hk hc₁ hc₀
    (by rw [← hc₀, ← hk, Category.assoc, hc₁]), ← Category.assoc, ← Category.assoc,
    sectionSpaceRestrictTo_comm q h]

/-- If restriction of sections of the base change `Z ×_S Q ⟶ Q` along `i` is a trivial Kan fibration
on the maps of ∞-operads, then so is restriction of relative algebras in `Z` along `i`. -/
private theorem trivialKanFibrations_restrictTo_of_baseChange {m : Q ⟶ FinitePointed.nerve.{u}}
    (hm : a ≫ s = m) (hInert : ∀ e, IsInertEdge (pullback.snd q a ≫ m) e ↔
      IsInertEdge (q ≫ s) (e ≫ pullback.fst q a) ∧ IsInertEdge m (e ≫ pullback.snd q a))
    {B' : SSet.{u}} (e : B' ≅ B) {i : B ⟶ Q} {i' : B' ⟶ Q} (he : e.hom ≫ i = i') {b : B ⟶ S}
    (hb : i ≫ a = b)
    {θ : (mapsOverSubcomplex (𝟙 Q) (pullback.snd q a) (IsOperadMap m (pullback.snd q a ≫ m)) :
      SSet.{u}) ⟶ sectionSpace (pullback.snd q a) i'}
    (h : θ ≫ pullback.fst _ _ = mapsOverInclusion _ _ _ ≫ (pre i').app _)
    (hθ : trivialKanFibrations θ) :
    trivialKanFibrations ((relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q i hb) := by
  obtain ⟨I, hI, hIι⟩ := exists_relativeAlgebra_baseChange (q := q) hm hInert (Category.id_comp a)
    (Category.id_comp _) (IsOperadMap.id _)
  refine trivialKanFibrations_of_iso I (sectionSpaceRestrictTo q e.hom rfl ≫
    sectionSpaceBaseChange q a i' _ (by rw [← he, Category.assoc, hb])) ?_ hθ
  have h' := restrictTo_baseChange_comm (q := q) (he.trans (Category.comp_id _).symm)
    (Category.comp_id _) hb rfl (Category.id_comp a) (by rw [← he, Category.assoc, hb])
    (Category.id_comp a)
  rw [sectionSpaceRestrictTo_id, Category.id_comp] at h'
  rw [eq_ι_comp_restrictTo (Category.comp_id _) h, reassoc_of% hIι, Category.assoc, h']

end BaseChange

section Unary

variable {Q Q₁ Z S : SSet.{u}} [Q.Quasicategory] [Z.Quasicategory] [S.Quasicategory]
  {s : S ⟶ FinitePointed.nerve.{u}} {a : Q ⟶ S} {q : Z ⟶ S}

/-- Let `Q` be an ∞-operad over the trivial ∞-operad. Then maps of ∞-operads from `Q` to an
∞-operad `Z` are determined by their restriction to the objects over `⟨1⟩`. -/
theorem trivialKanFibrations_restrictTo_unary
    {d : Q ⟶ nerve (WideSubcategory FinitePointed.inert.{u})}
    (hQ : IsInfinityOperad (d ≫ trivialOperad)) {z : Z ⟶ FinitePointed.nerve.{u}}
    (hZ : IsInfinityOperad z) {t : Q₁ ⟶ Δ[0]} {i : Q₁ ⟶ Q}
    (sq : IsPullback i t d (SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩)))
    {b : Q₁ ⟶ FinitePointed.nerve.{u}} (hb : i ≫ d ≫ trivialOperad = b) :
    trivialKanFibrations ((mapsOverSubcomplex (d ≫ trivialOperad) z
      (IsOperadMap (d ≫ trivialOperad) z)).ι ≫ sectionSpaceRestrictTo z i hb) := by
  have hr : Subcomplex.range (d ≫ trivialOperad) ≤ Subcomplex.range trivialOperad := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨d.app n x, rfl⟩
  obtain ⟨_, hT, -, hInert⟩ := hZ.of_isPullback_nerve (IsPullback.of_hasPullback z _) hQ
  obtain ⟨θ, h, hθ⟩ := exists_trivialKanFibrations_restriction_overOne hQ hr
    (hZ.1.isCocartesianFibration_of_isPullback_comp (IsPullback.of_hasPullback z _)) hT
  have pb := sq.paste_vert isPullback_trivialOperad_one
  rw [Category.comp_id] at pb
  have pb' := isPullback_fullSubcategory_overOne hr
  exact trivialKanFibrations_restrictTo_of_baseChange (s := 𝟙 _) (Category.comp_id _) hInert
    (pb'.isoIsPullback _ _ pb) (pb'.isoIsPullback_hom_fst _ _ pb) hb h hθ

private theorem exists_isIso_mapsOverSubcomplex_true {A B X : SSet.{u}} (b : A ⟶ B) (p : X ⟶ B) :
    ∃ l : sectionSpace p b ⟶ (mapsOverSubcomplex b p (fun _ ↦ True) : SSet.{u}), IsIso l ∧
      l ≫ (mapsOverSubcomplex b p (fun _ ↦ True)).ι = 𝟙 _ := by
  obtain ⟨l, hl⟩ := (exists_comp_mapsOverSubcomplex_ι_iff (P := fun _ ↦ True)
    (𝟙 (sectionSpace p b))).2 fun _ ↦ trivial
  exact ⟨l, ⟨_, hl, (cancel_mono (Subcomplex.ι _)).1 (by simp [hl])⟩, hl⟩

/-- Let `Q` be an ∞-operad over the trivial ∞-operad. Then an algebra over `Q` is determined by its
restriction to the objects over `⟨1⟩`. -/
theorem categoricalEquivalences_restrictTo_unary
    {d : Q ⟶ nerve (WideSubcategory FinitePointed.inert.{u})} (hS : IsInfinityOperad s)
    (hQ : IsInfinityOperad (d ≫ trivialOperad)) (ha : IsOperadMap (d ≫ trivialOperad) s a)
    (hZ : IsInfinityOperad (q ≫ s)) (hq : IsOperadFibration (q ≫ s) s q)
    {t : Q₁ ⟶ Δ[0]} {i : Q₁ ⟶ Q}
    (sq : IsPullback i t d (SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩))) {b : Q₁ ⟶ S}
    (hb : i ≫ a = b) :
    categoricalEquivalences
      ((relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q i hb) := by
  subst hb
  have hm := ha.1
  have absZ := trivialKanFibrations_restrictTo_unary hQ hZ sq
    (show _ = (i ≫ a) ≫ s by rw [Category.assoc, hm])
  have absS := trivialKanFibrations_restrictTo_unary hQ hS sq
    (show _ = (i ≫ a) ≫ s by rw [Category.assoc, hm])
  obtain ⟨jZ, _, hjZ⟩ := exists_isIso_mapsOverSubcomplex_true ((i ≫ a) ≫ s) (q ≫ s)
  obtain ⟨jS, _, hjS⟩ := exists_isIso_mapsOverSubcomplex_true ((i ≫ a) ≫ s) s
  obtain ⟨j, _, hj⟩ := exists_isIso_mapsOverSubcomplex_true (i ≫ a) q
  generalize d ≫ trivialOperad = m at *
  subst hm
  have hP : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk (a ≫ s)) (Over.mk (q ≫ s))).HomotopyCategory ↦
        IsOperadMap (a ≫ s) (q ≫ s)
          (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    isClosedUnderIsomorphisms_operadMapProperty
  have hP' : ObjectProperty.IsClosedUnderIsomorphisms fun _ :
      (overMappingSpace (Over.mk ((i ≫ a) ≫ s)) (Over.mk (q ≫ s))).HomotopyCategory ↦ True :=
    ⟨fun _ _ ↦ trivial⟩
  have : InnerFibration s := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have h := exists_categoricalEquivalences_mapsOverRestriction (a := a) (r := s) hq.2 i
    (Q := IsOperadMap (a ≫ s) (q ≫ s)) (R := IsOperadMap (a ≫ s) s) (Q' := fun _ ↦ True)
    (R' := fun _ ↦ True) (fun F hF ↦ hF.comp hq.1) (fun _ _ ↦ trivial) ha
    (f := (_ ≫ sectionSpaceRestrictTo (q ≫ s) i (Category.assoc _ _ _).symm) ≫ jZ)
    (g := (_ ≫ sectionSpaceRestrictTo s i (Category.assoc _ _ _).symm) ≫ jS)
    (by rw [mapsOverInclusion, Category.assoc, reassoc_of% hjZ, Category.assoc,
      sectionSpaceRestrictTo_fst]; rfl)
    (by rw [mapsOverInclusion, Category.assoc, reassoc_of% hjS, Category.assoc,
      sectionSpaceRestrictTo_fst]; rfl)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_of_trivialKanFibrations' absZ)
      (MorphismProperty.of_isIso _ _))
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_of_trivialKanFibrations' absS)
      (MorphismProperty.of_isIso _ _))
  obtain ⟨l, hl, el⟩ := h
  have : IsIso (mapsOverSubcomplex (i ≫ a) q (fun _ ↦ True)).ι := IsIso.of_isIso_fac_left hj
  exact eq_ι_comp_restrictTo (f := l ≫ Subcomplex.ι _) rfl ((Category.assoc _ _ _).trans hl) ▸
    categoricalEquivalences.comp_mem _ _ el (MorphismProperty.of_isIso _ _)

end Unary

section Corolla

variable {N : FinitePointed.{u}} {Q Z S : SSet.{u}} [Q.Quasicategory] [Z.Quasicategory]
  [S.Quasicategory] {d : Q ⟶ corollaNerve N} {s : S ⟶ FinitePointed.nerve.{u}} {a : Q ⟶ S}
  {q : Z ⟶ S}

/-- The restriction theorem for algebras over `Q`, where `Q` is coCartesian over the corolla
operad, in terms of restriction maps between simplicial sets of sections. -/
private theorem exists_corollaRestriction (hd : IsCocartesianFibration d)
    (hQ : IsInfinityOperad (d ≫ corollaProj N)) {t : Z ⟶ Q}
    (ht : IsOperadFibration (t ≫ d ≫ corollaProj N) (d ≫ corollaProj N) t)
    (hZ : IsInfinityOperad (t ≫ d ≫ corollaProj N)) :
    let Qs := pullback (SSet.const (nerveVertex (sourceObj N))) d
    let P₀ := mapsOverSubcomplex (pullback.snd (inputIncl N) d) t
      (IsOperadMap (pullback.snd (inputIncl N) d ≫ d ≫ corollaProj N) (t ≫ d ≫ corollaProj N))
    let P := mapsOverSubcomplex (𝟙 Q) t
      (IsOperadMap (d ≫ corollaProj N) (t ≫ d ≫ corollaProj N))
    ∃ (jε : Qs ⟶ pullback (activeEdge N) d) (j₀ : Qs ⟶ pullback (inputIncl N) d)
      (hjε : jε ≫ pullback.snd _ _ = pullback.snd _ _)
      (hj₀ : j₀ ≫ pullback.snd _ _ = pullback.snd _ _)
      (θ : (P : SSet.{u}) ⟶ pullback (sectionSpaceRestrictTo t jε hjε)
        (P₀.ι ≫ sectionSpaceRestrictTo t j₀ hj₀)),
      jε ≫ pullback.fst _ _ = pullback.fst _ _ ≫ stdSimplex.δ 1 ∧
      θ ≫ pullback.fst _ _ =
        P.ι ≫ sectionSpaceRestrictTo t (pullback.snd _ _) (Category.comp_id _) ∧
      θ ≫ pullback.snd _ _ ≫ P₀.ι =
        P.ι ≫ sectionSpaceRestrictTo t (pullback.snd _ _) (Category.comp_id _) ∧
      trivialKanFibrations θ := by
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_trivialKanFibrations_corollaRestriction hd hQ ht hZ
  exact ⟨_, _, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _, θ, pullback.lift_fst _ _ _,
    eq_ι_comp_restrictTo (Category.comp_id _) ((Category.assoc _ _ _).trans h₁),
    eq_ι_comp_restrictTo (f := θ ≫ pullback.snd _ _ ≫ Subcomplex.ι _) (Category.comp_id _) h₂, h₃⟩

/-- Let `Q` be coCartesian over the corolla operad, with restrictions `Qε` to the active edge, `Q₀`
to the input operad and `Qs` to the source. Then an algebra over `Q` is determined by its
restrictions to `Qε` and to `Q₀`, which agree on `Qs`. -/
theorem exists_trivialKanFibrations_corolla (hd : IsCocartesianFibration d)
    (hS : IsInfinityOperad s) (hQ : IsInfinityOperad (d ≫ corollaProj N))
    (ha : IsOperadMap (d ≫ corollaProj N) s a) (hZ : IsInfinityOperad (q ≫ s))
    (hq : IsOperadFibration (q ≫ s) s q) {Qε Q₀ Qs : SSet.{u}} {tε : Qε ⟶ Δ[1]} {iε : Qε ⟶ Q}
    (sqε : IsPullback tε iε (activeEdge N) d) {t₀ : Q₀ ⟶ inputNerve N} {i₀ : Q₀ ⟶ Q}
    (sq₀ : IsPullback t₀ i₀ (inputIncl N) d) {ts : Qs ⟶ Δ[0]} {is : Qs ⟶ Q}
    (sqs : IsPullback ts is (SSet.const (nerveVertex (sourceObj N))) d) {jε : Qs ⟶ Qε}
    (hjε : jε ≫ iε = is) (hjε' : jε ≫ tε = ts ≫ stdSimplex.δ 1) {j₀ : Qs ⟶ Q₀}
    (hj₀ : j₀ ≫ i₀ = is) {bε : Qε ⟶ S} (hε : iε ≫ a = bε) {b₀ : Q₀ ⟶ S} (h₀ : i₀ ≫ a = b₀)
    {bs : Qs ⟶ S} (hsε : jε ≫ bε = bs) (hs₀ : j₀ ≫ b₀ = bs) :
    ∃ (l₀ : (relativeAlgebraSubcomplex s a q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex s b₀ q : SSet.{u}))
      (w : ((relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q iε hε) ≫
          sectionSpaceRestrictTo q jε hsε =
        l₀ ≫ (relativeAlgebraSubcomplex s b₀ q).ι ≫ sectionSpaceRestrictTo q j₀ hs₀),
      l₀ ≫ (relativeAlgebraSubcomplex s b₀ q).ι =
          (relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q i₀ h₀ ∧
        trivialKanFibrations (pullback.lift _ l₀ w) := by
  have hm := ha.1
  obtain ⟨_, hT, hTq, hInert⟩ := isOperadFibration_of_isPullback (IsPullback.of_hasPullback q a)
    hS (hm.symm ▸ hQ) (hm.symm ▸ ha) hZ hq
  rw [hm] at hT hTq hInert
  have hb₀ : b₀ ≫ s = i₀ ≫ d ≫ corollaProj N := by rw [← h₀, Category.assoc, hm]
  have hi₀ : IsOperadMap (b₀ ≫ s) (d ≫ corollaProj N) i₀ := by
    have hN := isInfinityOperad_corollaProj N
    have : Q₀.Quasicategory := quasicategory_of_isPullback_isCocartesianFibration sq₀.flip hd
    obtain ⟨_, -, -, h⟩ := isOperadFibration_of_isPullback sq₀.flip hN
      (isInfinityOperad_inputProj N) (isOperadMap_inputIncl N) hQ
      (hN.1.isOperadFibration_of_isCocartesianFibration hd)
    rw [hb₀]
    refine ⟨rfl, fun e he ↦ ((h e).1 ?_).1⟩
    rwa [reassoc_of% sq₀.w]
  obtain ⟨l₀, hl₀⟩ := exists_relativeAlgebra_restrictTo (q := q) i₀ h₀ (hm.symm ▸ hi₀)
  have w : ((relativeAlgebraSubcomplex s a q).ι ≫ sectionSpaceRestrictTo q iε hε) ≫
      sectionSpaceRestrictTo q jε hsε = l₀ ≫ (relativeAlgebraSubcomplex s b₀ q).ι ≫
        sectionSpaceRestrictTo q j₀ hs₀ := by
    refine Eq.trans ?_ (congrArg (· ≫ sectionSpaceRestrictTo q j₀ hs₀) hl₀).symm
    simp only [Category.assoc, sectionSpaceRestrictTo_comp]
    exact congrArg (_ ≫ ·) (sectionSpaceRestrictTo_congr q (hjε.trans hj₀.symm) _ _)
  refine ⟨l₀, w, hl₀, ?_⟩
  obtain ⟨I, hI, hIι⟩ := exists_relativeAlgebra_baseChange (q := q) hm hInert (Category.id_comp a)
    (Category.id_comp _) (IsOperadMap.id _)
  let eε := sqε.isoPullback.symm
  let e₀ := sq₀.isoPullback.symm
  let es := sqs.isoPullback.symm
  have he₀ : e₀.hom ≫ i₀ = pullback.snd _ _ := sq₀.isoPullback_inv_snd
  have heε : eε.hom ≫ iε = pullback.snd _ _ := sqε.isoPullback_inv_snd
  have hes : es.hom ≫ is = pullback.snd _ _ := sqs.isoPullback_inv_snd
  have hbε : eε.hom ≫ bε = pullback.snd _ _ ≫ a := by rw [← hε, reassoc_of% heε]
  have hb₀' : e₀.hom ≫ b₀ = pullback.snd _ _ ≫ a := by rw [← h₀, reassoc_of% he₀]
  have hbs : es.hom ≫ bs = pullback.snd _ _ ≫ a := by
    rw [← hsε, ← hε, reassoc_of% hjε, reassoc_of% hes]
  obtain ⟨c, hc, hcι⟩ := exists_relativeAlgebra_isIso (s := s) (q := q) e₀ hb₀'
  obtain ⟨I₀, hI₀, hI₀ι⟩ := exists_relativeAlgebra_baseChange (q := q)
    (i := pullback.snd (inputIncl N) d) hm hInert rfl rfl (by
    rw [← he₀]
    exact (isOperadMap_iff_precomp_iso _ _ _ e₀ (by rw [hb₀, Category.assoc]) _).2 hi₀)
  obtain ⟨kε, k₀, hkε, hk₀, θ, hkε', hθ₁, hθ₂, hθ⟩ := exists_corollaRestriction hd hQ hTq hT
  have : Mono i₀ := PullbackCone.mono_snd_of_is_pullback_of_mono sq₀.isLimit
  have hsε' : es.hom ≫ jε = kε ≫ eε.hom :=
    sqε.hom_ext (by simp [eε, es, hjε', hkε']) (by simp [eε, es, hjε, hkε])
  have hs₀' : es.hom ≫ j₀ = k₀ ≫ e₀.hom := (cancel_mono i₀).1 (by simp [e₀, es, hj₀, hk₀])
  have hM : ((relativeAlgebraSubcomplex s b₀ q).ι ≫ sectionSpaceRestrictTo q j₀ hs₀) ≫
      sectionSpaceRestrictTo q es.hom hbs ≫ sectionSpaceBaseChange q a _ _ rfl =
        (c ≫ I₀) ≫ (mapsOverSubcomplex _ _ _).ι ≫
          sectionSpaceRestrictTo (pullback.snd q a) k₀ hk₀ := by
    rw [Category.assoc, restrictTo_baseChange_comm hs₀' hk₀ hs₀ hbs hb₀' rfl rfl, Category.assoc c,
      reassoc_of% hI₀ι, reassoc_of% hcι, Category.assoc]
  refine trivialKanFibrations_of_iso I (pullback.map _ _ _ _
    (sectionSpaceRestrictTo q eε.hom hbε ≫ sectionSpaceBaseChange q a _ _ rfl) (c ≫ I₀)
    (sectionSpaceRestrictTo q es.hom hbs ≫ sectionSpaceBaseChange q a _ _ rfl)
    (restrictTo_baseChange_comm hsε' hkε hsε hbs hbε rfl rfl) hM) (pullback.hom_ext ?_ ?_) hθ
  · have h := restrictTo_baseChange_comm (q := q) (heε.trans (Category.comp_id _).symm)
      (Category.comp_id _) hε hbε (Category.id_comp a) rfl (Category.id_comp a)
    rw [sectionSpaceRestrictTo_id, Category.id_comp] at h
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [h, hθ₁, reassoc_of% hIι]
  · have h := restrictTo_baseChange_comm (q := q) (he₀.trans (Category.comp_id _).symm)
      (Category.comp_id _) h₀ hb₀' (Category.id_comp a) rfl (Category.id_comp a)
    rw [sectionSpaceRestrictTo_id, Category.id_comp] at h
    apply (cancel_mono (Subcomplex.ι _)).1
    simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [hθ₂, reassoc_of% hIι, hI₀ι, reassoc_of% hcι, reassoc_of% hl₀, h]

end Corolla

end

end HigherAlgebra.Operad
