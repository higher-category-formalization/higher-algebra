module

public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.OvercategoryBaseChange
public import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter2.OvercategoryTargetLimits
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
-- Use the join-extension equation for the transpose in the mixed-slices isomorphism.
import all HigherToposTheory.Chapter2.InfinityColimits

/-!
# Inert arrows in an approximation comma category

For a functor `f : E ⟶ O` and a point `x` of `O`, consider the comma category
of arrows from `x` to `f`. To apply Quillen's Theorem A to the inclusion of
the inert arrows, slice at a pair `(c, α)`. Slicing preserves the pullback
defining the comma category. Commuting the two slices then identifies the
test category with the category of factorizations of `α` over `E` whose
first leg is inert. This is exactly the test in HA 2.3.3.6 (2′).
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory (overcategoryMap overcategoryMap_eq_postcomp)
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {E O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O)
  (x : (Δ[0] : SSet.{u}) ⟶ O)

/-- The full subcategory of the comma category of arrows from `x` to `f`
on those pairs for which the arrow is inert. -/
@[expose] def inertCommaSubcomplex :
    (pullback f (simplicialUndercategoryProjection x)).Subcomplex :=
  fullSubcategory _ fun z ↦
    let v := (pullback.snd f (simplicialUndercategoryProjection x)).app (op ⦋0⦌)
      (HomotopyCategory.objEquiv z)
    IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv x v).val)

/-- With fixed target `q`, every point of an undercategory over `q` comes
from a point of the overcategory of `q`, with the same underlying edge. -/
private theorem transpose_induction (q : (Δ[0] : SSet.{u}) ⟶ O)
    (P : ∀ y : (Δ[0] : SSet.{u}) ⟶ O, (Δ[0] ⟶ simplicialUndercategory y) → Prop)
    (h : ∀ a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      P (a ≫ simplicialOvercategoryProjection q) (overcategoryDiagramTranspose q a))
    (r : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory x)
    (hr : r ≫ simplicialUndercategoryProjection x = q) : P x r := by
  let a := (simplicialOvercategoryHomEquiv q Δ[0]).symm
    ⟨(simplicialUndercategoryHomEquiv x Δ[0] r).val,
      (simplicialUndercategoryProjection_homEquiv x r).symm.trans hr⟩
  have ha : (simplicialOvercategoryHomEquiv q Δ[0] a).val =
      (simplicialUndercategoryHomEquiv x Δ[0] r).val := by
    simp only [a, Equiv.apply_symm_apply]
  generalize a = a' at ha
  have hx : a' ≫ simplicialOvercategoryProjection q = x := by
    rw [simplicialOvercategoryProjection_homEquiv, ha]
    exact (simplicialUndercategoryHomEquiv x Δ[0] r).property
  subst x
  have he : overcategoryDiagramTranspose q a' = r := by
    apply (simplicialUndercategoryHomEquiv _ Δ[0]).injective
    exact Subtype.ext ((overcategoryDiagramTranspose_homEquiv q a').trans ha)
  exact he ▸ h a'

private theorem overcategoryMap_change {i : (Δ[0] : SSet.{u}) ⟶ E}
    {j : (Δ[0] : SSet.{u}) ⟶ O} (w : i ≫ f = j) :
    overcategoryMap w =
      simplicialOvercategoryChange i (𝟙 _) f ((Category.id_comp _).trans w) := by
  subst j
  exact overcategoryMap_eq_postcomp _ _

/-- An isomorphism of ambient simplicial sets identifies the full subcategory
cut out by the pointwise condition with the corresponding pullback. -/
private theorem contractible_restriction {X Y B : SSet.{u}} (e : X ≅ Y) (g : Y ⟶ B)
    (P : B _⦋0⦌ → Prop) (Q : X _⦋0⦌ → Prop)
    (h : ∀ v, P ((e.hom ≫ g).app (op ⦋0⦌) v) ↔ Q v)
    (hQ : IsWeaklyContractible (fullSubcategory X (fun z ↦ Q (HomotopyCategory.objEquiv z)) :
      SSet.{u})) :
    IsWeaklyContractible (pullback
      (fullSubcategory B (fun z ↦ P (HomotopyCategory.objEquiv z))).ι g) := by
  let A := fullSubcategory B (fun z ↦ P (HomotopyCategory.objEquiv z))
  have hA : fullSubcategory X (fun z ↦ Q (HomotopyCategory.objEquiv z)) =
      A.preimage (e.hom ≫ g) := by
    ext n z
    change _ ↔ (e.hom ≫ g).app n z ∈ A.obj n
    simp only [A, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    change Q (X.map v.op z) ↔ P (B.map v.op ((e.hom ≫ g).app n z))
    rw [← NatTrans.naturality_apply, h]
  let i := SSet.Subcomplex.eqToIso hA ≪≫ A.preimageIsoPullback (e.hom ≫ g) ≪≫
    asIso (pullback.map (e.hom ≫ g) A.ι g A.ι e.hom (𝟙 _) (𝟙 _)
      (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])) ≪≫
    pullbackSymmetry g A.ι
  exact (isWeaklyContractible_iff_of_iso i).1 hQ

/-- Slicing the comma category at the point given by `c` and the transpose
of `a` amounts to pulling back the undercategory of `a` along the slice
map of `f`. The projection back to the arrows out of the source of `a`
records the first leg of each triangle. -/
private theorem comma_slice_comparison {i : (Δ[0] : SSet.{u}) ⟶ E}
    {q : (Δ[0] : SSet.{u}) ⟶ O} (w : i ≫ f = q)
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (b : (Δ[0] : SSet.{u}) ⟶
      pullback f (simplicialUndercategoryProjection (a ≫ simplicialOvercategoryProjection q)))
    (h₁ : b ≫ pullback.fst _ _ = i) (h₂ : b ≫ pullback.snd _ _ = overcategoryDiagramTranspose q a) :
    ∃ e : pullback (overcategoryMap w) (simplicialUndercategoryProjection a) ≅
        simplicialOvercategory b,
      e.hom ≫ simplicialOvercategoryProjection b ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ simplicialUndercategoryPostcomp a (simplicialOvercategoryProjection q) := by
  let t := simplicialUndercategoryProjection a
  let s := simplicialUndercategoryProjection (a ≫ simplicialOvercategoryProjection q)
  let F := overcategoryMap w
  let G := overcategoryMap (overcategoryDiagramTranspose_projection q a)
  let j := simplicialUndercategoryOvercategoryIso q a
  have hj : j.hom ≫ G = t := by
    dsimp only [G]
    rw [overcategoryMap_change]
    exact simplicialUndercategoryOvercategoryIso_hom_change q a
  have h : IsPullback (overcategoryMap h₁) (overcategoryMap h₂) F G :=
    overcategoryInTarget_isPullback_of_forget
      (f := Under.homMk _ h₁) (g := Under.homMk _ h₂)
      (h := Under.homMk _ w) (i := Under.homMk _ (overcategoryDiagramTranspose_projection q a))
      (IsPullback.of_hasPullback f s)
  have h' : IsPullback (pullback.fst F t) (pullback.snd F t ≫ j.hom) F G :=
    (IsPullback.of_hasPullback F t).of_iso (Iso.refl _) (Iso.refl _) j (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [hj])
  refine ⟨IsPullback.isoIsPullback _ _ h' h, ?_⟩
  have hπ : overcategoryMap h₂ ≫ simplicialOvercategoryProjection (overcategoryDiagramTranspose q a) =
      simplicialOvercategoryProjection b ≫ pullback.snd f s := by
    rw [overcategoryMap_change, simplicialOvercategoryChange_projection]
  rw [← hπ, ← Category.assoc, IsPullback.isoIsPullback_hom_snd, Category.assoc]
  exact congrArg (pullback.snd F t ≫ ·) (simplicialUndercategoryOvercategoryIso_hom_projection q a)

/-- In HA 2.4.2.11 the inert arrows suffice for computing limits over
the comma category. Only the contractibility test (2′) of HA 2.3.3.6
is needed for this cofinality assertion. -/
theorem isLeftCofinal_inertCommaInclusion [E.Quasicategory] [O.Quasicategory]
    (h : ∀ (c : E _⦋0⦌),
      let q := (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
      let F := overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f)
      ∀ α : (simplicialOvercategory q) _⦋0⦌,
        let a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q := SSet.const α
        let t := simplicialUndercategoryProjection a
        let A := fullSubcategory (pullback F t) fun z ↦
          let v := (pullback.snd F t).app (op ⦋0⦌) (HomotopyCategory.objEquiv z)
          IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv a v).val ≫ simplicialOvercategoryProjection q)
        IsWeaklyContractible (A : SSet.{u})) :
    IsLeftCofinal (inertCommaSubcomplex p f x).ι := by
  have hx := isLeftFibration_simplicialUndercategoryProjection x
  let : InnerFibration (simplicialUndercategoryProjection x) :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hx _ i hi⟩
  let : InnerFibration (pullback.fst f (simplicialUndercategoryProjection x)) :=
    ⟨innerFibrations.pullback_fst _ _ InnerFibration.mem⟩
  have := SSet.quasicategory_of_innerFibration (pullback.fst f (simplicialUndercategoryProjection x))
  apply (isLeftCofinal_iff_isWeaklyContractible_pullback _).2
  intro b
  let s := simplicialUndercategoryProjection x
  let c := (pullback.fst f s).app (op ⦋0⦌) b
  let q : (Δ[0] : SSet.{u}) ⟶ O := SSet.const (f.app (op ⦋0⦌) c)
  let r := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.snd f s
  have hr : r ≫ s = q := by
    dsimp only [r]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, SSet.const_comp,
      SSet.const_comp]
  -- Describe the second component of b as the transpose of a point of the slice.
  refine transpose_induction x q (fun y k ↦
    ∀ d : (Δ[0] : SSet.{u}) ⟶ pullback f (simplicialUndercategoryProjection y),
      d ≫ pullback.fst _ _ = SSet.const c → d ≫ pullback.snd _ _ = k →
        IsWeaklyContractible (pullback (inertCommaSubcomplex p f y).ι
          (simplicialOvercategoryProjection d))) ?_ r hr (SSet.const b) (SSet.const_comp _ _) rfl
  intro a
  obtain ⟨α, rfl⟩ : ∃ α, a = SSet.const α :=
    ⟨SSet.yonedaEquiv a, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  intro d h₁ h₂
  let w := SSet.const_comp (X := (Δ[0] : SSet.{u})) c f
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q := SSet.const α
  obtain ⟨e, he⟩ := comma_slice_comparison f w a d h₁ h₂
  -- On vertices the first leg is the projection to the original comma category.
  let y := a ≫ simplicialOvercategoryProjection q
  let F := overcategoryMap w
  let t := simplicialUndercategoryProjection a
  refine contractible_restriction e (simplicialOvercategoryProjection d)
    (fun z ↦ IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv y
        ((pullback.snd f (simplicialUndercategoryProjection y)).app (op ⦋0⦌) z)).val))
    (fun z ↦ IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv a ((pullback.snd F t).app (op ⦋0⦌) z)).val ≫
        simplicialOvercategoryProjection q)) ?_ (h c α)
  intro v
  rw [← NatTrans.comp_app_apply, Category.assoc, he, NatTrans.comp_app_apply,
    simplicialUndercategoryVertexEquiv_postcomp]
  rfl

end

end HigherAlgebra.Operad
