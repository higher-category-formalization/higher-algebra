module

public import HASpec.Ch04.S01.S02.I005
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.ProductFiniteLimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HABook

/-- A cone over a discrete diagram is specified by its apex and its individual legs.
The undercategory of the apex turns the leg restrictions into the coproduct inclusions. -/
private theorem existsUnique_discreteCone {A : Type u} {C : SSet.{u}}
    (p : (Δ[0] : SSet.{u}) ⟶ C) (legs : A → (simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ C))
    (hlegs : ∀ a, simplicialLeftConePoint.app _ ≫ legs a = p) :
    ∃! q : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
      simplicialLeftConePoint.app _ ≫ q = p ∧
        ∀ a, simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ q = legs a := by
  let equiv := simplicialUndercategoryHomEquiv p
  let vertex (a : A) := SSet.yonedaEquiv ((equiv Δ[0]).symm ⟨legs a, hlegs a⟩)
  let g := discreteDiagram vertex
  have hrestrict (a : A) :
      discreteNerveVertex A a ≫ g = (equiv Δ[0]).symm ⟨legs a, hlegs a⟩ := by
    rw [show discreteNerveVertex A a ≫ g = SSet.yonedaEquiv.symm (vertex a) from
      discreteNerveVertex_comp_discreteDiagram vertex a]
    exact Equiv.symm_apply_apply _ _
  refine ⟨(equiv _ g).val, ⟨(equiv _ g).property, ?_⟩, ?_⟩
  · intro a
    change simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteNerveVertex A a) ≫
      (equiv _ g).val = legs a
    rw [← simplicialUndercategoryHomEquiv_naturality p, hrestrict, Equiv.apply_symm_apply]
  · rintro q ⟨hq, hqlegs⟩
    let f := (equiv (nerve (Discrete A))).symm ⟨q, hq⟩
    have hf : equiv (nerve (Discrete A)) f = ⟨q, hq⟩ := Equiv.apply_symm_apply _ _
    have hfg : f = g := by
      apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
      apply Sigma.hom_ext
      intro a
      rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι, hrestrict]
      apply (equiv Δ[0]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      change _ ≫ (equiv (nerve (Discrete A)) f).val = _
      rw [hf, Equiv.apply_symm_apply]
      exact hqlegs a
    exact (congrArg Subtype.val hf).symm.trans (congrArg (fun k ↦ (equiv _ k).val) hfg)

/-- Precompose the given homotopy with the cone assembled in the source. -/
private theorem productCone_iff_of_areHomotopic {A : Type u} {K C : SSet.{u}}
    [C.Quasicategory] (x : K _⦋0⦌) (e : A → ((Δ[1] : SSet.{u}) ⟶ K))
    (hsource : ∀ a, simplicialLeftConePoint.app _ ≫ (simplicialJoinStdIso 0 0).hom ≫ e a =
      SSet.const x)
    {X Y : K ⟶ C} (hXY : AreHomotopic X Y) :
    let productCone (F : K ⟶ C) : Prop :=
      ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
        simplicialLeftConePoint.app _ ≫ q = SSet.const (F.app (op ⦋0⦌) x) ∧
        (∀ a, simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ q =
          (simplicialJoinStdIso 0 0).hom ≫ e a ≫ F) ∧ IsLimitDiagram q
    productCone X ↔ productCone Y := by
  let leg (a : A) : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ K :=
    (simplicialJoinStdIso 0 0).hom ≫ e a
  have hleg (a : A) : simplicialLeftConePoint.app _ ≫ leg a = SSet.const x :=
    hsource a
  obtain ⟨q, ⟨hq, hqlegs⟩, _⟩ := existsUnique_discreteCone (SSet.const x) leg hleg
  have comparison (F : K ⟶ C) :
      (∃ r : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
        simplicialLeftConePoint.app _ ≫ r = SSet.const (F.app (op ⦋0⦌) x) ∧
        (∀ a, simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ r =
          (simplicialJoinStdIso 0 0).hom ≫ e a ≫ F) ∧ IsLimitDiagram r) ↔
        IsLimitDiagram (q ≫ F) := by
    have hpoint : simplicialLeftConePoint.app _ ≫ q ≫ F =
        SSet.const (F.app (op ⦋0⦌) x) := by
      rw [← Category.assoc, hq, SSet.const_comp]
    have hlegs (a : A) : simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ q ≫ F =
        leg a ≫ F := by
      rw [← Category.assoc, hqlegs a]
    obtain ⟨_, _, huniq⟩ := existsUnique_discreteCone (SSet.const (F.app (op ⦋0⦌) x))
      (fun a ↦ leg a ≫ F) (fun a ↦ by rw [← Category.assoc, hleg a, SSet.const_comp])
    constructor
    · rintro ⟨r, hr, hrlegs, hlim⟩
      have heq : r = q ≫ F :=
        (huniq r ⟨hr, hrlegs⟩).trans (huniq _ ⟨hpoint, hlegs⟩).symm
      exact heq ▸ hlim
    · exact fun hlim ↦ ⟨q ≫ F, hpoint, hlegs, hlim⟩
  exact (comparison X).trans ((isLimitDiagram_iff_of_areHomotopic (hXY.comp_left q)).trans
    (comparison Y).symm)

private theorem nerve_leg_source {D : Type u} [SmallCategory D] {x y : D} (e : x ⟶ y) :
    simplicialLeftConePoint.app (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ e : (nerve D) _⦋1⦌) =
      @SSet.const (Δ[0] : SSet.{u}) (nerve D) (ComposableArrows.mk₀ x) := by
  let edge : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ e
  let source : (nerve D) _⦋0⦌ := ComposableArrows.mk₀ x
  let inl : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) :=
    simplicialJoinInl _ _
  let joinIso := (simplicialJoinStdIso.{u} 0 0).hom
  change inl ≫ joinIso ≫ SSet.yonedaEquiv.symm edge = SSet.const source
  have hinl : inl ≫ joinIso = stdSimplex.δ (1 : Fin 2) := by
    change simplicialJoinInl _ _ ≫ (simplicialJoinStdIso 0 0).hom = _
    rw [simplicialJoinStdIso_inl]
    congr 1
    ext i
    fin_cases i
    rfl
  rw [← Category.assoc, hinl, stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

private theorem const_vertex {A C : SSet.{u}} (t : C _⦋0⦌) (v : A _⦋0⦌) :
    (SSet.const t : A ⟶ C).app (op ⦋0⦌) v = t :=
  calc
    _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ (SSet.const t : A ⟶ C)) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    _ = t := by rw [SSet.comp_const, SSet.yonedaEquiv_const]

/-- The reviewed Segal product condition defines a full quasicategory of monoid objects and
has the stated homotopy and final-object properties. -/
public theorem monoidObject : HASpec.monoidObject.{u} := by
  dsimp only [HASpec.monoidObject]
  intro C hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · let := functorSimplicialSet_quasicategory (nerve ((AsSmall.{u} SimplexCategory)ᵒᵖ)) C
    exact fullSubcategory_quasicategory _
  · intro X Y hXY
    refine forall_congr' fun n ↦ ?_
    apply productCone_iff_of_areHomotopic _ _ ?_ hXY
    exact fun _ ↦ nerve_leg_source _
  · intro X hX
    obtain ⟨q, hq, _, hlim⟩ := hX 0
    have h := (isLimitDiagram_iff_isFinal_of_isInitial
      (SSet.isInitialOfNotNonempty (fun ⟨x⟩ ↦ (x.obj 0).as.down.elim0)) q).1 hlim
    change IsFinal C (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)) at h
    rwa [hq, SSet.yonedaEquiv_const] at h
  · intro t ht n
    refine ⟨SSet.const t, ?_, ?_, ?_⟩
    · rw [SSet.comp_const]
      exact congrArg SSet.const (const_vertex t _).symm
    · intro i
      simp only [SSet.comp_const]
      rfl
    · apply isLimitDiagram_of_all_isFinal
      intro v
      exact (const_vertex t v).symm ▸ ht

end HABook
