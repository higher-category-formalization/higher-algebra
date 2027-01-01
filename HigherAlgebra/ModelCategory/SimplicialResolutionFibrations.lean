module

public import HigherAlgebra.ModelCategory.SimplicialResolutionMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerResolvedAdjunction
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# Kan fibrations between simplicial sets of maps to a resolution

Let `Y` be an injectively fibrant simplicial object of a model category `A`, and assume that `Y` is
weakly equivalent to a constant simplicial object. We prove that restriction along a cofibration
`x ⟶ x'` is a Kan fibration from the simplicial set of maps `x' ⟶ Y` to that of maps `x ⟶ Y`
(`kanFibrations_mapsTo_map`). In particular the simplicial set of maps `x ⟶ Y` is a Kan complex if
`x` is cofibrant (`kanComplex_mapsTo_obj`).

In the opposite category, `Y` is a cosimplicial resolution, and the simplicial sets of maps are the
values of the right adjoint of the associated realization functor. This adjunction is a Quillen
adjunction. The argument needs a category whose sets of maps are in the universe of the limits that
exist in it. So we first replace the sets of maps of `A` by small ones, and then compare the
simplicial sets in a common universe (`kanFibrations_uliftFunctor_map_iff`).

For a functorial simplicial resolution, we also compare the mapping spaces of simplicial objects
with the simplicial sets of maps (`SimplicialResolution.homToMapsTo`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Prod Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HigherAlgebra

section Frames

open HigherToposTheory.WeakExponentialLimit.Dugger

variable {S : Type u} [Category.{w} S] [ModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasColimitsOfSize.{w, w} S]

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private theorem fibrations_mapsTo_map_of_hasLimits {Y : SimplicialObject S}
    (hY : IsInjectivelyFibrantSimplicialObject Y) {y : S}
    (u : (SimplicialObject.const S).obj y ⟶ Y) (hu : ∀ n, weakEquivalences S (u.app n))
    {x x' : S} (i : x ⟶ x') (hi : cofibrations S i) :
    fibrations SSet.{w} ((mapsTo Y).map i.op) := by
  let C := Discrete PUnit.{w + 1}
  let F : C × SimplexCategory ⥤ Sᵒᵖ := CategoryTheory.Prod.snd _ _ ⋙ Y.rightOp
  let p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ (Functor.const C).obj (op y) :=
    { app j := (u.app (op j.2)).op
      naturality j k f := by
        have := u.naturality f.2.op
        exact Quiver.Hom.unop_inj this.symm }
  have hF : projectiveCofibrations _ Sᵒᵖ (initial.to F) := by
    rintro P Q g ⟨hg, hg'⟩
    refine ⟨fun {_ b} _ ↦ ?_⟩
    let T : SimplexCategoryᵒᵖ ⥤ (C × SimplexCategory)ᵒᵖ :=
      (CategoryTheory.Prod.sectR (⟨⟨⟩⟩ : C) SimplexCategory).op
    obtain ⟨k, hk⟩ := hY (X := T ⋙ Q.leftOp) (X' := T ⋙ P.leftOp)
      (Functor.whiskerLeft T (NatTrans.leftOp g)) (fun n ↦ ⟨hg _, hg' _⟩)
      { app n := (b.app (⟨⟨⟩⟩, n.unop)).unop
        naturality n m f := Quiver.Hom.op_inj
          (b.naturality (X := (⟨⟨⟩⟩, m.unop)) (Y := (⟨⟨⟩⟩, n.unop)) (𝟙 _ ×ₘ f.unop)).symm }
    refine ⟨⟨{
      l :=
        { app j := (k.app (op j.2)).op
          naturality j j' f := ?_ }
      fac_left := initial.hom_ext _ _
      fac_right := ?_ }⟩⟩
    · have h : f = (𝟙 (⟨⟨⟩⟩ : C) ×ₘ f.2) := Prod.ext (Subsingleton.elim _ _) rfl
      have := k.naturality f.2.op
      rw [h]
      exact Quiver.Hom.unop_inj this.symm
    · ext j
      exact NatTrans.congr_app hk (op j.2)
  have q : IsQuillenAdjunction (adjunction F) :=
    isQuillenAdjunction_of_resolution F p (fun j ↦ (weakEquivalence_iff _).2 (hu (op j.2)))
      (fun c n ↦ relativeLatching_of_projective F hF c n)
  have h : fibrations (Cᵒᵖ ⥤ SSet.{w}) ((singular F).map i.op) := by
    have hi' : fibrations Sᵒᵖ i.op := hi
    rw [← trivialCofibrations_rlp] at hi' ⊢
    intro K L j hj
    exact ((adjunction F).hasLiftingProperty_iff j i.op).1 (hi' _ (q.map_trivialCofibration j hj))
  have h' : fibrations SSet.{w} (((singular F).map i.op).app (op ⟨⟨⟩⟩)) := by
    rw [projectiveKanQuillenModelCategory_fibrations] at h
    exact h _
  let e (z : S) : ((singular F).obj (op z)).obj (op ⟨⟨⟩⟩) ≅ (mapsTo Y).obj (op z) :=
    NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun a := a.down.unop
        invFun a := ULift.up a.op
        left_inv _ := rfl
        right_inv _ := rfl }) (fun f ↦ by ext a; rfl)
  exact ((fibrations SSet.{w}).arrow_mk_iso_iff (Arrow.isoMk (e x') (e x) (by ext; rfl))).1 h'

end Frames

/-- A fully faithful functor preserves and reflects lifting properties between two given maps. -/
theorem _root_.CategoryTheory.Functor.FullyFaithful.hasLiftingProperty_map_iff {C D : Type*}
    [Category* C] [Category* D] {G : C ⥤ D} (hG : G.FullyFaithful) {a b x y : C} {i : a ⟶ b}
    {p : x ⟶ y} : HasLiftingProperty (G.map i) (G.map p) ↔ HasLiftingProperty i p := by
  constructor
  · intro h
    refine ⟨fun sq ↦ ?_⟩
    have sq' := sq.map G
    exact ⟨⟨hG.preimage sq'.lift, hG.map_injective (by simp), hG.map_injective (by simp)⟩⟩
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sq' : CommSq (hG.preimage f) i p (hG.preimage g) :=
      ⟨hG.map_injective (by simpa using sq.w)⟩
    refine ⟨⟨G.map sq'.lift, ?_, ?_⟩⟩
    · rw [← G.map_comp, sq'.fac_left, hG.map_preimage]
    · rw [← G.map_comp, sq'.fac_right, hG.map_preimage]

/-- Universe lifting preserves and reflects Kan fibrations. -/
theorem kanFibrations_uliftFunctor_map_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    SSet.modelCategoryQuillen.J.rlp ((SSet.uliftFunctor.{v, u}).map p) ↔
      SSet.modelCategoryQuillen.J.rlp p := by
  have h (n : ℕ) (i : Fin (n + 2)) :
      HasLiftingProperty (Λ[n + 1, i].ι : _ ⟶ (Δ[n + 1] : SSet.{max u v}))
        ((SSet.uliftFunctor.{v, u}).map p) ↔
      HasLiftingProperty (Λ[n + 1, i].ι : _ ⟶ (Δ[n + 1] : SSet.{u})) p := by
    refine (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoMk
      (f := Arrow.mk ((SSet.uliftFunctor.{v, u}).map Λ[n + 1, i].ι))
      (g := Arrow.mk Λ[n + 1, i].ι) (uliftHornIso (n + 1) i)
      (uliftStdIso ⦋n + 1⦌) (uliftHornIso_ι (n + 1) i)) _).symm.trans ?_
    exact fullyFaithfulSSetULift.hasLiftingProperty_map_iff
  constructor <;> intro hp _ _ _ hi <;>
    obtain ⟨n, ⟨i⟩⟩ := (iSup_iff _ _).1 hi
  · exact (h n i).1 (hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ _))
  · exact (h n i).2 (hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ _))

variable {A : Type u} [Category.{v} A] [ModelCategory A]

/-- A right adjoint whose left adjoint preserves trivial cofibrations preserves injectively fibrant
simplicial objects. -/
theorem IsInjectivelyFibrantSimplicialObject.map_rightAdjoint {B : Type*} [Category* B]
    [ModelCategory B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    (hL : trivialCofibrations B ≤ (trivialCofibrations A).inverseImage L)
    {Y : SimplicialObject A} (hY : IsInjectivelyFibrantSimplicialObject Y) :
    IsInjectivelyFibrantSimplicialObject (A := B) (Y ⋙ R) := by
  intro X X' i hi f
  let a := adj.whiskerRight SimplexCategoryᵒᵖ
  obtain ⟨g, hg⟩ := hY (Functor.whiskerRight i L) (fun n ↦ hL _ (hi n)) ((a.homEquiv X Y).symm f)
  refine ⟨a.homEquiv X' Y g, ?_⟩
  rw [← a.homEquiv_naturality_left]
  exact ((a.homEquiv X Y).eq_symm_apply).1 hg

private def mapsToIso {S : Type*} [Category.{w} S] {G : A ⥤ S} (hG : G.FullyFaithful)
    (Y : SimplicialObject A) (x : A) :
    (SSet.uliftFunctor.{v, w}).obj ((mapsTo (Y ⋙ G)).obj (op (G.obj x))) ≅
      (SSet.uliftFunctor.{w, v}).obj ((mapsTo Y).obj (op x)) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    (Equiv.ulift.trans (hG.homEquiv.symm.trans Equiv.ulift.symm))) fun {n m} f ↦ by
      ext a
      apply ULift.down_injective
      apply hG.map_injective
      change G.map (hG.preimage (a.down ≫ G.map (Y.map f))) =
        G.map (hG.preimage a.down ≫ Y.map f)
      rw [hG.map_preimage, G.map_comp, hG.map_preimage]

omit [ModelCategory A] in
private theorem mapsToIso_hom_naturality {S : Type*} [Category.{w} S] {G : A ⥤ S}
    (hG : G.FullyFaithful) (Y : SimplicialObject A) {x x' : A} (i : x ⟶ x') :
    (mapsToIso hG Y x').hom ≫ (SSet.uliftFunctor.{w, v}).map ((mapsTo Y).map i.op) =
      (SSet.uliftFunctor.{v, w}).map ((mapsTo (Y ⋙ G)).map (G.map i).op) ≫
        (mapsToIso hG Y x).hom := by
  ext n a
  apply ULift.down_injective
  apply hG.map_injective
  change G.map (i ≫ hG.preimage a.down) = G.map (hG.preimage (G.map i ≫ a.down))
  rw [hG.map_preimage, G.map_comp, hG.map_preimage]

/-- Let `Y` be an injectively fibrant simplicial object that is weakly equivalent to a constant
one. Then restriction along a cofibration `x ⟶ x'` is a Kan fibration from the simplicial set of
maps `x' ⟶ Y` to the simplicial set of maps `x ⟶ Y`. -/
theorem kanFibrations_mapsTo_map [LocallySmall.{w} A] [HasLimitsOfSize.{w, w} A]
    [HasColimitsOfSize.{w, w} A] {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) {y : A}
    (u : (SimplicialObject.const A).obj y ⟶ Y) (hu : ∀ n, weakEquivalences A (u.app n))
    {x x' : A} (i : x ⟶ x') (hi : cofibrations A i) :
    SSet.modelCategoryQuillen.J.rlp ((mapsTo Y).map i.op) := by
  let S := ShrinkHoms A
  let e : A ≌ S := ShrinkHoms.equivalence.{w} A
  let : CategoryWithCofibrations S := ⟨(cofibrations A).inverseImage e.inverse⟩
  let : CategoryWithFibrations S := ⟨(fibrations A).inverseImage e.inverse⟩
  let : CategoryWithWeakEquivalences S := ⟨(weakEquivalences A).inverseImage e.inverse⟩
  let : ModelCategory S := ModelCategory.transport e.symm rfl rfl rfl
  have : HasLimitsOfSize.{w, w} S := Adjunction.has_limits_of_equivalence e.inverse
  have : HasColimitsOfSize.{w, w} S := Adjunction.has_colimits_of_equivalence e.inverse
  have hY' : IsInjectivelyFibrantSimplicialObject (A := S) (Y ⋙ e.functor) :=
    hY.map_rightAdjoint e.symm.toAdjunction (fun _ _ _ h ↦ h)
  let u' : (SimplicialObject.const S).obj (e.functor.obj y) ⟶ Y ⋙ e.functor :=
    { app n := e.functor.map (u.app n)
      naturality n m f := by
        have := congrArg e.functor.map (u.naturality f)
        rw [e.functor.map_comp, e.functor.map_comp] at this
        refine Eq.trans ?_ this
        exact congrArg (· ≫ _) (e.functor.map_id y).symm }
  have he (W : MorphismProperty A) [W.RespectsIso] {a b : A} (f : a ⟶ b) (hf : W f) :
      W (e.inverse.map (e.functor.map f)) :=
    (W.arrow_mk_iso_iff (Arrow.isoMk (e.unitIso.app a) (e.unitIso.app b)
      (e.unitIso.hom.naturality f).symm)).1 hf
  have h : SSet.modelCategoryQuillen.J.rlp _ := fibrations_mapsTo_map_of_hasLimits hY' u'
    (fun n ↦ he (weakEquivalences A) _ (hu n)) (e.functor.map i) (he (cofibrations A) _ hi)
  rw [← kanFibrations_uliftFunctor_map_iff.{v}] at h
  rw [← kanFibrations_uliftFunctor_map_iff.{w}]
  exact (SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff (Arrow.isoMk
    (mapsToIso e.fullyFaithfulFunctor Y x') (mapsToIso e.fullyFaithfulFunctor Y x)
    (mapsToIso_hom_naturality e.fullyFaithfulFunctor Y i))).1 h

open SSet.modelCategoryQuillen in
/-- The simplicial set of maps from a cofibrant object to an injectively fibrant simplicial object
that is weakly equivalent to a constant one is a Kan complex. -/
theorem kanComplex_mapsTo_obj [LocallySmall.{w} A] [HasLimitsOfSize.{w, w} A]
    [HasColimitsOfSize.{w, w} A] {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) {y : A}
    (u : (SimplicialObject.const A).obj y ⟶ Y) (hu : ∀ n, weakEquivalences A (u.app n))
    (x : A) [IsCofibrant x] : ((mapsTo Y).obj (op x)).KanComplex := by
  have h := kanFibrations_mapsTo_map.{w} hY u hu (initial.to x) (mem_cofibrations _)
  have hT : IsTerminal ((mapsTo Y).obj (op (⊥_ A))) :=
    CategoryTheory.Functor.isTerminal fun n ↦ Types.isTerminalEquivUnique _ |>.symm
      { default := (initial.to _ : ⊥_ A ⟶ Y.obj n)
        uniq f := initial.hom_ext (f : ⊥_ A ⟶ Y.obj n) _ }
  exact (isFibrant_iff_of_isTerminal _ hT).2 ((fibration_iff _).2 h)

namespace SimplicialResolution

variable {A : Type u} [Category.{v} A] [ModelCategory A] (T : SimplicialResolution A)

/-- Restriction along the units of a resolution, from the mapping spaces between the resolutions of
objects and a simplicial object `Y` to the simplicial sets of maps to `Y`. -/
def homToMapsTo (Y : SimplicialObject A) :
    T.obj.op ⋙ (eHomFunctor SSet.{v} (SimplicialObject A)).flip.obj Y ⟶ mapsTo Y where
  app x := mapsToOfHom (T.unit.app x.unop) Y
  naturality x x' f := by
    ext n φ
    let φ : Functor.HomObj (T.obj.obj x.unop) Y (coyoneda.obj (op n)) := φ
    have h := NatTrans.congr_app (T.unit.naturality f.unop) n
    change (T.unit.app x'.unop).app n ≫ (T.obj.map f.unop).app n ≫ φ.app n (𝟙 n) =
      f.unop ≫ (T.unit.app x.unop).app n ≫ φ.app n (𝟙 n)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ φ.app n (𝟙 n)) h.symm

/-- If `Y` is injectively fibrant, then `homToMapsTo` is a trivial Kan fibration at each object. -/
theorem trivialKanFibrations_homToMapsTo_app {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) (x : Aᵒᵖ) :
    trivialKanFibrations ((T.homToMapsTo Y).app x) :=
  trivialKanFibrations_mapsToOfHom _ (T.trivialCofibrations_unit x.unop) hY

/-- The maps of a resolution to the simplicial sets of maps are weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_homToMapsTo_app {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) (x : Aᵒᵖ) :
    simplicialGeometricWeakEquivalences ((T.homToMapsTo Y).app x) :=
  simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (T.trivialKanFibrations_homToMapsTo_app hY x)

open SSet.modelCategoryQuillen in
/-- The mapping space between the resolutions of two objects is a Kan complex if the source is
cofibrant. -/
theorem kanComplex_hom [LocallySmall.{w} A] [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A]
    (x y : A) [IsCofibrant x] : (T.obj.obj x ⟶[SSet.{v}] T.obj.obj y).KanComplex := by
  have : ((mapsTo (T.obj.obj y)).obj (op x)).KanComplex :=
    kanComplex_mapsTo_obj.{w} (T.isInjectivelyFibrant y) (T.unit.app y)
      (fun n ↦ (T.trivialCofibrations_unit y n).2) x
  have h : Fibration (mapsToOfHom (T.unit.app x) (T.obj.obj y)) := by
    have h := T.trivialKanFibrations_homToMapsTo_app (T.isInjectivelyFibrant y) (op x)
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at h
    exact (fibration_iff _).2 (MorphismProperty.antitone_rlp J_le_monomorphisms _ h)
  exact isFibrant_of_fibration (mapsToOfHom (T.unit.app x) (T.obj.obj y))

end SimplicialResolution

end HigherAlgebra
