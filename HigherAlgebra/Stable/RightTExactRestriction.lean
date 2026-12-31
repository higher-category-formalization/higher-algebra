module

public import HigherAlgebra.Stable.SuspensionExtension
public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism

/-!
# Restriction of right t-exact functors to the connective parts

Let `C` and `D` be stable quasicategories with t-structures. A functor `C ⟶ D` is right t-exact if
it is exact and sends connective objects to connective objects. It restricts to a right exact
functor between the connective parts.

The main theorem `exists_categoricalEquivalences_rightTExactFunctors` says that this restriction is
an equivalence of functor categories if the t-structure on `C` is right bounded, that is, if every
object of `C` is a shift of a connective object.

A right exact functor on the connective part preserves suspensions. So functors, and families of
functors, extend to `C` along suspensions. An extension is exact: a fiber sequence of `C` becomes a
cofiber sequence of connective objects after finitely many suspensions.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_uncurry)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero IsInitial)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

omit [C.Quasicategory] [D.Quasicategory] in
/-- An exact functor preserves suspensions. -/
theorem IsExact.preservesSuspensions (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D}
    (hF : IsExact F) : PreservesSuspensions (𝟙 C) F := by
  intro σ hσ hσ'
  rw [Category.comp_id] at hσ hσ'
  exact ⟨hF.isCofiberSequence_comp hC hD hσ, hF.isZero_app hσ'⟩

/-- Let `A` be the first class of a truncation pair, for example the class of connective objects. A
functor on `A` that preserves finite colimits preserves suspensions. -/
theorem IsTruncationPair.preservesSuspensions (hC : IsStable C) (hD : IsStable D)
    {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B)
    {G : (fullSubcategory C A : SSet.{u}) ⟶ D} (hG : PreservesFiniteColimits G) :
    PreservesSuspensions (fullSubcategory C A).ι G := by
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hz (x : (fullSubcategory C A : SSet.{u}) _⦋0⦌) (hx : IsZero C x.1) :
      IsZero D (G.app _ x) := by
    have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    have : (fullSubcategory C A : SSet.{u}).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op
    refine isZero_of_isInitial hD.1
      (((preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts (fun K _ ↦
        h.hasColimitsOfShape_fullSubcategory_left hC (hC.admitsFiniteColimits K)) G).1 hG).1 x ?_)
    exact isFinal_of_isFullyFaithful
      (SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι A)) hx.1
  intro σ hσ hσ'
  refine ⟨⟨hz _ hσ.1, ?_⟩, hz _ hσ'⟩
  have h₁ : IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ σ) := by
    rw [← h.isColimitDiagram_comp_ι_iff hC, Category.assoc]
    exact hσ.2
  have h₂ := hG (Λ[2, 0] : SSet.{u}) _ h₁
  rwa [Category.assoc] at h₂

variable {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}

/-- Suppose that every object of `C` is a shift of a connective object. A functor on `C` is exact if
it preserves suspensions and its restriction to the connective objects preserves finite
colimits. -/
theorem IsTStructure.isExact_of_preservesSuspensions (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (hb : ∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (mk x)) {F : C ⟶ D}
    (hF : PreservesSuspensions (𝟙 C) F)
    (hF' : PreservesFiniteColimits ((fullSubcategory C P).ι ≫ F)) : IsExact F := by
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  have hz (z : C _⦋0⦌) (hz : IsZero C z) : IsZero D (F.app _ z) := by
    obtain ⟨σ, hσ, hσ', -⟩ := hs.isSuspension z
    obtain ⟨e⟩ := nonempty_iso_of_isZero hσ' hz
    exact isZero_of_nonempty_iso
      (hF σ (by rwa [Category.comp_id]) (by rwa [Category.comp_id])).2
      ⟨(SSet.mapHomotopyCategory F).mapIso e⟩
  refine ⟨hz, fun σ hσ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_range_le_fullSubcategory_shift hC h.1 h.2.2.2.1.1 hb σ
  induction n generalizing σ with
  | zero =>
    rw [Nat.cast_zero, neg_zero, shift_zero hC h.1] at hn
    let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}) :=
      SSet.Subcomplex.lift σ hn
    have hτ : τ ≫ (fullSubcategory C P).ι = σ := SSet.Subcomplex.lift_ι _ _
    refine (hD.isFiberSequence_iff_isCofiberSequence _).2 ⟨hz _ hσ.1, ?_⟩
    have h₁ : IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ τ) := by
      rw [← (h.isTruncationPair_left hC).isColimitDiagram_comp_ι_iff hC, Category.assoc, hτ]
      exact ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2
    have h₂ := hF' (Λ[2, 0] : SSet.{u}) _ h₁
    rwa [Category.assoc, reassoc_of% hτ] at h₂
  | succ n ih =>
    refine (hF.isFiberSequence_suspension_comp_iff hD hs σ).1 (ih _ ?_ ?_)
    · have h₁ := ((IsExact.id C).preservesSuspensions hC hC).isFiberSequence_suspension_comp_iff
        hC hs σ
      rw [Category.comp_id, Category.comp_id] at h₁
      exact h₁.2 hσ
    · exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
        ((hs.isSuspension _).shift_neg_succ_iff hC h.1 n).1
          ((mem_fullSubcategory_obj_zero _ _).1 (hn _ ⟨x, rfl⟩))

/-! ### The functor categories -/

/-- The functor that is an object of the functor category. -/
@[expose] noncomputable def functorOfObject {K C : SSet.{u}}
    (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
  (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)

/-- The quasicategory of right t-exact functors. These are the exact functors which send objects of
`P` to objects of `P'`. Here `P` and `P'` are the classes of connective objects. -/
@[expose] def rightTExactFunctors (P : ObjectProperty C.HomotopyCategory)
    (P' : ObjectProperty D.HomotopyCategory) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun X ↦ IsExact (functorOfObject X) ∧
    SSet.Subcomplex.range ((fullSubcategory C P).ι ≫ functorOfObject X) ≤ fullSubcategory D P'

/-- The quasicategory of right exact functors between two full subcategories, for example the
connective parts. -/
@[expose] def rightExactFunctors (P : ObjectProperty C.HomotopyCategory)
    (P' : ObjectProperty D.HomotopyCategory) :
    ((ihom (fullSubcategory C P : SSet.{u})).obj (fullSubcategory D P' : SSet.{u})).Subcomplex :=
  fullSubcategory _ fun X ↦ IsRightExact (functorOfObject X)

omit [C.Quasicategory] [D.Quasicategory] in
private theorem functorOfObject_app {T : SSet.{u}} (g : T ⟶ (ihom C).obj D) (t : T _⦋0⦌) :
    functorOfObject (mk (g.app _ t)) = sliceLeft (uncurry g) t :=
  (sliceLeft_uncurry g t).symm

omit [C.Quasicategory] [D.Quasicategory] in
private theorem sliceLeft_comp {B E : SSet.{u}} (F : C ⊗ B ⟶ D) (k : D ⟶ E) (b : B _⦋0⦌) :
    sliceLeft (F ≫ k) b = sliceLeft F b ≫ k := by
  simp only [sliceLeft, Category.assoc]

/-- The restriction to the connective parts, as a functor between the functor categories. -/
private theorem exists_restriction (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q)
    (h' : IsTStructure P' Q') :
    ∃ θ : (rightTExactFunctors P P' : SSet.{u}) ⟶ (rightExactFunctors P P' : SSet.{u}),
      θ ≫ (rightExactFunctors P P').ι ≫ (ihom _).map (fullSubcategory D P').ι =
        (rightTExactFunctors P P').ι ≫ (pre (fullSubcategory C P).ι).app D := by
  let i := (fullSubcategory C P).ι
  let E := rightTExactFunctors P P'
  have hE (t : (E : SSet.{u}) _⦋0⦌) : IsExact (sliceLeft (uncurry E.ι) t) ∧
      SSet.Subcomplex.range (i ≫ sliceLeft (uncurry E.ι) t) ≤ fullSubcategory D P' := by
    rw [← functorOfObject_app]
    exact (mem_fullSubcategory_obj_zero _ _).1 t.2
  have hw : SSet.Subcomplex.range (i ▷ _ ≫ uncurry E.ι) ≤ fullSubcategory D P' := by
    refine range_le_fullSubcategory_of_vertices _ _ ?_
    rintro ⟨x, t⟩
    rw [← sliceLeft_app_zero, sliceLeft_whiskerRight]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((hE t).2 _ ⟨x, rfl⟩)
  let w := SSet.Subcomplex.lift _ hw
  have hw' : w ≫ (fullSubcategory D P').ι = i ▷ _ ≫ uncurry E.ι := SSet.Subcomplex.lift_ι _ _
  have hr : SSet.Subcomplex.range (curry w) ≤ rightExactFunctors P P' :=
    range_le_fullSubcategory_of_vertices _ _ fun t ↦ by
      rw [functorOfObject_app, uncurry_curry,
        (h.isTruncationPair_left hC).isRightExact_iff_preservesFiniteColimits_comp_ι hC hD
          (h'.isTruncationPair_left hD), ← sliceLeft_comp, hw', sliceLeft_whiskerRight]
      intro K _ c hc
      rw [← Category.assoc]
      exact (preservesFiniteColimits_iff_isExact hC hD).2 (hE t).1 K _
        (((h.isTruncationPair_left hC).isColimitDiagram_comp_ι_iff hC c).2 hc)
  refine ⟨SSet.Subcomplex.lift _ hr, ?_⟩
  rw [SSet.Subcomplex.lift_ι_assoc]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, hw', uncurry_pre_app]

/-- If the t-structure on `C` is right bounded, then each restriction functor is an equivalence. -/
private theorem categoricalEquivalences_restriction (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hb : ∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (mk x))
    (θ : (rightTExactFunctors P P' : SSet.{u}) ⟶ (rightExactFunctors P P' : SSet.{u}))
    (hθ : θ ≫ (rightExactFunctors P P').ι ≫ (ihom _).map (fullSubcategory D P').ι =
      (rightTExactFunctors P P').ι ≫ (pre (fullSubcategory C P).ι).app D) :
    SSet.categoricalEquivalences θ := by
  let i := (fullSubcategory C P).ι
  let i' := (fullSubcategory D P').ι
  let E := rightTExactFunctors P P'
  let E' := rightExactFunctors P P'
  have hp := h.isTruncationPair_left hC
  have hp' := h'.isTruncationPair_left hD
  apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  intro A B j hj
  have : Mono j := hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  -- The two families of functors that are given.
  let a : C ⊗ A ⟶ D := uncurry (f ≫ E.ι)
  let b : (fullSubcategory C P : SSet.{u}) ⊗ B ⟶ (fullSubcategory D P' : SSet.{u}) :=
    uncurry (g ≫ E'.ι)
  have hab : i ▷ A ≫ a = _ ◁ j ≫ b ≫ i' := by
    rw [← uncurry_pre_app, ← uncurry_natural_right, ← uncurry_natural_left, Category.assoc,
      Category.assoc, ← hθ, reassoc_of% sq.w]
  have ha (x) : PreservesSuspensions (𝟙 C) (sliceLeft a x) := by
    rw [← functorOfObject_app]
    exact ((mem_fullSubcategory_obj_zero _ _).1 (f.app _ x).2).1.preservesSuspensions hC hD
  have hr (x) : PreservesFiniteColimits (sliceLeft (b ≫ i') x) := by
    rw [sliceLeft_comp, ← hp.isRightExact_iff_preservesFiniteColimits_comp_ι hC hD hp',
      ← functorOfObject_app]
    exact (mem_fullSubcategory_obj_zero _ _).1 (g.app _ x).2
  have h₀ (z : C _⦋0⦌) (hz : IsZero C z) : P (mk z) := by
    obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
    exact (hp.left_iff hC).2 fun _ _ ↦ ⟨t.hom_ext⟩
  obtain ⟨c, c₁, c₂, c₃⟩ := exists_extension_preservesSuspensions hC hD h.1 h.2.2.2.1.1
    h₀ hb j a (b ≫ i') hab ha fun x ↦ hp.preservesSuspensions hC hD (hr x)
  have hc (x : B _⦋0⦌) : sliceLeft (b ≫ i') x = i ≫ sliceLeft c x := by
    rw [← c₂, sliceLeft_whiskerRight]
  have hq : SSet.Subcomplex.range (curry c) ≤ E :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      rw [functorOfObject_app, uncurry_curry]
      refine ⟨h.isExact_of_preservesSuspensions hC hD hb (c₃ x) (hc x ▸ hr x), ?_⟩
      rw [← hc, sliceLeft_comp]
      rintro n _ ⟨y, rfl⟩
      exact ((sliceLeft b x).app _ y).2
  refine ⟨⟨SSet.Subcomplex.lift _ hq, ?_, ?_⟩⟩
  · rw [← cancel_mono E.ι, Category.assoc, SSet.Subcomplex.lift_ι, ← curry_natural_left, c₁,
      curry_uncurry]
  · have : Mono ((ihom (fullSubcategory C P : SSet.{u})).map i') := inferInstance
    rw [← cancel_mono E'.ι, ← cancel_mono ((ihom (fullSubcategory C P : SSet.{u})).map i')]
    simp only [Category.assoc]
    rw [hθ, SSet.Subcomplex.lift_ι_assoc]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, c₂, ← Category.assoc, uncurry_natural_right]

/-- Let `C` and `D` be stable quasicategories with t-structures, and suppose that every object of
`C` is a shift of a connective object. Then restriction to the connective parts is an equivalence
from the right t-exact functors `C ⟶ D` to the right exact functors between the connective
parts. -/
theorem IsTStructure.exists_categoricalEquivalences_rightTExactFunctors (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hb : ∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (mk x)) :
    ∃ θ : (rightTExactFunctors P P' : SSet.{u}) ⟶ (rightExactFunctors P P' : SSet.{u}),
      θ ≫ (rightExactFunctors P P').ι ≫ (ihom _).map (fullSubcategory D P').ι =
        (rightTExactFunctors P P').ι ≫ (pre (fullSubcategory C P).ι).app D ∧
      SSet.categoricalEquivalences θ := by
  obtain ⟨θ, hθ⟩ := exists_restriction hC hD h h'
  exact ⟨θ, hθ, categoricalEquivalences_restriction hC hD h h' hb θ hθ⟩

end HigherAlgebra.Stable
