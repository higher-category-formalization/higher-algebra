module

public import HASpec.Ch03.S02.S04.I001
import HigherToposTheory.Chapter1.FullSubcategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  BraidedCategory Opposite SSet
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero
  range_le_fullSubcategory_of_vertices)
open scoped Simplicial

universe u

namespace HABook

private def evaluateFamily {K P C : SSet.{u}} (F : K ⟶ (ihom P).obj C) : K ⊗ P ⟶ C :=
  (β_ K P).hom ≫ uncurry F

private theorem evaluateFamily_precomp {K L P C : SSet.{u}} (g : K ⟶ L)
    (F : L ⟶ (ihom P).obj C) :
    evaluateFamily (g ≫ F) = (g ▷ P) ≫ evaluateFamily F := by
  unfold evaluateFamily
  rw [uncurry_natural_left, ← Category.assoc, ← braiding_naturality_left, Category.assoc]

private theorem evaluateFamily_postcomp {K P C D : SSet.{u}} (F : K ⟶ (ihom P).obj C)
    (q : C ⟶ D) : evaluateFamily (F ≫ (ihom P).map q) = evaluateFamily F ≫ q := by
  simp only [evaluateFamily, uncurry_natural_right, Category.assoc]

private theorem evaluateFamily_curry {K P C : SSet.{u}} (F : K ⊗ P ⟶ C) :
    evaluateFamily (curry ((β_ K P).inv ≫ F)) = F := by
  simp only [evaluateFamily, uncurry_curry, Iso.hom_inv_id_assoc]

private theorem evaluateFamily_injective {K P C : SSet.{u}} :
    Function.Injective (evaluateFamily (K := K) (P := P) (C := C)) := by
  intro F G h
  exact uncurry_injective ((cancel_epi (β_ K P).hom).mp h)

private theorem vertexEdge_whiskerRight {K L P : SSet.{u}} (g : K ⟶ L)
    (v : K _⦋0⦌) (α : Δ[1] ⟶ P) :
    lift (SSet.const v) α ≫ (g ▷ P) =
      lift (SSet.const (g.app (op ⦋0⦌) v)) α := by
  rw [lift_whiskerRight, SSet.const_comp]

/-- Higher Algebra, Construction 3.2.4.1 (p. 369). The full subcomplex of the
function-space pullback represents the vertexwise inert-preserving families. -/
theorem algebraOperadConstruction : HASpec.algebraOperadConstruction.{u} := by
  unfold HASpec.algebraOperadConstruction
  intro inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration smashFunctor
    smashNerve isOperadBifunctor O P D C _ _ _ _ p q r s _ _ _ _ f t _ _
    isAdmissible isAlgTensor
  let b := (ihom P).map t
  let c := curry ((β_ O P).inv ≫ f)
  let B := pullback b c
  let a : B ⟶ (ihom P).obj C := pullback.fst b c
  let d : B ⟶ O := pullback.snd b c
  let E : B ⊗ P ⟶ C := evaluateFamily a
  have overBase : E ≫ t = (d ▷ P) ≫ f := by
    rw [← evaluateFamily_postcomp, show a ≫ b = d ≫ c from pullback.condition,
      evaluateFamily_precomp, evaluateFamily_curry]
  let Q : ObjectProperty B.HomotopyCategory := fun x ↦
    ∀ (α : Δ[1] ⟶ P), inertEdge q α →
      inertEdge s (lift (SSet.const (HomotopyCategory.objEquiv x)) α ≫ E)
  let A := fullSubcategory B Q
  let π := A.ι ≫ d
  have admissible (K : SSet.{u}) (k : K ⟶ O) (h : K ⟶ (A : SSet.{u}))
      (hh : h ≫ π = k) : isAdmissible k ((h ▷ P) ≫ (A.ι ▷ P) ≫ E) := by
    change _ = _ ∧ _
    constructor
    · rw [Category.assoc, Category.assoc, overBase, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, Category.assoc, show h ≫ A.ι ≫ d = k from hh]
    · intro v α hα
      rw [← Category.assoc, vertexEdge_whiskerRight h,
        ← Category.assoc, vertexEdge_whiskerRight A.ι]
      exact (mem_fullSubcategory_obj_zero Q _).mp (h.app (op ⦋0⦌) v).2 α hα
  let e (K : SSet.{u}) (k : K ⟶ O) :
      {h : K ⟶ (A : SSet.{u}) // h ≫ π = k} ≃ {F : K ⊗ P ⟶ C // isAdmissible k F} :=
    Equiv.ofBijective (fun h ↦ ⟨(h.1 ▷ P) ≫ (A.ι ▷ P) ≫ E, admissible K k h.1 h.2⟩) (by
      constructor
      · intro h₁ h₂ he
        have evEq (h : K ⟶ (A : SSet.{u})) :
            evaluateFamily ((h ≫ A.ι) ≫ a) = (h ▷ P) ≫ (A.ι ▷ P) ≫ E := by
          rw [evaluateFamily_precomp, comp_whiskerRight, Category.assoc]
        have he' := congrArg Subtype.val he
        change (h₁.1 ▷ P) ≫ (A.ι ▷ P) ≫ E = (h₂.1 ▷ P) ≫ (A.ι ▷ P) ≫ E at he'
        apply Subtype.ext
        apply (cancel_mono A.ι).mp
        apply pullback.hom_ext
        · exact evaluateFamily_injective ((evEq _).trans (he'.trans (evEq _).symm))
        · exact (Category.assoc _ _ _).trans
            (h₁.2.trans (h₂.2.symm.trans (Category.assoc _ _ _).symm))
      · rintro ⟨F, hF⟩
        change F ≫ t = (k ▷ P) ≫ f ∧ _ at hF
        let F' := curry ((β_ K P).inv ≫ F)
        have hSquare : F' ≫ b = k ≫ c := by
          apply evaluateFamily_injective
          rw [evaluateFamily_postcomp, evaluateFamily_precomp, evaluateFamily_curry,
            evaluateFamily_curry]
          exact hF.1
        let l : K ⟶ B := pullback.lift F' k hSquare
        have hl : (l ▷ P) ≫ E = F := by
          rw [← evaluateFamily_precomp, show l ≫ a = F' from pullback.lift_fst _ _ _,
            evaluateFamily_curry]
        have hr : Subcomplex.range l ≤ A := by
          apply range_le_fullSubcategory_of_vertices Q l
          intro v α hα
          change inertEdge s (lift (SSet.const (l.app (op ⦋0⦌) v)) α ≫ E)
          rw [← vertexEdge_whiskerRight l, Category.assoc, hl]
          exact hF.2 v α hα
        refine ⟨⟨Subcomplex.lift l hr, ?_⟩, Subtype.ext ?_⟩
        · simp only [π, ← Category.assoc, Subcomplex.lift_ι, d, l, pullback.lift_snd]
        · change (Subcomplex.lift l hr ▷ P) ≫ (A.ι ▷ P) ≫ E = F
          rw [← comp_whiskerRight_assoc, Subcomplex.lift_ι, hl])
  constructor
  · refine ⟨A, π, e, ?_⟩
    intro K L g k h
    change ((g ≫ h.1) ▷ P) ≫ (A.ι ▷ P) ≫ E =
      (g ▷ P) ≫ (h.1 ▷ P) ≫ (A.ι ▷ P) ≫ E
    rw [comp_whiskerRight, Category.assoc]
  · intro A₁ A₂ π₁ π₂ h₁ h₂
    obtain ⟨e₁, n₁⟩ := h₁
    obtain ⟨e₂, n₂⟩ := h₂
    -- Use naturality for a commuting triangle in the ordinary slice.
    have naturality {X : SSet.{u}} {pX : X ⟶ O}
        (eX : ∀ (K : SSet.{u}) (k : K ⟶ O),
          {h : K ⟶ X // h ≫ pX = k} ≃ {F : K ⊗ P ⟶ C // isAdmissible k F})
        (nX : ∀ {K L : SSet.{u}} (g : K ⟶ L) (k : L ⟶ O)
          (h : {h : L ⟶ X // h ≫ pX = k}),
          (eX K (g ≫ k) ⟨g ≫ h.1, by rw [Category.assoc, h.2]⟩).1 =
            (g ▷ P) ≫ (eX L k h).1)
        {K L : SSet.{u}} (g : K ⟶ L) {k : L ⟶ O} {l : K ⟶ O} (w : g ≫ k = l)
        (h : {h : L ⟶ X // h ≫ pX = k}) :
        (eX K l ⟨g ≫ h.1, by rw [Category.assoc, h.2, w]⟩).1 =
          (g ▷ P) ≫ (eX L k h).1 := by
      subst l
      exact nX g k h
    -- The images of the identity lifts determine the two comparison maps.
    let i₁ : {h : A₁ ⟶ A₁ // h ≫ π₁ = π₁} := ⟨𝟙 _, Category.id_comp _⟩
    let i₂ : {h : A₂ ⟶ A₂ // h ≫ π₂ = π₂} := ⟨𝟙 _, Category.id_comp _⟩
    let g := (e₂ A₁ π₁).symm (e₁ A₁ π₁ i₁)
    let h := (e₁ A₂ π₂).symm (e₂ A₂ π₂ i₂)
    have hg : (e₂ A₁ π₁ g).1 = (e₁ A₁ π₁ i₁).1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (e₂ A₁ π₁) _)
    have hh : (e₁ A₂ π₂ h).1 = (e₂ A₂ π₂ i₂).1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (e₁ A₂ π₂) _)
    have homInv : g.1 ≫ h.1 = 𝟙 A₁ := by
      let j : {l : A₁ ⟶ A₁ // l ≫ π₁ = π₁} := ⟨g.1 ≫ h.1,
        by rw [Category.assoc, h.2, g.2]⟩
      suffices j = i₁ from congrArg Subtype.val this
      apply (e₁ A₁ π₁).injective
      apply Subtype.ext
      calc
        (e₁ A₁ π₁ j).1 = (g.1 ▷ P) ≫ (e₁ A₂ π₂ h).1 :=
          naturality e₁ n₁ g.1 g.2 h
        _ = (e₂ A₁ π₁ g).1 := by
          rw [hh]
          simpa only [i₂, Category.comp_id] using (naturality e₂ n₂ g.1 g.2 i₂).symm
        _ = (e₁ A₁ π₁ i₁).1 := hg
    have invHom : h.1 ≫ g.1 = 𝟙 A₂ := by
      let j : {l : A₂ ⟶ A₂ // l ≫ π₂ = π₂} := ⟨h.1 ≫ g.1,
        by rw [Category.assoc, g.2, h.2]⟩
      suffices j = i₂ from congrArg Subtype.val this
      apply (e₂ A₂ π₂).injective
      apply Subtype.ext
      calc
        (e₂ A₂ π₂ j).1 = (h.1 ▷ P) ≫ (e₂ A₁ π₁ g).1 :=
          naturality e₂ n₂ h.1 h.2 g
        _ = (e₁ A₂ π₂ h).1 := by
          rw [hg]
          simpa only [i₁, Category.comp_id] using (naturality e₁ n₁ h.1 h.2 i₁).symm
        _ = (e₂ A₂ π₂ i₂).1 := hh
    -- By slice Yoneda, compatibility is detected on the first universal family.
    have uniqueComparison : ∃! φ : A₁ ≅ A₂, ∃ w : φ.hom ≫ π₂ = π₁,
        (e₂ A₁ π₁ ⟨φ.hom, w⟩).1 = (e₁ A₁ π₁ i₁).1 := by
      refine ⟨⟨g.1, h.1, homInv, invHom⟩, ⟨g.2, hg⟩, ?_⟩
      rintro ψ ⟨w, hw⟩
      apply Iso.ext
      have eqLift : (⟨ψ.hom, w⟩ : {j : A₁ ⟶ A₂ // j ≫ π₂ = π₁}) = g :=
        (e₂ A₁ π₁).injective (Subtype.ext (hw.trans hg.symm))
      exact congrArg Subtype.val eqLift
    obtain ⟨φ, ⟨w, _⟩, _⟩ := uniqueComparison
    exact ⟨φ, w⟩

end HABook
