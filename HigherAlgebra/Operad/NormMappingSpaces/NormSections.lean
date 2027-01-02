module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.PresentableFibrations

/-!
# Sections and maps out of a fiber product

Let `p : C ⟶ O`, `qE : E ⟶ O`, `u : C ⟶ S` and `q : D ⟶ S` be maps of simplicial sets, and let
`β : E ×_O C ⟶ D` be a map over `S`. Consider a commutative square with sides `d : A' ⟶ A`,
`f : A ⟶ O`, `g : A' ⟶ C` and `p`. A map `s : A ⟶ E` over `O` gives the map
`a ↦ β (s (d a), g a)` from `A'` to `D` over `S`. This defines the map `normSections` from the
simplicial set of maps over `O` to that of maps over `S`. It is natural in the square
(`sectionSpaceRestrictTo_normSections`). The main cases are `u = p` and `u = 𝟙 C`.
For an object `v` of `E` over `Z`, we also define the map `normEvaluation` from the fiber of `C`
over `Z` to the fiber of `D`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.NormMappingSpaces

variable {O C D E S A A' B B' K : SSet.{u}} {p : C ⟶ O} {u : C ⟶ S} {q : D ⟶ S} {qE : E ⟶ O}
  {β : pullback qE p ⟶ D}

/-- The family of maps `(a, k) ↦ β (h (d a, k), g a)` for a family `h` of maps over `f`. -/
noncomputable def normFamily (β : pullback qE p ⟶ D) {d : A' ⟶ A} {f : A ⟶ O} {g : A' ⟶ C}
    {b : A' ⟶ O} (hd : d ≫ f = b) (hg : g ≫ p = b) (h : A ⊗ K ⟶ E) (hh : h ≫ qE = fst A K ≫ f) :
    A' ⊗ K ⟶ D :=
  pullback.lift (d ▷ K ≫ h) (fst A' K ≫ g) (by
    rw [Category.assoc, hh, whiskerRight_fst_assoc, hd, Category.assoc, hg]) ≫ β

/-- Composition of a map over `O` with one side of a square and with `β`. -/
noncomputable def normSections (hβ : β ≫ q = pullback.snd qE p ≫ u) {d : A' ⟶ A} {f : A ⟶ O}
    {g : A' ⟶ C} {b : A' ⟶ O} (hd : d ≫ f = b) (hg : g ≫ p = b) {a : A' ⟶ S} (ha : g ≫ u = a) :
    sectionSpace qE f ⟶ sectionSpace q a :=
  (sectionSpaceHomEquiv q a _).symm
    ⟨normFamily β hd hg (sectionSpaceHomEquiv qE f _ (𝟙 _)).val
      (sectionSpaceHomEquiv qE f _ (𝟙 _)).property, by
        rw [normFamily, Category.assoc, hβ, pullback.lift_snd_assoc, Category.assoc, ha]⟩

variable (hβ : β ≫ q = pullback.snd qE p ≫ u)

/-- The family of maps that corresponds to a composite with `normSections`. -/
theorem sectionSpaceHomEquiv_normSections {d : A' ⟶ A} {f : A ⟶ O} {g : A' ⟶ C} {b : A' ⟶ O}
    (hd : d ≫ f = b) (hg : g ≫ p = b) {a : A' ⟶ S} (ha : g ≫ u = a) (s : K ⟶ sectionSpace qE f) :
    (sectionSpaceHomEquiv q a K (s ≫ normSections hβ hd hg ha)).val =
      normFamily β hd hg (sectionSpaceHomEquiv qE f K s).val (sectionSpaceHomEquiv qE f K s).2 := by
  rw [sectionSpaceHomEquiv_comp_parameter, normSections, Equiv.apply_symm_apply]
  simp only [normFamily]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, whisker_exchange_assoc,
      ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, whiskerLeft_fst_assoc]

/-- `normSections` commutes with restriction along a map of squares. -/
@[reassoc]
theorem sectionSpaceRestrictTo_normSections {d : A' ⟶ A} {f : A ⟶ O} {g : A' ⟶ C} {b : A' ⟶ O}
    (hd : d ≫ f = b) (hg : g ≫ p = b) {a : A' ⟶ S} (ha : g ≫ u = a) {e : B' ⟶ B} {f' : B ⟶ O}
    {g' : B' ⟶ C} {b' : B' ⟶ O} (he : e ≫ f' = b') (hg' : g' ≫ p = b') {a' : B' ⟶ S}
    (ha' : g' ≫ u = a') {k : B ⟶ A} {k' : B' ⟶ A'} (hk : k' ≫ d = e ≫ k) (h : k ≫ f = f')
    (h' : k' ≫ g = g') (h'' : k' ≫ a = a') :
    sectionSpaceRestrictTo qE k h ≫ normSections hβ he hg' ha' =
      normSections hβ hd hg ha ≫ sectionSpaceRestrictTo q k' h'' := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_normSections, sectionSpaceHomEquiv_restrictTo,
    ← Category.id_comp (normSections hβ hd hg ha), sectionSpaceHomEquiv_normSections]
  have hr := sectionSpaceHomEquiv_restrictTo qE k h (𝟙 _)
  rw [Category.id_comp] at hr
  simp only [normFamily]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hr, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, hk]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, whiskerRight_fst_assoc, h']

/-- The canonical comparison map from sections over `O` to sections over `C` induced by a pairing
`α : E ×_O C ⟶ C ×_O D`. If `α` is the identity, this is the map
`Quasicategory.overMappingRestriction`. -/
noncomputable def normComparison {O C Ct Ot O' : SSet.{u}} (p : C ⟶ O) (qC : Ct ⟶ C)
    (qO : Ot ⟶ O) (α : pullback qO p ⟶ Ct) (hα : α ≫ qC = pullback.snd qO p) (f : O' ⟶ O) :
    overMappingSpace (Over.mk f) (Over.mk qO) ⟶
      overMappingSpace (Over.mk (pullback.snd f p)) (Over.mk qC) :=
  let ev := overMappingSpaceHomEquiv (Over.mk f) (Over.mk qO)
    (overMappingSpace (Over.mk f) (Over.mk qO)) (𝟙 _)
  let toPb : pullback f p ⊗ overMappingSpace (Over.mk f) (Over.mk qO) ⟶ pullback qO p :=
    pullback.lift ((pullback.fst f p ▷ _) ≫ ev.val)
      (fst (pullback f p) _ ≫ pullback.snd f p) (by
        have hev : ev.val ≫ qO = fst O' _ ≫ f := ev.property
        rw [Category.assoc, hev, ← Category.assoc, whiskerRight_fst, Category.assoc,
          Category.assoc, pullback.condition])
  (overMappingSpaceHomEquiv (Over.mk (pullback.snd f p)) (Over.mk qC) _).symm
    ⟨toPb ≫ α, by
      dsimp only [Over.mk_left, Over.mk_hom]
      rw [Category.assoc, hα, pullback.lift_snd]⟩

/-- The evaluation of a vertex `v ∈ E_Z` as a functor `C_Z ⟶ D_Z`. -/
noncomputable def normEvaluation {O C D E : SSet.{u}}
    (p : C ⟶ O) (q : D ⟶ O) (qE : E ⟶ O)
    (α : pullback qE p ⟶ pullback p q) (hα : α ≫ pullback.fst p q = pullback.snd qE p)
    (Z : O _⦋0⦌) (v : (strictFiber qE Z) _⦋0⦌) : strictFiber p Z ⟶ strictFiber q Z :=
  let toPbZ : strictFiber p Z ⟶ pullback qE p :=
    pullback.lift (SSet.const ((pullback.fst qE _).app (op ⦋0⦌) v)) (pullback.fst p _) (by
      have hqv : qE.app (op ⦋0⦌) ((pullback.fst qE _).app (op ⦋0⦌) v) = Z := by
        have h := ConcreteCategory.congr_hom
          (congr_app (pullback.condition (f := qE)
            (g := (SSet.const Z : (Δ[0] : SSet.{u}) ⟶ O))) (op ⦋0⦌)) v
        simpa [SSet.const_app] using h
      rw [SSet.const_comp, hqv, pullback.condition, SSet.comp_const])
  pullback.lift (toPbZ ≫ α ≫ pullback.snd p q) (pullback.snd p _) (by
    dsimp only [toPbZ]
    rw [Category.assoc, Category.assoc, ← pullback.condition (f := p) (g := q),
      ← Category.assoc α, hα, ← Category.assoc, pullback.lift_snd, pullback.condition])

/-- The composite of a map `a` to the fiber of `p` over `Z` with the evaluation at `v`. -/
theorem comp_normEvaluation_fst {O C D E P : SSet.{u}} (p : C ⟶ O) (q : D ⟶ O) (qE : E ⟶ O)
    (α : pullback qE p ⟶ pullback p q) (hα : α ≫ pullback.fst p q = pullback.snd qE p)
    {Z : O _⦋0⦌} (v : (strictFiber qE Z) _⦋0⦌) (a : P ⟶ strictFiber p Z) {c : P ⟶ C}
    (ha : a ≫ pullback.fst p _ = c) (w) :
    a ≫ normEvaluation p q qE α hα Z v ≫ pullback.fst q _ =
      pullback.lift (SSet.const ((pullback.fst qE _).app (op ⦋0⦌) v)) c w ≫ α ≫
        pullback.snd p q := by
  rw [normEvaluation, pullback.lift_fst, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.comp_const]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ha]

/-- The family of sections of `q` obtained from a family `i : R ⟶ sectionSpace qE φ` and a map
`M : B ⊗ P ⟶ C`, in terms of the evaluation `ev` of sections. -/
theorem associator_comp_eq_normFamily {O C D E P B R : SSet.{u}} {p : C ⟶ O} {qE : E ⟶ O}
    (β : pullback qE p ⟶ D) {φ : B ⟶ O} {M : B ⊗ P ⟶ C} {i : R ⟶ sectionSpace qE φ}
    {ev : B ⊗ sectionSpace qE φ ⟶ E} (hev : ev = (sectionSpaceHomEquiv qE φ _ (𝟙 _)).val)
    {m : P ⊗ B ⟶ C} (hm : lift (snd _ _) (fst _ _) ≫ M = m) {b : P ⊗ B ⟶ O}
    (hd : snd P B ≫ φ = b) (hg : m ≫ p = b) (w) (w') :
    (α_ P B R).hom ≫ pullback.lift (snd P (B ⊗ R) ≫ B ◁ i ≫ ev)
        (lift (snd P (B ⊗ R) ≫ fst B R) (fst P (B ⊗ R)) ≫ M) w ≫ β =
      normFamily β hd hg (sectionSpaceHomEquiv qE φ R i).val w' := by
  subst hev hm
  rw [normFamily, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
      Category.comp_id, ← Category.assoc]
    congr 1
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← Category.assoc]
    congr 1

end HigherAlgebra.Operad.NormMappingSpaces
