module

public import HigherAlgebra.Operad.AlgebraLimits.Assembly
import HigherAlgebra.Quasicategories.UniversalExtension
import HigherAlgebra.Quasicategory.RelativeLimitFamilies

/-!
# The universal family of good limit cones

Let `p : C ⟶ D` be an inner fibration. We consider a family of diagrams in `C` with parameters in a
simplicial set `E`, and a family of cones in `D` on its image. Let `good` be a condition on cones
in `C` such that a good cone is a limit relative to `p`. If each member of the family has a good
cone, then the good cones are classified by a simplicial set which is a trivial Kan fibration
over `E`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst)
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram trivialKanFibrations
  fullSubcategory range_le_fullSubcategory_of_vertices mem_fullSubcategory_obj_zero)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K E C D : SSet.{u}}

/-- The members of a family with new parameters. -/
theorem sliceLeft_whiskerLeft {K E E' X : SSet.{u}} (l : K ⊗ E ⟶ X) (s : E' ⟶ E)
    (v : E' _⦋0⦌) : sliceLeft (K ◁ s ≫ l) v = sliceLeft l (s.app _ v) := by
  rw [sliceLeft, sliceLeft, CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.const_comp]

/-- The good cones of a family are classified by a trivial Kan fibration over the parameters. -/
theorem exists_universalLimitFamily (p : C ⟶ D) [InnerFibration p] (f : K ⊗ E ⟶ C)
    (b : simplicialLeftCone K ⊗ E ⟶ D) (h : f ≫ p = simplicialLeftConeDiagram.app K ▷ E ≫ b)
    (good : (simplicialLeftCone K ⟶ C) → Prop) (hgood : ∀ c, good c → IsRelativeLimitDiagram p c)
    (h₀ : ∀ e : E _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = sliceLeft f e ∧ c ≫ p = sliceLeft b e ∧ good c) :
    ∃ (G : SSet.{u}) (P : G ⟶ E) (e : simplicialLeftCone K ⊗ G ⟶ C),
      simplicialLeftConeDiagram.app K ▷ G ≫ e = K ◁ P ≫ f ∧
      e ≫ p = simplicialLeftCone K ◁ P ≫ b ∧ (∀ v, good (sliceLeft e v)) ∧
      trivialKanFibrations P ∧
      (∀ {T : SSet.{u}} (t : T ⟶ E) (l : simplicialLeftCone K ⊗ T ⟶ C),
        simplicialLeftConeDiagram.app K ▷ T ≫ l = K ◁ t ≫ f →
        l ≫ p = simplicialLeftCone K ◁ t ≫ b → (∀ v, good (sliceLeft l v)) →
        ∃ s : T ⟶ G, s ≫ P = t ∧ simplicialLeftCone K ◁ s ≫ e = l) ∧
      ∀ {T : SSet.{u}} (s s' : T ⟶ G), s ≫ P = s' ≫ P →
        simplicialLeftCone K ◁ s ≫ e = simplicialLeftCone K ◁ s' ≫ e → s = s' := by
  let L := simplicialLeftCone K
  let i : K ⟶ L := simplicialLeftConeDiagram.app K
  obtain ⟨G₀, r, e', he₁', he₂', pack, ext⟩ := Quasicategory.exists_universalExtension i p f b
  let P : ObjectProperty G₀.HomotopyCategory := fun x ↦
    good (sliceLeft e' (HomotopyCategory.objEquiv x))
  let F := fullSubcategory G₀ P
  have mem {T : SSet.{u}} (s : T ⟶ G₀) (hs : ∀ v, good (sliceLeft (L ◁ s ≫ e') v)) :
      ∃ s' : T ⟶ (F : SSet.{u}), s' ≫ F.ι = s :=
    ⟨Subcomplex.lift s (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      change good (sliceLeft e' (s.app _ v))
      rw [← sliceLeft_whiskerLeft]
      exact hs v), Subcomplex.lift_ι _ _⟩
  have isGood (v : (F : SSet.{u}) _⦋0⦌) : good (sliceLeft (L ◁ F.ι ≫ e') v) := by
    rw [sliceLeft_whiskerLeft]
    exact (mem_fullSubcategory_obj_zero P _).1 v.2
  have univ {T : SSet.{u}} (t : T ⟶ E) (l : L ⊗ T ⟶ C) (h₁ : i ▷ T ≫ l = K ◁ t ≫ f)
      (h₂ : l ≫ p = L ◁ t ≫ b) (h₃ : ∀ v, good (sliceLeft l v)) :
      ∃ s : T ⟶ (F : SSet.{u}), s ≫ F.ι ≫ r = t ∧ L ◁ s ≫ L ◁ F.ι ≫ e' = l := by
    obtain ⟨s, hs, hs'⟩ := pack t l h₁ h₂
    obtain ⟨s, rfl⟩ := mem s (by rwa [hs'])
    exact ⟨s, by rwa [Category.assoc] at hs, by rwa [whiskerLeft_comp_assoc] at hs'⟩
  have hF₁ : i ▷ _ ≫ L ◁ F.ι ≫ e' = K ◁ (F.ι ≫ r) ≫ f := by
    rw [← whisker_exchange_assoc, he₁', whiskerLeft_comp_assoc]
  have hF₂ : (L ◁ F.ι ≫ e') ≫ p = L ◁ (F.ι ≫ r) ≫ b := by
    rw [Category.assoc, he₂', whiskerLeft_comp_assoc]
  have hext {T : SSet.{u}} (s s' : T ⟶ (F : SSet.{u})) (h₁ : s ≫ F.ι ≫ r = s' ≫ F.ι ≫ r)
      (h₂ : L ◁ s ≫ L ◁ F.ι ≫ e' = L ◁ s' ≫ L ◁ F.ι ≫ e') : s = s' :=
    (cancel_mono F.ι).1 (ext _ _ h₁ (by
      rwa [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]))
  refine ⟨F, F.ι ≫ r, L ◁ F.ι ≫ e', hF₁, hF₂, isGood, ?_, univ, hext⟩
  rintro _ _ _ ⟨n⟩
  constructor
  intro a d sq
  have h₂ : d = 𝟙 _ ≫ d := (Category.id_comp _).symm
  have key : ∃ l : L ⊗ Δ[n] ⟶ C, i ▷ _ ≫ l = K ◁ d ≫ f ∧ l ≫ p = L ◁ d ≫ b ∧
      (∀ v, good (sliceLeft l v)) ∧ L ◁ (boundary n).ι ≫ l = L ◁ a ≫ L ◁ F.ι ≫ e' := by
    have hf : (K ◁ d ≫ f) ≫ p = i ▷ _ ≫ L ◁ d ≫ b := by
      rw [Category.assoc, h, whisker_exchange_assoc]
    have hc (x : (Δ[n] : SSet.{u}) _⦋0⦌) : ∃ c : L ⟶ C, i ≫ c = sliceLeft (K ◁ d ≫ f) x ∧
        c ≫ p = sliceLeft (L ◁ d ≫ b) x ∧ good c := by
      obtain ⟨c, hc⟩ := h₀ (d.app _ x)
      refine ⟨c, ?_⟩
      rwa [sliceLeft_whiskerLeft, sliceLeft_whiskerLeft]
    obtain ⟨l, hl₁, hl₂, -, hl₄⟩ := HigherAlgebra.Quasicategory.extendsLimitFamilies p
      (boundary n).ι (K ◁ d ≫ f) (L ◁ d ≫ b) hf
      (fun x ↦ (hc x).imp fun c hc ↦ ⟨hc.1, hc.2.1, hgood _ hc.2.2⟩)
      (L ◁ a ≫ L ◁ F.ι ≫ e')
      (by
        refine (whisker_exchange_assoc i a (L ◁ F.ι ≫ e')).symm.trans
          ((congrArg (K ◁ a ≫ ·) hF₁).trans ?_)
        refine (whiskerLeft_comp_assoc K a (F.ι ≫ r) f).symm.trans ?_
        exact (congrArg (fun t ↦ K ◁ t ≫ f) sq.w).trans (whiskerLeft_comp_assoc _ _ _ _))
      (by
        rw [Category.assoc, hF₂, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        exact congrArg (fun t ↦ L ◁ t ≫ b) sq.w)
      (fun v ↦ hgood _ (by rw [sliceLeft_whiskerLeft]; exact isGood _))
    rcases n with _ | n
    · obtain ⟨c, hc₁, hc₂, hc₃⟩ := hc (stdSimplex.obj₀Equiv.symm 0)
      have hx (X : SSet.{u}) : fst X (Δ[0] : SSet.{u}) ≫
          lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine ⟨fst _ _ ≫ c, ?_, ?_, fun v ↦ ?_, ?_⟩
      · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hc₁, sliceLeft,
          reassoc_of% hx]
      · rw [Category.assoc, hc₂, sliceLeft, reassoc_of% hx]
      · rwa [sliceLeft, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · have h₀ : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := by
          rw [boundary_zero]
          exact Subcomplex.isInitialBot
        exact (h₀.isInitialObj (tensorLeft L)).hom_ext _ _
    · refine ⟨l, hl₁, hl₂, fun v ↦ ?_, hl₄⟩
      let v' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨v, by rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos n)]; trivial⟩
      have := sliceLeft_whiskerLeft l (boundary (n + 1)).ι v'
      change good (sliceLeft l ((boundary (n + 1)).ι.app _ v'))
      rw [← this, hl₄, sliceLeft_whiskerLeft]
      exact isGood _
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := key
  obtain ⟨s, hs, hs'⟩ := univ d l hl₁ hl₂ hl₃
  refine ⟨⟨⟨s, hext _ _ ?_ ?_, hs⟩⟩⟩
  · rw [Category.assoc, hs]
    exact sq.w.symm
  · rw [whiskerLeft_comp_assoc, hs', hl₄]

end HigherAlgebra.Quasicategories
