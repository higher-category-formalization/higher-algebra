module

public import HASpec.Ch04.S08.S04.I002
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Presentable.ColimitCategoryPresentable
import HigherAlgebra.Presentable.ColimitCategoryTensor.ColimitOperadTensor
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Higher Algebra, Lemma 4.8.4.2

Let `𝒦` be a small collection of simplicial sets. Then the ∞-category `Cat_∞(𝒦)` is presentable,
and the tensor product `⊗ : Cat_∞(𝒦) × Cat_∞(𝒦) → Cat_∞(𝒦)` preserves small colimits separately
in each variable.
-/

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open Ch04S08S04I002Helpers
open HigherToposTheory.ColimitPreservingBifunctors
  (PreservesSmallColimitsSeparately sliceLeft sliceRight)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.Presentable HigherAlgebra.Presentable.ColimitCategoryTensor
open scoped Simplicial

universe u v

namespace HABook

noncomputable section

/-! ### The two forms of the category of operators -/

variable {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}

/-- The simplicial colored operad with the given data. -/
private def toColored (S : SimplicialOperadData O Mul) : SimplicialColoredOperad O Mul :=
  ⟨S.one, S.comp, S.map_comp, S.comp_one, S.one_comp, S.assoc⟩

private theorem toColored_catInfinityColimitOperad (𝒦 : ObjectProperty SSet.{u}) :
    toColored (catInfinityColimitOperad 𝒦) = colimitOperad 𝒦 := by
  refine SimplicialColoredOperad.ext (funext fun X ↦ Subtype.ext (colimitOperad_one_val X).symm) ?_
  funext n I J _ _ F _ e X W Y Z h φ ψ
  exact Subtype.ext (colimitOperad_comp_val e h φ ψ).symm

private theorem comp_congr (S : SimplicialOperadData O Mul) {n : SimplexCategoryᵒᵖ} {I J : Type v}
    [Finite I] [Finite J] {F : J → Type v} [∀ j, Finite (F j)] {e e' : (Σ j, F j) ≃ I}
    (he : ∀ p, e p = e' p) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩)) (h' : ∀ j a, W j a = X (e' ⟨j, a⟩))
    (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj n) (ψ : (Mul J Y Z).obj n) :
    S.comp e h φ ψ = S.comp e' h' φ ψ := by
  obtain rfl := Equiv.ext he
  rfl

private theorem operadMapIdSimplex_eq (S : SimplicialOperadData O Mul) (A : OperadObj S)
    (n : SimplexCategoryᵒᵖ) : operadMapIdSimplex S A n =
      (SimplicialColoredOperad.Operators.id (S := toColored S) ⟨A.base, A.color⟩).app n .unit := by
  refine Eq.trans ?_ (SimplicialColoredOperad.Operators.id_app (S := toColored S)
    ⟨A.base, A.color⟩ n .unit).symm
  exact Sigma.ext rfl (heq_of_eq (funext fun j ↦ comp_congr S (fun _ ↦ rfl) _ _ _ _))

private theorem operadMapComp_eq (S : SimplicialOperadData O Mul) (A B D : OperadObj S)
    (n : SimplexCategoryᵒᵖ) (p : (operadMapSSet S A B ⊗ operadMapSSet S B D).obj n) :
    (operadMapComp S A B D).app n p =
      ColoredOperad.Operators.comp (C := (toColored S).degree n) (A := ⟨A.base, A.color⟩)
        (B := ⟨B.base, B.color⟩) (D := ⟨D.base, D.color⟩) p.1 p.2 := by
  exact Sigma.ext rfl (heq_of_eq (funext fun k ↦ comp_congr S (fun _ ↦ rfl) _ _ _ _))

private def operatorsIso (S : SimplicialOperadData O Mul) :
    operadSmallSimplicialCat S ≅ (toColored S).operators where
  hom :=
    { obj := fun A ↦ ⟨A.base, A.color⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun A ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        operadMapIdSimplex_eq S A n)
      map_comp := fun A B D ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
        (operadMapComp_eq S A B D n)) }
  inv :=
    { obj := fun A ↦ ⟨A.1, A.2⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun A ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (operadMapIdSimplex_eq S ⟨A.1, A.2⟩ n).symm)
      map_comp := fun A B D ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (operadMapComp_eq S ⟨A.1, A.2⟩ ⟨B.1, B.2⟩ ⟨D.1, D.2⟩ n p).symm) }
  hom_inv_id := EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun _ _ ↦ rfl
  inv_hom_id := EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun _ _ ↦ rfl

private theorem operatorsIso_hom_forget (S : SimplicialOperadData O Mul) :
    (operatorsIso S).hom ≫ (toColored S).forget = operadForget S :=
  EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun _ _ ↦ rfl

private theorem exists_operadicNerveIso (𝒦 : ObjectProperty SSet.{u}) :
    ∃ e : operadicNerve (catInfinityColimitOperad 𝒦) ≅ (colimitOperad 𝒦).operadicNerve,
      e.hom ≫ (colimitOperad 𝒦).operadicNerveProjection =
        operadicNerveProj (catInfinityColimitOperad 𝒦) := by
  rw [← toColored_catInfinityColimitOperad]
  exact ⟨simplicialNerveFunctor.mapIso (operatorsIso _), (simplicialNerveFunctor.map_comp_assoc
    _ _ _).symm.trans (congrArg (simplicialNerveFunctor.map · ≫ _) (operatorsIso_hom_forget _))⟩

/-! ### Isomorphisms over the base -/

variable {X₁ X₂ S : SSet.{v}} {p₁ : X₁ ⟶ S} {p₂ : X₂ ⟶ S}

/-- An isomorphism over the base gives an isomorphism of fibers. -/
private def fiberIso (e : X₁ ≅ X₂) (h : e.hom ≫ p₂ = p₁) (s : S _⦋0⦌) :
    strictFiber p₁ s ≅ strictFiber p₂ s where
  hom := baseChangeMap h (SSet.const s)
  inv := baseChangeMap (r := e.inv) ((Iso.inv_comp_eq e).2 h.symm) (SSet.const s)
  hom_inv_id := by ext1 <;> simp
  inv_hom_id := by ext1 <;> simp

private theorem isEdgeTransport_of_iso (e : X₁ ≅ X₂) (h : e.hom ≫ p₂ = p₁) {s t : S _⦋0⦌}
    {g : Edge s t} {F : strictFiber p₁ s ⟶ strictFiber p₁ t} (hF : IsEdgeTransport p₁ g F) :
    IsEdgeTransport p₂ g ((fiberIso e h s).inv ≫ F ≫ (fiberIso e h t).hom) := by
  obtain ⟨H, h₀, h₁, hH, hc⟩ := hF
  have hc' (c : (strictFiber p₂ s) _⦋0⦌) : lift (SSet.const c) (𝟙 (Δ[1] : SSet.{v})) ≫
      (fiberIso e h s).inv ▷ _ = lift (SSet.const ((fiberIso e h s).inv.app _ c)) (𝟙 _) := by
    ext1 <;> simp [SSet.const_comp]
  refine ⟨(fiberIso e h s).inv ▷ _ ≫ H ≫ e.hom, ?_, ?_, ?_, fun c ↦ ?_⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% h₀]
    simp [fiberIso]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% h₁]
    simp [fiberIso]
  · rw [Category.assoc, Category.assoc, h, hH, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · rw [reassoc_of% hc' c]
    refine isCocartesianEdge_of_isPullback (a := e.inv) (g := 𝟙 _) (p := p₁)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, (Iso.inv_comp_eq e).2 h.symm]⟩) _ ?_
    rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hc _

private theorem isTensorFunctor_of_iso (e : X₁ ≅ X₂) (h : e.hom ≫ p₂ = p₁)
    {J : Type v} {T U : S _⦋0⦌} {T' : J → S _⦋0⦌} {g : ∀ j, Edge T (T' j)} {f : Edge T U}
    {G : (∏ᶜ fun j ↦ strictFiber p₁ (T' j)) ⟶ strictFiber p₁ U} (hG : IsTensorFunctor p₁ g f G) :
    IsTensorFunctor p₂ g f (Limits.Pi.map (fun j ↦ (fiberIso e h (T' j)).inv) ≫ G ≫
      (fiberIso e h U).hom) := by
  obtain ⟨F, L, hF, hL, hFL⟩ := hG
  refine ⟨_, _, fun j ↦ isEdgeTransport_of_iso e h (hF j), isEdgeTransport_of_iso e h hL, ?_⟩
  have hm : Limits.Pi.lift (fun j ↦ (fiberIso e h T).inv ≫ F j ≫ (fiberIso e h (T' j)).hom) ≫
      Limits.Pi.map (fun j ↦ (fiberIso e h (T' j)).inv) =
        (fiberIso e h T).inv ≫ Limits.Pi.lift F := by
    ext1 j
    simp
  rw [reassoc_of% hm, ← Category.assoc (Limits.Pi.lift F)]
  exact (hFL.comp_right _).comp_left _

private theorem operad_isTensorFunctor_iff {J : Type v} {T U : S _⦋0⦌} {T' : J → S _⦋0⦌}
    {g : ∀ j, Edge T (T' j)} {f : Edge T U}
    {G : (∏ᶜ fun j ↦ strictFiber p₁ (T' j)) ⟶ strictFiber p₁ U} :
    Operad.IsTensorFunctor p₁ g f G ↔ IsTensorFunctor p₁ g f G := by
  have h {s t} {g : Edge s t} {F : strictFiber p₁ s ⟶ strictFiber p₁ t} :
      (∃ H, Quasicategory.IsEdgeTransport p₁ g F H) ↔ IsEdgeTransport p₁ g F :=
    exists_congr fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  delta Operad.IsTensorFunctor Ch04S08S04I002Helpers.IsTensorFunctor
  simp only [h]

private theorem preservesSmallColimitsSeparately_of_iso {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] (e : A ≅ B) {G : (∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ A) ⟶ A}
    (hG : PreservesSmallColimitsSeparately.{u, u + 1}
      (HigherAlgebra.pairToPi B ≫ Limits.Pi.map (fun _ ↦ e.inv) ≫ G ≫ e.hom)) :
    PreservesSmallColimitsSeparately.{u, u + 1} (Ch04S08S04I002Helpers.pairToPi A ≫ G) := by
  have he := SSet.categoricalEquivalences.of_isIso e.hom
  have h : (e.hom ⊗ₘ e.hom) ≫ HigherAlgebra.pairToPi B ≫ Limits.Pi.map (fun _ ↦ e.inv) =
      Ch04S08S04I002Helpers.pairToPi A := by
    ext1 ⟨i⟩
    delta Ch04S08S04I002Helpers.pairToPi HigherAlgebra.pairToPi
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
      Limits.Pi.lift_comp_π]
    fin_cases i
    · exact (CartesianMonoidalCategory.tensorHom_fst_assoc _ _ _).trans (by simp)
    · exact (CartesianMonoidalCategory.tensorHom_snd_assoc _ _ _).trans (by simp)
  have h₁ (y : A _⦋0⦌) : e.hom ≫ lift (𝟙 B) (SSet.const (e.hom.app _ y)) =
      lift (𝟙 A) (SSet.const y) ≫ (e.hom ⊗ₘ e.hom) := by
    ext1 <;> simp [SSet.const_comp]
  have h₂ (y : A _⦋0⦌) : e.hom ≫ lift (SSet.const (e.hom.app _ y)) (𝟙 B) =
      lift (SSet.const y) (𝟙 A) ≫ (e.hom ⊗ₘ e.hom) := by
    ext1 <;> simp [SSet.const_comp]
  refine ⟨fun y ↦ (preservesSmallColimits_iff_of_homotopic_equivalences he he ?_).2
    (hG.1 (e.hom.app _ y)), fun y ↦ (preservesSmallColimits_iff_of_homotopic_equivalences he he
      ?_).2 (hG.2 (e.hom.app _ y))⟩
  all_goals refine (congrArg (AreHomotopic _) ?_).mp (.refl _)
  · rw [sliceLeft, sliceLeft, reassoc_of% h₁ y, reassoc_of% h, Category.assoc, Category.assoc]
  · rw [sliceRight, sliceRight, reassoc_of% h₂ y, reassoc_of% h, Category.assoc, Category.assoc]

/-! ### Higher Algebra, Lemma 4.8.4.2 -/

/-- Higher Algebra, Lemma 4.8.4.2. -/
theorem catInfinityColimitPresentableTensor : HASpec.catInfinityColimitPresentableTensor.{u} := by
  intro I K 𝒦 p F ρEdges mulEdge
  have : ObjectProperty.EssentiallySmall.{u} 𝒦 :=
    .of_le (Q := .ofObj K) fun _ ⟨i, h⟩ ↦ h ▸ ObjectProperty.ofObj_apply K i
  obtain ⟨e, he⟩ := exists_operadicNerveIso 𝒦
  have hq := isCocartesianFibration_colimitOperadProj K
  have : (colimitOperad 𝒦).operadicNerve.Quasicategory := quasicategory_colimitOperadNerve 𝒦
  have : InnerFibration (colimitOperad 𝒦).operadicNerveProjection :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  refine ⟨(isPresentableQuasicategory_catInfinityColimit 𝒦).1, ?_, fun G hG ↦ ?_⟩
  · obtain ⟨G, hG⟩ := Operad.isInfinityOperad_id.exists_isTensorFunctor hq
      (by rw [Category.comp_id]; exact isInfinityOperad_colimitOperadProj 𝒦)
      (Operad.isDirectSum_edgeMk_ρ (FinitePointed.obj 2))
      (nerve.edgeMk (FinitePointed.allToOne (FinitePointed.obj 2)))
    exact ⟨_, isTensorFunctor_of_iso e.symm ((Iso.inv_comp_eq e).2 he.symm)
      (operad_isTensorFunctor_iff.1 hG)⟩
  · have := Quasicategory.quasicategory_strictFiber (p := (colimitOperad 𝒦).operadicNerveProjection)
    have : F.Quasicategory := quasicategory_of_iso (fiberIso e he _)
    exact preservesSmallColimitsSeparately_of_iso (fiberIso e he _)
      (preservesSmallColimitsSeparately_colimitOperadTensor K
        (operad_isTensorFunctor_iff.2 (isTensorFunctor_of_iso e he hG)))

end

end HABook
