module

public import HigherAlgebra.Fibrations.EdgeHomotopies
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Uniqueness of homotopies with Cartesian edges

Let `p : X ⟶ S` be an inner fibration. Consider two homotopies of maps `B ⟶ X` which have the same
end, the same image in `S`, and the same restriction to a subcomplex of `B` that contains all
vertices. If the edges of the homotopies at the last vertices of the remaining simplices are
Cartesian, then the homotopies have homotopic sources.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {X S B : SSet.{u}} {p : X ⟶ S}

/-- Homotopies on two subcomplexes which agree on the intersection define a homotopy on the
union. -/
theorem exists_homotopy_sup {Y : SSet.{u}} (P Q : Y.Subcomplex)
    (f : (P : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X) (g : (Q : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h : Subcomplex.homOfLE (inf_le_left : P ⊓ Q ≤ P) ▷ _ ≫ f =
      Subcomplex.homOfLE (inf_le_right : P ⊓ Q ≤ Q) ▷ _ ≫ g) :
    ∃ k : ((P ⊔ Q : Y.Subcomplex) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ Q) ▷ _ ≫ k = f ∧
        Subcomplex.homOfLE (le_sup_right : Q ≤ P ⊔ Q) ▷ _ ≫ k = g := by
  have sq : Subcomplex.BicartSq (P ⊓ Q) P Q (P ⊔ Q) := ⟨rfl, rfl⟩
  have sq' := sq.isPushout.map (tensorRight (Δ[1] : SSet.{u}))
  exact ⟨sq'.desc f g h, sq'.inl_desc _ _ _, sq'.inr_desc _ _ _⟩

/-- Two homotopies on a union of two subcomplexes are equal if their restrictions are equal. -/
theorem homotopy_sup_ext {Y : SSet.{u}} {P Q : Y.Subcomplex}
    {k k' : ((P ⊔ Q : Y.Subcomplex) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    (h₁ : Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ Q) ▷ _ ≫ k =
      Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ Q) ▷ _ ≫ k')
    (h₂ : Subcomplex.homOfLE (le_sup_right : Q ≤ P ⊔ Q) ▷ _ ≫ k =
      Subcomplex.homOfLE (le_sup_right : Q ≤ P ⊔ Q) ▷ _ ≫ k') : k = k' := by
  have sq : Subcomplex.BicartSq (P ⊓ Q) P Q (P ⊔ Q) := ⟨rfl, rfl⟩
  exact (sq.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext h₁ h₂

private theorem const_app_ne {n : SimplexCategoryᵒᵖ} (x y : B.obj n) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ (Δ[1] : SSet.{u})).app n x ≠
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ (Δ[1] : SSet.{u})).app n y := by
  intro h
  have h' := congrArg ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, SSet.const_app,
    SSet.const_app] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-- Two homotopies with the same end and the same image in `S`, which agree on a subcomplex that
contains all vertices, have homotopic sources if the edges at the last vertices of the remaining
simplices are Cartesian. -/
theorem areHomotopic_of_cartesian_homotopies [X.Quasicategory] [InnerFibration p] (A : B.Subcomplex)
    (hA : ∀ v : B _⦋0⦌, v ∈ A.obj (op ⦋0⦌)) (f g : B ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h : A.ι ▷ _ ≫ f = A.ι ▷ _ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g) (hp : f ≫ p = g ≫ p)
    (hf : ∀ (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B), SSet.yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      IsCartesianEdge p (lift (SSet.const (σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))))
        (𝟙 _) ≫ f)) : AreHomotopic (ι₀ ≫ f) (ι₀ ≫ g) := by
  let σ (j : Fin 2) : B ⟶ B ⊗ (Δ[1] : SSet.{u}) :=
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))
  let D (j : Fin 2) : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    Subcomplex.preimage A (fst B Δ[1]) ⊔ Subcomplex.range (σ j)
  have hfst (j : Fin 2) (x : B _⦋0⦌) (c) : (x, c) ∈ (D j).obj (op ⦋0⦌) := Or.inl (hA x)
  obtain ⟨k, hk₀, hk₁⟩ := exists_homotopy_sup (D 0) (D 1) (((D 0).ι ≫ fst _ _) ▷ _ ≫ f)
    (((D 1).ι ≫ fst _ _) ▷ _ ≫ g) (by
      have hD : ∀ (n : SimplexCategoryᵒᵖ) (x : (B ⊗ (Δ[1] : SSet.{u})).obj n),
          x ∈ (D 0 ⊓ D 1).obj n → x.1 ∈ A.obj n := by
        rintro n x ⟨h₀ | ⟨y, rfl⟩, h₁ | ⟨y', hy'⟩⟩
        · exact h₀
        · exact h₀
        · exact h₁
        · exact (const_app_ne _ _ (congrArg Prod.snd hy'.symm)).elim
      let d : ((D 0 ⊓ D 1 : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) :=
        Subcomplex.lift ((D 0 ⊓ D 1).ι ≫ fst _ _) (by
          rintro n _ ⟨x, rfl⟩
          exact hD n x.1 x.2)
      have hd : d ≫ A.ι = (D 0 ⊓ D 1).ι ≫ fst _ _ := Subcomplex.lift_ι _ _
      have h' := congrArg (d ▷ _ ≫ ·) h
      simp only [← comp_whiskerRight_assoc, hd] at h' ⊢
      exact h')
  have hk : k ≫ p = (D 0 ⊔ D 1).ι ▷ _ ≫ fst B Δ[1] ▷ _ ≫ f ≫ p := by
    refine homotopy_sup_ext ?_ ?_
    · rw [reassoc_of% hk₀, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      rfl
    · rw [reassoc_of% hk₁, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hp]
      rfl
  have hk' : (D 0 ⊔ D 1).ι ≫ fst _ _ ≫ ι₁ ≫ f = ι₁ ≫ k := by
    have h : fst _ _ ≫ (D 0 ⊔ D 1).ι ≫ fst _ _ ≫ ι₁ ≫ f =
        fst ((D 0 ⊔ D 1 : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex) : SSet.{u}) Δ[1] ≫ ι₁ ≫ k := by
      refine homotopy_sup_ext ?_ ?_ <;> rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      · exact congrArg (fst _ _ ≫ ·) ((ι₁_comp_assoc ((D 0).ι ≫ fst _ _) f).symm.trans
          (congrArg (ι₁ ≫ ·) hk₀).symm)
      · rw [h₁]
        exact congrArg (fst _ _ ≫ ·) ((ι₁_comp_assoc ((D 1).ι ≫ fst _ _) g).symm.trans
          (congrArg (ι₁ ≫ ·) hk₁).symm)
    have h' := congrArg (ι₀ ≫ ·) h
    simpa only [ι₀_fst_assoc] using h'
  have hkA : ∀ (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B ⊗ (Δ[1] : SSet.{u})),
      SSet.yonedaEquiv σ ∉ (D 0 ⊔ D 1).obj (op ⦋n + 1⦌) →
        ∀ v : ((D 0 ⊔ D 1 : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex) : SSet.{u}) _⦋0⦌,
          v.1 = σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) →
            IsCartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ k) := by
    intro n σ hσ v hv
    let v₀ : (D 0 : SSet.{u}) _⦋0⦌ := ⟨v.1, hfst 0 v.1.1 v.1.2⟩
    have e : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ k =
        lift (SSet.const v.1.1) (𝟙 (Δ[1] : SSet.{u})) ≫ f := by
      have e' : SSet.const (X := Δ[1]) v =
          SSet.const v₀ ≫ Subcomplex.homOfLE (le_sup_left : D 0 ≤ D 0 ⊔ D 1) := by
        rw [SSet.const_comp]
        rfl
      rw [e', ← CartesianMonoidalCategory.lift_whiskerRight_assoc, hk₀,
        CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      rfl
    rw [e, hv]
    refine hf n (σ ≫ fst _ _) fun hA ↦ hσ (Or.inl (Or.inl ?_))
    rwa [SSet.yonedaEquiv_comp] at hA
  obtain ⟨H, hH₁, hHk, hHp, -⟩ := exists_cartesian_homotopy (p := p) (D 0 ⊔ D 1)
    (fst _ _ ≫ ι₁ ≫ f) k (fst B Δ[1] ▷ _ ≫ f ≫ p) hk'
    (by rw [ι₁_comp_assoc]; simp only [Category.assoc]) hk hkA
    (fun v hv ↦ (hv (Or.inl (hfst 0 v.1 v.2))).elim)
  have h₀ : (D 0).ι ▷ _ ≫ H = ((D 0).ι ≫ fst _ _) ▷ _ ≫ f := by
    rw [← hk₀, ← hHk, ← comp_whiskerRight_assoc]
    rfl
  have h₁' : (D 1).ι ▷ _ ≫ H = ((D 1).ι ≫ fst _ _) ▷ _ ≫ g := by
    rw [← hk₁, ← hHk, ← comp_whiskerRight_assoc]
    rfl
  have hH (v : B _⦋0⦌) : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ ι₀ ≫ H =
      SSet.const ((ι₀ ≫ f).app _ v) := by
    let e : (Δ[1] : SSet.{u}) ⟶ (D 0 : SSet.{u}) :=
      Subcomplex.lift (lift (SSet.const v) (𝟙 _)) (by
        rintro n _ ⟨x, rfl⟩
        exact Or.inl (A.map _ (hA v)))
    have he : e ≫ (D 0).ι = lift (SSet.const v) (𝟙 _) := Subcomplex.lift_ι _ _
    rw [← he, Category.assoc, ← ι₀_comp_assoc, h₀, ← ι₀_comp_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% he, CartesianMonoidalCategory.lift_fst, ι₀_comp_assoc, SSet.const_comp]
  have hH' (j : Fin 2) (f' : B ⊗ (Δ[1] : SSet.{u}) ⟶ X)
      (hf' : (D j).ι ▷ _ ≫ H = ((D j).ι ≫ fst _ _) ▷ _ ≫ f') :
      lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₀ ≫ H = ι₀ ≫ f' := by
    let e : B ⟶ (D j : SSet.{u}) := Subcomplex.lift (σ j) le_sup_right
    have he : e ≫ (D j).ι = σ j := Subcomplex.lift_ι _ _
    change σ j ≫ _ = _
    rw [← he, Category.assoc, ← ι₀_comp_assoc, hf', ← ι₀_comp_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% he, CartesianMonoidalCategory.lift_fst, id_whiskerRight, Category.id_comp]
  have key := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt (H := ι₀ ≫ H) fun v ↦ by
    have h := UniversalToposSheafMorphisms.isEquivalenceEdge_const ((ι₀ ≫ f).app _ v)
    rw [← hH v] at h
    exact h
  have e₀ : ι₀ = lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have e₁ : ι₁ = lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e₀, hH' 0 f h₀, e₁, hH' 1 g h₁'] at key
  exact key

end HigherAlgebra.Fibrations
