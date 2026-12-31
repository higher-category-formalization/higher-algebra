module

public import HigherAlgebra.Fibrations.CylinderExtension
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedPrismFiltration
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import HigherToposTheory.Chapter2.CartesianFibrations

/-!
# Extending homotopies along Cartesian and coCartesian edges

Let `p : X ⟶ S` be an inner fibration and `A` a subcomplex of `B`. A map `B ⟶ X`, a homotopy on `A`
that starts at its restriction, and a homotopy `B × Δ¹ ⟶ S` have a common extension
`B × Δ¹ ⟶ X`, if the edges at the vertices can be chosen coCartesian. The dual statement for
homotopies with a given end asks for Cartesian edges only at the last vertices of the simplices
outside `A`.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {B X S : SSet.{u}} {p : X ⟶ S}

open LeanFormalizations.Quasicategories (lastOuterHornFinalEdge
  lastOuterHornFinalEdge_comp_inclusion) in
private theorem finalEdge_prismSimplex (n : ℕ) :
    lastOuterHornFinalEdge.{u} n ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫
      prismSimplex (Fin.last (0 + n + 1)) =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (0 + n + 1)))) (𝟙 _) := by
  rw [← Category.assoc, lastOuterHornFinalEdge_comp_inclusion]
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i
  · exact (prismWalk_apply (Fin.last (0 + n + 1)) (Fin.last (0 + n + 1)).castSucc).trans
      (dite_eq_left le_rfl)
  · exact (prismWalk_apply (Fin.last (0 + n + 1)) (Fin.last (0 + n + 2))).trans
      (dite_eq_right (by simp))

/-- A map on `∂Δ[n + 1] × Δ[1] ∪ Δ[n + 1] × {1}` extends to `Δ[n + 1] × Δ[1]` over the base, if the
edge at the last vertex is Cartesian. -/
theorem hasLift_terminalPrism [InnerFibration p] (n : ℕ)
    {t : (terminalPrism (n + 1) : SSet.{u}) ⟶ X}
    {c : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ S} (sq : CommSq t (terminalPrism (n + 1)).ι p c)
    (e : (Δ[1] : SSet.{u}) ⟶ (terminalPrism (n + 1) : SSet.{u}))
    (he : e ≫ (terminalPrism (n + 1)).ι =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 _))
    (h : IsCartesianEdge p (e ≫ t)) : sq.HasLift := by
  obtain ⟨n, rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
  have key (k : ℕ) (hk : k ≤ 0 + n + 2) : ∃ F : (terminalPrismStage (0 + n + 1) k : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (terminalPrism_le_stage (0 + n + 1) k) ≫ F = t ∧
        F ≫ p = (terminalPrismStage (0 + n + 1) k).ι ≫ c := by
    induction k with
    | zero =>
      have h₀ := terminalPrismStage_zero.{u} (0 + n + 1)
      refine ⟨Subcomplex.homOfLE h₀.le ≫ t, rfl, ?_⟩
      rw [Category.assoc, sq.w, Subcomplex.homOfLE_ι_assoc]
    | succ k ih =>
      obtain ⟨F, hF, hFp⟩ := ih (by omega)
      let i : Fin (0 + n + 2) := ⟨k, hk⟩
      have P := terminalPrismStage_isPushout i
      let d := (terminalPrismStage (0 + n + 1) k).lift _ (range_horn_le_terminalPrismStage i) ≫ F
      have sq' : CommSq d (horn (0 + n + 2) i.succ).ι p (prismSimplex i ≫ c) :=
        ⟨by rw [Category.assoc, hFp, Subcomplex.lift_ι_assoc, Category.assoc]⟩
      have : sq'.HasLift := by
        by_cases hi : k < 0 + n + 1
        · exact (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (Fin.succ_pos i)
            (Fin.lt_def.2 (Nat.succ_lt_succ hi)))).sq_hasLift sq'
        · obtain rfl : k = 0 + n + 1 := by omega
          refine (isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 h n sq' ?_
          rw [← hF, ← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.assoc,
            Subcomplex.homOfLE_ι, he]
          exact finalEdge_prismSimplex n
      refine ⟨P.desc sq'.lift F sq'.fac_left, ?_, ?_⟩
      · refine Eq.trans ?_ hF
        exact congrArg (Subcomplex.homOfLE (terminalPrism_le_stage (0 + n + 1) k) ≫ ·)
          (P.inr_desc sq'.lift F sq'.fac_left)
      · apply P.hom_ext
        · rw [P.inl_desc_assoc, sq'.fac_right, Subcomplex.lift_ι_assoc]
        · rw [P.inr_desc_assoc, hFp, Subcomplex.homOfLE_ι_assoc]
  obtain ⟨F, hF, hFp⟩ := key (0 + n + 2) le_rfl
  have hle : (⊤ : (Δ[0 + n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex) ≤
      terminalPrismStage (0 + n + 1) (0 + n + 2) :=
    (terminalPrismStage_last (0 + n + 1)).ge
  refine ⟨⟨⟨(Subcomplex.topIso _).inv ≫ Subcomplex.homOfLE hle ≫ F, ?_, ?_⟩⟩⟩
  · rw [← hF]; rfl
  · rw [Category.assoc, Category.assoc, hFp]; rfl

private theorem face_ι (i : Fin 2) : (stdSimplex.face {i} : (Δ[1] : SSet.{u}).Subcomplex).ι =
    SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  ext ⟨m⟩ ⟨x, hx⟩
  induction m using SimplexCategory.rec with | _ m =>
  apply stdSimplex.ext
  intro j
  exact Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hx j)

/-- The extension theorem for cylinders with the condition `V`, for one end of the interval. -/
private theorem exists_extension (i : Fin 2) (A : B.Subcomplex) (a : B ⟶ X)
    (k : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (b : B ⊗ Δ[1] ⟶ S)
    (h : A.ι ≫ a = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ k)
    (ha : a ≫ p = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ b)
    (hk : k ≫ p = A.ι ▷ _ ≫ b) (V : B _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ X) → Prop)
    (hA : ∀ v : (A : SSet.{u}) _⦋0⦌, V v.1 (lift (SSet.const v) (𝟙 _) ≫ k))
    (h₀ : ∀ v ∉ A.obj (op ⦋0⦌), ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
      e.app _ (stdSimplex.obj₀Equiv.symm i) = a.app _ v ∧
        e ≫ p = lift (SSet.const v) (𝟙 _) ≫ b ∧ V v e)
    (h₁ : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ B), SSet.yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      ∀ t : ((boundary (n + 1)).unionProd (stdSimplex.face {i}) : SSet.{u}) ⟶ X,
        t ≫ p = ((boundary (n + 1)).unionProd (stdSimplex.face {i})).ι ≫ σ ▷ _ ≫ b →
        (∀ (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌)
          (e : (Δ[1] : SSet.{u}) ⟶
            ((boundary (n + 1)).unionProd (stdSimplex.face {i}) : SSet.{u})),
          e ≫ ((boundary (n + 1)).unionProd (stdSimplex.face {i})).ι =
            lift (SSet.const v) (𝟙 _) → V (σ.app _ v) (e ≫ t)) →
        ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ X,
          ((boundary (n + 1)).unionProd (stdSimplex.face {i})).ι ≫ H = t ∧
            H ≫ p = σ ▷ _ ≫ b) :
    ∃ H : B ⊗ Δ[1] ⟶ X, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = a ∧
      A.ι ▷ _ ≫ H = k ∧ H ≫ p = b ∧ ∀ v : B _⦋0⦌, V v (lift (SSet.const v) (𝟙 _) ≫ H) := by
  let K₀ : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {i}
  have hK (C : SSet.{u}) : C ◁ K₀.ι =
      fst _ _ ≫ lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, face_ι, Category.assoc,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.comp_const]
  have P := Subcomplex.unionProd.isPushout A K₀
  have hw : A.ι ▷ (K₀ : SSet.{u}) ≫ fst _ _ ≫ a = (A : SSet.{u}) ◁ K₀.ι ≫ k := by
    rw [hK, Category.assoc, ← h, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let g := P.desc (fst _ _ ≫ a) k hw
  have hg₁ : Subcomplex.unionProd.ι₁ A K₀ ≫ g = fst _ _ ≫ a := P.inl_desc _ _ _
  have hg₂ : Subcomplex.unionProd.ι₂ A K₀ ≫ g = k := P.inr_desc _ _ _
  obtain ⟨H, hH, hHp, hV⟩ := exists_cylinder_extension (A := A) (K₀ := K₀) (p := p) (b := b)
    (g := g) V (by
      apply P.hom_ext
      · rw [reassoc_of% hg₁, Subcomplex.unionProd.ι₁_ι_assoc, ha, hK, Category.assoc]
      · rw [reassoc_of% hg₂, Subcomplex.unionProd.ι₂_ι_assoc, hk]) (fun v hv e he ↦ by
      have : e = lift (SSet.const (⟨v, hv⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 _) ≫
          Subcomplex.unionProd.ι₂ A K₀ := by
        rw [← cancel_mono (Subcomplex.ι _), he, Category.assoc, Subcomplex.unionProd.ι₂_ι,
          CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        rfl
      rw [this, Category.assoc, hg₂]
      exact hA ⟨v, hv⟩) (fun v hv ↦ by
      obtain ⟨e, he, hep, heV⟩ := h₀ v hv
      refine ⟨e, hep, fun j hj ↦ ?_, heV⟩
      have : j = lift (SSet.const v) (𝟙 _) ≫ Subcomplex.unionProd.ι₁ A K₀ := by
        rw [← cancel_mono (Subcomplex.ι _), hj, Category.assoc, Subcomplex.unionProd.ι₁_ι,
          CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
      rw [this, Category.assoc, hg₁, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
        ← he, face_ι, SSet.const_comp]) h₁
  refine ⟨H, ?_, ?_, hHp, hV⟩
  · let j : (K₀ : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [stdSimplex.mem_face_iff]
      intro j
      exact Finset.mem_singleton.2 rfl⟩
    have : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 B) (SSet.const j) ≫
          Subcomplex.unionProd.ι₁ A K₀ ≫ (A.unionProd K₀).ι := by
      rw [Subcomplex.unionProd.ι₁_ι, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
      rfl
    rw [this, Category.assoc, Category.assoc, hH, hg₁, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]
  · rw [← hg₂, ← hH, Subcomplex.unionProd.ι₂_ι_assoc]

/-- A map `a : B ⟶ X` and a homotopy `k` on `A` that starts at `a` extend to a homotopy `B × Δ¹ ⟶ X`
over `b` whose edges at the vertices are coCartesian, if `k` has coCartesian edges and there is
a coCartesian edge over `b` at each vertex outside `A`. -/
theorem exists_cocartesian_homotopy [InnerFibration p] (A : B.Subcomplex) (a : B ⟶ X)
    (k : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (b : B ⊗ Δ[1] ⟶ S) (h : A.ι ≫ a = ι₀ ≫ k)
    (ha : a ≫ p = ι₀ ≫ b) (hk : k ≫ p = A.ι ▷ _ ≫ b)
    (hA : ∀ v : (A : SSet.{u}) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ k))
    (h₀ : ∀ v ∉ A.obj (op ⦋0⦌), ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) = a.app _ v ∧
        e ≫ p = lift (SSet.const v) (𝟙 _) ≫ b ∧ IsCocartesianEdge p e) :
    ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = a ∧ A.ι ▷ _ ≫ H = k ∧ H ≫ p = b ∧
      ∀ v : B _⦋0⦌, IsCocartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ H) := by
  refine exists_extension 0 A a k b h ha hk (fun _ e ↦ IsCocartesianEdge p e) hA h₀ ?_
  intro n σ _ t ht hV
  have sq : CommSq t (initialPrism (n + 1)).ι p (σ ▷ _ ≫ b) := ⟨ht⟩
  have := (isPCocartesianEdge_iff_hasLift_initialPrism p _).1
    (hV (stdSimplex.obj₀Equiv.symm 0) (initialPrismVerticalEdge n) (initialPrismVerticalEdge_ι n))
    n sq rfl
  obtain ⟨⟨l⟩⟩ := this
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-- A map `a : B ⟶ X` and a homotopy `k` on `A` that ends at `a` extend to a homotopy `B × Δ¹ ⟶ X`
over `b`, if there is a Cartesian edge over `b` at each vertex outside `A`, and the edge of `k` at
the last vertex of each simplex outside `A` is Cartesian. -/
theorem exists_cartesian_homotopy [InnerFibration p] (A : B.Subcomplex) (a : B ⟶ X)
    (k : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (b : B ⊗ Δ[1] ⟶ S) (h : A.ι ≫ a = ι₁ ≫ k)
    (ha : a ≫ p = ι₁ ≫ b) (hk : k ≫ p = A.ι ▷ _ ≫ b)
    (hA : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ B), SSet.yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      ∀ v : (A : SSet.{u}) _⦋0⦌, v.1 = σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) →
        IsCartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ k))
    (h₀ : ∀ v ∉ A.obj (op ⦋0⦌), ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = a.app _ v ∧
        e ≫ p = lift (SSet.const v) (𝟙 _) ≫ b ∧ IsCartesianEdge p e) :
    ∃ H : B ⊗ Δ[1] ⟶ X, ι₁ ≫ H = a ∧ A.ι ▷ _ ≫ H = k ∧ H ≫ p = b ∧
      ∀ v ∉ A.obj (op ⦋0⦌), IsCartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ H) := by
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := exists_extension 1 A a k b h ha hk
    (fun v e ↦ (∀ w : (A : SSet.{u}) _⦋0⦌, w.1 = v → e = lift (SSet.const w) (𝟙 _) ≫ k) ∧
      (v ∉ A.obj (op ⦋0⦌) → IsCartesianEdge p e))
    (fun v ↦ ⟨fun w hw ↦ by rw [Subtype.ext hw], fun hv ↦ (hv v.2).elim⟩)
    (fun v hv ↦ by
      obtain ⟨e, he, hep, h⟩ := h₀ v hv
      exact ⟨e, he, hep, fun w hw ↦ (hv (hw ▸ w.2)).elim, fun _ ↦ h⟩) (by
      intro n σ hσ t ht hV
      have sq : CommSq t (terminalPrism (n + 1)).ι p (σ ▷ _ ≫ b) := ⟨ht⟩
      let v : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
      let v' : (boundary (n + 1) : SSet.{u}) _⦋0⦌ :=
        ⟨v, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
      let e : (Δ[1] : SSet.{u}) ⟶ (terminalPrism (n + 1) : SSet.{u}) :=
        lift (SSet.const v') (𝟙 _) ≫ Subcomplex.unionProd.ι₂ _ _
      have he : e ≫ (terminalPrism (n + 1)).ι = lift (SSet.const v) (𝟙 _) := by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (lift (SSet.const v') (𝟙 _) ≫ ·) (Subcomplex.unionProd.ι₂_ι _ _)).trans ?_
        rw [CartesianMonoidalCategory.lift_whiskerRight,
          SSet.const_comp]
        rfl
      have := hasLift_terminalPrism n sq e he (by
        obtain ⟨h₅, h₆⟩ := hV v e he
        by_cases hv : σ.app _ v ∈ A.obj (op ⦋0⦌)
        · exact (h₅ ⟨_, hv⟩ rfl) ▸ hA n σ hσ ⟨_, hv⟩ rfl
        · exact h₆ hv)
      obtain ⟨⟨l⟩⟩ := this
      exact ⟨l.l, l.fac_left, l.fac_right⟩)
  exact ⟨H, h₁, h₂, h₃, fun v hv ↦ (h₄ v).2 hv⟩

end HigherAlgebra.Fibrations
