module

public import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherToposTheory.Chapter7.CoherentProperGlobalSections

/-!
# Pasting of adjointable squares

We use the squares of `HigherAlgebra.Quasicategories.AdjointableSquares`. Such a square is a
morphism from a functor `G` to a functor `G'`, given by functors `U` and `V` between the sources and
the targets and an isomorphism from `G ≫ V` to `U ≫ G'`.

* `identitySquare G` is the identity of `G`. It is left adjointable if `G` has a left adjoint, and
  right adjointable if `G` has a right adjoint.
* `pasteSquare α β` is the composite of a square from `G` to `G'` and a square from `G'` to `G''`.
  It is left or right adjointable if `α` and `β` are.

The proofs compare the squares with the squares of homotopy categories. There the results are known:
the mate of a composite square is the composite of the mates.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Opposite
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial CategoryTheory.TwoSquare

universe u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace HigherAlgebra.Quasicategories

/-! ### Mates in ordinary categories -/

section Ordinary

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {E : Type u₅} {F : Type u₆}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D] [Category.{v₅} E]
  [Category.{v₆} F]

private theorem isIso_mateEquiv_of_eq_id {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {P : A ⥤ A}
    {Q : B ⥤ B} (hP : P = 𝟭 A) (hQ : Q = 𝟭 B) (γ : TwoSquare P L L Q)
    (hγ : ∀ X, γ.app X = eqToHom (by subst hP hQ; rfl)) :
    IsIso (show R ⋙ P ⟶ Q ⋙ R from mateEquiv adj adj γ) := by
  subst hP hQ
  have (X : B) : IsIso ((show R ⋙ 𝟭 A ⟶ 𝟭 B ⋙ R from mateEquiv adj adj γ).app X) := by
    have h : (show R ⋙ 𝟭 A ⟶ 𝟭 B ⋙ R from mateEquiv adj adj γ).app X = 𝟙 (R.obj X) := by
      simp [mateEquiv, hγ]
    have h' : IsIso (𝟙 (R.obj X)) := inferInstance
    exact (congrArg (fun φ : R.obj X ⟶ R.obj X ↦ IsIso φ) h).mpr h'
  exact NatIso.isIso_of_isIso_app _

private theorem isIso_mateEquiv_of_eq_comp {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    {L₃ : E ⥤ F} {R₃ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) {P₁ : A ⥤ C}
    {P₂ : C ⥤ E} {P : A ⥤ E} {Q₁ : B ⥤ D} {Q₂ : D ⥤ F} {Q : B ⥤ F} (hP : P = P₁ ⋙ P₂)
    (hQ : Q = Q₁ ⋙ Q₂) (σ : TwoSquare P₁ L₁ L₂ Q₁) (τ : TwoSquare P₂ L₂ L₃ Q₂)
    (γ : TwoSquare P L₁ L₃ Q)
    (hγ : ∀ X, γ.app X = eqToHom (by subst hP; rfl) ≫ τ.app (P₁.obj X) ≫ Q₂.map (σ.app X) ≫
      eqToHom (by subst hQ; rfl))
    (h₁ : IsIso (show R₁ ⋙ P₁ ⟶ Q₁ ⋙ R₂ from mateEquiv adj₁ adj₂ σ))
    (h₂ : IsIso (show R₂ ⋙ P₂ ⟶ Q₂ ⋙ R₃ from mateEquiv adj₂ adj₃ τ)) :
    IsIso (show R₁ ⋙ P ⟶ Q ⋙ R₃ from mateEquiv adj₁ adj₃ γ) := by
  subst hP hQ
  obtain rfl : γ = σ ≫ₕ τ := by
    ext X
    simpa [TwoSquare.hComp] using hγ X
  rw [mateEquiv_vcomp adj₁ adj₂ adj₃ σ τ]
  unfold TwoSquare.vComp
  infer_instance

end Ordinary

section Squares

variable {C D C' D' C'' D'' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
  [D'.Quasicategory] [C''.Quasicategory] [D''.Quasicategory]

private theorem mapHomotopyCategory_id_eq (X : SSet.{u}) : mapHomotopyCategory (𝟙 X) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id X)

private theorem mapHomotopyCategory_comp_eq {X Y Z : SSet.{u}} (k : X ⟶ Y) (l : Y ⟶ Z) :
    mapHomotopyCategory (k ≫ l) = mapHomotopyCategory k ⋙ mapHomotopyCategory l :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp k l)

/-! ### Identity squares -/

/-- The identity square of a functor `G`. -/
noncomputable def identitySquare (G : C ⟶ D) :
    functorHomotopyObj (G ≫ 𝟙 D) ≅ functorHomotopyObj (𝟙 C ≫ G) :=
  eqToIso (congrArg functorHomotopyObj ((Category.comp_id G).trans (Category.id_comp G).symm))

omit [C.Quasicategory] [D.Quasicategory] in
private theorem natTransComponent_eqToHom {f g : C ⟶ D} (h : f = g) (x : C _⦋0⦌) :
    natTransComponent (eqToHom (congrArg functorHomotopyObj h)) x =
      eqToHom (congrArg (fun k ↦ mk (k.app (op ⦋0⦌) x)) h) := by
  subst h
  exact natTransComponent_id f x

/-- The identity square of a functor with a left adjoint is left adjointable. -/
theorem leftAdjointable_identitySquare {G : C ⟶ D}
    (hG : ∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) : LeftAdjointable (identitySquare G) := by
  refine leftAdjointable_iff.2 ⟨hG, hG, ?_⟩
  obtain ⟨F, hF⟩ := hG
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  refine isLeftAdjointable_of_eq (mapHomotopyCategory_id_eq D).symm
    (mapHomotopyCategory_id_eq C).symm (fun X ↦ ?_) (isLeftAdjointable_id_horizontal adj)
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    refine (homotopySquareIso_hom_app _ x).trans ((natTransComponent_eqToHom
      ((Category.comp_id G).trans (Category.id_comp G).symm) x).trans ?_)
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.comp_id]
    rfl

/-- The identity square of a functor with a right adjoint is right adjointable. -/
theorem rightAdjointable_identitySquare {G : C ⟶ D}
    (hG : ∃ H : D ⟶ C, IsQuasicategoryLeftAdjoint G H) : RightAdjointable (identitySquare G) := by
  refine rightAdjointable_iff.2 ⟨hG, hG, ?_⟩
  obtain ⟨H, hH⟩ := hG
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hH
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  refine ⟨_, _, adj, adj, isIso_mateEquiv_of_eq_id adj (mapHomotopyCategory_id_eq C)
    (mapHomotopyCategory_id_eq D) _ fun X ↦ ?_⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact (homotopySquareIso_inv_app _ x).trans (natTransComponent_eqToHom
      ((Category.id_comp G).trans (Category.comp_id G).symm) x)

/-! ### Composite squares -/

variable {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'} {U' : C' ⟶ C''} {V' : D' ⟶ D''}
  {G'' : C'' ⟶ D''}

/-- An isomorphism between functors followed by a functor `k`. -/
@[simps]
noncomputable def natTransWhiskerRightIso {K Y Z : SSet.{u}} (k : Y ⟶ Z) {f g : K ⟶ Y}
    {f' g' : K ⟶ Z} (hf : f ≫ k = f') (hg : g ≫ k = g')
    (φ : functorHomotopyObj f ≅ functorHomotopyObj g) :
    functorHomotopyObj f' ≅ functorHomotopyObj g' where
  hom := natTransWhiskerRight k hf hg φ.hom
  inv := natTransWhiskerRight k hg hf φ.inv
  hom_inv_id := by rw [← natTransWhiskerRight_comp, φ.hom_inv_id, natTransWhiskerRight_id]
  inv_hom_id := by rw [← natTransWhiskerRight_comp, φ.inv_hom_id, natTransWhiskerRight_id]

/-- The restriction of an isomorphism between functors along a functor `k`. -/
@[simps]
noncomputable def natTransWhiskerLeftIso {K L Y : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ Y}
    {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g')
    (φ : functorHomotopyObj f ≅ functorHomotopyObj g) :
    functorHomotopyObj f' ≅ functorHomotopyObj g' where
  hom := natTransWhiskerLeft k hf hg φ.hom
  inv := natTransWhiskerLeft k hg hf φ.inv
  hom_inv_id := by rw [← natTransWhiskerLeft_comp, φ.hom_inv_id, natTransWhiskerLeft_id]
  inv_hom_id := by rw [← natTransWhiskerLeft_comp, φ.inv_hom_id, natTransWhiskerLeft_id]

/-- The composite of a square from `G` to `G'` and a square from `G'` to `G''`. It is the composite
`G ≫ V ≫ V' ≅ U ≫ G' ≫ V' ≅ U ≫ U' ≫ G''`. -/
noncomputable def pasteSquare (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
    (β : functorHomotopyObj (G' ≫ V') ≅ functorHomotopyObj (U' ≫ G'')) :
    functorHomotopyObj (G ≫ V ≫ V') ≅ functorHomotopyObj ((U ≫ U') ≫ G'') :=
  natTransWhiskerRightIso V' (Category.assoc G V V') (Category.assoc U G' V') α ≪≫
    natTransWhiskerLeftIso U rfl (Category.assoc U U' G'').symm β

variable {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
  {β : functorHomotopyObj (G' ≫ V') ≅ functorHomotopyObj (U' ≫ G'')}

omit [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [C''.Quasicategory] in
/-- The components of a composite square. -/
theorem natTransComponent_pasteSquare_hom (x : C _⦋0⦌) :
    natTransComponent (pasteSquare α β).hom x =
      (mapHomotopyCategory V').map (natTransComponent α.hom x) ≫
        natTransComponent β.hom (U.app (op ⦋0⦌) x) := by
  rw [pasteSquare, Iso.trans_hom, natTransComponent_comp]
  exact congrArg₂ (· ≫ ·) (natTransComponent_whiskerRight V' α.hom x)
    (natTransComponent_whiskerLeft U β.hom x)

omit [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [C''.Quasicategory] in
/-- The components of the inverse of a composite square. -/
theorem natTransComponent_pasteSquare_inv (x : C _⦋0⦌) :
    natTransComponent (pasteSquare α β).inv x =
      natTransComponent β.inv (U.app (op ⦋0⦌) x) ≫
        (mapHomotopyCategory V').map (natTransComponent α.inv x) := by
  rw [pasteSquare, Iso.trans_inv, natTransComponent_comp]
  exact congrArg₂ (· ≫ ·) (natTransComponent_whiskerLeft U β.inv x)
    (natTransComponent_whiskerRight V' α.inv x)

/-- The composite of two left adjointable squares is left adjointable. -/
theorem LeftAdjointable.pasteSquare (hα : LeftAdjointable α) (hβ : LeftAdjointable β) :
    LeftAdjointable (pasteSquare α β) := by
  obtain ⟨hG, -, hα⟩ := leftAdjointable_iff.1 hα
  obtain ⟨-, hG'', hβ⟩ := leftAdjointable_iff.1 hβ
  refine leftAdjointable_iff.2 ⟨hG, hG'', isLeftAdjointable_of_eq
    (mapHomotopyCategory_comp_eq V V').symm (mapHomotopyCategory_comp_eq U U').symm (fun X ↦ ?_)
    (isLeftAdjointable_paste_horizontal _ _ hα hβ)⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    refine (homotopySquareIso_hom_app _ x).trans ((natTransComponent_pasteSquare_hom x).trans ?_)
    rw [← homotopySquareIso_hom_app, ← homotopySquareIso_hom_app]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp,
      Category.comp_id]
    exact Eq.symm ((Category.id_comp _).trans (Category.comp_id _))

/-- The composite of two right adjointable squares is right adjointable. -/
theorem RightAdjointable.pasteSquare (hα : RightAdjointable α) (hβ : RightAdjointable β) :
    RightAdjointable (pasteSquare α β) := by
  obtain ⟨hG, -, R₁, R₂, adj₁, adj₂, hα⟩ := rightAdjointable_iff.1 hα
  obtain ⟨-, hG'', R₂', R₃, adj₂', adj₃, hβ⟩ := rightAdjointable_iff.1 hβ
  rw [isIso_mateEquiv_iff adj₂' adj₂ adj₃ adj₃] at hβ
  refine rightAdjointable_iff.2 ⟨hG, hG'', _, _, adj₁, adj₃, isIso_mateEquiv_of_eq_comp adj₁ adj₂
    adj₃ (mapHomotopyCategory_comp_eq U U') (mapHomotopyCategory_comp_eq V V') _ _ _ (fun X ↦ ?_)
    hα hβ⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    refine (homotopySquareIso_inv_app _ x).trans ((natTransComponent_pasteSquare_inv x).trans ?_)
    rw [← homotopySquareIso_inv_app, ← homotopySquareIso_inv_app]
    exact ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.comp_id _))).symm

end Squares

end HigherAlgebra.Quasicategories
