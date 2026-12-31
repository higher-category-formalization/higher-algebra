module

public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
import Mathlib.CategoryTheory.Adjunction.Unique
-- The isomorphism `homotopyNatIsoOfHomotopy` is not exposed, and no public lemma gives its
-- components.
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Adjointable squares of quasicategories

Consider functors `G : C ⟶ D`, `U : C ⟶ C'`, `V : D ⟶ D'` and `G' : C' ⟶ D'` between quasicategories
and an isomorphism `α` from `G ≫ V` to `U ≫ G'` in the homotopy category of `Fun(C, D')`. This is a
square that commutes up to a given equivalence.

* If `F` and `F'` are left adjoint to `G` and `G'`, then the left mate `leftMate` is a morphism from
  `V ≫ F'` to `F ≫ U`. The square is left adjointable (`LeftAdjointable`) if `F` and `F'` exist and
  the left mate is an isomorphism.
* If `H` and `H'` are right adjoint to `G` and `G'`, then the right mate `rightMate` is a morphism
  from `H ≫ U` to `V ≫ H'`. The square is right adjointable (`RightAdjointable`) if `H` and `H'`
  exist and the right mate is an isomorphism.

The isomorphism `α` induces an isomorphism `homotopySquareIso α` of functors between the homotopy
categories. The components of a unit and of its counit are the unit and the counit of an adjunction
between the homotopy categories. So the components of the two mates are the components of the mates
of `homotopySquareIso α` and of its inverse. A morphism between functors is an isomorphism if all
its components are. This gives `isIso_leftMate_iff` and `isIso_rightMate_iff`: a mate is an
isomorphism if and only if the corresponding mate between the homotopy categories is. For ordinary
categories the condition does not depend on the chosen adjoints. So it does not depend on them here
(`leftAdjointable_iff_isIso_leftMate`, `rightAdjointable_iff_isIso_rightMate`).

If `G` and `G'` have left adjoints and `U` and `V` have right adjoints, then the square is left
adjointable if and only if the transposed square is right adjointable
(`leftAdjointable_iff_rightAdjointable_symm`). In the homotopy categories the two mates are
conjugate to each other.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Opposite
open SSet (mapHomotopyCategory)
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace HigherAlgebra.Quasicategories

/-! ### Mates in ordinary categories -/

section Ordinary

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  {P : A ⥤ C} {Q : B ⥤ D} {L₁ : A ⥤ B} {L₂ : C ⥤ D} {R₁ R₁' : B ⥤ A} {R₂ R₂' : D ⥤ C}

private theorem mateEquiv_eq_comp (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁ ⊣ R₁') (adj₂ : L₂ ⊣ R₂)
    (adj₂' : L₂ ⊣ R₂') (α : TwoSquare P L₁ L₂ Q) :
    (show R₁' ⋙ P ⟶ Q ⋙ R₂' from mateEquiv adj₁' adj₂' α) =
      Functor.whiskerRight (adj₁'.rightAdjointUniq adj₁).hom P ≫
        (show R₁ ⋙ P ⟶ Q ⋙ R₂ from mateEquiv adj₁ adj₂ α) ≫
          Functor.whiskerLeft Q (adj₂.rightAdjointUniq adj₂').hom := by
  ext X
  apply (adj₂'.homEquiv _ _).symm.injective
  have h := α.naturality ((adj₁'.rightAdjointUniq adj₁).hom.app X)
  dsimp only [Functor.comp_map] at h
  simp only [Functor.comp_obj, mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, Adjunction.homEquiv_counit,
    Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    Adjunction.counit_naturality_assoc, Adjunction.left_triangle_components_assoc,
    NatTrans.naturality, NatTrans.naturality_assoc,
    Adjunction.unit_rightAdjointUniq_hom_app_assoc]
  rw [reassoc_of% h, ← Q.map_comp, Adjunction.rightAdjointUniq_hom_app_counit]

/-- Whether the mate of a square of ordinary categories is an isomorphism does not depend on the
chosen right adjoints. -/
theorem isIso_mateEquiv_iff (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁ ⊣ R₁') (adj₂ : L₂ ⊣ R₂)
    (adj₂' : L₂ ⊣ R₂') (α : TwoSquare P L₁ L₂ Q) :
    IsIso (show R₁ ⋙ P ⟶ Q ⋙ R₂ from mateEquiv adj₁ adj₂ α) ↔
      IsIso (show R₁' ⋙ P ⟶ Q ⋙ R₂' from mateEquiv adj₁' adj₂' α) := by
  constructor <;> intro h
  · rw [mateEquiv_eq_comp adj₁ adj₁' adj₂ adj₂']
    infer_instance
  · rw [mateEquiv_eq_comp adj₁' adj₁ adj₂' adj₂]
    infer_instance

/-- Let `β` be a square of ordinary categories such that the functors `G` and `G'` have left
adjoints and the functors `U` and `V` have right adjoints. The square is left adjointable if and
only if the mate of `β` for the adjunctions of `U` and `V` is an isomorphism. -/
theorem isLeftAdjointable_iff_isIso_mateEquiv {G : A ⥤ B} {U : A ⥤ C} {V : B ⥤ D}
    {G' : C ⥤ D} {F : B ⥤ A} {F' : D ⥤ C} {H : C ⥤ A} {H' : D ⥤ B} (adjG : F ⊣ G) (adjG' : F' ⊣ G')
    (adjU : U ⊣ H) (adjV : V ⊣ H') (β : G ⋙ V ≅ U ⋙ G') :
    IsLeftAdjointable β ↔ IsIso (show H ⋙ G ⟶ G' ⋙ H' from mateEquiv adjU adjV β.hom) := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adjG' adjG,
    pushPullTransform_eq_mateEquiv_symm]
  have e := iterated_mateEquiv_conjugateEquiv adjG adjG' adjV adjU
    ((mateEquiv adjG adjG').symm β.hom)
  rw [Equiv.apply_symm_apply] at e
  rw [e]
  exact ⟨fun h ↦ @conjugateEquiv_iso _ _ _ _ _ _ _ _ (adjG.comp adjU) (adjV.comp adjG') _ h,
    fun h ↦ @conjugateEquiv_of_iso _ _ _ _ _ _ _ _ (adjG.comp adjU) (adjV.comp adjG') _ h⟩

end Ordinary

/-! ### Transformations between the functors of homotopy categories -/

section HomotopyCategories

variable {K Y : SSet.{u}} [K.Quasicategory] [Y.Quasicategory] {f g : K ⟶ Y}

/-- The natural transformation between functors of homotopy categories whose components are the
components of a morphism in the homotopy category of the functor quasicategory. -/
noncomputable def homotopyNatTrans (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    mapHomotopyCategory f ⟶ mapHomotopyCategory g :=
  SSet.Truncated.HomotopyCategory.mkNatTrans (fun x ↦ natTransComponent φ x) fun _ _ e ↦
    natTransComponent_naturality φ (SSet.Truncated.HomotopyCategory.homMk e)

/-- The components of `homotopyNatTrans φ` are the components of `φ`. -/
@[simp]
theorem homotopyNatTrans_app (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : K _⦋0⦌) :
    (homotopyNatTrans φ).app (mk x) = natTransComponent φ x :=
  rfl

omit [K.Quasicategory] [Y.Quasicategory] in
private theorem hom_ext_mk {P Q : K.HomotopyCategory ⥤ Y.HomotopyCategory} {σ τ : P ⟶ Q}
    (h : ∀ x : K _⦋0⦌, σ.app (mk x) = τ.app (mk x)) : σ = τ := by
  ext X
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact h x

omit [K.Quasicategory] [Y.Quasicategory] in
private theorem isIso_iff_app_mk {P Q : K.HomotopyCategory ⥤ Y.HomotopyCategory} (τ : P ⟶ Q) :
    IsIso τ ↔ ∀ x : K _⦋0⦌, IsIso (τ.app (mk x)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h x ↦ h _, fun h X ↦ ?_⟩
  induction X using SSet.HomotopyCategory.rec with
  | mk x => exact h x

/-- An isomorphism in the homotopy category of the functor quasicategory induces an isomorphism
between the functors of homotopy categories. -/
@[simps]
noncomputable def homotopyNatIso (α : functorHomotopyObj f ≅ functorHomotopyObj g) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g where
  hom := homotopyNatTrans α.hom
  inv := homotopyNatTrans α.inv
  hom_inv_id := by
    refine hom_ext_mk fun x ↦ (natTransComponent_comp α.hom α.inv x).symm.trans ?_
    rw [α.hom_inv_id, natTransComponent_id]
    rfl
  inv_hom_id := by
    refine hom_ext_mk fun x ↦ (natTransComponent_comp α.inv α.hom x).symm.trans ?_
    rw [α.inv_hom_id, natTransComponent_id]
    rfl

omit [K.Quasicategory] in
/-- If the class of the homotopy `h` is an isomorphism, then the components of `h` are
equivalences. -/
theorem isIso_homMk_homEdge (α : functorHomotopyObj f ≅ functorHomotopyObj g)
    (h : SSet.Homotopy f g) (hα : natTransHom h = α.hom) (x : K _⦋0⦌) :
    IsIso (homMk (homEdge h x)) := by
  rw [← natTransComponent_natTransHom, hα]
  exact (isIso_iff_isIso_natTransComponent α.hom).1 inferInstance x

/-- If the isomorphism `α` is the class of the homotopy `h`, then the induced isomorphism of
functors is the one induced by `h`. -/
theorem homotopyNatIsoOfHomotopy_eq (α : functorHomotopyObj f ≅ functorHomotopyObj g)
    (h : SSet.Homotopy f g) (hα : natTransHom h = α.hom) (hh) :
    homotopyNatIsoOfHomotopy h hh = homotopyNatIso α := by
  refine Iso.ext (hom_ext_mk fun x ↦ ?_)
  rw [homotopyNatIso_hom, homotopyNatTrans_app, ← hα, natTransComponent_natTransHom]
  rfl

end HomotopyCategories

/-! ### Squares of quasicategories -/

section Squares

variable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
  [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}

/-- The left mate of a square `α` from `G ≫ V` to `U ≫ G'`, for left adjoints `F` of `G` and `F'` of
`G'`. It is the composite `V ≫ F' ⟶ F ≫ G ≫ V ≫ F' ≅ F ≫ U ≫ G' ≫ F' ⟶ F ≫ U` of the unit of `F`
and `G`, the isomorphism `α` and the counit of `F'` and `G'`. -/
noncomputable def leftMate {F : D ⟶ C} {F' : D' ⟶ C'} (η : AdjunctionUnitTransformation F G)
    {η' : AdjunctionUnitTransformation F' G'} (hη' : η'.IsUnit)
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) :
    functorHomotopyObj (V ≫ F') ⟶ functorHomotopyObj (F ≫ U) :=
  natTransWhiskerRight (V ≫ F') (Category.id_comp _) (Category.assoc F G (V ≫ F'))
      (natTransHom η) ≫
    natTransWhiskerLeft F (congrArg (F ≫ ·) (Category.assoc G V F'))
      (congrArg (F ≫ ·) (Category.assoc U G' F')) (natTransWhiskerRight F' rfl rfl α.hom) ≫
    natTransWhiskerLeft (F ≫ U) (Category.assoc F U (G' ≫ F')) (Category.comp_id _) hη'.counit

/-- The right mate of a square `α` from `G ≫ V` to `U ≫ G'`, for right adjoints `H` of `G` and `H'`
of `G'`. It is the composite `H ≫ U ⟶ H ≫ U ≫ G' ≫ H' ≅ H ≫ G ≫ V ≫ H' ⟶ V ≫ H'` of the unit of
`G'` and `H'`, the inverse of `α` and the counit of `G` and `H`. -/
noncomputable def rightMate {H : D ⟶ C} {H' : D' ⟶ C'} {η : AdjunctionUnitTransformation G H}
    (hη : η.IsUnit) (η' : AdjunctionUnitTransformation G' H')
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) :
    functorHomotopyObj (H ≫ U) ⟶ functorHomotopyObj (V ≫ H') :=
  natTransWhiskerLeft (H ≫ U) (Category.comp_id _) (Category.assoc H U (G' ≫ H'))
      (natTransHom η') ≫
    natTransWhiskerLeft H (congrArg (H ≫ ·) (Category.assoc U G' H'))
      (congrArg (H ≫ ·) (Category.assoc G V H')) (natTransWhiskerRight H' rfl rfl α.inv) ≫
    natTransWhiskerRight (V ≫ H') (Category.assoc H G (V ≫ H')) (Category.id_comp _) hη.counit

variable (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))

/-- A square of quasicategories that commutes up to the isomorphism `α` is left adjointable if `G`
and `G'` have left adjoints for which the left mate of `α` is an isomorphism. -/
def LeftAdjointable : Prop :=
  ∃ (F : D ⟶ C) (F' : D' ⟶ C') (η : AdjunctionUnitTransformation F G)
    (η' : AdjunctionUnitTransformation F' G') (_ : η.IsUnit) (hη' : η'.IsUnit),
    IsIso (leftMate η hη' α)

/-- A square of quasicategories that commutes up to the isomorphism `α` is right adjointable if `G`
and `G'` have right adjoints for which the right mate of `α` is an isomorphism. -/
def RightAdjointable : Prop :=
  ∃ (H : D ⟶ C) (H' : D' ⟶ C') (η : AdjunctionUnitTransformation G H)
    (η' : AdjunctionUnitTransformation G' H') (hη : η.IsUnit) (_ : η'.IsUnit),
    IsIso (rightMate hη η' α)

/-- The square of homotopy categories that is induced by a square of quasicategories. -/
noncomputable def homotopySquareIso :
    mapHomotopyCategory G ⋙ mapHomotopyCategory V ≅
      mapHomotopyCategory U ⋙ mapHomotopyCategory G' :=
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp G V)).symm ≪≫ homotopyNatIso α ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp U G'))

private theorem eqToHom_comp_comp_eqToHom {𝒞 : Type u₁} [Category.{v₁} 𝒞] {X Y : 𝒞} (h : X = X)
    (h' : Y = Y) (f : X ⟶ Y) : eqToHom h ≫ f ≫ eqToHom h' = f := by
  simp

omit [D.Quasicategory] [C'.Quasicategory] in
/-- The components of the induced square of homotopy categories. -/
theorem homotopySquareIso_hom_app (x : C _⦋0⦌) :
    (homotopySquareIso α).hom.app (mk x) = natTransComponent α.hom x := by
  simp only [homotopySquareIso, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app]
  exact eqToHom_comp_comp_eqToHom rfl rfl _

omit [D.Quasicategory] [C'.Quasicategory] in
/-- The components of the inverse of the induced square of homotopy categories. -/
theorem homotopySquareIso_inv_app (x : C _⦋0⦌) :
    (homotopySquareIso α).inv.app (mk x) = natTransComponent α.inv x := by
  simp only [homotopySquareIso, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, eqToHom_app,
    Category.assoc]
  exact eqToHom_comp_comp_eqToHom rfl rfl _

omit [D.Quasicategory] [C'.Quasicategory] in
/-- The square of homotopy categories induced by `α.symm` is the inverse of the one induced by
`α`. -/
theorem homotopySquareIso_symm : homotopySquareIso α.symm = (homotopySquareIso α).symm :=
  Iso.ext (hom_ext_mk fun x ↦ (homotopySquareIso_hom_app α.symm x).trans
    (homotopySquareIso_inv_app α x).symm)

omit [C.Quasicategory] in
/-- The components of the left mate. -/
private theorem natTransComponent_leftMate {F : D ⟶ C} {F' : D' ⟶ C'}
    (η : AdjunctionUnitTransformation F G) {η' : AdjunctionUnitTransformation F' G'}
    (hη' : η'.IsUnit) (x : D _⦋0⦌) :
    natTransComponent (leftMate η hη' α) x =
      (mapHomotopyCategory (V ≫ F')).map (natTransComponent (natTransHom η) x) ≫
        (mapHomotopyCategory F').map (natTransComponent α.hom (F.app _ x)) ≫
          natTransComponent hη'.counit (U.app _ (F.app _ x)) := by
  simp only [leftMate, natTransComponent_comp]
  exact congrArg₂ (· ≫ ·) (natTransComponent_whiskerRight (V ≫ F') (natTransHom η) x)
    (congrArg₂ (· ≫ ·) ((natTransComponent_whiskerLeft F (natTransWhiskerRight F' rfl rfl α.hom)
      x).trans (natTransComponent_whiskerRight F' α.hom _))
      (natTransComponent_whiskerLeft (F ≫ U) hη'.counit x))

/-- The components of the right mate. -/
private theorem natTransComponent_rightMate {H : D ⟶ C} {H' : D' ⟶ C'}
    {η : AdjunctionUnitTransformation G H} (hη : η.IsUnit)
    (η' : AdjunctionUnitTransformation G' H') (x : D _⦋0⦌) :
    natTransComponent (rightMate hη η' α) x =
      natTransComponent (natTransHom η') (U.app _ (H.app _ x)) ≫
        (mapHomotopyCategory H').map (natTransComponent α.inv (H.app _ x)) ≫
          (mapHomotopyCategory (V ≫ H')).map (natTransComponent hη.counit x) := by
  simp only [rightMate, natTransComponent_comp]
  exact congrArg₂ (· ≫ ·) (natTransComponent_whiskerLeft (H ≫ U) (natTransHom η') x)
    (congrArg₂ (· ≫ ·) ((natTransComponent_whiskerLeft H (natTransWhiskerRight H' rfl rfl α.inv)
      x).trans (natTransComponent_whiskerRight H' α.inv _))
      (natTransComponent_whiskerRight (V ≫ H') hη.counit x))

private theorem map_comp_map {A B E : SSet.{u}} (k : A ⟶ B) (l : B ⟶ E)
    {x y : A.HomotopyCategory} (e : x ⟶ y) :
    (mapHomotopyCategory (k ≫ l)).map e =
      (mapHomotopyCategory l).map ((mapHomotopyCategory k).map e) :=
  (Functor.congr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp k l)) e).trans
    (eqToHom_comp_comp_eqToHom rfl rfl _)

/-- The left mate of a square of quasicategories is an isomorphism if and only if the induced square
of homotopy categories is left adjointable. -/
theorem isIso_leftMate_iff {F : D ⟶ C} {F' : D' ⟶ C'} {η : AdjunctionUnitTransformation F G}
    (hη : η.IsUnit) {η' : AdjunctionUnitTransformation F' G'} (hη' : η'.IsUnit) :
    IsIso (leftMate η hη' α) ↔ IsLeftAdjointable (homotopySquareIso α) := by
  obtain ⟨adj, hu, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adj', -, hc⟩ := exists_adjunction_natTransComponent hη'
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj' adj, isIso_iff_isIso_natTransComponent,
    isIso_iff_app_mk]
  refine forall_congr' fun x ↦ iff_of_eq (congrArg (fun φ ↦ IsIso φ) ?_)
  rw [natTransComponent_leftMate, pushPullTransform_app, hu]
  exact congrArg₂ (· ≫ ·) (map_comp_map V F' _) (congrArg₂ (· ≫ ·)
    (congrArg (mapHomotopyCategory F').map (homotopySquareIso_hom_app α _).symm) (hc _).symm)

/-- The right mate of a square of quasicategories is an isomorphism if and only if the mate of the
inverse of the induced square of homotopy categories is an isomorphism. The adjunctions between the
homotopy categories are arbitrary. -/
theorem isIso_rightMate_iff {H : D ⟶ C} {H' : D' ⟶ C'} {η : AdjunctionUnitTransformation G H}
    (hη : η.IsUnit) {η' : AdjunctionUnitTransformation G' H'} (hη' : η'.IsUnit) {R R'}
    (adj₁ : mapHomotopyCategory G ⊣ R) (adj₁' : mapHomotopyCategory G' ⊣ R') :
    IsIso (rightMate hη η' α) ↔
      IsIso (show R ⋙ mapHomotopyCategory U ⟶ mapHomotopyCategory V ⋙ R' from
        mateEquiv adj₁ adj₁' (homotopySquareIso α).inv) := by
  obtain ⟨adj, -, hc⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adj', hu, -⟩ := exists_adjunction_natTransComponent hη'
  rw [isIso_mateEquiv_iff adj₁ adj adj₁' adj', isIso_iff_isIso_natTransComponent, isIso_iff_app_mk]
  refine forall_congr' fun x ↦ iff_of_eq (congrArg (fun φ ↦ IsIso φ) ?_)
  have e : (show mapHomotopyCategory H ⋙ mapHomotopyCategory U ⟶
      mapHomotopyCategory V ⋙ mapHomotopyCategory H' from
        mateEquiv adj adj' (homotopySquareIso α).inv).app (mk x) =
      adj'.unit.app (mk (U.app _ (H.app _ x))) ≫
        (mapHomotopyCategory H').map ((homotopySquareIso α).inv.app (mk (H.app _ x))) ≫
          (mapHomotopyCategory H').map ((mapHomotopyCategory V).map (adj.counit.app (mk x))) := by
    simp only [Functor.comp_obj, SSet.mapHomotopyCategory_obj_mk, mateEquiv, Equiv.coe_fn_mk,
      NatTrans.comp_app, Functor.id_obj, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Category.id_comp]
    exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)
  rw [natTransComponent_rightMate, e, hu, hc]
  exact congrArg₂ (_ ≫ · ≫ ·) (congrArg (mapHomotopyCategory H').map
    (homotopySquareIso_inv_app α _).symm) (map_comp_map V H' _)

variable {α}

/-- Left adjointability does not depend on the chosen left adjoints and units: the square is left
adjointable if and only if the left mate for the given ones is an isomorphism. -/
theorem leftAdjointable_iff_isIso_leftMate {F : D ⟶ C} {F' : D' ⟶ C'}
    {η : AdjunctionUnitTransformation F G} (hη : η.IsUnit)
    {η' : AdjunctionUnitTransformation F' G'} (hη' : η'.IsUnit) :
    LeftAdjointable α ↔ IsIso (leftMate η hη' α) := by
  refine ⟨?_, fun h ↦ ⟨F, F', η, η', hη, hη', h⟩⟩
  rintro ⟨_, _, _, _, hη₁, hη₁', h⟩
  exact (isIso_leftMate_iff α hη hη').2 ((isIso_leftMate_iff α hη₁ hη₁').1 h)

/-- Right adjointability does not depend on the chosen right adjoints and units: the square is right
adjointable if and only if the right mate for the given ones is an isomorphism. -/
theorem rightAdjointable_iff_isIso_rightMate {H : D ⟶ C} {H' : D' ⟶ C'}
    {η : AdjunctionUnitTransformation G H} (hη : η.IsUnit)
    {η' : AdjunctionUnitTransformation G' H'} (hη' : η'.IsUnit) :
    RightAdjointable α ↔ IsIso (rightMate hη η' α) := by
  refine ⟨?_, fun h ↦ ⟨H, H', η, η', hη, hη', h⟩⟩
  rintro ⟨_, _, _, _, hη₁, hη₁', h⟩
  obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adj', -⟩ := exists_adjunction_natTransComponent hη'
  exact (isIso_rightMate_iff α hη hη' adj adj').2 ((isIso_rightMate_iff α hη₁ hη₁' adj adj').1 h)

/-- A square of quasicategories is left adjointable if and only if `G` and `G'` have left adjoints
and the induced square of homotopy categories is left adjointable. -/
theorem leftAdjointable_iff :
    LeftAdjointable α ↔ (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ∧
      (∃ F' : D' ⟶ C', IsQuasicategoryLeftAdjoint F' G') ∧
        IsLeftAdjointable (homotopySquareIso α) := by
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation]
  constructor
  · rintro ⟨F, F', η, η', hη, hη', h⟩
    exact ⟨⟨F, η, hη⟩, ⟨F', η', hη'⟩, (isIso_leftMate_iff α hη hη').1 h⟩
  · rintro ⟨⟨F, η, hη⟩, ⟨F', η', hη'⟩, h⟩
    exact ⟨F, F', η, η', hη, hη', (isIso_leftMate_iff α hη hη').2 h⟩

/-- A square of quasicategories is right adjointable if and only if `G` and `G'` have right adjoints
and the mate of the inverse of the induced square of homotopy categories is an isomorphism. -/
theorem rightAdjointable_iff :
    RightAdjointable α ↔ (∃ H : D ⟶ C, IsQuasicategoryLeftAdjoint G H) ∧
      (∃ H' : D' ⟶ C', IsQuasicategoryLeftAdjoint G' H') ∧
        ∃ (R : D.HomotopyCategory ⥤ C.HomotopyCategory)
          (R' : D'.HomotopyCategory ⥤ C'.HomotopyCategory)
          (adj : mapHomotopyCategory G ⊣ R) (adj' : mapHomotopyCategory G' ⊣ R'),
          IsIso (show R ⋙ mapHomotopyCategory U ⟶ mapHomotopyCategory V ⋙ R' from
            mateEquiv adj adj' (homotopySquareIso α).inv) := by
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation]
  constructor
  · rintro ⟨H, H', η, η', hη, hη', h⟩
    obtain ⟨adj, -⟩ := exists_adjunction_natTransComponent hη
    obtain ⟨adj', -⟩ := exists_adjunction_natTransComponent hη'
    exact ⟨⟨H, η, hη⟩, ⟨H', η', hη'⟩, _, _, adj, adj', (isIso_rightMate_iff α hη hη' adj adj').1 h⟩
  · rintro ⟨⟨H, η, hη⟩, ⟨H', η', hη'⟩, R, R', adj, adj', h⟩
    exact ⟨H, H', η, η', hη, hη', (isIso_rightMate_iff α hη hη' adj adj').2 h⟩

/-- Suppose that `G` and `G'` have left adjoints and that `U` and `V` have right adjoints. Then the
square is left adjointable if and only if the transposed square is right adjointable. In the
transposed square `U` and `V` take the place of `G` and `G'`, and the isomorphism is the inverse of
`α`. -/
theorem leftAdjointable_iff_rightAdjointable_symm
    (hG : ∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G)
    (hG' : ∃ F' : D' ⟶ C', IsQuasicategoryLeftAdjoint F' G')
    (hU : ∃ H : C' ⟶ C, IsQuasicategoryLeftAdjoint U H)
    (hV : ∃ H' : D' ⟶ D, IsQuasicategoryLeftAdjoint V H') :
    LeftAdjointable α ↔ RightAdjointable α.symm := by
  simp only [isQuasicategoryLeftAdjoint_iff_exists_unitTransformation] at hG hG' hU hV
  obtain ⟨F, η, hη⟩ := hG
  obtain ⟨F', η', hη'⟩ := hG'
  obtain ⟨H, ε, hε⟩ := hU
  obtain ⟨H', ε', hε'⟩ := hV
  obtain ⟨adjG, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adjG', -⟩ := exists_adjunction_natTransComponent hη'
  obtain ⟨adjU, -⟩ := exists_adjunction_natTransComponent hε
  obtain ⟨adjV, -⟩ := exists_adjunction_natTransComponent hε'
  rw [leftAdjointable_iff_isIso_leftMate hη hη', rightAdjointable_iff_isIso_rightMate hε hε',
    isIso_leftMate_iff α hη hη', isIso_rightMate_iff α.symm hε hε' adjU adjV,
    homotopySquareIso_symm, isLeftAdjointable_iff_isIso_mateEquiv adjG adjG' adjU adjV]
  rfl

end Squares

end HigherAlgebra.Quasicategories
