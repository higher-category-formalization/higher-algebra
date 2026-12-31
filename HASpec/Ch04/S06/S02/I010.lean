module

public import HASpec.Ch04.S06.S02.I001
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation IsCocartesianEdge IsQuasicategoryLeftAdjoint
  functorHomotopyObj natTransHom natTransWhiskerLeft natTransWhiskerRight)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HASpec

namespace BimoduleSpec

-- Left adjointable square (HA Definition 4.7.4.13)
noncomputable def leftMate {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
    [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
    {F : D ⟶ C} {F' : D' ⟶ C'} (η : AdjunctionUnitTransformation F G)
    {η' : AdjunctionUnitTransformation F' G'} (hη' : η'.IsUnit)
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) :
    functorHomotopyObj (V ≫ F') ⟶ functorHomotopyObj (F ≫ U) :=
  natTransWhiskerRight (V ≫ F') (Category.id_comp _) (Category.assoc F G (V ≫ F'))
      (natTransHom η) ≫
    natTransWhiskerLeft F (congrArg (F ≫ ·) (Category.assoc G V F'))
      (congrArg (F ≫ ·) (Category.assoc U G' F')) (natTransWhiskerRight F' rfl rfl α.hom) ≫
    natTransWhiskerLeft (F ≫ U) (Category.assoc F U (G' ≫ F')) (Category.comp_id _) hη'.counit

def LeftAdjointable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
  ∃ (F : D ⟶ C) (F' : D' ⟶ C') (η : AdjunctionUnitTransformation F G)
    (η' : AdjunctionUnitTransformation F' G') (_ : η.IsUnit) (hη' : η'.IsUnit),
    IsIso (leftMate η hη' α)

def IsTensorX {CTens MTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})
    (q : MTens ⟶ RMNerve.{u}) (α : CTens ⟶ pullback q assocToRM)
    (hα : α ≫ pullback.snd q assocToRM = p)
    {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌)
    (G : RModOf p q α hα A ⟶ RModOf p q α hα B)
    (liftG : RModOf p q α hα A ⟶ RBim2 q)
    (HG : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q) : Prop :=
  liftG ≫ rbimToRMod q ⟨1⟩ = incRMod p q α hα A ∧
  liftG ≫ rbimToBarRM q ⟨1⟩ 1 (by decide) =
    constMap (RModOf p q α hα A) ((αBarR p q α hα).app (op ⦋0⦌) ((incBMod p A B).app (op ⦋0⦌) X)) ∧
  (RModOf p q α hα A ◁ stdSimplex.δ (1 : Fin 2) ≫ HG =
    CartesianMonoidalCategory.fst _ _ ≫ liftG ≫ incR2 q) ∧
  (RModOf p q α hα A ◁ stdSimplex.δ (0 : Fin 2) ≫ HG =
    CartesianMonoidalCategory.fst _ _ ≫ G ≫ incR p q α hα B) ∧
  (HG ≫ rbimProj q = CartesianMonoidalCategory.snd _ _ ≫
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d1_first.op)) ∧
  isRBimOverConstAlg p q α hα HG B ∧
  (∀ n : (RModOf p q α hα A) _⦋0⦌,
    IsCocartesianEdge (rbimProj q)
      (CartesianMonoidalCategory.lift (SSet.const n) (𝟙 (Δ[1] : SSet.{u})) ≫ HG))

noncomputable def mkUR {CTens MTens M'Tens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})
    (q : MTens ⟶ RMNerve.{u}) (q' : M'Tens ⟶ RMNerve.{u})
    (α : CTens ⟶ pullback q assocToRM) (α' : CTens ⟶ pullback q' assocToRM)
    (hα : α ≫ pullback.snd q assocToRM = p) (hα' : α' ≫ pullback.snd q' assocToRM = p)
    (U : MTens ⟶ M'Tens)
    (hUα : α ≫ pullback.fst q assocToRM ≫ U = α' ≫ pullback.fst q' assocToRM)
    (Ustar : RBim q ⟶ RBim q')
    (hUstarApp : ∀ (n : SimplexCategoryᵒᵖ) (x : (RBim q).obj n) (m : SimplexCategoryᵒᵖ)
      (u : m.unop ⟶ n.unop) (t : TensRMNerve.obj m)
      (ht : ΔFirstOpNerve.map u.op x.1.1.1 = tensRMToDelta.app m t)
      (ht' : ΔFirstOpNerve.map u.op (Ustar.app n x).1.1.1 = tensRMToDelta.app m t),
      (Ustar.app n x).1.1.2 m u t ht' = U.app m (x.1.1.2 m u t ht))
    (hUstarProj : Ustar ≫ rbimProj q' = rbimProj q)
    (R : (AlgC p) _⦋0⦌) : RModOf p q α hα R ⟶ RModOf p q' α' hα' R :=
  let Ustar1 : RModN q ⟶ RModN q' :=
    pullback.lift (pullback.fst (rbimProj q) (ptR ⟨0⟩) ≫ Ustar)
      (pullback.snd (rbimProj q) (ptR ⟨0⟩))
      (by dsimp only [RModN]; rw [Category.assoc, hUstarProj, pullback.condition])
  pullback.lift (incRMod p q α hα R ≫ Ustar1)
    (pullback.snd (rmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))) (by
      apply (sectionSpaceHomEquiv q' assocToRM _).injective
      apply Subtype.ext
      have hL : (sectionSpaceHomEquiv q' assocToRM
          (RModOf p q α hα R) (incRMod p q α hα R ≫ Ustar1 ≫ rmodToOver q')).val =
          (sectionSpaceHomEquiv q assocToRM
            (RModOf p q α hα R) (incRMod p q α hα R ≫ rmodToOver q)).val ≫ U := by
        rw [← Category.assoc, sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter]
        dsimp only [rmodToOver]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        apply NatTrans.ext; funext m
        refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_
        change ((pullback.fst (rbimProj q') (ptR ⟨0⟩)).app m
          (Ustar1.app m ((incRMod p q α hα R).app m x))).1.1.2 m (𝟙 m.unop) _ _ =
          U.app m (((pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m
            ((incRMod p q α hα R).app m x)).1.1.2 m (𝟙 m.unop) _ _)
        have hU1 : Ustar1 ≫ pullback.fst (rbimProj q') (ptR ⟨0⟩) =
            pullback.fst (rbimProj q) (ptR ⟨0⟩) ≫ Ustar :=
          pullback.lift_fst _ _ _
        have h1 : (pullback.fst (rbimProj q') (ptR ⟨0⟩)).app m
            (Ustar1.app m ((incRMod p q α hα R).app m x)) =
            Ustar.app m ((pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m
              ((incRMod p q α hα R).app m x)) :=
          ConcreteCategory.congr_hom (congr_app hU1 m) ((incRMod p q α hα R).app m x)
        have hEq : ∀ (y : (RBim q').obj m)
            (_ : y = Ustar.app m ((pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m
              ((incRMod p q α hα R).app m x))) h₁ h₂,
            y.1.1.2 m (𝟙 m.unop) ((nerveMap assocToTensRMF).app m t) h₁ =
              U.app m (((pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m
                ((incRMod p q α hα R).app m x)).1.1.2 m (𝟙 m.unop)
                  ((nerveMap assocToTensRMF).app m t) h₂) := by
          intro y hy h₁ h₂; subst hy
          exact hUstarApp m _ m (𝟙 m.unop) _ h₂ h₁
        exact hEq _ h1 _ _
      have hCond : incRMod p q α hα R ≫ rmodToOver q =
          pullback.snd (rmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R)) ≫
            SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R) :=
        pullback.condition (f := rmodToOver q)
          (g := SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))
      rw [Category.assoc, hL, hCond]
      have hC : ∀ {N : SSet.{u}} (qN : N ⟶ RMNerve)
          (g : RModOf p q α hα R ⟶ (Δ[0] : SSet.{u}))
          (f : AssocNerve ⟶ N) (hf : f ≫ qN = assocToRM),
          (sectionSpaceHomEquiv qN assocToRM
            (RModOf p q α hα R)
            (g ≫ SSet.const ((sectionVertexEquiv (Over.mk assocToRM)
              (Over.mk qN)).symm (Over.homMk f hf)))).val =
          CartesianMonoidalCategory.fst AssocNerve (RModOf p q α hα R) ≫ f := by
        intro N qN g f hf
        rw [sectionSpaceHomEquiv_comp_parameter]
        have h0 : (sectionSpaceHomEquiv qN assocToRM (Δ[0] : SSet.{u})
            (SSet.const ((sectionVertexEquiv (Over.mk assocToRM)
              (Over.mk qN)).symm (Over.homMk f hf)))).val =
            CartesianMonoidalCategory.fst AssocNerve Δ[0] ≫ f := by
          simpa [SSet.yonedaEquiv_symm_zero] using
            sectionVertexEquiv_symm_apply
              (Over.mk assocToRM) (Over.mk qN) (Over.homMk f hf)
        rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      let sndR : RModOf p q α hα R ⟶ (Δ[0] : SSet.{u}) :=
        pullback.snd (rmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))
      have hL2 : (sectionSpaceHomEquiv q assocToRM (RModOf p q α hα R)
          (sndR ≫ SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))).val =
          CartesianMonoidalCategory.fst AssocNerve (RModOf p q α hα R) ≫
            (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
              ((AlgCSub p).ι.app (op ⦋0⦌) R)).left ≫ α ≫ pullback.fst q assocToRM :=
        hC q sndR _ _
      have hR2 : (sectionSpaceHomEquiv q' assocToRM (RModOf p q α hα R)
          (sndR ≫ SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q' α' hα' R))).val =
          CartesianMonoidalCategory.fst AssocNerve (RModOf p q α hα R) ≫
            (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
              ((AlgCSub p).ι.app (op ⦋0⦌) R)).left ≫ α' ≫ pullback.fst q' assocToRM :=
        hC q' sndR _ _
      change (sectionSpaceHomEquiv q assocToRM (RModOf p q α hα R)
          (sndR ≫ SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))).val ≫ U =
        (sectionSpaceHomEquiv q' assocToRM (RModOf p q α hα R)
          (sndR ≫ SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q' α' hα' R))).val
      rw [hL2, hR2, Category.assoc, Category.assoc, Category.assoc, hUα])

/-- The data that exhibit `iso : U_B ∘ G_M ≃ G_{M'} ∘ U_A` as the canonical identification
`U(M₀ ⊗_A X) ≃ U(M₀) ⊗_A X`. Here `GM`, `GM'` are the functors `- ⊗_A X` for `M` and `M'` with the
witnesses `(liftM, HM)` and `(liftM', HM')` of `IsTensorX`, and `Ustar`, `Ustar2`, `UA`, `UB` are
induced by the `C`-linear functor `U : M ⟶ M'`. The data are a homotopy `hLift` between the two
composable pairs `(U(M₀), X)`, constant in both components, a homotopy `h` that represents `iso`,
and two families of triangles `K₁`, `K₂` that relate `h` and `hLift` through the coCartesian edges
`HM` and `HM'`. -/
def IsTensorSquare {CTens MTens M'Tens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})
    (q : MTens ⟶ RMNerve.{u}) (q' : M'Tens ⟶ RMNerve.{u})
    (α : CTens ⟶ pullback q assocToRM) (α' : CTens ⟶ pullback q' assocToRM)
    (hα : α ≫ pullback.snd q assocToRM = p) (hα' : α' ≫ pullback.snd q' assocToRM = p)
    {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌)
    (Ustar : RBim q ⟶ RBim q') (Ustar2 : RBim2 q ⟶ RBim2 q')
    (UA : RModOf p q α hα A ⟶ RModOf p q' α' hα' A)
    (UB : RModOf p q α hα B ⟶ RModOf p q' α' hα' B)
    (GM : RModOf p q α hα A ⟶ RModOf p q α hα B)
    (GM' : RModOf p q' α' hα' A ⟶ RModOf p q' α' hα' B)
    (liftM : RModOf p q α hα A ⟶ RBim2 q) (liftM' : RModOf p q' α' hα' A ⟶ RBim2 q')
    (HM : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q)
    (HM' : RModOf p q' α' hα' A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q')
    [(RModOf p q' α' hα' B).Quasicategory]
    (iso : functorHomotopyObj (GM ≫ UB) ≅ functorHomotopyObj (UA ≫ GM')) : Prop :=
  ∃ (hLift : SSet.Homotopy (liftM ≫ Ustar2) (UA ≫ liftM'))
    (h : SSet.Homotopy (GM ≫ UB) (UA ≫ GM'))
    (K₁ K₂ : RModOf p q α hα A ⊗ (Δ[2] : SSet.{u}) ⟶ RBim q'),
    hLift.h ≫ rbimToRMod q' ⟨1⟩ =
      CartesianMonoidalCategory.fst _ _ ≫ UA ≫ incRMod p q' α' hα' A ∧
    hLift.h ≫ rbimToBarRM q' ⟨1⟩ 1 (by decide) =
      constMap _ ((αBarR p q' α' hα').app (op ⦋0⦌) ((incBMod p A B).app (op ⦋0⦌) X)) ∧
    natTransHom h = iso.hom ∧
    K₁ ≫ rbimProj q' = CartesianMonoidalCategory.snd _ _ ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (𝟙 (⟨1⟩ : ΔFirstObj.{u})).op d1_first.op) ∧
    K₂ ≫ rbimProj q' = CartesianMonoidalCategory.snd _ _ ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₂ d1_first.op (𝟙 (⟨0⟩ : ΔFirstObj.{u})).op) ∧
    isRBimOverConstAlg p q' α' hα' K₁ B ∧
    isRBimOverConstAlg p q' α' hα' K₂ B ∧
    RModOf p q α hα A ◁ stdSimplex.δ (2 : Fin 3) ≫ K₁ = hLift.h ≫ incR2 q' ∧
    RModOf p q α hα A ◁ stdSimplex.δ (0 : Fin 3) ≫ K₁ = (UA ▷ (Δ[1] : SSet.{u})) ≫ HM' ∧
    RModOf p q α hα A ◁ stdSimplex.δ (2 : Fin 3) ≫ K₂ = HM ≫ Ustar ∧
    RModOf p q α hα A ◁ stdSimplex.δ (0 : Fin 3) ≫ K₂ = h.h ≫ incR p q' α' hα' B ∧
    RModOf p q α hα A ◁ stdSimplex.δ (1 : Fin 3) ≫ K₁ =
      RModOf p q α hα A ◁ stdSimplex.δ (1 : Fin 3) ≫ K₂

/-- For every `M` as in condition (1) of Proposition 4.6.2.10 the functor
`G_M = (- ⊗_A X) : RMod_A(M) ⟶ RMod_B(M)` exists, with the strict witness of `IsTensorX`. -/
def TensorFunctorExists {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})
    {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌) : Prop :=
  ∀ (MTens : SSet.{u}) [MTens.Quasicategory] (q : MTens ⟶ RMNerve.{u})
    (α : CTens ⟶ pullback q assocToRM)
    (_ : isOperadCocartesianFibration rmMap q)
    (hα : α ≫ pullback.snd q assocToRM = p)
    (_ : SSet.categoricalEquivalences α),
    let M := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
    AdmitsGeoReal M →
    (∃ T : M ⊗ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M,
      isRightAction q T ∧ PreservesGeoReal T) →
    ∃ (G : RModOf p q α hα A ⟶ RModOf p q α hα B)
      (liftG : RModOf p q α hα A ⟶ RBim2 q)
      (HG : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q),
      IsTensorX p q α hα X G liftG HG

/-- For every `C`-linear functor `U : M ⟶ M'` as in condition (2) of Proposition 4.6.2.10, and for
all choices of the functors `G_M` and `G_{M'}`, the square of that condition commutes by a
canonical natural equivalence, with the witness of `IsTensorSquare`. -/
def TensorSquareExists {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})
    {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌) : Prop :=
  ∀ (MTens M'Tens : SSet.{u}) [MTens.Quasicategory] [M'Tens.Quasicategory]
    (q : MTens ⟶ RMNerve.{u}) (q' : M'Tens ⟶ RMNerve.{u})
    (α : CTens ⟶ pullback q assocToRM) (α' : CTens ⟶ pullback q' assocToRM)
    (U : MTens ⟶ M'Tens)
    (_ : isOperadCocartesianFibration rmMap q)
    (_ : isOperadCocartesianFibration rmMap q')
    (hα : α ≫ pullback.snd q assocToRM = p)
    (hα' : α' ≫ pullback.snd q' assocToRM = p)
    (_ : SSet.categoricalEquivalences α)
    (_ : SSet.categoricalEquivalences α'),
    let M := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
    let M' := pullback q' (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
    AdmitsGeoReal M →
    AdmitsGeoReal M' →
    (∃ T : M ⊗ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M,
      isRightAction q T ∧ PreservesGeoReal T) →
    (∃ T' : M' ⊗ pullback q' (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M',
      isRightAction q' T' ∧ PreservesGeoReal T') →
    -- U is C-linear (RM-variant of Definition 4.6.2.7) and preserves geometric realizations
    ∀ (hUq : U ≫ q' = q)
      (_ : ∀ e : (Δ[1] : SSet.{u}) ⟶ MTens, IsCocartesianEdge q e → IsCocartesianEdge q' (e ≫ U))
      (hUα : α ≫ pullback.fst q assocToRM ≫ U = α' ≫ pullback.fst q' assocToRM),
      let Um : M ⟶ M' :=
        pullback.lift (pullback.fst q _ ≫ U) (pullback.snd q _)
          (by rw [Category.assoc, hUq, pullback.condition])
      PreservesGeoReal Um →
      ∀ (Ustar : RBim q ⟶ RBim q')
        (hUstarApp : ∀ (n : SimplexCategoryᵒᵖ) (x : (RBim q).obj n) (m : SimplexCategoryᵒᵖ)
          (u : m.unop ⟶ n.unop) (t : TensRMNerve.obj m)
          (ht : ΔFirstOpNerve.map u.op x.1.1.1 = tensRMToDelta.app m t)
          (ht' : ΔFirstOpNerve.map u.op (Ustar.app n x).1.1.1 = tensRMToDelta.app m t),
          (Ustar.app n x).1.1.2 m u t ht' = U.app m (x.1.1.2 m u t ht))
        (hUstarProj : Ustar ≫ rbimProj q' = rbimProj q),
        let Ustar2 : RBim2 q ⟶ RBim2 q' :=
          pullback.lift (incR2 q ≫ Ustar)
            (pullback.snd (rbimProj q) (ptR ⟨1⟩))
            (by dsimp only [incR2, RBim2]; rw [Category.assoc, hUstarProj, pullback.condition])
        let UA : RModOf p q α hα A ⟶ RModOf p q' α' hα' A :=
          mkUR p q q' α α' hα hα' U hUα Ustar hUstarApp hUstarProj A
        let UB : RModOf p q α hα B ⟶ RModOf p q' α' hα' B :=
          mkUR p q q' α α' hα hα' U hUα Ustar hUstarApp hUstarProj B
        ∀ (GM : RModOf p q α hα A ⟶ RModOf p q α hα B)
          (GM' : RModOf p q' α' hα' A ⟶ RModOf p q' α' hα' B)
          (liftM : RModOf p q α hα A ⟶ RBim2 q)
          (liftM' : RModOf p q' α' hα' A ⟶ RBim2 q')
          (HM : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q)
          (HM' : RModOf p q' α' hα' A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q')
          [(RModOf p q α hα A).Quasicategory]
          [(RModOf p q α hα B).Quasicategory]
          [(RModOf p q' α' hα' A).Quasicategory]
          [(RModOf p q' α' hα' B).Quasicategory],
          IsTensorX p q α hα X GM liftM HM →
          IsTensorX p q' α' hα' X GM' liftM' HM' →
          ∃ iso : functorHomotopyObj (GM ≫ UB) ≅ functorHomotopyObj (UA ≫ GM'),
            IsTensorSquare p q q' α α' hα hα' X Ustar Ustar2 UA UB GM GM' liftM liftM' HM HM' iso

end BimoduleSpec

open BimoduleSpec

/-- Higher Algebra, Proposition 4.6.2.10 (September 18, 2017, pp. 624–625).

Let `C` be a monoidal ∞-category which admits geometric realizations and for which the tensor
product `⊗ : C × C ⟶ C` preserves geometric realizations. Let `A, B ∈ Alg(C)` and
`X ∈ _A BMod_B(C)`. Then `X` is left dualizable if and only if both of the following conditions
hold:

1. For every ∞-category `M` right-tensored over `C` such that `M` admits geometric realizations
   and the action `M × C ⟶ M` preserves geometric realizations, the functor
   `G_M : RMod_A(M) ⟶ RMod_B(M)` given by `M₀ ↦ M₀ ⊗_A X` admits a left adjoint.
   (Note: the September 2017 PDF has a minor typographical slip printing "right-tensored over M"
   in the first sentence of (1); the immediately following sentence and clause (2) confirm the
   intended meaning "right-tensored over C".)
2. For every `C`-linear functor `U : M ⟶ M'` between ∞-categories right-tensored over `C`
   satisfying the hypotheses of (1) such that `U` preserves geometric realizations of simplicial
   objects, the canonically commuting square
   ```
   RMod_A(M)  --G_M-->  RMod_B(M)
       |                    |
      U_A                  U_B
       v                    v
   RMod_A(M') --G_M'-> RMod_B(M')
   ```
   is left adjointable (HA Definition 4.7.4.13).

In (1) and (2) the functors `G_M` and the commuting square are given by strict witnesses
(`IsTensorX`, `IsTensorSquare`), and the conditions quantify over all of them. The first two
clauses of the statement record that these witnesses exist for every `X`, dualizable or not, so
that the quantification over them is never vacuous. The book uses this without comment.

The bimodule ∞-category `ABModB p A B` is a strict fibre and is empty unless `A` and `B` have
equal values at `⟨0⟩`, so for other pairs `(A, B)` the statement says nothing. Nothing is lost up
to equivalence, because the fibre of `C⊗` over `⟨0⟩` is contractible. -/
def leftDualizableBimoduleCriterion : Prop :=
  ∀ (CTens : SSet.{u}) [CTens.Quasicategory] (p : CTens ⟶ AssocNerve.{u}),
    isOperadCocartesianFibration assocMap p →
    let C := pullback p pt1
    AdmitsGeoReal C →
    (∃ T : C ⊗ C ⟶ C, isBinaryTensor p T ∧ PreservesGeoReal T) →
    ∀ (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌),
      -- Condition (1) of Proposition 4.6.2.10
      let cond1 : Prop :=
        ∀ (MTens : SSet.{u}) [MTens.Quasicategory] (q : MTens ⟶ RMNerve.{u})
          (α : CTens ⟶ pullback q assocToRM)
          (_ : isOperadCocartesianFibration rmMap q)
          (hα : α ≫ pullback.snd q assocToRM = p)
          (_ : SSet.categoricalEquivalences α),
          let M := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
          AdmitsGeoReal M →
          (∃ T : M ⊗ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M,
            isRightAction q T ∧ PreservesGeoReal T) →
          ∀ (G : RModOf p q α hα A ⟶ RModOf p q α hα B)
            (liftG : RModOf p q α hα A ⟶ RBim2 q)
            (HG : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q),
            IsTensorX p q α hα X G liftG HG →
            ∃ F : RModOf p q α hα B ⟶ RModOf p q α hα A,
              IsQuasicategoryLeftAdjoint F G
      -- Condition (2) of Proposition 4.6.2.10
      let cond2 : Prop :=
        ∀ (MTens M'Tens : SSet.{u}) [MTens.Quasicategory] [M'Tens.Quasicategory]
          (q : MTens ⟶ RMNerve.{u}) (q' : M'Tens ⟶ RMNerve.{u})
          (α : CTens ⟶ pullback q assocToRM) (α' : CTens ⟶ pullback q' assocToRM)
          (U : MTens ⟶ M'Tens)
          (_ : isOperadCocartesianFibration rmMap q)
          (_ : isOperadCocartesianFibration rmMap q')
          (hα : α ≫ pullback.snd q assocToRM = p)
          (hα' : α' ≫ pullback.snd q' assocToRM = p)
          (_ : SSet.categoricalEquivalences α)
          (_ : SSet.categoricalEquivalences α'),
          let M := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
          let M' := pullback q' (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
          AdmitsGeoReal M →
          AdmitsGeoReal M' →
          (∃ T : M ⊗ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M,
            isRightAction q T ∧ PreservesGeoReal T) →
          (∃ T' : M' ⊗ pullback q' (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ M',
            isRightAction q' T' ∧ PreservesGeoReal T') →
          -- U is C-linear (RM-variant of Definition 4.6.2.7) and preserves geometric realizations
          ∀ (hUq : U ≫ q' = q)
            (_ : ∀ e : (Δ[1] : SSet.{u}) ⟶ MTens, IsCocartesianEdge q e → IsCocartesianEdge q' (e ≫ U))
            (hUα : α ≫ pullback.fst q assocToRM ≫ U = α' ≫ pullback.fst q' assocToRM),
            let Um : M ⟶ M' :=
              pullback.lift (pullback.fst q _ ≫ U) (pullback.snd q _)
                (by rw [Category.assoc, hUq, pullback.condition])
            PreservesGeoReal Um →
            ∀ (Ustar : RBim q ⟶ RBim q')
              (hUstarApp : ∀ (n : SimplexCategoryᵒᵖ) (x : (RBim q).obj n) (m : SimplexCategoryᵒᵖ)
                (u : m.unop ⟶ n.unop) (t : TensRMNerve.obj m)
                (ht : ΔFirstOpNerve.map u.op x.1.1.1 = tensRMToDelta.app m t)
                (ht' : ΔFirstOpNerve.map u.op (Ustar.app n x).1.1.1 = tensRMToDelta.app m t),
                (Ustar.app n x).1.1.2 m u t ht' = U.app m (x.1.1.2 m u t ht))
              (hUstarProj : Ustar ≫ rbimProj q' = rbimProj q),
              let Ustar2 : RBim2 q ⟶ RBim2 q' :=
                pullback.lift (incR2 q ≫ Ustar)
                  (pullback.snd (rbimProj q) (ptR ⟨1⟩))
                  (by dsimp only [incR2, RBim2]; rw [Category.assoc, hUstarProj, pullback.condition])
              let UA : RModOf p q α hα A ⟶ RModOf p q' α' hα' A :=
                mkUR p q q' α α' hα hα' U hUα Ustar hUstarApp hUstarProj A
              let UB : RModOf p q α hα B ⟶ RModOf p q' α' hα' B :=
                mkUR p q q' α α' hα hα' U hUα Ustar hUstarApp hUstarProj B
              ∀ (GM : RModOf p q α hα A ⟶ RModOf p q α hα B)
                (GM' : RModOf p q' α' hα' A ⟶ RModOf p q' α' hα' B)
                (liftM : RModOf p q α hα A ⟶ RBim2 q)
                (liftM' : RModOf p q' α' hα' A ⟶ RBim2 q')
                (HM : RModOf p q α hα A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q)
                (HM' : RModOf p q' α' hα' A ⊗ (Δ[1] : SSet.{u}) ⟶ RBim q')
                [(RModOf p q α hα A).Quasicategory]
                [(RModOf p q α hα B).Quasicategory]
                [(RModOf p q' α' hα' A).Quasicategory]
                [(RModOf p q' α' hα' B).Quasicategory]
                (iso : functorHomotopyObj (GM ≫ UB) ≅ functorHomotopyObj (UA ≫ GM')),
                IsTensorX p q α hα X GM liftM HM →
                IsTensorX p q' α' hα' X GM' liftM' HM' →
                -- Canonical commutativity square witness (via vertical lift homotopy + two 2-simplices)
                IsTensorSquare p q q' α α' hα hα' X Ustar Ustar2 UA UB GM GM' liftM liftM' HM HM' iso →
                LeftAdjointable iso
      TensorFunctorExists p X ∧ TensorSquareExists p X ∧
        (IsLeftDualizable p X ↔ (cond1 ∧ cond2))

end HASpec
