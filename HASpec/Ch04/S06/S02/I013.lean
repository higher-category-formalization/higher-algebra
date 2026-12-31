module

public import HASpec.Ch04.S06.S02.I001
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.InitialFinalObjects

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCartesianEdge)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HASpec

namespace BimoduleSpec

abbrev v0 : AssocNerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨FinitePointed.obj 0⟩ : AssocObj.{u})

noncomputable def algEv₀ {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) : AlgC p ⟶ CTens :=
  CartesianMonoidalCategory.lift (constMap (AlgC p) v0) (𝟙 (AlgC p)) ≫
    (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (AlgC p) (AlgCSub p).ι).val

theorem bimToAlg₀Eq {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) :
    bimToAlg p 0 ≫ algEv₀ p = bimToAlg p 1 ≫ algEv₀ p := by
  have hEv : ∀ cVal : Fin 2,
      bimToAlg p cVal ≫ algEv₀ p =
        CartesianMonoidalCategory.lift (constMap (BModC p) v0) (𝟙 (BModC p)) ≫
          (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p)
            (bimToOver p cVal)).val := by
    intro cVal
    dsimp only [algEv₀]
    rw [← Category.assoc]
    have hL : bimToAlg p cVal ≫ CartesianMonoidalCategory.lift (constMap (AlgC p) v0) (𝟙 (AlgC p)) =
        CartesianMonoidalCategory.lift (constMap (BModC p) v0) (𝟙 (BModC p)) ≫
          (AssocNerve.{u} ◁ bimToAlg p cVal) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [constMap]
      · simp
    have hStep : (AssocNerve.{u} ◁ (bimToAlg p cVal : BModC p ⟶ (AlgCSub p).toSSet)) ≫
        (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (AlgCSub p).toSSet (AlgCSub p).ι).val =
        (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p)
          ((bimToAlg p cVal : BModC p ⟶ (AlgCSub p).toSSet) ≫ (AlgCSub p).ι)).val :=
      (sectionSpaceHomEquiv_comp_parameter p (𝟙 AssocNerve.{u})
        (f := (bimToAlg p cVal : BModC p ⟶ (AlgCSub p).toSSet)) (h := (AlgCSub p).ι)).symm
    have hLift : (bimToAlg p cVal : BModC p ⟶ (AlgCSub p).toSSet) ≫ (AlgCSub p).ι =
        bimToOver p cVal := by
      dsimp only [bimToAlg]
      exact SSet.Subcomplex.lift_ι _ _
    rw [hL, Category.assoc]
    exact congrArg (CartesianMonoidalCategory.lift (constMap (BModC p) v0) (𝟙 (BModC p)) ≫ ·)
      (hStep.trans (congrArg (fun f ↦ (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p) f).val) hLift))
  rw [hEv 0, hEv 1]
  apply NatTrans.ext; funext m
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hEval : ∀ cVal : Fin 2,
      (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p) (bimToOver p cVal)).val.app m
          ((constMap (BModC p) v0).app m x, x) =
        ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m x).1.1.2 m (𝟙 m.unop)
          ((nerveMap (assocToBM cVal)).app m ((constMap (BModC p) v0).app m x)) (by
            have hcond := ConcreteCategory.congr_hom
              (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) m) x
            rw [op_id, ConcreteCategory.congr_hom (ΔEndOpNerve.map_id m) _]
            refine eqConstΔEnd _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
            exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj i) hcond) := fun cVal ↦ by
    dsimp only [bimToOver]
    rw [Equiv.apply_symm_apply (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p))]
    rfl
  change (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p) (bimToOver p 0)).val.app m
        ((constMap (BModC p) v0).app m x, x) =
      (sectionSpaceHomEquiv p (𝟙 AssocNerve.{u}) (BModC p) (bimToOver p 1)).val.app m
        ((constMap (BModC p) v0).app m x, x)
  rw [hEval 0, hEval 1]
  have hArg : ∀ (t₁ t₂ : TensEndNerve.{u}.obj m) (_ : t₁ = t₂) h₁ h₂,
      ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m x).1.1.2 m (𝟙 m.unop) t₁ h₁ =
      ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m x).1.1.2 m (𝟙 m.unop) t₂ h₂ := by
    intro t₁ t₂ ht h₁ h₂; subst ht; rfl
  refine hArg _ _ ?_ _ _
  have hObj0 : (assocToBM 0).obj ⟨FinitePointed.obj 0⟩ =
      (assocToBM 1).obj ⟨FinitePointed.obj 0⟩ := by
    dsimp [assocToBM]
    congr 1; congr 1; apply Subtype.ext; apply Prod.ext <;> funext s <;> exact s.down.elim0
  refine CategoryTheory.Functor.ext (fun _ ↦ hObj0) (fun i j g ↦ ?_)
  have hPt : ∀ f : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj.{u} 0, f = 𝟙 _ := by
    rintro ⟨f, hf⟩
    change Pointed.Hom.mk f hf = Pointed.Hom.mk id rfl
    congr 1; funext r
    rcases r with _ | ⟨⟨k, hk⟩⟩
    · exact hf
    · exact (Nat.not_lt_zero k hk).elim
  have hMap0 : ∀ (cVal : Fin 2),
      ((nerveMap (assocToBM cVal)).app m ((constMap (BModC p) v0).app m x)).map g =
        𝟙 ((assocToBM cVal).obj ⟨FinitePointed.obj 0⟩) := fun cVal ↦ by
    have hg : ((constMap (BModC p) v0).app m x).map g =
        𝟙 (⟨FinitePointed.obj 0⟩ : AssocObj.{u}) := by
      apply Subtype.ext; apply Prod.ext
      · exact hPt _
      · funext r; exact r.down.elim0
    change (assocToBM cVal).map (((constMap (BModC p) v0).app m x).map g) = _
    rw [hg]
    exact (assocToBM cVal).map_id ⟨FinitePointed.obj 0⟩
  change ((nerveMap (assocToBM 0)).app m ((constMap (BModC p) v0).app m x)).map g =
    eqToHom hObj0 ≫
      ((nerveMap (assocToBM 1)).app m ((constMap (BModC p) v0).app m x)).map g ≫
      eqToHom hObj0.symm
  rw [hMap0 0, hMap0 1]
  have hId : ∀ {X Y : TensObj.{u}} (h : X = Y), 𝟙 X = eqToHom h ≫ 𝟙 Y ≫ eqToHom h.symm := fun h ↦ by
    subst h; simp
  exact hId hObj0

noncomputable def bimToAlgsPair {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) :
    BModC p ⟶ pullback (algEv₀ p) (algEv₀ p) :=
  pullback.lift (bimToAlg p 0) (bimToAlg p 1) (bimToAlg₀Eq p)

end BimoduleSpec

open BimoduleSpec

/-- Higher Algebra, Proposition 4.6.2.13 (September 18, 2017, p. 625).

Let `C` be a monoidal ∞-category which admits geometric realizations and for which the tensor
product `⊗ : C × C ⟶ C` preserves geometric realizations. Let `A, B ∈ Alg(C)` and let
`X ∈ _A BMod_B(C)`. The following four conditions are equivalent:

(a) The object `X` is left dualizable.
(b) For every map `B' ⟶ B` in `Alg(C)`, the restriction-of-scalars image of `X` in
    `_A BMod_{B'}(C)` is left dualizable.
(c) There exists a map `B' ⟶ B` in `Alg(C)` such that the restriction-of-scalars image of `X` in
    `_A BMod_{B'}(C)` is left dualizable.
(d) Let `1` denote the unit object of `C`, regarded as an initial object of `Alg(C)`. Then the
    restriction-of-scalars image of `X` in `LMod_A(C) ≃ _A BMod_1(C)` is left dualizable.

Restriction of scalars along `(id_A, f : B' ⟶ B)` is expressed via Cartesian edges for the
explicit forgetful projection `bimToAlgsPair : BMod(C) ⟶ Alg(C) ×_{C⊗_{⟨0⟩}} Alg(C)` (HA
Corollary 4.3.3.2, p. 549, which establishes that `BMod(C) ⟶ Alg(C) × Alg(C)` is a Cartesian
fibration). Note that because `bimToAlg p 0` and `bimToAlg p 1` agree strictly at `⟨0⟩`
(`bimToAlg₀Eq`), `bimToAlgsPair` factors through the strict pullback over the contractible Kan
complex `C⊗_{⟨0⟩}`, so `IsRestriction f X' e` tests morphisms `f : B' ⟶ B` in the strict fiber
over `id_{A(⟨0⟩)}` under `algEv₀ : Alg(C) ⟶ C⊗_{⟨0⟩}` (since `algEv₀` is a categorical fibration
over a contractible Kan complex, every morphism in `Alg(C)_{/B}` — including from an initial
algebra `1` — is equivalent to one in this strict fiber).

The bimodule ∞-category `ABModB p A B` is a strict fibre and is empty unless `A` and `B` have
equal values at `⟨0⟩`, so for other pairs `(A, B)` the statement says nothing. Nothing is lost up
to equivalence, because the fibre of `C⊗` over `⟨0⟩` is contractible. The
same convention applies to `ABModB p A B'` for the algebras `B'` in conditions (b), (c) and (d);
in the presence of `X`, a restriction along `f : B' ⟶ B` exists only for `f` in the strict fiber
above. -/
def leftDualizableRestriction : Prop :=
  ∀ (CTens : SSet.{u}) [CTens.Quasicategory] (p : CTens ⟶ AssocNerve.{u}),
    isOperadCocartesianFibration assocMap p →
    let C := pullback p pt1
    AdmitsGeoReal C →
    (∃ T : C ⊗ C ⟶ C, isBinaryTensor p T ∧ PreservesGeoReal T) →
    ∀ (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌),
      let IsRestriction {B' : (AlgC p) _⦋0⦌} (f : Edge B' B)
          (X' : (ABModB p A B') _⦋0⦌)
          (e : Edge ((incBMod p A B').app (op ⦋0⦌) X') ((incBMod p A B).app (op ⦋0⦌) X)) : Prop :=
        (bimToAlgs p).app (op ⦋1⦌) e.edge = ((Edge.id A).edge, f.edge) ∧
        IsCartesianEdge (bimToAlgsPair p) (SSet.yonedaEquiv.symm e.edge)
      let condA : Prop := IsLeftDualizable p X
      let condB : Prop :=
        ∀ (B' : (AlgC p) _⦋0⦌) (f : Edge B' B) (X' : (ABModB p A B') _⦋0⦌)
          (e : Edge ((incBMod p A B').app (op ⦋0⦌) X') ((incBMod p A B).app (op ⦋0⦌) X)),
          IsRestriction f X' e → IsLeftDualizable p X'
      let condC : Prop :=
        ∃ (B' : (AlgC p) _⦋0⦌) (f : Edge B' B) (X' : (ABModB p A B') _⦋0⦌)
          (e : Edge ((incBMod p A B').app (op ⦋0⦌) X') ((incBMod p A B).app (op ⦋0⦌) X)),
          IsRestriction f X' e ∧ IsLeftDualizable p X'
      let condD : Prop :=
        ∃ (U : (AlgC p) _⦋0⦌) (f : Edge U B) (X' : (ABModB p A U) _⦋0⦌)
          (e : Edge ((incBMod p A U).app (op ⦋0⦌) X') ((incBMod p A B).app (op ⦋0⦌) X)),
          HigherToposTheory.SimplicialMap.IsHInitial U ∧ IsRestriction f X' e ∧ IsLeftDualizable p X'
      (condA ↔ condB) ∧ (condA ↔ condC) ∧ (condA ↔ condD)

end HASpec
