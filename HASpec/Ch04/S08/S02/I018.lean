module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra Limits
open MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsPresentableQuasicategory IsPullbackSquare IsPushoutSquare IsQuasicategoryLeftAdjoint
  SimplicialMap.IsFullyFaithful catInfinity catInfinityEdgeFunctor catInfinityEdgeSource
  catInfinityEdgeTarget evalAtVertex fullSubcategory largeCatInfinity nerveEdge onePointSpaceVertex
  overMappingSpace overMappingSpaceVertexEquiv pointedObjectsTarget spaces squareShapeVertex)
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal IsPointed IsZero
  arrowEndpoint rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace SpectraIdempotentPrL

def KComm : ((ihom (Δ[1] : SSet.{u + 2})).obj FinitePointed.nerve.{u + 2}).Subcomplex :=
  fullSubcategory _ fun e ↦
    ∃ (M N : FinitePointed.{u + 2}) (f : M ⟶ N),
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2}).symm
        (HomotopyCategory.objEquiv e) = nerveEdge f ∧
      ∀ j : ULift.{u + 2} (Fin N.arity),
        Subsingleton { x : Option (ULift.{u + 2} (Fin M.arity)) // f.toFun x = some j }

def e0 : (KComm.{u} : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} :=
  KComm.ι ≫ arrowEndpoint FinitePointed.nerve.{u + 2} 0

def e1 : (KComm.{u} : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} :=
  KComm.ι ≫ arrowEndpoint FinitePointed.nerve.{u + 2} 1

def K0Comm : (KComm.{u} : SSet.{u + 2}).Subcomplex :=
  fullSubcategory (KComm.{u} : SSet.{u + 2}) fun e ↦
    ∃ (M N : FinitePointed.{u + 2}) (f : M ⟶ N),
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2}).symm
        (HomotopyCategory.objEquiv e).1 = nerveEdge f ∧
      ∀ x : Option (ULift.{u + 2} (Fin M.arity)), f.toFun x = none

abbrev idKRaw : FinitePointed.nerve.{u + 2} ⟶
    (ihom (Δ[1] : SSet.{u + 2})).obj FinitePointed.nerve.{u + 2} :=
  curry (snd (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2})

theorem idKRaw_le_KComm : Subcomplex.range idKRaw.{u} ≤ KComm.{u} :=
  HigherToposTheory.range_le_fullSubcategory_of_vertices _ idKRaw fun v ↦ by
    let M : FinitePointed.{u + 2} := v.obj 0
    refine ⟨M, M, 𝟙 M, ?_, fun j ↦
      ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩⟩
    have h1 : (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2}).symm
        (idKRaw.app (op ⦋0⦌) v) = SSet.const v := by
      apply (SSet.functionSpaceVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      have hcomp : SSet.yonedaEquiv.symm (idKRaw.app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ idKRaw := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hcomp]
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hrhs : uncurry (SSet.yonedaEquiv.symm
          (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2}
            (SSet.const v))) = SSet.const v := by
        have h := HigherToposTheory.overMappingSpace_fiberPoint_vertex
          (Over.mk (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2}))
        dsimp only [Over.mk_left, Over.mk_hom] at h
        rw [← h, Equiv.symm_apply_apply]
        exact LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint _ _
      rw [hrhs]
      change (Δ[1] ◁ SSet.yonedaEquiv.symm v) ≫ snd Δ[1] FinitePointed.nerve.{u + 2} = _
      rw [CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    change (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) FinitePointed.nerve.{u + 2}).symm
        (idKRaw.app (op ⦋0⦌) v) = nerveEdge (𝟙 M)
    rw [h1]
    apply SSet.yonedaEquiv.injective
    have hr : SSet.yonedaEquiv (nerveEdge (𝟙 M)) = ComposableArrows.mk₁ (𝟙 M) :=
      Equiv.apply_symm_apply _ _
    rw [hr]
    refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change v.map (𝟙 0) = 𝟙 M ≫ 𝟙 M ≫ 𝟙 M
    exact (v.map_id 0).trans (by simp only [Category.id_comp]; rfl)

def idK : FinitePointed.nerve.{u + 2} ⟶ (KComm.{u} : SSet.{u + 2}) :=
  Subcomplex.lift idKRaw idKRaw_le_KComm

theorem hidK0 : idK.{u} ≫ e0 = 𝟙 FinitePointed.nerve.{u + 2} := by
  dsimp only [idK, e0]
  rw [← Category.assoc, Subcomplex.lift_ι]
  dsimp only [idKRaw]
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

theorem hidK1 : idK.{u} ≫ e1 = 𝟙 FinitePointed.nerve.{u + 2} := by
  dsimp only [idK, e1]
  rw [← Category.assoc, Subcomplex.lift_ι]
  dsimp only [idKRaw]
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

noncomputable abbrev P : Over FinitePointed.nerve.{u + 2} ⥤ Over FinitePointed.nerve.{u + 2} :=
  Over.pullback e0.{u} ⋙ Over.map e1.{u}

noncomputable def ModTilde {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2}) : SSet.{u + 2} where
  obj k := Σ σ : (stdSimplex.obj k.unop : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2},
    P.obj (Over.mk σ) ⟶ Over.mk p
  map {k l} α := ↾fun s ↦
    ⟨stdSimplex.map α.unop ≫ s.1,
      P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
        (stdSimplex.map α.unop) rfl) ≫ s.2⟩
  map_id k := by
    apply ConcreteCategory.hom_ext; intro s
    have hσ : stdSimplex.map (𝟙 k.unop) ≫ s.1 = s.1 := by simp
    have hO : Over.mk (stdSimplex.map (𝟙 k.unop) ≫ s.1) = Over.mk s.1 :=
      congrArg Over.mk hσ
    refine Sigma.ext hσ ?_
    have hheq : ∀ {A B : Over FinitePointed.nerve.{u + 2}} (h : A = B)
        (f : P.obj A ⟶ Over.mk p) (g : P.obj B ⟶ Over.mk p),
        f = P.map (eqToHom h) ≫ g → HEq f g := fun h f g hfg ↦ by subst h; simpa using hfg
    refine hheq hO _ _ ?_
    change P.map _ ≫ s.2 = P.map (eqToHom hO) ≫ s.2
    congr 1; apply congrArg P.map; apply Over.OverMorphism.ext
    have hleft : ∀ {f g : (stdSimplex.obj k.unop : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2}}
        (h : f = g), (eqToHom (congrArg Over.mk h)).left = 𝟙 _ := fun h ↦ by subst h; rfl
    change stdSimplex.map (𝟙 k.unop) = (eqToHom hO).left
    rw [hleft hσ]; simp
  map_comp {k l m} α β := by
    apply ConcreteCategory.hom_ext; intro s
    have hσ : stdSimplex.map (β.unop ≫ α.unop) ≫ s.1 =
        stdSimplex.map β.unop ≫ stdSimplex.map α.unop ≫ s.1 := by
      rw [stdSimplex.map_comp, Category.assoc]
    have hO : Over.mk (stdSimplex.map (β.unop ≫ α.unop) ≫ s.1) =
        Over.mk (stdSimplex.map β.unop ≫ stdSimplex.map α.unop ≫ s.1) :=
      congrArg Over.mk hσ
    refine Sigma.ext hσ ?_
    have hheq : ∀ {A B : Over FinitePointed.nerve.{u + 2}} (h : A = B)
        (f : P.obj A ⟶ Over.mk p) (g : P.obj B ⟶ Over.mk p),
        f = P.map (eqToHom h) ≫ g → HEq f g := fun h f g hfg ↦ by subst h; simpa using hfg
    refine hheq hO _ _ ?_
    change P.map _ ≫ s.2 = P.map (eqToHom hO) ≫ P.map _ ≫ P.map _ ≫ s.2
    rw [← Category.assoc, ← Category.assoc, ← P.map_comp, ← P.map_comp]
    congr 1

def modTildeProj {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2}) :
    ModTilde p ⟶ FinitePointed.nerve.{u + 2} where
  app k := ↾fun s ↦ SSet.yonedaEquiv s.1
  naturality {k l} α := by
    apply ConcreteCategory.hom_ext; intro s
    exact (SSet.yonedaEquiv_naturality _ _).symm

theorem pullback_cond_idK {k : SimplexCategoryᵒᵖ}
    (σ : (stdSimplex.obj k.unop : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2}) :
    𝟙 (stdSimplex.obj k.unop : SSet.{u + 2}) ≫ σ = (σ ≫ idK) ≫ e0 := by
  rw [Category.id_comp, Category.assoc, hidK0, Category.comp_id]

noncomputable def modTildeForget {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2}) :
    ModTilde p ⟶ X where
  app k := ↾fun s ↦
    SSet.yonedaEquiv (pullback.lift (𝟙 (stdSimplex.obj k.unop : SSet.{u + 2}))
      (s.1 ≫ idK) (pullback_cond_idK s.1) ≫ s.2.left)
  naturality {k l} α := by
    apply ConcreteCategory.hom_ext; intro s
    change SSet.yonedaEquiv _ = X.map α (SSet.yonedaEquiv _)
    rw [← Quiver.Hom.op_unop α, SSet.yonedaEquiv_naturality]
    congr 1
    change pullback.lift (𝟙 (stdSimplex.obj l.unop : SSet.{u + 2}))
        ((stdSimplex.map α.unop ≫ s.1) ≫ idK) _ ≫
      ((P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
        (stdSimplex.map α.unop) rfl)).left ≫ s.2.left) =
      stdSimplex.map α.unop ≫
      pullback.lift (𝟙 (stdSimplex.obj k.unop : SSet.{u + 2})) (s.1 ≫ idK) _ ≫ s.2.left
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
    apply pullback.hom_ext <;> simp [P]

theorem modTildeForget_comp {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2}) :
    modTildeForget p ≫ p = modTildeProj p := by
  apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro t
  rcases t with ⟨σ, f⟩
  change SSet.yonedaEquiv ((pullback.lift (𝟙 (stdSimplex.obj k.unop : SSet.{u + 2}))
      (σ ≫ idK) (pullback_cond_idK σ) ≫ f.left) ≫ p) = SSet.yonedaEquiv σ
  rw [Category.assoc]
  have hw : f.left ≫ p = pullback.snd σ e0 ≫ e1 := Over.w f
  rw [hw, ← Category.assoc, pullback.lift_snd, Category.assoc, hidK1, Category.comp_id]

noncomputable def ModA {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
    (A : FinitePointed.nerve.{u + 2} ⟶ X) : (ModTilde p).Subcomplex :=
  let inertEdge {Y : SSet.{u + 2}} (q : Y ⟶ FinitePointed.nerve.{u + 2})
      (e : (Δ[1] : SSet.{u + 2}) ⟶ Y) : Prop :=
    (∃ (M N : FinitePointed.{u + 2}) (f : M ⟶ N),
      e ≫ q = nerveEdge f ∧
      ∀ i : ULift.{u + 2} (Fin N.arity),
        ∃! x : Option (ULift.{u + 2} (Fin M.arity)), f.toFun x = some i) ∧
    IsCocartesianEdge q e
  { obj k := { s |
      (pullback.lift (pullback.fst s.1 (K0Comm.ι ≫ e0))
          (pullback.snd s.1 (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
          (by rw [Category.assoc]; exact pullback.condition) ≫ s.2.left =
        pullback.snd s.1 (K0Comm.ι ≫ e0) ≫ K0Comm.ι ≫ e1 ≫ A) ∧
      (∀ (v : (Δ[0] : SSet.{u + 2}) ⟶ stdSimplex.obj k.unop)
        (e : (Δ[1] : SSet.{u + 2}) ⟶ pullback (v ≫ s.1) e0),
        inertEdge (𝟙 FinitePointed.nerve.{u + 2}) (e ≫ pullback.snd (v ≫ s.1) e0 ≫ e0) →
        inertEdge (𝟙 FinitePointed.nerve.{u + 2}) (e ≫ pullback.snd (v ≫ s.1) e0 ≫ e1) →
        inertEdge p (e ≫ (P.map (Over.homMk v rfl : Over.mk (v ≫ s.1) ⟶ Over.mk s.1) ≫
          s.2).left)) }
    map {k l} α s hs := by
      rcases s with ⟨σ, f⟩
      constructor
      · change pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0))
            (pullback.snd (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
            (by rw [Category.assoc]; exact pullback.condition) ≫
          ((P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ σ)) (V := Over.mk σ)
            (stdSimplex.map α.unop) rfl)).left ≫ f.left) =
          pullback.snd (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0) ≫ K0Comm.ι ≫ e1 ≫ A
        have hmap : pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0))
              (pullback.snd (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
              (by rw [Category.assoc]; exact pullback.condition) ≫
            (P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ σ)) (V := Over.mk σ)
              (stdSimplex.map α.unop) rfl)).left =
            pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0) ≫
                stdSimplex.map α.unop)
              (pullback.snd (stdSimplex.map α.unop ≫ σ) (K0Comm.ι ≫ e0))
              (by rw [Category.assoc]; exact pullback.condition) ≫
            pullback.lift (pullback.fst σ (K0Comm.ι ≫ e0))
              (pullback.snd σ (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
              (by rw [Category.assoc]; exact pullback.condition) := by
          apply pullback.hom_ext <;> simp [P]
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ f.left) hmap).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) hs.1).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ K0Comm.ι ≫ e1 ≫ A) (pullback.lift_snd _ _ _)
      · change ∀ (v : (Δ[0] : SSet.{u + 2}) ⟶ stdSimplex.obj l.unop)
            (e : (Δ[1] : SSet.{u + 2}) ⟶ pullback (v ≫ stdSimplex.map α.unop ≫ σ) e0),
            inertEdge (𝟙 FinitePointed.nerve.{u + 2})
              (e ≫ pullback.snd (v ≫ stdSimplex.map α.unop ≫ σ) e0 ≫ e0) →
            inertEdge (𝟙 FinitePointed.nerve.{u + 2})
              (e ≫ pullback.snd (v ≫ stdSimplex.map α.unop ≫ σ) e0 ≫ e1) →
            inertEdge p (e ≫ (P.map (Over.homMk
                (U := Over.mk (v ≫ stdSimplex.map α.unop ≫ σ))
                (V := Over.mk (stdSimplex.map α.unop ≫ σ)) v rfl) ≫
              P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ σ))
                (V := Over.mk σ) (stdSimplex.map α.unop) rfl) ≫ f).left)
        intro v e he0 he1
        let lp : pullback (v ≫ stdSimplex.map α.unop ≫ σ) e0 ⟶
            pullback ((v ≫ stdSimplex.map α.unop) ≫ σ) e0 :=
          pullback.lift (pullback.fst (v ≫ stdSimplex.map α.unop ≫ σ) e0)
            (pullback.snd (v ≫ stdSimplex.map α.unop ≫ σ) e0)
            (by rw [Category.assoc]; exact pullback.condition)
        have hv := hs.2 (v ≫ stdSimplex.map α.unop) (e ≫ lp)
          (by simpa [lp, Category.assoc] using he0)
          (by simpa [lp, Category.assoc] using he1)
        let m1 := P.map (Over.homMk (U := Over.mk (v ≫ stdSimplex.map α.unop ≫ σ))
          (V := Over.mk (stdSimplex.map α.unop ≫ σ)) v rfl)
        let m2 := P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ σ))
          (V := Over.mk σ) (stdSimplex.map α.unop) rfl)
        let m12 := P.map (Over.homMk (U := Over.mk ((v ≫ stdSimplex.map α.unop) ≫ σ))
          (V := Over.mk σ) (v ≫ stdSimplex.map α.unop) rfl)
        have hmor : m1.left ≫ m2.left = lp ≫ m12.left := by
          apply pullback.hom_ext <;> simp [m1, m2, m12, lp, P]
        have hcomp : e ≫ (m1 ≫ m2 ≫ f).left = (e ≫ lp) ≫ (m12 ≫ f).left := by
          change e ≫ (m1.left ≫ m2.left ≫ f.left) = (e ≫ lp) ≫ (m12.left ≫ f.left)
          refine (congrArg (e ≫ ·) (Category.assoc _ _ _).symm).trans ?_
          refine (congrArg (fun g ↦ e ≫ g ≫ f.left) hmor).trans ?_
          exact (Category.assoc _ _ _).symm.trans (congrArg (e ≫ ·) (Category.assoc _ _ _))
        exact hcomp.symm ▸ hv }

end SpectraIdempotentPrL

/-- Higher Algebra, Proposition 4.8.2.18 (September 2017, p. 722).

Let `Sp = spectrumObjects spaces.{u}` denote the ∞-category of spectra, and let `S ∈ Sp` denote
the sphere spectrum (the image of a final object of `spaces.{u}` under a left adjoint `Σ^∞_+` to
`Ω^∞ = ev_{S^0} : Sp ⟶ spaces.{u}`). Let `(Cat_∞^×, pCat, π)` be a Cartesian symmetric monoidal
structure on `largeCatInfinity.{u}` (Definition 2.4.1.1) and `Pr^L,⊗ ⊆ Cat_∞^×` be the symmetric
monoidal subcategory of `u`-presentable ∞-categories and separately colimit-preserving functors
(Notation 4.8.1.2, Proposition 4.8.1.15). Then:
1. There exists a 0-sphere `s0 ∈ pointedFiniteSpaces.{u}` and a sphere spectrum `sphere ∈ Sp`.
2. `(Sp, S)` is idempotent in `Pr^L`: for any unit `xS ≃ S`, any `xSp ≃ Sp`, and any binary tensor
   product `T` on `Pr^L`, there exists a morphism `e : xS ⟶ xSp` in `Pr^L` sending final objects to
   `sphere` which exhibits `xSp` as an idempotent object of `Pr^L`.
3. There exists an idempotent commutative algebra `A ∈ CAlg(Pr^L)` with underlying object equivalent
   to `Sp` whose unit map sends final objects to `sphere`; and for every such `A`, the forgetful
   functor `Mod_A(Pr^L) ⟶ Pr^L` is fully faithful, with essential image `Pr^St ⊆ Pr^L`, the full
   subcategory spanned by the stable presentable ∞-categories (Definition 1.1.1.9). -/
def spectraIdempotentPrL : Prop :=
  let inert {M N : FinitePointed.{u + 2}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 2} (Fin N.arity),
      ∃! x : Option (ULift.{u + 2} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u + 2}) (i : ULift.{u + 2} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u + 2}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u + 2} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isInfinityOperad (X : SSet.{u + 2}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 2}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u + 2}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u + 2}} (f : M ⟶ N) :
        Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u + 2}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u + 2}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u + 2} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u + 2}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u + 2}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let oneC : Prop := ∀ (M N : FinitePointed.{u + 2}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u + 2}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u + 2} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u + 2}) (z : ULift.{u + 2} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
  let inertEdge {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (e : (Δ[1] : SSet.{u + 2}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u + 2}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (q : Y ⟶ FinitePointed.nerve.{u + 2}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u + 2}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u + 2}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u + 2}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u + 2} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u + 2}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let CAlg {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2}) :
      (Fun (𝟙 FinitePointed.nerve.{u + 2}) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 FinitePointed.nerve.{u + 2}) p) fun F ↦
      isOperadMap (𝟙 FinitePointed.nerve.{u + 2}) p (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u + 2}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u + 2} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u + 2}) ⟶ S)
  let inc {X S : SSet.{u + 2}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u + 2}} (q : X ⟶ FinitePointed.nerve.{u + 2}) {N : FinitePointed.{u + 2}}
      (z : ULift.{u + 2} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      {M N : FinitePointed.{u + 2}} (f : M ⟶ N)
      (F : fiber p (ComposableArrows.mk₀ M) ⟶ fiber p (ComposableArrows.mk₀ N)) : Prop :=
    ∃ H : fiber p (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p _ ∧ ι₁ ≫ H = F ≫ inc p _ ∧
      H ≫ p = snd _ _ ≫ nerveEdge f ∧
      ∀ c : (fiber p (ComposableArrows.mk₀ M)) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isUnit {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (u : (fiber p one) _⦋0⦌) : Prop :=
    ∃ (x₀ : (fiber p (ComposableArrows.mk₀ (FinitePointed.obj 0))) _⦋0⦌)
      (d : Edge ((inc p _).app (op ⦋0⦌) x₀) ((inc p one).app (op ⦋0⦌) u)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)
  let isTensor2 {X : SSet.{u + 2}} (p : X ⟶ FinitePointed.nerve.{u + 2})
      (T : fiber p one ⊗ fiber p one ⟶ fiber p one) : Prop :=
    ∃ (F₀ F₁ H : fiber p (ComposableArrows.mk₀ (FinitePointed.obj 2)) ⟶ fiber p one),
      induced p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced p (β (FinitePointed.obj 2)) H ∧
      AreHomotopic (lift F₀ F₁ ≫ T) H
  -- Stable ∞-category (HA Definition 1.1.1.9)
  let Stable (C : SSet.{u + 1}) : Prop :=
    let corner (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : C _⦋0⦌ :=
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
    let FiberSequence (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (corner σ) ∧ IsPullbackSquare σ
    let CofiberSequence (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (corner σ) ∧ IsPushoutSquare σ
    IsPointed C ∧
    (∀ f : (Δ[1] : SSet.{u + 1}) ⟶ C,
      (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, IsZero C (corner σ) →
      (FiberSequence σ ↔ CofiberSequence σ)
  -- 0-sphere and sphere spectrum
  let Sp : SSet.{u + 1} := (spectrumObjects spaces.{u} : SSet.{u + 1})
  let IsZeroSphere (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
    ∃ (f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}))
      (pt : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌),
      pt.1 = SSet.yonedaEquiv onePointSpaceVertex.{u} ∧
      IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})) ∧
      Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) pt) ≅ HomotopyCategory.mk s0)
  let Ωinf (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Sp ⟶ spaces.{u} :=
    (spectrumObjects spaces.{u}).ι ≫ evalAtVertex s0 spaces.{u}
  let IsSphereSpectrum (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (sphere : Sp _⦋0⦌) : Prop :=
    ∃ L : spaces.{u} ⟶ Sp,
      IsQuasicategoryLeftAdjoint L (Ωinf s0) ∧
      ∀ pt : spaces.{u} _⦋0⦌, IsFinal spaces.{u} pt →
        Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) pt) ≅ HomotopyCategory.mk sphere)
  -- Cartesian structure on `Cat_∞` (HA Definition 2.4.1.1)
  let isCartesianStructure {CatX : SSet.{u + 2}} [CatX.Quasicategory]
      (pCat : CatX ⟶ FinitePointed.nerve.{u + 2}) (π : CatX ⟶ largeCatInfinity.{u}) : Prop :=
    isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u + 2}) pCat ∧
    (∀ (N : FinitePointed.{u + 2}) (z : ULift.{u + 2} (Fin N.arity) → CatX _⦋0⦌)
      (x : CatX _⦋0⦌) (e : ∀ i, Edge x (z i)), isSum pCat z x e →
      ∀ w : largeCatInfinity.{u} _⦋0⦌,
        HasSimplicialHomotopyInverse
          (Pi.lift fun i ↦ rightMappingSpacePostcompose w ((e i).map π))) ∧
    (∀ (N : FinitePointed.{u + 2}) (f : (Δ[1] : SSet.{u + 2}) ⟶ CatX),
      f ≫ pCat = nerveEdge (β N) → IsCocartesianEdge pCat f → IsEquivalenceEdge (f ≫ π)) ∧
    categoricalEquivalences (inc pCat one ≫ π)
  (∃ s0, IsZeroSphere s0 ∧ ∃ sphere, IsSphereSpectrum s0 sphere) ∧
  ∀ (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (sphere : Sp _⦋0⦌),
    IsZeroSphere s0 → IsSphereSpectrum s0 sphere →
    ∀ (CatX : SSet.{u + 2}) [CatX.Quasicategory]
      (pCat : CatX ⟶ FinitePointed.nerve.{u + 2}) (π : CatX ⟶ largeCatInfinity.{u}),
      isCartesianStructure pCat π →
      let isPrLObj (x : CatX _⦋0⦌) : Prop :=
        ∀ (N : FinitePointed.{u + 2}) (z : ULift.{u + 2} (Fin N.arity) → CatX _⦋0⦌)
          (e : ∀ i, Edge x (z i)), isSum pCat z x e →
            ∀ i, IsPresentableQuasicategory.{u, u + 1}
              (catInfinity.vertexEquiv (π.app (op ⦋0⦌) (z i))).1
      let isPrLEdge (f : (Δ[1] : SSet.{u + 2}) ⟶ CatX) : Prop :=
        ∀ (M N : FinitePointed.{u + 2}) (α : M ⟶ N), f ≫ pCat = nerveEdge α →
          let x : CatX _⦋0⦌ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
          let y : CatX _⦋0⦌ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
          ∀ (z : ULift.{u + 2} (Fin M.arity) → CatX _⦋0⦌) (ex : ∀ i, Edge x (z i))
            (w : ULift.{u + 2} (Fin N.arity) → CatX _⦋0⦌) (ey : ∀ j, Edge y (w j)),
            isSum pCat z x ex → isSum pCat w y ey →
            ∀ (j : ULift.{u + 2} (Fin N.arity)) (σ : (Δ[2] : SSet.{u + 2}) ⟶ CatX),
              stdSimplex.δ 2 ≫ σ = f →
              stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm (ey j).edge →
              let fj : (Δ[1] : SSet.{u + 2}) ⟶ CatX := stdSimplex.δ 1 ≫ σ
              ∀ (i₀ : ULift.{u + 2} (Fin M.arity)), α.toFun (some i₀) = some j →
                let exMap (i : ULift.{u + 2} (Fin M.arity)) : (Δ[1] : SSet.{u + 2}) ⟶ CatX :=
                  SSet.yonedaEquiv.symm (ex i).edge
                ∀ (s : (catInfinityEdgeTarget (exMap i₀ ≫ π)).1 ⟶
                    (catInfinityEdgeSource (fj ≫ π)).1)
                  (hs : ∀ i, catInfinityEdgeSource (fj ≫ π) = catInfinityEdgeSource (exMap i ≫ π)),
                  AreHomotopic
                    (s ≫ eqToHom (congrArg (·.1) (hs i₀)) ≫ catInfinityEdgeFunctor (exMap i₀ ≫ π))
                    (𝟙 _) →
                  (∀ i, i ≠ i₀ → ∃ c : (catInfinityEdgeTarget (exMap i ≫ π)).1 _⦋0⦌,
                    AreHomotopic
                      (s ≫ eqToHom (congrArg (·.1) (hs i)) ≫ catInfinityEdgeFunctor (exMap i ≫ π))
                      (SSet.const c)) →
                  PreservesSmallColimits.{u, u + 1}
                    (s ≫ catInfinityEdgeFunctor (fj ≫ π))
      let PrLOperad : CatX.Subcomplex :=
        { obj k := { σ |
            (∀ v : ⦋0⦌ ⟶ k.unop, isPrLObj (CatX.map v.op σ)) ∧
            (∀ e : ⦋1⦌ ⟶ k.unop, isPrLEdge (stdSimplex.map e ≫ SSet.yonedaEquiv.symm σ)) }
          map {k l} α σ hσ := by
            have hMap (d : SimplexCategory) (β : d ⟶ l.unop) :
                stdSimplex.map β ≫ SSet.yonedaEquiv.symm (CatX.map α σ) =
                  stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
              have hα : SSet.yonedaEquiv.symm (CatX.map α σ) =
                  stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
                rfl
              rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
            exact ⟨fun v ↦ by
              have hv := hσ.1 (v ≫ α.unop)
              change isPrLObj (CatX.map (α ≫ v.op) σ) at hv
              rw [CatX.map_comp] at hv
              exact hv,
              fun e ↦ hMap ⦋1⦌ e ▸ hσ.2 (e ≫ α.unop)⟩ }
      let pPrL : (PrLOperad : SSet.{u + 2}) ⟶ FinitePointed.nerve.{u + 2} := PrLOperad.ι ≫ pCat
      let PrL1 : SSet.{u + 2} := fiber pPrL one
      let catOf (x : PrL1 _⦋0⦌) : SSet.{u + 1} :=
        (catInfinity.vertexEquiv ((inc pPrL one ≫ PrLOperad.ι ≫ π).app (op ⦋0⦌) x)).1
      ∀ [hQ : (PrLOperad : SSet.{u + 2}).Quasicategory],
        isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u + 2}) pPrL →
        let isSpAlg (xS : PrL1 _⦋0⦌) (A : (CAlg pPrL : SSet.{u + 2}) _⦋0⦌) : Prop :=
          IsCocartesianEdge pPrL (nerveEdge (β (FinitePointed.obj 2)) ≫ map A.1) ∧
          ∃ (A₁ : PrL1 _⦋0⦌) (e : Edge xS A₁),
            (inc pPrL one).app (op ⦋0⦌) A₁ = (map A.1).app (op ⦋0⦌) one ∧
            (∃ (c₀ : Edge ((map A.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 0)))
                ((inc pPrL one).app (op ⦋0⦌) xS))
              (u₀ : Edge ((map A.1).app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 0)))
                ((inc pPrL one).app (op ⦋0⦌) A₁)),
              IsCocartesianEdge pPrL (SSet.yonedaEquiv.symm c₀.edge) ∧
              pPrL.app (op ⦋1⦌) c₀.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
              SSet.yonedaEquiv.symm u₀.edge = nerveEdge (β (FinitePointed.obj 0)) ≫ map A.1 ∧
              Nonempty (Edge.CompStruct c₀ (e.map (inc pPrL one)) u₀)) ∧
            let eCat : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
              SSet.yonedaEquiv.symm e.edge ≫ inc pPrL one ≫ PrLOperad.ι ≫ π
            ∃ hSp : (catInfinityEdgeTarget eCat).1 ⟶ Sp,
              categoricalEquivalences hSp ∧
              ∀ pt : (catInfinityEdgeSource eCat).1 _⦋0⦌, IsFinal _ pt →
                Nonempty (HomotopyCategory.mk ((catInfinityEdgeFunctor eCat ≫ hSp).app (op ⦋0⦌) pt) ≅
                  HomotopyCategory.mk sphere)
        ∀ (xS : PrL1 _⦋0⦌), isUnit pPrL xS →
          (∃ hS : catOf xS ⟶ spaces.{u}, categoricalEquivalences hS) →
          (∀ (xSp : PrL1 _⦋0⦌) (T : PrL1 ⊗ PrL1 ⟶ PrL1)
            (hSp : catOf xSp ⟶ Sp), categoricalEquivalences hSp → isTensor2 pPrL T →
            ∃ e : Edge xS xSp,
              let eCat : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
                SSet.yonedaEquiv.symm e.edge ≫ inc pPrL one ≫ PrLOperad.ι ≫ π
              (∃ hSp' : (catInfinityEdgeTarget eCat).1 ⟶ Sp,
                categoricalEquivalences hSp' ∧
                ∀ pt : (catInfinityEdgeSource eCat).1 _⦋0⦌, IsFinal _ pt →
                  Nonempty (HomotopyCategory.mk
                    ((catInfinityEdgeFunctor eCat ≫ hSp').app (op ⦋0⦌) pt) ≅
                    HomotopyCategory.mk sphere)) ∧
              IsEquivalenceEdge (lift (SSet.const xSp) (SSet.yonedaEquiv.symm e.edge) ≫ T) ∧
              IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const xSp) ≫ T)) ∧
          (∃ A : (CAlg pPrL : SSet.{u + 2}) _⦋0⦌, isSpAlg xS A) ∧
          ∀ A : (CAlg pPrL : SSet.{u + 2}) _⦋0⦌, isSpAlg xS A →
            let pM : (SpectraIdempotentPrL.ModA pPrL (map A.1) : SSet.{u + 2}) ⟶
                FinitePointed.nerve.{u + 2} :=
              (SpectraIdempotentPrL.ModA pPrL (map A.1)).ι ≫
                SpectraIdempotentPrL.modTildeProj pPrL
            let G : (SpectraIdempotentPrL.ModA pPrL (map A.1) : SSet.{u + 2}) ⟶
                (PrLOperad : SSet.{u + 2}) :=
              (SpectraIdempotentPrL.ModA pPrL (map A.1)).ι ≫
                SpectraIdempotentPrL.modTildeForget pPrL
            let G1 : fiber pM one ⟶ PrL1 :=
              pullback.lift (inc pM one ≫ G) (pullback.snd pM _) (by
                have hGp : G ≫ pPrL = pM := by
                  change (SpectraIdempotentPrL.ModA pPrL (map A.1)).ι ≫
                      SpectraIdempotentPrL.modTildeForget pPrL ≫ pPrL =
                    (SpectraIdempotentPrL.ModA pPrL (map A.1)).ι ≫
                      SpectraIdempotentPrL.modTildeProj pPrL
                  rw [SpectraIdempotentPrL.modTildeForget_comp]
                rw [Category.assoc, hGp, pullback.condition])
            SimplicialMap.IsFullyFaithful G1 ∧
            ∀ D : PrL1 _⦋0⦌,
              (∃ M : (fiber pM one) _⦋0⦌,
                Nonempty (HomotopyCategory.mk (G1.app (op ⦋0⦌) M) ≅ HomotopyCategory.mk D)) ↔
                Stable (catOf D)

end HASpec
