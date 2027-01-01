module

public import HASpec.Ch04.S05.S01.I001
import HigherAlgebra.Module.CommSourceFibration
import HigherAlgebra.Module.ModuleGeneralizedOperad
import HigherAlgebra.Operad.Generalized.SectionRestriction
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import all HigherAlgebra.Operad.Generalized.PullbackFibers
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

public section

open CategoryTheory HigherAlgebra MonoidalCategory Opposite SSet
open HASpec.Ch04S05S01
open scoped Simplicial

universe u

namespace HABook

private abbrev zeroPoint : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)

/-- Over the nullary object every arrow in a chain is null (HA 3.3.3.15). -/
private def nullChain {n : SimplexCategoryᵒᵖ} (s : kComm.{u}.obj n)
    (h : ∀ i, (s.obj i).arrow.left.arity = 0) : k0Comm.{u}.obj n where
  obj i := ⟨(s.obj i).arrow, by
    intro x
    cases x with
    | none => exact (s.obj i).arrow.hom.map_point
    | some a => exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq a.down.isLt (h i)))⟩
  map f := s.map f
  map_id i := s.map_id i
  map_comp f g := s.map_comp f g

private def includeShape {X : SSet.{u}} (b : X ⟶ FinitePointed.nerve.{u}) :
    strictPullback b k0CommE0 ⟶ strictPullback b kCommE0 :=
  strictPullbackLift (strictPullbackFst b k0CommE0)
    (strictPullbackSnd b k0CommE0 ≫ k0CommIncl) (by ext n x; exact x.2)

private def nullShape {X : SSet.{u}} {b : X ⟶ FinitePointed.nerve.{u}}
    (hb : b = SSet.const zeroPoint) :
    strictPullback b kCommE0 ⟶ strictPullback b k0CommE0 where
  app n := TypeCat.ofHom fun x ↦
    ⟨(x.1.1, nullChain x.1.2 fun i ↦ by
      have e := x.2.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hb n) x.1.1)
      exact congrArg (fun z : FinitePointed.nerve.{u}.obj n ↦ (z.obj i).arity) e), x.2⟩
  naturality _ _ _ := rfl

private theorem shapeIso {X : SSet.{u}} {b : X ⟶ FinitePointed.nerve.{u}}
    (hb : b = SSet.const zeroPoint) : IsIso (includeShape b) :=
  ⟨nullShape hb, by ext n x <;> rfl, by ext n x <;> rfl⟩

private abbrev restrictRaw {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    strictPushforward kCommE0 kCommE1 p ⟶ strictPushforward k0CommE0 k0CommE1 p :=
  strictPushforwardPrecomp k0CommIncl.{u} rfl rfl p

private theorem reflectInert {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {n : SimplexCategoryᵒᵖ} (s : PushforwardSimplex kCommE0 kCommE1 p n)
    (hb : s.base = SSet.const zeroPoint)
    (hs : (restrictRaw p).app n s ∈ (pAlgOperad p).obj n) :
    s ∈ (modTildeOperad p).obj n := by
  dsimp only [modTildeOperad]
  rw [HigherToposTheory.mem_fullSubcategory_obj]
  intro v e he
  have hv := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 hs v
  let b := SSet.stdSimplex.map v ≫ s.base
  let f := strictPullbackMapLeft (SSet.stdSimplex.map v) s.base kCommE0 ≫ s.fiber
  have hz : b = SSet.const zeroPoint := by unfold b; rw [hb]; rfl
  have hiShape : IsIso (includeShape b) := shapeIso hz
  change (Δ[1] : SSet.{u}) ⟶ strictPullback b kCommE0 at e
  have eq : (e ≫ inv (includeShape b)) ≫ includeShape b = e := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hi : isInertKCommEdge ((e ≫ inv (includeShape b)) ≫ includeShape b ≫
      strictPullbackSnd b kCommE0) := by
    rw [← Category.assoc, eq]
    exact he
  have h : isInertEdge p ((e ≫ inv (includeShape b)) ≫ includeShape b ≫ f) :=
    hv (show (Δ[1] : SSet.{u}) ⟶ strictPullback b k0CommE0 from
      e ≫ inv (includeShape b)) hi
  rw [← Category.assoc, eq] at h
  exact h

private theorem uniqueExtension {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    {n : SimplexCategoryᵒᵖ} (y : (pAlgOperad p : SSet.{u}).obj n)
    (hy : y.1.base = SSet.const zeroPoint) :
    ∃! x : (modTildeOperad p : SSet.{u}).obj n, (modTildeToPAlg p).app n x = y := by
  let b := y.1.base
  have := shapeIso hy
  let s : PushforwardSimplex kCommE0 kCommE1 p n :=
    ⟨b, inv (includeShape b) ≫ y.1.fiber, by
      apply (cancel_epi (includeShape b)).mp
      rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, y.1.comm]
      rfl⟩
  have hr : (restrictRaw p).app n s = y.1 := by
    refine PushforwardSimplex.ext rfl ?_
    intro k z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id_assoc (includeShape b) y.1.fiber) k) z
  refine ⟨⟨s, reflectInert s hy (by rw [hr]; exact y.2)⟩, Subtype.ext hr, ?_⟩
  intro x hx
  have h : (restrictRaw p).app n x.1 = (restrictRaw p).app n s :=
    (congrArg Subtype.val hx).trans hr.symm
  apply Subtype.ext
  have hb : x.1.base = s.base :=
    congrArg (fun d : PushforwardSimplex k0CommE0 k0CommE1 p n ↦ d.base) h
  apply PushforwardSimplex.ext hb
  intro k z
  have := shapeIso (hb.trans hy)
  obtain ⟨w, rfl⟩ := ((isIso_iff_bijective ((includeShape x.1.base).app k)).mp
    inferInstance).2 z
  exact (show ∀ (a d : PushforwardSimplex k0CommE0 k0CommE1 p n) (e : a = d)
      (t : (strictPullback a.base k0CommE0).obj k),
      a.fiber.app k t = d.fiber.app k ⟨t.1, by rw [← e]; exact t.2⟩ from
    fun a d e t ↦ by subst d; rfl) _ _ h w

/-- HA 4.5.1.1, zero-fiber comparison of Remark 3.3.3.15 after the pullback
of Definition 3.3.3.8. The comparison only needs the underlying map to Fin∗. -/
private theorem commModulesZeroFiberToCAlg_isIso {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    IsIso (strictPullbackFst (commModulesOperadToFinStar p)
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ≫ commModulesOperadToCAlg p) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro n
  rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
  intro a
  let z := (stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) : _ ⟶ (Δ[0] : SSet.{u}))
  let t := (SSet.const zeroPoint).app n (SSet.yonedaEquiv z)
  let y := (finStarProdCAlgToPAlg p).app n (t, a)
  have hy : y.1.base = SSet.const zeroPoint := by
    change SSet.yonedaEquiv.symm t = _
    rfl
  obtain ⟨x, hx, hu⟩ := uniqueExtension p y hy
  refine ⟨⟨(⟨(x, (t, a)), hx⟩, SSet.yonedaEquiv z), rfl⟩, rfl, ?_⟩
  rintro ⟨⟨⟨⟨w, ⟨b, a'⟩⟩, hw⟩, d⟩, hd⟩ ha
  have ed : d = SSet.yonedaEquiv z := SSet.yonedaEquiv.symm.injective
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  subst d
  change b = t at hd
  change a' = a at ha
  subst b a'
  have ew := hu w hw
  subst w
  rfl

noncomputable section

open Limits HigherToposTheory HigherAlgebra.Module
open HigherAlgebra.Module.OperadicModuleTildeAlgebras

private abbrev commBase := FinitePointed.nerve.{u}
private abbrev r : commBase.{u} ⟶ commBase.{u} := 𝟙 _

private def toOrdinary : SemiInertFinStar.{u} ⥤ commSemiInertArrows.{u}.FullSubcategory where
  obj a := ⟨a.arrow, a.semiInert⟩
  map f := ObjectProperty.homMk f

private def fromOrdinary : commSemiInertArrows.{u}.FullSubcategory ⥤ SemiInertFinStar.{u} where
  obj a := ⟨a.obj, a.property⟩
  map f := f.hom

private def kCommChart : kComm.{u} ≅ (KO r.{u} : SSet.{u}) :=
  (show kComm.{u} ≅ nerve commSemiInertArrows.{u}.FullSubcategory from
    { hom := nerveMap toOrdinary
      inv := nerveMap fromOrdinary
      hom_inv_id := rfl
      inv_hom_id := rfl }) ≪≫ commSemiInertArrowIso

private theorem kCommChart_source : kCommChart.{u}.hom ≫ e₀ r = kCommE0 := by
  rw [kCommChart, Iso.trans_hom, Category.assoc, commSemiInertArrowIso_hom_e₀]
  rfl

private theorem kCommChart_target : kCommChart.{u}.hom ≫ e₁ r = kCommE1 := by
  rw [kCommChart, Iso.trans_hom, Category.assoc, commSemiInertArrowIso_hom_e₁]
  rfl

private theorem kCommChart_vertex (a : SemiInertFinStar.{u}) :
    (functionSpaceVertexEquiv Δ[1] commBase.{u}).symm
      (kCommChart.hom.app (op ⦋0⦌) (nerveVertex a)).val = nerveEdge a.arrow.hom := by
  have h : (nerveMap toOrdinary).app (op ⦋0⦌) (nerveVertex a) =
      nerveVertex (toOrdinary.obj a) := ComposableArrows.ext₀ rfl
  change (functionSpaceVertexEquiv Δ[1] commBase.{u}).symm (commSemiInertArrowIso.hom.app
    (op ⦋0⦌) ((nerveMap toOrdinary).app (op ⦋0⦌) (nerveVertex a))).val = _
  rw [h, commSemiInertArrowIso_vertex]
  rfl

private theorem isNullEdge_id_iff {X Y : FinitePointed.{u}} (f : X ⟶ Y) :
    IsNullEdge r (nerveEdge f) ↔ isNullFinStar f := by
  constructor
  · rintro ⟨U, V, g, hg, hn⟩
    have h : Arrow.mk f = Arrow.mk g :=
      congrArg ComposableArrows.arrowEquiv (SSet.yonedaEquiv.symm.injective
        ((Category.comp_id _).symm.trans hg))
    cases h
    exact hn
  · exact fun h => ⟨X, Y, f, Category.comp_id _, h⟩

private abbrev nullProperty : ObjectProperty (KO r.{u} : SSet.{u}).HomotopyCategory :=
  fun v => IsNullEdge r ((functionSpaceVertexEquiv Δ[1] commBase).symm (HomotopyCategory.objEquiv v).val)

private def k0CommChartHom : k0Comm.{u} ⟶ (nullArrows r.{u} : SSet.{u}) :=
  Subcomplex.lift (k0CommIncl ≫ kCommChart.hom)
    (range_le_fullSubcategory_of_vertices nullProperty _ fun x => by
      let a : NullFinStar := x.obj 0
      have hx : k0CommIncl.app (op ⦋0⦌) x = nerveVertex (nullToSemiInertFinStar.obj a) :=
        ComposableArrows.ext₀ rfl
      change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] commBase).symm
        (kCommChart.hom.app (op ⦋0⦌) (k0CommIncl.app (op ⦋0⦌) x)).val)
      rw [hx, kCommChart_vertex]
      exact (isNullEdge_id_iff _).2 a.null)

private theorem k0CommChartHom_ι :
    k0CommChartHom.{u} ≫ (nullArrows r.{u}).ι = k0CommIncl ≫ kCommChart.hom :=
  Subcomplex.lift_ι _ _

attribute [local irreducible] kCommChart

private theorem null_ordinary_vertices {n : SimplexCategoryᵒᵖ}
    (x : (nullArrows r.{u} : SSet.{u}).obj n) (i : Fin (n.unop.len + 1)) :
    isNullFinStar (((kCommChart.inv.app n x.val).obj i).arrow.hom) := by
  let v := SimplexCategory.const ⦋0⦌ n.unop i
  let y : kComm.{u}.obj n := kCommChart.inv.app n x.val
  have h : kCommChart.hom.app n y = x.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app kCommChart.inv_hom_id n) x.val
  have hy : kComm.map v.op y = nerveVertex (y.obj i) := ComposableArrows.ext₀ rfl
  have he : kCommChart.hom.app (op ⦋0⦌) (nerveVertex (y.obj i)) =
      (KO r.{u} : SSet.{u}).map v.op x.val :=
    (congrArg (kCommChart.hom.app (op ⦋0⦌)) hy.symm).trans
      ((NatTrans.naturality_apply kCommChart.hom v.op y).trans
        (congrArg ((KO r.{u} : SSet.{u}).map v.op) h))
  have hv := (mem_fullSubcategory_obj nullProperty x.val).1 x.property v
  change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] commBase).symm
    (((KO r : SSet.{u}).map v.op x.val).val)) at hv
  rw [← he, kCommChart_vertex] at hv
  exact (isNullEdge_id_iff _).1 hv

private def nullChainOfVertices {n : SimplexCategoryᵒᵖ} (x : kComm.{u}.obj n)
    (hx : ∀ i, isNullFinStar (x.obj i).arrow.hom) : k0Comm.{u}.obj n where
  obj i := ⟨(x.obj i).arrow, hx i⟩
  map f := x.map f
  map_id i := x.map_id i
  map_comp f g := x.map_comp f g

private theorem nullChainOfVertices_incl {n : SimplexCategoryᵒᵖ}
    (x : k0Comm.{u}.obj n) :
    nullChainOfVertices (k0CommIncl.app n x) (fun i => (x.obj i).null) = x := by
  cases x
  rfl

private theorem nullIncl_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (k0CommIncl.{u}.app n) := by
  intro x y h
  have key {a b : kComm.{u}.obj n}
      (ha : ∀ i, isNullFinStar (a.obj i).arrow.hom)
      (hb : ∀ i, isNullFinStar (b.obj i).arrow.hom) (e : a = b) :
      nullChainOfVertices a ha = nullChainOfVertices b hb := by
    cases e
    rfl
  exact (nullChainOfVertices_incl x).symm.trans
    ((key (fun i => (x.obj i).null) (fun i => (y.obj i).null) h).trans (nullChainOfVertices_incl y))

private def k0CommChartInv : (nullArrows r.{u} : SSet.{u}) ⟶ k0Comm.{u} where
  app n := TypeCat.ofHom fun x =>
    nullChainOfVertices (kCommChart.inv.app n x.val) (null_ordinary_vertices x)
  naturality n m v := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nullIncl_app_injective m
    exact NatTrans.naturality_apply kCommChart.inv v x.val

private theorem k0CommChartInv_incl :
    k0CommChartInv.{u} ≫ k0CommIncl = (nullArrows r.{u}).ι ≫ kCommChart.inv := by
  ext n x
  rfl

private def k0CommChart : k0Comm.{u} ≅ (nullArrows r.{u} : SSet.{u}) where
  hom := k0CommChartHom
  inv := k0CommChartInv
  hom_inv_id := by
    have key : (k0CommChartHom ≫ k0CommChartInv) ≫ k0CommIncl.{u} = k0CommIncl := by
      rw [Category.assoc, k0CommChartInv_incl, ← Category.assoc, k0CommChartHom_ι,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext n x
    exact nullIncl_app_injective n
      (ConcreteCategory.congr_hom (NatTrans.congr_app key n) x)
  inv_hom_id := by
    apply (cancel_mono (nullArrows r.{u}).ι).1
    rw [Category.assoc, k0CommChartHom_ι, ← Category.assoc, k0CommChartInv_incl,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem k0CommChart_source : k0CommChart.{u}.hom ≫ ((nullArrows r).ι ≫ e₀ r) = k0CommE0 := by
  change k0CommChartHom ≫ _ = _
  rw [← Category.assoc, k0CommChartHom_ι, Category.assoc, kCommChart_source]

private theorem k0CommChart_target : k0CommChart.{u}.hom ≫ ((nullArrows r).ι ≫ e₁ r) = k0CommE1 := by
  change k0CommChartHom ≫ _ = _
  rw [← Category.assoc, k0CommChartHom_ι, Category.assoc, kCommChart_target]


private theorem strictPullback_isPullback {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    IsPullback (strictPullbackFst f g) (strictPullbackSnd f g) f g := by
  apply IsPullback.mk' (by ext n x; exact x.2)
  · intro T a b h₀ h₁
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  · intro T a b h
    exact ⟨strictPullbackLift a b h, rfl, rfl⟩

private theorem strictPullback_hom_ext {A B S X : SSet.{u}} {f : A ⟶ S} {g : B ⟶ S}
    {a b : X ⟶ strictPullback f g}
    (h₀ : a ≫ strictPullbackFst f g = b ≫ strictPullbackFst f g)
    (h₁ : a ≫ strictPullbackSnd f g = b ≫ strictPullbackSnd f g) : a = b :=
  (strictPullback_isPullback f g).hom_ext h₀ h₁

private def strictEval {K O C : SSet.{u}} (a₀ a₁ : K ⟶ O) (p : C ⟶ O) :
    strictPullback (strictPushforwardProj a₀ a₁ p) a₀ ⟶ C where
  app n := TypeCat.ofHom fun x =>
    x.1.1.fiber.app n ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), x.1.2), x.2⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    change x.1.1.fiber.app m ⟨((SSet.stdSimplex.map f.unop).app m
      (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)), K.map f x.1.2), _⟩ =
      C.map f (x.1.1.fiber.app n ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), x.1.2), x.2⟩)
    rw [← NatTrans.naturality_apply]
    apply congrArg (x.1.1.fiber.app m)
    apply Subtype.ext
    apply Prod.ext
    · change SSet.stdSimplex.objEquiv.symm (𝟙 m.unop ≫ f.unop) =
        SSet.stdSimplex.objEquiv.symm (f.unop ≫ 𝟙 n.unop)
      rw [Category.id_comp, Category.comp_id]
    · rfl

private theorem strictEval_over {K O C : SSet.{u}} (a₀ a₁ : K ⟶ O) (p : C ⟶ O) :
    strictEval a₀ a₁ p ≫ p = strictPullbackSnd _ _ ≫ a₁ := by
  ext n x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app x.1.1.comm n)
    ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), x.1.2), x.2⟩

private def strictTranspose {Y K O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {p : C ⟶ O}
    {f : Y ⟶ O} (F : strictPullback f a₀ ⟶ C) (hF : F ≫ p = strictPullbackSnd f a₀ ≫ a₁) :
    Y ⟶ strictPushforward a₀ a₁ p where
  app n := TypeCat.ofHom fun y =>
    { base := SSet.yonedaEquiv.symm y ≫ f
      fiber := strictPullbackMapLeft (SSet.yonedaEquiv.symm y) f a₀ ≫ F
      comm := by rw [Category.assoc, hF]; rfl }
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro y
    refine PushforwardSimplex.ext (by
      change SSet.yonedaEquiv.symm (Y.map g y) ≫ f =
        SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm y ≫ f
      rw [SSet.yonedaEquiv_symm_naturality_left_assoc]; rfl) ?_
    intro k x
    change F.app k ⟨((SSet.yonedaEquiv.symm (Y.map g y)).app k x.1.1, x.1.2), _⟩ =
      F.app k ⟨((SSet.yonedaEquiv.symm y).app k ((SSet.stdSimplex.map g.unop).app k x.1.1), x.1.2), _⟩
    apply congrArg (F.app k)
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.yonedaEquiv_symm_naturality_left g.unop y).symm k) x.1.1
    · rfl

private theorem strictTranspose_over {Y K O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {p : C ⟶ O}
    {f : Y ⟶ O} (F : strictPullback f a₀ ⟶ C) (hF : F ≫ p = strictPullbackSnd f a₀ ≫ a₁) :
    strictTranspose F hF ≫ strictPushforwardProj a₀ a₁ p = f := by
  ext n y
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ f) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private def pushforwardEval {K O C : SSet.{u}} (a₀ a₁ : K ⟶ O) (p : C ⟶ O) :
    pullback (strictPushforwardProj a₀ a₁ p) a₀ ⟶ C :=
  (strictPullback_isPullback _ _).isoPullback.inv ≫ strictEval a₀ a₁ p

private theorem pushforwardEval_over {K O C : SSet.{u}} (a₀ a₁ : K ⟶ O) (p : C ⟶ O) :
    pushforwardEval a₀ a₁ p ≫ p = pullback.snd _ _ ≫ a₁ := by
  rw [pushforwardEval, Category.assoc, strictEval_over, ← Category.assoc,
    IsPullback.isoPullback_inv_snd]

private theorem fiber_value_congr {K O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {p : C ⟶ O}
    {n k : SimplexCategoryᵒᵖ} {s t : PushforwardSimplex a₀ a₁ p n} (h : s = t)
    {x : (strictPullback s.base a₀).obj k} {y : (strictPullback t.base a₀).obj k}
    (hxy : x.val = y.val) : s.fiber.app k x = t.fiber.app k y := by
  subst t
  rw [show x = y from Subtype.ext hxy]

private theorem fiber_value_naturality {Y K O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {p : C ⟶ O}
    (g : Y ⟶ strictPushforward a₀ a₁ p) {n k : SimplexCategoryᵒᵖ} (y : Y.obj n)
    (x : (strictPullback (g.app n y).base a₀).obj k)
    (z : (strictPullback (g.app k (Y.map (SSet.stdSimplex.objEquiv x.val.1).op y)).base a₀).obj k)
    (hz : z.val = (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), x.val.2)) :
    (g.app k (Y.map (SSet.stdSimplex.objEquiv x.val.1).op y)).fiber.app k z =
      (g.app n y).fiber.app k x := by
  let t := SSet.stdSimplex.objEquiv x.val.1
  have h : g.app k (Y.map t.op y) = (strictPushforward a₀ a₁ p).map t.op (g.app n y) :=
    NatTrans.naturality_apply g t.op y
  let z' : (strictPullback ((strictPushforward a₀ a₁ p).map t.op (g.app n y)).base a₀).obj k :=
    ⟨z.val, (congrArg (fun w : PushforwardSimplex a₀ a₁ p k => w.base.app k z.val.1)
      h).symm.trans z.2⟩
  refine (fiber_value_congr h (x := z) (y := z') rfl).trans ?_
  change (g.app n y).fiber.app k ⟨((SSet.stdSimplex.map t).app k z'.val.1, z'.val.2), _⟩ = _
  apply congrArg ((g.app n y).fiber.app k)
  apply Subtype.ext
  apply Prod.ext
  · change (SSet.stdSimplex.map t).app k z.val.1 = x.val.1
    rw [congrArg Prod.fst hz]
    change SSet.stdSimplex.objEquiv.symm (𝟙 k.unop ≫ t) = x.val.1
    rw [Category.id_comp]
    exact Equiv.symm_apply_apply _ _
  · change z.val.2 = x.val.2
    exact congrArg Prod.snd hz

private theorem strictPushforward_isPushforward {K O C : SSet.{u}} (a₀ a₁ : K ⟶ O)
    (p : C ⟶ O) :
    IsPushforward K a₀ a₁ p (strictPushforward a₀ a₁ p) (strictPushforwardProj a₀ a₁ p)
      (pushforwardEval a₀ a₁ p) (pushforwardEval_over a₀ a₁ p) := by
  intro Y f
  let π := strictPushforwardProj a₀ a₁ p
  let i := (strictPullback_isPullback f a₀).isoPullback
  have compare (g : Y ⟶ strictPushforward a₀ a₁ p) (hg : g ≫ π = f) :
      i.hom ≫ pullback.map f a₀ π a₀ g (𝟙 _) (𝟙 _) (by simpa using hg.symm) (by simp) ≫
        pushforwardEval a₀ a₁ p =
      strictPullbackLift (strictPullbackFst f a₀ ≫ g) (strictPullbackSnd f a₀)
        (by rw [Category.assoc, hg]; ext n x; exact x.2) ≫ strictEval a₀ a₁ p := by
    dsimp only [pushforwardEval]
    rw [← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ strictEval a₀ a₁ p)
    apply strictPullback_hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst,
        pullback.map, pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst]
      rfl
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd,
        pullback.map, pullback.lift_snd, Category.comp_id, IsPullback.isoPullback_hom_snd]
      rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ eq
    apply Subtype.ext
    have eq' := congrArg (i.hom ≫ ·) (congrArg Subtype.val eq)
    rw [compare g hg, compare g' hg'] at eq'
    ext n y
    have hb : (g.app n y).base = (g'.app n y).base := by
      apply SSet.yonedaEquiv.injective
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg n) y).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg' n) y).symm
    refine PushforwardSimplex.ext hb fun k x => ?_
    let t := SSet.stdSimplex.objEquiv x.1.1
    let z : (strictPullback f a₀).obj k := ⟨(Y.map t.op y, x.1.2), by
      change f.app k (Y.map t.op y) = a₀.app k x.1.2
      have h : f.app n y = SSet.yonedaEquiv (g.app n y).base :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg n) y).symm
      calc
        _ = O.map t.op (f.app n y) := NatTrans.naturality_apply f t.op y
        _ = O.map t.op (SSet.yonedaEquiv (g.app n y).base) := congrArg (O.map t.op) h
        _ = (g.app n y).base.app k x.val.1 := by
          have he := SSet.yonedaEquiv_symm_app_objEquiv_symm
            (SSet.yonedaEquiv (g.app n y).base) t
          rw [Equiv.symm_apply_apply] at he
          exact he.symm.trans (congrArg ((g.app n y).base.app k) (Equiv.symm_apply_apply _ _))
        _ = _ := x.2⟩
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app eq' k) z
    change (g.app k (Y.map t.op y)).fiber.app k _ =
      (g'.app k (Y.map t.op y)).fiber.app k _ at q
    exact (fiber_value_naturality g y x _ rfl).symm.trans
      (q.trans (fiber_value_naturality g' y ⟨x.val, by rw [← hb]; exact x.2⟩ _ rfl))
  · rintro ⟨F, hF⟩
    have hF' : (i.hom ≫ F) ≫ p = strictPullbackSnd f a₀ ≫ a₁ := by
      rw [Category.assoc, hF, ← Category.assoc, IsPullback.isoPullback_hom_snd]
    refine ⟨⟨strictTranspose (i.hom ≫ F) hF', strictTranspose_over _ _⟩, ?_⟩
    apply Subtype.ext
    apply (cancel_epi i.hom).1
    rw [compare (strictTranspose (i.hom ≫ F) hF') (strictTranspose_over _ _)]
    ext n x
    change (i.hom ≫ F).app n ⟨((SSet.yonedaEquiv.symm x.1.1).app n
      (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)), x.1.2), _⟩ = _
    apply congrArg ((i.hom ≫ F).app n)
    apply Subtype.ext
    apply Prod.ext
    · change (SSet.yonedaEquiv.symm x.val.1).app n (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)) =
          x.val.1
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans
        (by change Y.map (𝟙 n) x.val.1 = _; simp)
    · rfl


private def chartPullback {Y K L O : SSet.{u}} (f : Y ⟶ O) {a₀ : K ⟶ O} {b₀ : L ⟶ O}
    (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀) : pullback f a₀ ≅ pullback f b₀ where
  hom := pullback.lift (pullback.fst f a₀) (pullback.snd f a₀ ≫ i.hom) (by
    rw [Category.assoc, h₀, pullback.condition])
  inv := pullback.lift (pullback.fst f b₀) (pullback.snd f b₀ ≫ i.inv) (by
    rw [Category.assoc, ← h₀, Iso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

private theorem chartPullback_inv_snd {Y K L O : SSet.{u}} (f : Y ⟶ O)
    {a₀ : K ⟶ O} {b₀ : L ⟶ O} (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀) :
    (chartPullback f i h₀).inv ≫ pullback.snd f a₀ = pullback.snd f b₀ ≫ i.inv :=
  pullback.lift_snd _ _ _

private def chartEval {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O} (p : C ⟶ O)
    (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀) :
    pullback (strictPushforwardProj a₀ a₁ p) b₀ ⟶ C :=
  (chartPullback _ i h₀).inv ≫ pushforwardEval a₀ a₁ p

private theorem chartEval_over {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ b₁ : L ⟶ O}
    (p : C ⟶ O) (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀) (h₁ : i.hom ≫ b₁ = a₁) :
    chartEval (a₁ := a₁) p i h₀ ≫ p = pullback.snd _ b₀ ≫ b₁ := by
  rw [chartEval, Category.assoc, pushforwardEval_over, ← Category.assoc, chartPullback_inv_snd,
    Category.assoc, ← h₁, Iso.inv_hom_id_assoc]

private theorem chartPushforward {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ b₁ : L ⟶ O}
    (p : C ⟶ O) (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀) (h₁ : i.hom ≫ b₁ = a₁) :
    IsPushforward L b₀ b₁ p (strictPushforward a₀ a₁ p) (strictPushforwardProj a₀ a₁ p)
      (chartEval p i h₀) (chartEval_over p i h₀ h₁) := by
  intro Y f
  let π := strictPushforwardProj a₀ a₁ p
  let equiv :
      { F : pullback f a₀ ⟶ C // F ≫ p = pullback.snd f a₀ ≫ a₁ } ≃
        { F : pullback f b₀ ⟶ C // F ≫ p = pullback.snd f b₀ ≫ b₁ } :=
    { toFun := fun F => ⟨(chartPullback f i h₀).inv ≫ F.val, by
        rw [Category.assoc, F.property, ← Category.assoc, chartPullback_inv_snd,
          Category.assoc, ← h₁, Iso.inv_hom_id_assoc]⟩
      invFun := fun F => ⟨(chartPullback f i h₀).hom ≫ F.val, by
        rw [Category.assoc, F.property, ← Category.assoc]
        change (pullback.lift _ (pullback.snd f a₀ ≫ i.hom) _ ≫ pullback.snd f b₀) ≫ b₁ = _
        rw [pullback.lift_snd, Category.assoc, h₁]⟩
      left_inv := fun F => Subtype.ext (by simp)
      right_inv := fun F => Subtype.ext (by simp) }
  have h := equiv.bijective.comp ((strictPushforward_isPushforward a₀ a₁ p) Y f)
  convert h using 1
  funext g
  apply Subtype.ext
  change pullback.map f b₀ π b₀ g.val (𝟙 _) (𝟙 _) _ _ ≫ chartEval p i h₀ =
    (chartPullback f i h₀).inv ≫
      pullback.map f a₀ π a₀ g.val (𝟙 _) (𝟙 _) _ _ ≫ pushforwardEval a₀ a₁ p
  rw [chartEval, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, chartPullback, pullback.lift_fst]
    rw [pullback.map, pullback.lift_fst, pullback.map, pullback.lift_fst, ← Category.assoc,
      pullback.lift_fst]
  · simp only [Category.assoc, chartPullback, pullback.lift_snd]
    rw [← Category.assoc (pullback.map f b₀ π b₀ _ _ _ _ _) _ i.inv,
      pullback.map, pullback.lift_snd, Category.comp_id, pullback.map, pullback.lift_snd,
      Category.comp_id, pullback.lift_snd]

variable {C : SSet.{u}}
private abbrev modProjection (p : C ⟶ FinitePointed.nerve.{u}) :=
  strictPushforwardProj kCommE0 kCommE1 p

private abbrev algProjection (p : C ⟶ FinitePointed.nerve.{u}) :=
  strictPushforwardProj k0CommE0 k0CommE1 p

private abbrev evalMod (p : C ⟶ FinitePointed.nerve.{u}) :=
  chartEval (a₁ := kCommE1) p kCommChart kCommChart_source

private abbrev evalAlg (p : C ⟶ FinitePointed.nerve.{u}) :=
  chartEval (a₁ := k0CommE1) p k0CommChart k0CommChart_source

private theorem evalMod_over (p : C ⟶ FinitePointed.nerve.{u}) :
    evalMod p ≫ p = pullback.snd (modProjection p) (e₀ r) ≫ e₁ r :=
  chartEval_over p _ _ kCommChart_target

private theorem evalAlg_over (p : C ⟶ FinitePointed.nerve.{u}) :
    evalAlg p ≫ p = pullback.snd (algProjection p) ((nullArrows r).ι ≫ e₀ r) ≫
      (nullArrows r).ι ≫ e₁ r :=
  chartEval_over p _ _ k0CommChart_target

private theorem strictCommMod_isPushforward (p : C ⟶ FinitePointed.nerve.{u}) :
    IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) p (strictPushforward kCommE0 kCommE1 p)
      (modProjection p) (evalMod p) (evalMod_over p) :=
  chartPushforward p _ _ kCommChart_target

private theorem strictCommAlg_isPushforward (p : C ⟶ FinitePointed.nerve.{u}) :
    IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r) ((nullArrows r).ι ≫ e₁ r)
      p (strictPushforward k0CommE0 k0CommE1 p) (algProjection p) (evalAlg p) (evalAlg_over p) :=
  chartPushforward p _ _ k0CommChart_target


open MonoidalClosed
open HigherAlgebra.Operad HigherAlgebra.Quasicategory HASpec.Ch04S05S01
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence isCategoricalEquivalence_iff_categoricalEquivalences)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareLeftEdge squareRightEdge squareBottomEdge)

private theorem inertSquare_iff {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N') :
    isInertDecompSquare f g h k ↔ FinitePointed.IsInertPushoutSquare f g h k := by
  constructor <;> rintro ⟨hw, hf, hg, hh, hk, H⟩
  · exact ⟨hw, hf, hg, hh, hk, fun x => ⟨(H x).1.symm, fun hf hg => (H x).2 hg hf⟩⟩
  · exact ⟨hw, hf, hg, hh, hk, fun x => ⟨(H x).1.symm, fun hg hf => (H x).2 hf hg⟩⟩

private theorem finStarSquare_sides {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N') (hw : f ≫ h = g ≫ k) :
    IsSquareOf f g h k (finStarSquare f g h k hw) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective <;>
    exact ComposableArrows.ext₁ rfl rfl rfl

private abbrev corner := (Λ[2, 2] : SSet.{u})
private abbrev cone := simplicialLeftCone corner.{u}
private abbrev square := (Δ[1] : SSet.{u}) ⊗ Δ[1]

private abbrev coneSquare : cone.{u} ≅ square.{u} := horn22LeftConeIsoSquare
private abbrev cornerInCone : corner.{u} ⟶ cone.{u} :=
  LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) corner

private theorem coCartMapsIso {X S A B : SSet.{u}} (p : X ⟶ S)
    {a : A ⟶ S} {b : B ⟶ S} (e : A ≅ B) (he : e.hom ≫ b = a) :
    ∃ i : cocartesianMapsOver p b ≅ cocartesianMapsOver p a,
      i.hom ≫ cocartesianMapsOverInclusion p a =
        cocartesianMapsOverInclusion p b ≫ (pre e.hom).app X ∧
      i.inv ≫ cocartesianMapsOverInclusion p b =
        cocartesianMapsOverInclusion p a ≫ (pre e.inv).app X := by
  let Q {T : SSet.{u}} (F : T ⟶ X) := ∀ d : (Δ[1] : SSet.{u}) ⟶ T, IsCocartesianEdge p (d ≫ F)
  obtain ⟨f, hf⟩ := exists_mapsOverSubcomplex_precomp (p := p) (Q := Q) (Q' := Q)
    e.hom he fun F _ hF d => by rw [← Category.assoc]; exact hF _
  obtain ⟨g, hg⟩ := exists_mapsOverSubcomplex_precomp (p := p) (Q := Q) (Q' := Q)
    e.inv ((Iso.inv_comp_eq e).2 he.symm) fun F _ hF d => by rw [← Category.assoc]; exact hF _
  change f ≫ mapsOverInclusion a p Q = _ at hf
  change g ≫ mapsOverInclusion b p Q = _ at hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
  · change f ≫ g = 𝟙 (mapsOverSubcomplex b p Q : SSet.{u})
    rw [← cancel_mono (mapsOverInclusion b p Q), Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  · change g ≫ f = 𝟙 (mapsOverSubcomplex a p Q : SSet.{u})
    rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hf, ← Category.assoc, hg,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]

private theorem coCartRestriction_bridge {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (σ : square.{u} ⟶ FinitePointed.nerve.{u}) :
    (∃ res : cocartesianMapsOver p (coneSquare.hom ≫ σ) ⟶
        cocartesianMapsOver p (cornerInCone ≫ coneSquare.hom ≫ σ),
      res ≫ cocartesianMapsOverInclusion p _ =
        cocartesianMapsOverInclusion p (coneSquare.hom ≫ σ) ≫ (pre cornerInCone).app X ∧
      IsCategoricalEquivalence res) ↔
    (∃ res : cocartesianMapsOver p σ ⟶ cocartesianMapsOver p (bookCospanInSquare ≫ σ),
      res ≫ cocartesianMapsOverInclusion p _ =
        cocartesianMapsOverInclusion p σ ≫ (pre bookCospanInSquare).app X ∧
      categoricalEquivalences res) := by
  have h : cornerInCone.{u} ≫ coneSquare.hom = bookCospanInSquare :=
    HigherAlgebra.Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom
  have h' : cornerInCone.{u} ≫ coneSquare.hom ≫ σ = bookCospanInSquare ≫ σ := by
    rw [← Category.assoc, h]
  rw [h']
  obtain ⟨i, hi, hi'⟩ := coCartMapsIso p (b := σ) coneSquare rfl
  constructor
  · rintro ⟨res, hr, he⟩
    refine ⟨i.hom ≫ res, ?_, categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 he)⟩
    rw [Category.assoc, hr, ← Category.assoc i.hom, hi, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, h]
  · rintro ⟨res, hr, he⟩
    refine ⟨i.inv ≫ res, ?_, (isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he)⟩
    rw [Category.assoc, hr, ← Category.assoc i.inv, hi', Category.assoc,
      ← NatTrans.comp_app, ← pre_map]
    congr 2
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem generalizedOperad_bridge {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) :
    isGeneralizedInfinityOperad X p ↔ IsGeneralizedOperad p := by
  rw [isGeneralizedOperad_iff_restriction]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_, ?_⟩
    · intro M N M' N' f g h k H σ hs
      have H' := (inertSquare_iff f g h k).2 H
      have e := hs.eq (finStarSquare_sides f g h k H'.1)
      subst σ
      apply (coCartRestriction_bridge p _).1
      exact (h₂ f g h k H').1
    · intro M N M' N' f g h k H σ t hs ht ht₀ ht₁ ht₂ ht₃
      have H' := (inertSquare_iff f g h k).2 H
      have e := hs.eq (finStarSquare_sides f g h k H'.1)
      have hc : (coneSquare.{u}.hom ≫ t) ≫ p = coneSquare.hom ≫ finStarSquare f g h k H'.1 :=
        (Category.assoc _ _ _).trans (congrArg (coneSquare.hom ≫ ·) (ht.trans e))
      apply (h₂ f g h k H').2 (coneSquare.hom ≫ t) hc
      intro v
      rw [← Category.assoc]
      exact isCocartesianEdge_comp_square
        (fun i => by fin_cases i; exacts [ht₀, ht₃])
        (fun i => by fin_cases i; exacts [ht₁, ht₂]) _
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, ?_⟩
    intro M N M' N' f g h k H
    let σ := finStarSquare f g h k H.1
    have H' := (inertSquare_iff f g h k).1 H
    have hs := finStarSquare_sides f g h k H.1
    constructor
    · exact (coCartRestriction_bridge p σ).2 (h₂ M N M' N' f g h k H' σ hs)
    · intro c hc hcc
      let t : square.{u} ⟶ X := coneSquare.inv ≫ c
      change c ≫ p = coneSquare.{u}.hom ≫ σ at hc
      have ht : t ≫ p = σ :=
        (Category.assoc _ _ _).trans ((congrArg (coneSquare.inv ≫ ·) hc).trans
          (Iso.inv_hom_id_assoc _ _))
      have hsides (v : (Δ[1] : SSet.{u}) ⟶ square.{u}) :
          IsCocartesianEdge p (v ≫ t) :=
        (congrArg (IsCocartesianEdge p) (Category.assoc v coneSquare.inv c)).mp (hcc _)
      have hh := h₃ M N M' N' f g h k H' σ t hs ht
        (hsides _) (hsides _) (hsides _) (hsides _)
      change IsRelativeLimitDiagram p (coneSquare.{u}.hom ≫ coneSquare.inv ≫ c) at hh
      rwa [Iso.hom_inv_id_assoc] at hh

private theorem infinityOperad_bridge {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) : isInfinityOperad X p ↔ IsInfinityOperad p := by
  rfl



open CartesianMonoidalCategory (fst snd lift)

/-! ### Evaluation on the frozen marked presentations -/

private theorem chartEval_lift {T K L O C : SSet.{u}}
    {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O} (p : C ⟶ O)
    (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀)
    (l : T ⟶ pullback (strictPushforwardProj a₀ a₁ p) b₀) :
    l ≫ chartEval p i h₀ =
      strictPullbackLift (l ≫ pullback.fst _ b₀) (l ≫ pullback.snd _ b₀ ≫ i.inv)
        (by
          have ht : i.inv ≫ a₀ = b₀ := (Iso.inv_comp_eq i).2 h₀.symm
          rw [Category.assoc, Category.assoc, Category.assoc, ht, pullback.condition]) ≫ strictEval a₀ a₁ p := by
  dsimp only [chartEval, pushforwardEval]
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ strictEval a₀ a₁ p)
  apply strictPullback_hom_ext
  · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst,
      chartPullback, pullback.lift_fst]
    rfl
  · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd, chartPullback_inv_snd]
    rfl

private theorem strictPushforward_face {K O C : SSet.{u}} {a₀ a₁ : K ⟶ O}
    {p : C ⟶ O} (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    SSet.yonedaEquiv.symm s ≫ strictPushforwardProj a₀ a₁ p = s.base := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact Equiv.symm_apply_apply _ _

private def chartFiberIso {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O}
    {p : C ⟶ O} (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀)
    (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    pullback (SSet.yonedaEquiv.symm s ≫ strictPushforwardProj a₀ a₁ p) b₀ ≅
      strictPullback s.base a₀ :=
  (chartPullback _ i h₀).symm ≪≫
    eqToIso (congrArg (pullback · a₀) (strictPushforward_face s)) ≪≫
      (strictPullback_isPullback s.base a₀).isoPullback.symm

private theorem chartFiberIso_hom_fst {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O}
    {p : C ⟶ O} (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀)
    (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    (chartFiberIso i h₀ s).hom ≫ strictPullbackFst s.base a₀ = pullback.fst _ b₀ := by
  rw [chartFiberIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    IsPullback.isoPullback_inv_fst]
  have alg {g g' : (Δ[0] : SSet.{u}) ⟶ O} (e : g = g') :
      eqToHom (congrArg (pullback · a₀) e) ≫ pullback.fst g' a₀ = pullback.fst g a₀ := by
    cases e
    exact Category.id_comp _
  rw [eqToIso.hom, alg (strictPushforward_face s)]
  exact pullback.lift_fst _ _ _

private theorem chartFiberIso_hom_snd {K L O C : SSet.{u}} {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O}
    {p : C ⟶ O} (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀)
    (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    (chartFiberIso i h₀ s).hom ≫ strictPullbackSnd s.base a₀ = pullback.snd _ b₀ ≫ i.inv := by
  rw [chartFiberIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    IsPullback.isoPullback_inv_snd]
  have alg {g g' : (Δ[0] : SSet.{u}) ⟶ O} (e : g = g') :
      eqToHom (congrArg (pullback · a₀) e) ≫ pullback.snd g' a₀ = pullback.snd g a₀ := by
    cases e
    exact Category.id_comp _
  rw [eqToIso.hom, alg (strictPushforward_face s)]
  exact chartPullback_inv_snd _ _ _

private theorem chartEval_vertex {K L O C : SSet.{u}}
    {a₀ a₁ : K ⟶ O} {b₀ : L ⟶ O} (p : C ⟶ O) (i : K ≅ L) (h₀ : i.hom ≫ b₀ = a₀)
    (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    let π := strictPushforwardProj a₀ a₁ p
    let v := SSet.yonedaEquiv.symm s
    pullback.map (v ≫ π) b₀ π b₀ v (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ chartEval p i h₀ =
      (chartFiberIso i h₀ s).hom ≫ s.fiber := by
  intro π v
  let m := pullback.map (v ≫ π) b₀ π b₀ v (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hf' : m ≫ pullback.fst π b₀ = pullback.fst (v ≫ π) b₀ ≫ v := pullback.lift_fst _ _ _
  have hs' : m ≫ pullback.snd π b₀ = pullback.snd (v ≫ π) b₀ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  change m ≫ chartEval p i h₀ = _
  rw [chartEval_lift]
  have hLift :
      strictPullbackLift (m ≫ pullback.fst π b₀) (m ≫ pullback.snd π b₀ ≫ i.inv)
        (by
          have ht : i.inv ≫ a₀ = b₀ := (Iso.inv_comp_eq i).2 h₀.symm
          rw [Category.assoc, Category.assoc, Category.assoc, ht, pullback.condition]) =
      strictPullbackLift (pullback.fst (v ≫ π) b₀ ≫ v) (pullback.snd (v ≫ π) b₀ ≫ i.inv)
        (by
          have ht : i.inv ≫ a₀ = b₀ := (Iso.inv_comp_eq i).2 h₀.symm
          rw [Category.assoc, Category.assoc, ht]
          exact pullback.condition) := by
    apply strictPullback_hom_ext
    · exact hf'
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.inv) hs')
  rw [hLift]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro y
  let x := (chartFiberIso i h₀ s).hom.app n y
  have hf := ConcreteCategory.congr_hom
    (NatTrans.congr_app (chartFiberIso_hom_fst i h₀ s) n) y
  change x.val.1 = (pullback.fst (v ≫ π) b₀).app n y at hf
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (chartFiberIso_hom_snd i h₀ s) n) y
  change x.val.2 = i.inv.app n ((pullback.snd (v ≫ π) b₀).app n y) at hs
  let t := SSet.stdSimplex.objEquiv x.val.1
  have he : v.app n ((pullback.fst (v ≫ π) b₀).app n y) =
      (strictPushforward a₀ a₁ p).map t.op s := by
    rw [← hf]
    rfl
  change (v.app n ((pullback.fst (v ≫ π) b₀).app n y)).fiber.app n
    ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), i.inv.app n ((pullback.snd (v ≫ π) b₀).app n y)), _⟩
      = s.fiber.app n x
  let z : (strictPullback ((strictPushforward a₀ a₁ p).map t.op s).base a₀).obj n :=
    ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), x.val.2), by
      change s.base.app n (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop ≫ t)) = a₀.app n x.val.2
      rw [Category.id_comp]
      exact (congrArg (s.base.app n) (Equiv.symm_apply_apply _ _)).trans x.2⟩
  refine (fiber_value_congr he (y := z) (Prod.ext rfl hs.symm)).trans ?_
  change s.fiber.app n ⟨((SSet.stdSimplex.map t).app n z.val.1, z.val.2), _⟩ = _
  apply congrArg (s.fiber.app n)
  apply Subtype.ext
  apply Prod.ext
  · change SSet.stdSimplex.objEquiv.symm (𝟙 n.unop ≫ t) = x.val.1
    rw [Category.id_comp]
    exact Equiv.symm_apply_apply _ _
  · rfl

private abbrev inertBaseEdge (e : (Δ[1] : SSet.{u}) ⟶ commBase.{u}) : Prop :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ isInertFinStar f

private theorem inertBaseEdge_iff (e : (Δ[1] : SSet.{u}) ⟶ commBase.{u}) :
    IsInertEdge r e ↔ inertBaseEdge e := by
  rw [IsInertEdge, Category.comp_id]
  refine and_iff_left ?_
  exact (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun _ _ c sq _ => CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

private theorem fiberMarking_iff {K L : SSet.{u}} {a₀ a₁ : K ⟶ commBase.{u}}
    {b₀ b₁ : L ⟶ commBase.{u}} (p : C ⟶ commBase.{u}) (i : K ≅ L)
    (h₀ : i.hom ≫ b₀ = a₀) (h₁ : i.hom ≫ b₁ = a₁)
    (s : (strictPushforward a₀ a₁ p) _⦋0⦌) :
    FiberPreservesInert r p L b₀ b₁ _ (strictPushforwardProj a₀ a₁ p) (chartEval p i h₀) s ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback s.base a₀,
        inertBaseEdge (e ≫ strictPullbackSnd s.base a₀ ≫ a₀) →
        inertBaseEdge (e ≫ strictPullbackSnd s.base a₀ ≫ a₁) →
        isInertEdge p (e ≫ s.fiber) := by
  let E := chartFiberIso i h₀ s
  have comp {a : K ⟶ commBase.{u}} {b : L ⟶ commBase.{u}} (h : i.hom ≫ b = a)
      (e : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm s ≫ strictPushforwardProj a₀ a₁ p) b₀) :
      (e ≫ E.hom) ≫ strictPullbackSnd s.base a₀ ≫ a = e ≫ pullback.snd _ b₀ ≫ b := by
    rw [Category.assoc, ← Category.assoc E.hom, chartFiberIso_hom_snd, Category.assoc,
      ← h, Iso.inv_hom_id_assoc]
  dsimp only [FiberPreservesInert]
  have ev := chartEval_vertex p i h₀ s
  dsimp only at ev
  simp only [Category.comp_id, ev, inertBaseEdge_iff]
  constructor
  · intro h e he₀ he₁
    have he : (e ≫ E.inv) ≫ E.hom = e := by rw [Category.assoc, E.inv_hom_id, Category.comp_id]
    have H := h (e ≫ E.inv)
      (by rw [← comp h₀, he]; exact he₀)
      (by rw [← comp h₁, he]; exact he₁)
    rwa [← Category.assoc (e ≫ E.inv), he] at H
  · intro h e he₀ he₁
    have H := h (e ≫ E.hom)
      (by rwa [comp h₀])
      (by rwa [comp h₁])
    rwa [Category.assoc] at H

private theorem strictModTilde_eq (p : C ⟶ commBase.{u}) :
    ModTilde r p (modProjection p) (evalMod p) = modTildeOperad p := by
  apply congrArg (fullSubcategory _)
  funext v
  apply propext
  rw [fiberMarking_iff p kCommChart kCommChart_source kCommChart_target]
  constructor
  · exact fun h e he => h e he.1 he.2
  · exact fun h e he₀ he₁ => h e ⟨he₀, he₁⟩

private abbrev libPartialAlgebras (p : C ⟶ commBase.{u}) :=
  fullSubcategory (strictPushforward k0CommE0 k0CommE1 p) fun v =>
    FiberPreservesInert r p (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) _ (algProjection p) (evalAlg p) (HomotopyCategory.objEquiv v)

private theorem strictPAlg_eq (p : C ⟶ commBase.{u}) :
    libPartialAlgebras p = pAlgOperad p := by
  apply congrArg (fullSubcategory _)
  funext v
  apply propext
  rw [fiberMarking_iff p k0CommChart k0CommChart_source k0CommChart_target]
  constructor
  · intro h e he
    exact h e (by simpa only [k0CommE0, Category.assoc] using he.1)
      (by simpa only [k0CommE1, Category.assoc] using he.2)
  · intro h e he₀ he₁
    exact h e ⟨by simpa only [k0CommE0, Category.assoc] using he₀,
      by simpa only [k0CommE1, Category.assoc] using he₁⟩

private abbrev libAlgebras (p : C ⟶ commBase.{u}) :=
  fullSubcategory (overMappingSpace (Over.mk r) (Over.mk p)) fun v =>
    IsOperadMap r (p ≫ r) (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk p)
      (HomotopyCategory.objEquiv v)).left

private theorem strictCAlg_eq (p : C ⟶ commBase.{u}) : libAlgebras p = commAlgebras p := by
  apply congrArg (fullSubcategory _)
  funext v
  rw [Category.comp_id]
  rfl

private theorem k0CommChart_inv_incl :
    (nullArrows r.{u}).ι ≫ kCommChart.inv = k0CommChart.inv ≫ k0CommIncl := by
  apply (cancel_mono kCommChart.hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  rw [← k0CommChartHom_ι, ← Category.assoc]
  change (nullArrows r).ι = (k0CommChart.inv ≫ k0CommChart.hom) ≫ _
  rw [Iso.inv_hom_id, Category.id_comp]

private theorem commRestrictionEval {T : SSet.{u}} (p : C ⟶ commBase.{u})
    (m : T ⟶ pullback (modProjection p) (e₀ r))
    (a : T ⟶ pullback (algProjection p) ((nullArrows r).ι ≫ e₀ r))
    (hm : a ≫ pullback.fst _ _ = m ≫ pullback.fst _ _ ≫ restrictRaw p)
    (ha : m ≫ pullback.snd _ _ = a ≫ pullback.snd _ _ ≫ (nullArrows r).ι) :
    a ≫ evalAlg p = m ≫ evalMod p := by
  rw [evalAlg, evalMod, chartEval_lift, chartEval_lift]
  ext n x
  let s : PushforwardSimplex kCommE0 kCommE1 p n := (m ≫ pullback.fst _ _).app n x
  let t : PushforwardSimplex k0CommE0 k0CommE1 p n := (a ≫ pullback.fst _ _).app n x
  let j := (a ≫ pullback.snd _ _ ≫ k0CommChart.inv).app n x
  let j' := (m ≫ pullback.snd _ _ ≫ kCommChart.inv).app n x
  have ht : t = (restrictRaw p).app n s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hm n) x
  have hi : j' = k0CommIncl.app n j := by
    have h : m ≫ pullback.snd _ _ ≫ kCommChart.inv =
        (a ≫ pullback.snd _ _ ≫ k0CommChart.inv) ≫ k0CommIncl := by
      rw [← Category.assoc m, ha, Category.assoc a, Category.assoc a,
        Category.assoc (pullback.snd _ _) (nullArrows r).ι,
        k0CommChart_inv_incl, ← Category.assoc, ← Category.assoc a, Category.assoc]
      exact (Category.assoc _ _ _).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
  change t.fiber.app n ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), j), _⟩ =
    s.fiber.app n ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), j'), _⟩
  let y : (strictPullback ((restrictRaw p).app n s).base k0CommE0).obj n :=
    ⟨(SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), j), by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := algProjection p) (g := (nullArrows r).ι ≫ e₀ r)) n)
        (a.app n x)
      have hj := ConcreteCategory.congr_hom (NatTrans.congr_app
        (show k0CommChart.inv ≫ k0CommE0 = (nullArrows r).ι ≫ e₀ r by
          rw [← k0CommChart_source, Iso.inv_hom_id_assoc]) n) ((pullback.snd (algProjection p) ((nullArrows r).ι ≫ e₀ r)).app n (a.app n x))
      exact (congrArg SSet.yonedaEquiv (congrArg PushforwardSimplex.base ht)).symm.trans h |>.trans hj.symm⟩
  refine (fiber_value_congr ht (y := y) rfl).trans ?_
  apply congrArg (s.fiber.app n)
  exact Subtype.ext (Prod.ext rfl hi.symm)

open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

private abbrev CAlg (p : C ⟶ commBase.{u}) := (commAlgebras p : SSet.{u})

private abbrev cAlgEval (p : C ⟶ commBase.{u}) : commBase.{u} ⊗ CAlg p ⟶ C :=
  (overMappingSpaceHomEquiv (Over.mk r) (Over.mk p) (CAlg p) (commAlgebras p).ι).val

private theorem cAlgEval_simplex (p : C ⟶ commBase.{u}) (n : SimplexCategoryᵒᵖ)
    (a : (CAlg p).obj n) (z : commBase.{u}.obj n) :
    (sectionSpaceHomEquiv p r (SSet.stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n a))).val.app n
        (z, SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)) =
      (cAlgEval p).app n (z, a) := by
  let f : SSet.stdSimplex.obj n.unop ⟶ CAlg p := SSet.yonedaEquiv.symm a
  have h : SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n a) = f ≫ (commAlgebras p).ι :=
    (SSet.yonedaEquiv_symm_comp a (commAlgebras p).ι).symm
  rw [h, sectionSpaceHomEquiv_comp_parameter]
  let idSimplex := SSet.stdSimplex.objEquiv.symm (β := n.unop ⟶ n.unop) (𝟙 n.unop)
  change (cAlgEval p).app n (z, f.app n idSimplex) = _
  apply congrArg ((cAlgEval p).app n)
  exact congrArg (z, ·) (Equiv.apply_symm_apply SSet.yonedaEquiv a)

private theorem strictComparison_base (p : C ⟶ commBase.{u}) :
    finStarProdCAlgToPAlg p ≫ (pAlgOperad p).ι ≫ algProjection p = fst commBase (CAlg p) := by
  ext n x
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((fst commBase (CAlg p)).app n x)) = _
  exact Equiv.apply_symm_apply _ _

private theorem strictRestriction_base (p : C ⟶ commBase.{u}) :
    modTildeToPAlg p ≫ (pAlgOperad p).ι ≫ algProjection p =
      (modTildeOperad p).ι ≫ modProjection p := by
  ext n x
  rfl

private theorem strictComparison_eval {T : SSet.{u}} (p : C ⟶ commBase.{u})
    (g : T ⟶ commBase.{u} ⊗ CAlg p)
    (a : T ⟶ pullback (algProjection p) ((nullArrows r).ι ≫ e₀ r))
    (h : a ≫ pullback.fst _ _ = g ≫ finStarProdCAlgToPAlg p ≫ (pAlgOperad p).ι) :
    a ≫ evalAlg p =
      lift (a ≫ pullback.snd _ _ ≫ (nullArrows r).ι ≫ e₁ r)
        (g ≫ snd commBase (CAlg p)) ≫ cAlgEval p := by
  rw [evalAlg, chartEval_lift]
  ext n x
  let s : PushforwardSimplex k0CommE0 k0CommE1 p n := (a ≫ pullback.fst _ _).app n x
  let t : PushforwardSimplex k0CommE0 k0CommE1 p n :=
    ((finStarProdCAlgToPAlg p ≫ (pAlgOperad p).ι).app n ((g.app n) x))
  let j := (a ≫ pullback.snd _ _ ≫ k0CommChart.inv).app n x
  let idSimplex := SSet.stdSimplex.objEquiv.symm (β := n.unop ⟶ n.unop) (𝟙 n.unop)
  have ht : s = t := ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
  have hz : k0CommE1.app n j =
      (a ≫ pullback.snd _ _ ≫ (nullArrows r).ι ≫ e₁ r).app n x := by
    have h : k0CommChart.inv ≫ k0CommE1 = (nullArrows r).ι ≫ e₁ r := by
      rw [← k0CommChart_target, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Category.assoc _ _ _ |>.trans (congrArg (fun f => a ≫ pullback.snd _ _ ≫ f) h)) n) x
  change s.fiber.app n ⟨(idSimplex, j), _⟩ = _
  let y : (strictPullback t.base k0CommE0).obj n :=
    ⟨(idSimplex, j), (congrArg (fun v : PushforwardSimplex k0CommE0 k0CommE1 p n =>
      v.base.app n idSimplex) ht).symm.trans (by
        have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := algProjection p) (g := (nullArrows r).ι ≫ e₀ r)) n) (a.app n x)
        have hj := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show k0CommChart.inv ≫ k0CommE0 = (nullArrows r).ι ≫ e₀ r by
            rw [← k0CommChart_source, Iso.inv_hom_id_assoc]) n) ((pullback.snd (algProjection p) ((nullArrows r).ι ≫ e₀ r)).app n (a.app n x))
        exact h₀.trans hj.symm)⟩
  refine (fiber_value_congr ht (y := y) rfl).trans ?_
  change (sectionSpaceHomEquiv p r (SSet.stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n ((g ≫ snd commBase (CAlg p)).app n x)))).val.app n
        (k0CommE1.app n j, idSimplex) =
      (cAlgEval p).app n
        ((a ≫ pullback.snd _ _ ≫ (nullArrows r).ι ≫ e₁ r).app n x, (g ≫ snd commBase (CAlg p)).app n x)
  exact (cAlgEval_simplex p n _ _).trans (congrArg ((cAlgEval p).app n) (Prod.ext hz rfl))


/-! ### Application of the module family theorem -/

open HigherToposTheory.SimplicialMap
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Operad
open CartesianMonoidalCategory (braiding_hom_fst braiding_hom_snd braiding_inv_fst braiding_inv_snd)

private abbrev swapCAlg (p : C ⟶ commBase.{u}) : commBase.{u} ⊗ CAlg p ≅ CAlg p ⊗ commBase.{u} :=
  β_ commBase.{u} (CAlg p)

private abbrev commFamilyProjection (p : C ⟶ commBase.{u}) :
    commModulesOperad p ⟶ CAlg p ⊗ commBase.{u} :=
  strictPullbackSnd (modTildeToPAlg p) (finStarProdCAlgToPAlg p) ≫ (swapCAlg p).hom

private theorem commFamilyProjection_fst (p : C ⟶ commBase.{u}) :
    commFamilyProjection p ≫ fst (CAlg p) commBase = commModulesOperadToCAlg p := by
  exact (Category.assoc _ _ _).trans
    (congrArg (fun f => strictPullbackSnd (modTildeToPAlg p) (finStarProdCAlgToPAlg p) ≫ f)
      (braiding_hom_fst _ _))

private theorem commFamilyProjection_snd (p : C ⟶ commBase.{u}) :
    commFamilyProjection p ≫ snd (CAlg p) commBase = commModulesOperadToFinStar p := by
  exact (Category.assoc _ _ _).trans
    (congrArg (fun f => strictPullbackSnd (modTildeToPAlg p) (finStarProdCAlgToPAlg p) ≫ f)
      (braiding_hom_snd _ _))

private theorem strictCommOverOperad [C.Quasicategory] (p : C ⟶ commBase.{u})
    (h : IsOperadFamily (commFamilyProjection p)) (A : (CAlg p) _⦋0⦌) :
    ∃ _ : (commModulesOverOperad p A).Quasicategory,
      IsInfinityOperad (commModulesOverOperadToFinStar p A) := by
  obtain ⟨hf, hO⟩ := h.2.2.2 A
  let t : (Δ[0] : SSet.{u}) ⟶ CAlg p := SSet.const A
  let e : strictPullback (commModulesOperadToCAlg p) t ≅
      pullback (commFamilyProjection p ≫ fst (CAlg p) commBase) t :=
    (strictPullback_isPullback _ _).isoPullback ≪≫
      eqToIso (congrArg (pullback · t) (commFamilyProjection_fst p).symm)
  have hproj : e.hom ≫ pullback.fst _ t =
      strictPullbackFst (commModulesOperadToCAlg p) t := by
    dsimp only [e]
    rw [Iso.trans_hom, Category.assoc]
    have h {f g : commModulesOperad p ⟶ CAlg p} (he : f = g) :
        (eqToIso (congrArg (pullback · t) he)).hom ≫ pullback.fst g t = pullback.fst f t := by
      cases he
      exact Category.id_comp _
    rw [h (commFamilyProjection_fst p).symm, IsPullback.isoPullback_hom_fst]
  let : (familyFiber (commFamilyProjection p) A).Quasicategory := hf
  apply hO.of_isIso e.hom
  change e.hom ≫ pullback.fst _ t ≫ commFamilyProjection p ≫ snd (CAlg p) commBase = _
  rw [← Category.assoc e.hom, hproj, commFamilyProjection_snd]
  rfl

/-- The structural properties of the commutative module operad and its fixed-algebra fibers. -/
theorem commutativeAlgebraModules : HASpec.commutativeAlgebraModules.{u} := by
  intro C hC p hp
  have hp' := (generalizedOperad_bridge p).1 hp
  have family :
      (∃ _ : (commModulesOperad p).Quasicategory,
        IsGeneralizedOperad (commModulesOperadToFinStar p)) ∧
      IsCategoricalFibration (commModulesOperadToCAlg p) ∧ IsOperadFamily (commFamilyProjection p) := by
    have hq : IsOperadFibration (p ≫ r) r p := by
      rw [Category.comp_id]
      exact hp'.1.isOperadFibration
    have hC : IsGeneralizedOperad (p ≫ r) := by simpa only [Category.comp_id] using hp'
    let D := ModTilde r p (modProjection p) (evalMod p)
    let Q := libPartialAlgebras p
    let Alg := libAlgebras p
    let a₀ := (nullArrows r).ι ≫ e₀ r
    let a₁ := (nullArrows r).ι ≫ e₁ r
    have h :
        ∀ (θ : (D : SSet.{u}) ⟶ (Q : SSet.{u}))
          (hθ : θ ≫ Q.ι ≫ algProjection p = D.ι ≫ modProjection p),
        (pullback.map (D.ι ≫ modProjection p) a₀ (algProjection p) a₀ (θ ≫ Q.ι)
            (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.assoc θ, hθ]) (by simp) ≫ evalAlg p =
          pullback.map (D.ι ≫ modProjection p) a₀ (modProjection p) (e₀ r) D.ι
            (nullArrows r).ι (𝟙 _) (Category.comp_id _) (Category.comp_id _) ≫ evalMod p) →
        ∀ (φ : (Alg : SSet.{u}) ⊗ commBase ⟶ (Q : SSet.{u}))
          (hφ : φ ≫ Q.ι ≫ algProjection p = snd (Alg : SSet.{u}) commBase),
        (pullback.map (snd (Alg : SSet.{u}) commBase) a₀ (algProjection p) a₀ (φ ≫ Q.ι)
            (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.assoc φ, hφ]) (by simp) ≫ evalAlg p =
          lift (pullback.snd _ _ ≫ a₁) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) commBase) ≫
            (overMappingSpaceHomEquiv (Over.mk r) (Over.mk p) (Alg : SSet.{u}) Alg.ι).val) →
        ∀ {B : SSet.{u}} {i : B ⟶ (D : SSet.{u})} {b : B ⟶ (Alg : SSet.{u}) ⊗ commBase},
          IsPullback i b θ φ →
          (∃ _ : B.Quasicategory, IsGeneralizedOperad (b ≫ snd (Alg : SSet.{u}) commBase ≫ r)) ∧
          IsOperadFibration (b ≫ snd (Alg : SSet.{u}) commBase ≫ r) (snd (Alg : SSet.{u}) commBase ≫ r) b ∧
          IsCategoricalFibration (b ≫ fst (Alg : SSet.{u}) commBase) ∧
          IsOperadFamily (b ≫ ((Alg : SSet.{u}) ◁ r)) :=
      moduleOperadFamily (r := r) (q := p) isInfinityOperad_id
        ⟨FinitePointed.zeroVertex, FinitePointed.zero_isZero⟩
        categoricalFibrations_commSource isFlat_commSource hq hC
        (strictCommMod_isPushforward p) (strictCommAlg_isPushforward p)
    have eD : D = modTildeOperad p := strictModTilde_eq p
    have eQ : Q = pAlgOperad p := strictPAlg_eq p
    have eA : Alg = commAlgebras p := strictCAlg_eq p
    clear_value D Q Alg
    subst D Q Alg
    let θ := modTildeToPAlg p
    let φ := (swapCAlg p).inv ≫ finStarProdCAlgToPAlg p
    have hθ : θ ≫ (pAlgOperad p).ι ≫ algProjection p =
        (modTildeOperad p).ι ≫ modProjection p := strictRestriction_base p
    have hφ : φ ≫ (pAlgOperad p).ι ≫ algProjection p = snd (CAlg p) commBase := by
      dsimp only [φ]
      rw [Category.assoc, strictComparison_base, braiding_inv_fst]
    have hθev :
        pullback.map ((modTildeOperad p).ι ≫ modProjection p) ((nullArrows r).ι ≫ e₀ r)
          (algProjection p) ((nullArrows r).ι ≫ e₀ r) (θ ≫ (pAlgOperad p).ι) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, Category.assoc θ, hθ]) (by simp) ≫ evalAlg p =
        pullback.map ((modTildeOperad p).ι ≫ modProjection p) ((nullArrows r).ι ≫ e₀ r)
          (modProjection p) (e₀ r) (modTildeOperad p).ι (nullArrows r).ι (𝟙 _)
          (Category.comp_id _) (Category.comp_id _) ≫ evalMod p := by
      apply commRestrictionEval p
      · rw [pullback.map, pullback.lift_fst, pullback.map, pullback.lift_fst_assoc]
        rfl
      · rw [pullback.map, pullback.lift_snd, pullback.map, pullback.lift_snd_assoc, Category.comp_id]
    have hφev :
        pullback.map (snd (CAlg p) commBase) ((nullArrows r).ι ≫ e₀ r)
          (algProjection p) ((nullArrows r).ι ≫ e₀ r) (φ ≫ (pAlgOperad p).ι)
          (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.assoc φ, hφ]) (by simp) ≫ evalAlg p =
        lift (pullback.snd _ _ ≫ (nullArrows r).ι ≫ e₁ r) (pullback.fst _ _ ≫ fst (CAlg p) commBase) ≫
          cAlgEval p := by
      let a₀ := (nullArrows r).ι ≫ e₀ r
      let b := snd (CAlg p) commBase
      let a := pullback.map b a₀ (algProjection p) a₀ (φ ≫ (pAlgOperad p).ι)
        (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.assoc φ, hφ]) (by simp)
      let g := pullback.fst b a₀ ≫ (swapCAlg p).inv
      have h₁ : a ≫ pullback.fst _ _ = g ≫ finStarProdCAlgToPAlg p ≫ (pAlgOperad p).ι := by
        dsimp only [a, g, φ]
        rw [pullback.map, pullback.lift_fst]
        simp only [Category.assoc]
      have h₂ : a ≫ pullback.snd _ _ = pullback.snd b a₀ :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have h₃ : g ≫ snd commBase (CAlg p) = pullback.fst b a₀ ≫ fst (CAlg p) commBase := by
        dsimp only [g]
        rw [Category.assoc, braiding_inv_snd]
      change a ≫ evalAlg p = _
      rw [strictComparison_eval p g a h₁, ← Category.assoc a, h₂, h₃]
    have hs : IsPullback (strictPullbackFst θ (finStarProdCAlgToPAlg p)) (commFamilyProjection p) θ φ := by
      apply (strictPullback_isPullback θ (finStarProdCAlgToPAlg p)).of_iso
        (Iso.refl _) (Iso.refl _) (swapCAlg p) (Iso.refl _)
      · simp
      · exact (Category.id_comp _).symm
      · simp
      · change finStarProdCAlgToPAlg p ≫ 𝟙 _ =
          (swapCAlg p).hom ≫ (swapCAlg p).inv ≫ finStarProdCAlgToPAlg p
        rw [Category.comp_id, Iso.hom_inv_id_assoc]
    obtain ⟨⟨hB, hpB⟩, _, hcat, hfamily⟩ := h θ hθ hθev φ hφ hφev hs
    have hpB' : IsGeneralizedOperad (commFamilyProjection p ≫ snd (CAlg p) commBase ≫ r) := hpB
    rw [Category.comp_id, commFamilyProjection_snd] at hpB'
    have hfamily' : IsOperadFamily (commFamilyProjection p ≫ (CAlg p) ◁ r) := hfamily
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at hfamily'
    exact ⟨⟨hB, hpB'⟩, commFamilyProjection_fst p ▸ hcat, hfamily'⟩
  obtain ⟨⟨hB, hpB⟩, hcat, hfam⟩ := family
  refine ⟨hB, (generalizedOperad_bridge _).2 hpB, hcat, commModulesZeroFiberToCAlg_isIso p, ?_⟩
  intro A
  obtain ⟨hA, hOp⟩ := strictCommOverOperad p hfam A
  let f := commModulesOverOperadToFinStar p A
  let ν : (Δ[0] : SSet.{u}) ⟶ commBase.{u} := SSet.const (nerveVertex (FinitePointed.obj 1))
  let s := strictPullbackSnd f ν
  let : InnerFibration f := (innerFibration_nerve_iff_quasicategory f).2 hA
  have hs : InnerFibration s := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (strictPullback_isPullback _ _) (mem_innerFibrations f))
  exact ⟨hA, (infinityOperad_bridge _).2 hOp, @quasicategory_of_innerFibration _ _ s hs inferInstance⟩


end

end HABook
