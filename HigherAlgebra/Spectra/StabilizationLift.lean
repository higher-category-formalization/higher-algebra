module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ExactFunctor
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.FiniteSpaces.UniversalProperty
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.CofiberFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.SplitCofibers
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Lifting reduced excisive functors into spectrum objects

For any stable quasicategory `E`, every object `y` of `E` is the value at the
pointed zero-sphere of a reduced excisive functor `pointedFiniteSpaces ⟶ E`.
Concretely, extend `y` to a right exact functor `G : finiteSpaces ⟶ E` via the
universal property of finite spaces (`HA Remark 1.4.2.6`) and postcompose
`(ihom Δ[1]).map G` with the exact cofiber functor of `E`.

By variable interchange (`HigherAlgebra.Excision.reducedExcisiveSwapIso`), any
reduced excisive functor `f : C ⟶ D` from a stable quasicategory `C` to a
quasicategory `D` with finite limits lifts along `Ω∞ : Sp(D) ⟶ D` to an exact
functor `F : C ⟶ Sp(D)` with `AreHomotopic (F ≫ Ω∞) f`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Quasicategories
open HigherAlgebra.Spectra HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsZero arrowEndpoint fixedSourceArrowsHomEquiv
  fixedSourceArrowsInclusion pointUndercategoryToFixedSourceArrows
  pointUndercategoryToFixedSourceArrows_computation cylinderToPrefixPointJoin
  cylinderToPrefixPointJoin_zero_comp_std)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Spectra

private abbrev Sq := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]

/-- In a quasicategory, a square whose four corners are final objects is a pushout square. -/
private theorem isPushoutSquare_of_all_isFinal {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h00 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h11 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsPushoutSquare σ := by
  have isEqEdge {a b : C _⦋0⦌} (ha : IsFinal C a) (hb : IsFinal C b) (e : Edge a b) :
      IsIso (homMk e) := by
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal a).2 ha).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal b).2 hb).isTerminal_homotopyCategory
    have heq : homMk e = (t₁.uniqueUpToIso t₂).hom := t₂.hom_ext _ _
    rw [heq]
    infer_instance
  have htop : IsEquivalenceEdge (SSet.ι₀ ≫ σ) := by
    let e := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ))
    have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
    have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
    exact isEqEdge (hsrc.symm ▸ h00) (htgt.symm ▸ h10) e
  have hbot : IsEquivalenceEdge (SSet.ι₁ ≫ σ) := by
    let e := Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))
    have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
    have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
    exact isEqEdge (hsrc.symm ▸ h01) (htgt.symm ▸ h11) e
  exact (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ htop).2 hbot

/-- In a stable quasicategory, the cofiber of an equivalence edge is a zero object. -/
private theorem isZero_right_of_hasFiberSequence_isIso {E : SSet.{u}} [E.Quasicategory]
    (hE : IsStable E) {a b c : E _⦋0⦌} {f : Edge a b} {g : Edge b c}
    (hfg : HasFiberSequence f g) (hf : IsIso (homMk f)) : IsZero E c := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  have hcof : IsCofiberSequence σ := (hE.isFiberSequence_iff_isCofiberSequence σ).1 hσ
  have htop : IsEquivalenceEdge (SSet.ι₀ ≫ σ) := by
    have h1 : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm f.edge := hs.left.symm
    rw [h1]
    exact (EdgeClass.isEquivalenceEdge_edge_iff f).2 hf
  have hbot : IsEquivalenceEdge (SSet.ι₁ ≫ σ) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ htop).1 hcof.2
  have hq : SSet.ι₁ ≫ σ = SSet.yonedaEquiv.symm q.edge := hs.right.symm
  rw [hq] at hbot
  have hq_iso : IsIso (homMk q) := (EdgeClass.isEquivalenceEdge_edge_iff q).1 hbot
  have hz : IsZero E z := hs.corners.2.2.1 ▸ hσ.1
  exact isZero_of_nonempty_iso hz ⟨asIso (homMk q)⟩

/-- In a preadditive category, the cokernel of the first injection of a binary coproduct
is isomorphic to the second summand. -/
private theorem nonempty_iso_of_cokernel_binaryCofan {A : Type*} [Category* A] [Preadditive A]
    {X Y Z : A} {iT iF : X ⟶ Y} (hcol : IsColimit (BinaryCofan.mk iT iF))
    {g : Y ⟶ Z} {w : iT ≫ g = 0} (hg : IsColimit (CokernelCofork.ofπ g w)) :
    Nonempty (Z ≅ X) := by
  let pF : Y ⟶ X := BinaryCofan.IsColimit.desc hcol 0 (𝟙 X)
  have hpF_T : iT ≫ pF = 0 := hcol.fac (BinaryCofan.mk 0 (𝟙 X)) ⟨WalkingPair.left⟩
  have hpF_F : iF ≫ pF = 𝟙 X := hcol.fac (BinaryCofan.mk 0 (𝟙 X)) ⟨WalkingPair.right⟩
  have hcok : IsColimit (CokernelCofork.ofπ pF hpF_T) := by
    refine CokernelCofork.IsColimit.ofπ pF hpF_T
      (fun {W} u hu => iF ≫ u)
      (fun {W} u hu => BinaryCofan.IsColimit.hom_ext hcol
        (by change iT ≫ pF ≫ iF ≫ u = iT ≫ u; rw [← Category.assoc, hpF_T, zero_comp, hu])
        (by change iF ≫ pF ≫ iF ≫ u = iF ≫ u; rw [← Category.assoc, hpF_F, Category.id_comp]))
      (fun {W} u hu m hm => by
        rw [← Category.id_comp m, ← hpF_F, Category.assoc, hm])
  exact ⟨hg.coconePointUniqueUpToIso hcok⟩

/-- The underlying arrow of `(finalUndercategoryToPointed ht).app (op ⦋0⦌) u` agrees with
the join-model undercategory arrow of `u`. -/
private theorem finalUndercategoryToPointed_arrow {S : SSet.{u}} {t : S _⦋0⦌} (ht : IsFinal S t)
    (u : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm
      ((finalUndercategoryToPointed ht).app (op ⦋0⦌) u).val =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm u)).val := by
  let v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const t) := SSet.yonedaEquiv.symm u
  let a : (Δ[1] : SSet.{u}) ⟶ S :=
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm
      ((finalUndercategoryToPointed ht).app (op ⦋0⦌) u).val
  have h1 : a = CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (fixedSourceArrowsHomEquiv t (v ≫ undercategoryToFixedSource rfl)).val := by
    have hcomp : v ≫ finalUndercategoryToPointed ht ≫ (pointedObjects S).ι =
        (v ≫ undercategoryToFixedSource rfl) ≫ fixedSourceArrowsInclusion t := by
      rw [finalUndercategoryToPointed_ι, Category.assoc]
    have hv : v ≫ finalUndercategoryToPointed ht ≫ (pointedObjects S).ι =
        LeanFormalizations.Quasicategories.functionSpaceDiagramPoint a := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change ((finalUndercategoryToPointed ht).app (op ⦋0⦌) u).val =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ S a))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hlhs : uncurry (v ≫ finalUndercategoryToPointed ht ≫ (pointedObjects S).ι) =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[0] ≫ a := by
      rw [hv]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hconst, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint a Δ[0]
    have hrhs : uncurry ((v ≫ undercategoryToFixedSource rfl) ≫ fixedSourceArrowsInclusion t) =
        (fixedSourceArrowsHomEquiv t (v ≫ undercategoryToFixedSource rfl)).val :=
      (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry t _).symm
    have hun := (hlhs.symm.trans (congrArg uncurry hcomp)).trans hrhs
    have hpre := congrArg (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) hun
    simpa only [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] using hpre
  change a = _
  rw [h1]
  have h2 : v ≫ undercategoryToFixedSource rfl =
      (v ≫ (simplicialUndercategoryIsoShared _).hom) ≫ pointUndercategoryToFixedSourceArrows t := by
    rw [undercategoryToFixedSource, Category.assoc]
  rw [h2, pointUndercategoryToFixedSourceArrows_computation]
  have hjoin : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ cylinderToPrefixPointJoin 0 =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, cylinderToPrefixPointJoin_zero_comp_std,
      CartesianMonoidalCategory.lift_fst, Iso.inv_hom_id]
  have hright : (((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv
      Δ[0] (Under.mk (SSet.const t))).symm
        (v ≫ (simplicialUndercategoryIsoShared (SSet.const t)).hom)).right =
      (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0] (SSet.yonedaEquiv.symm u)).val := by
    let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const t)
    let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction
      (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u}) p
    let g : (Δ[0] : SSet.{u}) ⟶
        (LeanFormalizations.Quasicategories.joinExtensionsArrow (Δ[0] : SSet.{u}) ⋙
          Arrow.leftFunc).obj p :=
      v ≫ (simplicialUndercategoryIsoShared (SSet.const t)).hom
    let a := e.symm g
    have he := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_homEquiv_app_right
      a (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    rw [show e a = g from e.apply_symm_apply g] at he
    have hv : g.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = SSet.yonedaEquiv g := by
      have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) g
      rw [Category.id_comp] at h
      exact h.symm
    rw [hv, Equiv.symm_apply_apply] at he
    change (SSet.yonedaEquiv g).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u}))) ≫ a.right at he
    have ha : a.right = (SSet.yonedaEquiv g).right :=
      (he.trans ((congrArg (fun h ↦ h ≫ a.right)
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id
          ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u})))).trans (Category.id_comp _))).symm
    have hg : SSet.yonedaEquiv g =
        (simplicialUndercategoryIsoShared (SSet.const t)).hom.app (op ⦋0⦌) u := by
      have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm u)
        (simplicialUndercategoryIsoShared (SSet.const t)).hom
      rw [Equiv.apply_symm_apply] at h
      exact h
    have h2 := simplicialUndercategoryHomEquiv_stdSimplex_right (SSet.const t) ⦋0⦌
      (SSet.yonedaEquiv.symm u)
    rw [Equiv.apply_symm_apply] at h2
    exact ha.trans ((congrArg Under.Hom.right hg).trans
      ((simplicialUndercategoryIsoShared_hom_app_right (SSet.const t) (op ⦋0⦌) u).trans h2.symm))
  have hisoEq : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv := by
    let e₁ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    let e₂ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅
        Δ[0 + 0 + 1] := HigherToposTheory.simplicialJoinStdIso.{u} 0 0
    let α : (Δ[1] : SSet.{u}) ≅ Δ[1] := e₁.symm ≪≫ e₂
    have hα : α.hom = 𝟙 (Δ[1] : SSet.{u}) := by
      let u₁ : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv α.hom)
      let v₁ : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv α.inv)
      have hcomp_eq (f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
          SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ g)) =
            SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f) ≫
              SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g) := by
        let uf := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)
        have hf : SSet.yonedaEquiv f =
            (Δ[1] : SSet.{u}).map uf.op (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
          apply SSet.stdSimplex.objEquiv.injective
          change uf = uf ≫ 𝟙 ⦋1⦌
          exact (Category.comp_id uf).symm
        rw [SSet.yonedaEquiv_comp, hf]
        have hnat := ConcreteCategory.congr_hom (g.naturality uf.op)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        dsimp only [types_comp_apply] at hnat
        rw [hnat]
        have hg : g.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = SSet.yonedaEquiv g := by
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        rw [hg]
        rfl
      have huv : u₁ ≫ v₁ = 𝟙 ⦋1⦌ := by
        rw [← hcomp_eq α.hom α.inv, α.hom_inv_id]
        rfl
      have hinj : Function.Injective u₁.toOrderHom := fun x y hxy => by
        have h1 : v₁.toOrderHom (u₁.toOrderHom x) = x :=
          congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ => k.toOrderHom x) huv
        have h2 : v₁.toOrderHom (u₁.toOrderHom y) = y :=
          congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ => k.toOrderHom y) huv
        rw [hxy] at h1
        exact h1.symm.trans h2
      have hu1 : u₁ = 𝟙 ⦋1⦌ := by
        apply SimplexCategory.Hom.ext
        ext i
        have h01 : u₁.toOrderHom (0 : Fin 2) ≤ u₁.toOrderHom (1 : Fin 2) :=
          u₁.toOrderHom.monotone (by decide)
        have hne : u₁.toOrderHom (0 : Fin 2) ≠ u₁.toOrderHom (1 : Fin 2) :=
          fun h => absurd (hinj h) (by decide)
        have hlt : (u₁.toOrderHom (0 : Fin 2) : Fin 2).val <
            (u₁.toOrderHom (1 : Fin 2) : Fin 2).val :=
          lt_of_le_of_ne h01 (Fin.val_ne_of_ne hne)
        have hlt1 : (u₁.toOrderHom (1 : Fin 2) : Fin 2).val < 2 :=
          (u₁.toOrderHom (1 : Fin 2)).isLt
        fin_cases i
        · change (u₁.toOrderHom (0 : Fin 2) : Fin 2).val = 0; omega
        · change (u₁.toOrderHom (1 : Fin 2) : Fin 2).val = 1; omega
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      exact hu1
    calc e₁.inv = e₁.inv ≫ e₂.hom ≫ e₂.inv := by rw [e₂.hom_inv_id, Category.comp_id]
      _ = α.hom ≫ e₂.inv := by rw [← Category.assoc]; rfl
      _ = e₂.inv := by rw [hα, Category.id_comp]
  erw [← Category.assoc (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))), hjoin, hright, hisoEq]
  rfl

/-- For any stable quasicategory `E`, any pointed zero-sphere `z`, and any object `y` of `E`,
there exists a reduced excisive functor `Φ : pointedFiniteSpaces ⟶ E` with `Φ(z) ≅ y`. -/
public theorem exists_reducedExcisive_of_isStable {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsStable E)
    (z : {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere s})
    (y : E _⦋0⦌) :
    ∃ Φ : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ E,
      IsReduced Φ ∧ IsExcisive Φ ∧ Nonempty (mk (Φ.app (op ⦋0⦌) z.val) ≅ mk y) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  -- 1. Extend `y` to a right exact functor `G : finiteSpaces ⟶ E` with `G(pt) ≅ y`.
  let R := fullSubcategory ((ihom S).obj E) fun x =>
    IsRightExact ((functionSpaceVertexEquiv S E).symm (HomotopyCategory.objEquiv x))
  have hR_eq : SimplicialMap.IsCategoricalEquivalence (R.ι ≫ evalAtVertex pt E) :=
    isCategoricalEquivalence_evalAtPoint_rightExact E hE.admitsFiniteColimits
  have hEss : (mapHomotopyCategory (R.ι ≫ evalAtVertex pt E)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).mp hR_eq).2
  obtain ⟨vR, ⟨hvR⟩⟩ := hEss.mem_essImage (mk y)
  let vG := HomotopyCategory.objEquiv vR
  let G : S ⟶ E := (functionSpaceVertexEquiv S E).symm vG.val
  have hG_rex : IsRightExact G := (mem_fullSubcategory_obj_zero _ _).mp vG.property
  have hG_fin : PreservesFiniteColimits G :=
    (isRightExact_iff_preservesFiniteColimits
      ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits S).mpr
        admitsFiniteColimits_finiteSpaces) G).mp hG_rex
  have hG_pt : Nonempty (mk (G.app (op ⦋0⦌) pt) ≅ mk y) := by
    have hev : (R.ι ≫ evalAtVertex pt E).app (op ⦋0⦌) vG = G.app (op ⦋0⦌) pt := by
      change (evalAtVertex pt E).app (op ⦋0⦌) vG.val = _
      have h := evalAtVertex_app_functionSpaceVertexEquiv G pt
      rw [Equiv.apply_symm_apply] at h
      exact h
    exact ⟨eqToIso (congrArg mk hev.symm) ≪≫ hvR⟩
  -- 2. Take the exact cofiber functor `K : Fun(Δ[1], E) ⟶ E` and define `Φ`.
  obtain ⟨K, hK_ex, hK_fib⟩ := hE.exists_cofiberFunctor
  let Φ : P ⟶ E := (pointedFiniteSpaces.{u}).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map G ≫ K
  have hΦ_red : IsReduced Φ := by
    intro w hw
    have hw_src : IsFinal S (((pointedFiniteSpaces.{u}).ι ≫ arrowEndpoint S 0).app (op ⦋0⦌) w) :=
      PointedGroupEMDefinition.pointedObjects_source_isFinal w
    have hw_tgt : IsFinal S ((pointedObjectsTarget S).app (op ⦋0⦌) w) :=
      (isFinal_pointedObjects_iff w).1 hw
    let e := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm w.val))
    have hsrc : S.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv _ S).symm w.val)) =
        ((pointedFiniteSpaces.{u}).ι ≫ arrowEndpoint S 0).app (op ⦋0⦌) w := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have h := evalAtVertex_app_functionSpaceVertexEquiv
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm w.val)
        (stdSimplex.obj₀Equiv.symm 0)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have htgt : S.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv _ S).symm w.val)) =
        (pointedObjectsTarget S).app (op ⦋0⦌) w := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have h := evalAtVertex_app_functionSpaceVertexEquiv
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm w.val)
        (stdSimplex.obj₀Equiv.symm 1)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc.symm ▸ hw_src)).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt.symm ▸ hw_tgt)).isTerminal_homotopyCategory
    have he_iso : IsIso (homMk e) := by
      have h : homMk e = (t₁.uniqueUpToIso t₂).hom := t₂.hom_ext _ _
      rw [h]; infer_instance
    have hGe_iso : IsIso (homMk (e.map G)) := by
      change IsIso ((mapHomotopyCategory G).map (homMk e))
      infer_instance
    obtain ⟨g, hfg⟩ := hK_fib (e.map G)
    have hval : ((ihom (Δ[1] : SSet.{u + 1})).map G).app (op ⦋0⦌) w.val =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E (SSet.yonedaEquiv.symm (e.map G).edge) := by
      have h1 : SSet.yonedaEquiv.symm (e.map G).edge =
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm w.val ≫ G := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rw [h1, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    have hZ : IsZero E (Φ.app (op ⦋0⦌) w) := by
      change IsZero E (K.app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u + 1})).map G).app (op ⦋0⦌) w.val))
      rw [hval]
      exact isZero_right_of_hasFiberSequence_isIso hE hfg hGe_iso
    exact hZ.2
  have hΦ_ex : IsExcisive Φ := by
    apply (isExcisive_iff_preservesPushouts hE).2
    intro q hq
    let σ : Sq ⟶ P := horn20RightConeIsoSquare.inv ≫ q
    have hσ_eq : horn20RightConeIsoSquare.hom ≫ σ = q := Iso.hom_inv_id_assoc _ _
    have hσ_po : IsPushoutSquare σ := by rwa [IsPushoutSquare, hσ_eq]
    suffices hpo : IsPushoutSquare (σ ≫ Φ) by
      rwa [IsPushoutSquare, ← Category.assoc, hσ_eq] at hpo
    have hK_po : IsPushoutSquare ((σ ≫ (pointedFiniteSpaces.{u}).ι ≫
        (ihom (Δ[1] : SSet.{u + 1})).map G) ≫ K) := by
      refine hK_ex.isPushoutSquare_comp (hE.functorCategory _) hE ?_
      have hpushE : AdmitsPushouts E := (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hE).2.2.1
      refine (isColimitDiagram_functorSimplicialSet_iff
        (horn20RightConeIsoSquare.hom ≫ σ ≫ (pointedFiniteSpaces.{u}).ι ≫
          (ihom (Δ[1] : SSet.{u + 1})).map G) fun _ => hpushE _).2 fun k => ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      have hev_eq : (horn20RightConeIsoSquare.hom ≫ σ ≫ (pointedFiniteSpaces.{u}).ι ≫
          (ihom (Δ[1] : SSet.{u + 1})).map G) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) E =
          (horn20RightConeIsoSquare.hom ≫ σ ≫ (pointedFiniteSpaces.{u}).ι ≫
            arrowEndpoint S i) ≫ G := by
        simp only [Category.assoc]
        rfl
      refine (congrArg IsColimitDiagram hev_eq).mpr ?_
      apply hG_fin (Λ[2, 0] : SSet.{u + 1})
      fin_cases i
      · exact isPushoutSquare_of_all_isFinal _
          (PointedGroupEMDefinition.pointedObjects_source_isFinal _)
          (PointedGroupEMDefinition.pointedObjects_source_isFinal _)
          (PointedGroupEMDefinition.pointedObjects_source_isFinal _)
          (PointedGroupEMDefinition.pointedObjects_source_isFinal _)
      · exact (isPushoutSquare_iff_pointedObjectsTarget exists_isFinal_finiteSpaces σ).1 hσ_po
    simpa only [Φ, Category.assoc] using hK_po
  -- 3. Evaluate `Φ` at the pointed zero-sphere `z.val`.
  have hΦ_z : Nonempty (mk (Φ.app (op ⦋0⦌) z.val) ≅ mk y) := by
    obtain ⟨ht, c, hc, ⟨hzIso⟩⟩ := z.property
    let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
    let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
      (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
    let w₀ : P _⦋0⦌ := (leg ≫ finalUndercategoryToPointed ht).app (op ⦋0⦌) c
    -- Reindex `c` to a coproduct diagram on `nerve (Discrete (ULift Bool))`.
    let eB := discreteNerveIsoCoproduct (ULift.{u + 1} Bool)
    let : (nerve (Discrete (ULift.{u + 1} Bool))).Finite := finite_nerve_discrete _
    let qc := (simplicialUndercategoryVertexEquiv (Sigma.desc q) c).val
    let d : simplicialRightCone (nerve (Discrete (ULift.{u + 1} Bool))) ⟶ S :=
      simplicialJoinBifunctor.map (eB.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ qc
    have hd_col : IsColimitDiagram d :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso eB.hom) qc).1
        ((isInfinityColimit_iff_isColimitDiagram _ _).1 hc)
    have hdG_col : IsColimitDiagram (d ≫ G) :=
      hG_fin (nerve (Discrete (ULift.{u + 1} Bool))) d hd_col
    obtain ⟨hCofan⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hdG_col
    -- Compare the `true`-leg of `d` with the underlying arrow of `w₀`.
    let a₀ := (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S).symm w₀.val
    let e₀ := Edge.mk' (SSet.yonedaEquiv a₀)
    have he₀_eq : a₀ = (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryHomEquiv (SSet.const pt) Δ[0]
          (SSet.yonedaEquiv.symm (leg.app (op ⦋0⦌) c))).val :=
      finalUndercategoryToPointed_arrow ht (leg.app (op ⦋0⦌) c)
    have hconst_eB (b : ULift.{u + 1} Bool) :
        SSet.const (discreteVertex b) ≫ eB.hom =
          Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) b := by
      have hv : SSet.const (discreteVertex b) = discreteNerveVertex (ULift.{u + 1} Bool) b := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [hv]
      exact discreteNerveVertex_comp_hom (ULift.{u + 1} Bool) b
    have hlegT : (colimitConeLeg d (discreteVertex ⟨true⟩)).edge = e₀.edge := by
      have h1 := colimitConeLeg_edge d (discreteVertex ⟨true⟩)
      rw [h1]
      change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ _) = SSet.yonedaEquiv a₀
      rw [he₀_eq]
      congr 1
      have hleg_comp : SSet.yonedaEquiv.symm (leg.app (op ⦋0⦌) c) =
          SSet.yonedaEquiv.symm c ≫ leg := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hleg_comp]
      congr 1
      have hlhs : simplicialJoinBifunctor.map
            ((SSet.const (discreteVertex ⟨true⟩) : (Δ[0] : SSet.{u + 1}) ⟶ _) ×ₘ
              𝟙 (Δ[0] : SSet.{u + 1})) ≫ d =
          simplicialJoinBifunctor.map
            (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩ ×ₘ
              𝟙 (Δ[0] : SSet.{u + 1})) ≫ qc := by
        dsimp only [d]
        erw [← Category.assoc, ← Functor.map_comp]
        congr 2
        exact Prod.ext (hconst_eB ⟨true⟩) (Category.comp_id _)
      rw [hlhs]
      dsimp only [leg, qc]
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        simplicialUndercategoryVertexEquiv_apply_val]
    have hsrc (b : ULift.{u + 1} Bool) :
        (colimitConeDiagram (d ≫ G)).app (op ⦋0⦌) (discreteVertex b) = G.app (op ⦋0⦌) pt := by
      change ((simplicialRightConeDiagram.app _ ≫ d ≫ G).app (op ⦋0⦌) (discreteVertex b)) = _
      have hb : simplicialRightConeDiagram.app _ ≫ d = eB.hom ≫ Sigma.desc q := by
        change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (eB.hom ×ₘ 𝟙 Δ[0]) ≫ qc = _
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        exact congrArg (eB.hom ≫ ·) (simplicialUndercategoryVertexEquiv (Sigma.desc q) c).property
      have h1 : (SSet.const (discreteVertex b) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
          (simplicialRightConeDiagram.app (nerve (Discrete (ULift.{u + 1} Bool))) ≫ d) ≫ G =
          SSet.const (G.app (op ⦋0⦌) pt) := by
        rw [hb, ← Category.assoc, ← Category.assoc, hconst_eB, Sigma.ι_comp_desc]
        exact SSet.const_comp pt G
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
      simpa only [Category.assoc] using h2
    -- Form a `BinaryCofan` in `E.HomotopyCategory` whose first leg is `homMk (e₀.map G)`.
    have hGe₀_leg : (e₀.map G).edge = (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩)).edge := by
      have hlegG : (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩)).edge =
          G.app (op ⦋1⦌) (colimitConeLeg d (discreteVertex ⟨true⟩)).edge := by
        rw [colimitConeLeg_edge (d ≫ G), colimitConeLeg_edge d, ← SSet.yonedaEquiv_comp]
        congr 1
      rw [hlegG, hlegT]
      rfl
    have hsrc_e₀ : G.app (op ⦋0⦌) (S.δ 1 (SSet.yonedaEquiv a₀)) = G.app (op ⦋0⦌) pt := by
      have h := (e₀.map G).src_eq
      exact h.symm.trans ((congrArg (E.δ 1) hGe₀_leg).trans
        ((colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩)).src_eq.trans (hsrc ⟨true⟩)))
    have htgt_e₀ : G.app (op ⦋0⦌) (S.δ 0 (SSet.yonedaEquiv a₀)) = colimitConeApex (d ≫ G) := by
      have h := (e₀.map G).tgt_eq
      exact h.symm.trans ((congrArg (E.δ 0) hGe₀_leg).trans
        (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩)).tgt_eq)
    let iT : mk (G.app (op ⦋0⦌) pt) ⟶ mk (colimitConeApex (d ≫ G)) :=
      eqToHom (congrArg mk (hsrc ⟨true⟩)).symm ≫
        homMk (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩))
    let iF : mk (G.app (op ⦋0⦌) pt) ⟶ mk (colimitConeApex (d ≫ G)) :=
      eqToHom (congrArg mk (hsrc ⟨false⟩)).symm ≫
        homMk (colimitConeLeg (d ≫ G) (discreteVertex ⟨false⟩))
    have hBin : IsColimit (BinaryCofan.mk iT iF) := by
      refine BinaryCofan.isColimitMk
        (fun s => Cofan.IsColimit.desc hCofan fun b =>
          eqToHom (congrArg mk (hsrc b)) ≫ (if b.down then s.inl else s.inr))
        (fun s => by
          dsimp only [iT]
          rw [Category.assoc]
          erw [Cofan.IsColimit.fac hCofan]
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl)
        (fun s => by
          dsimp only [iF]
          rw [Category.assoc]
          erw [Cofan.IsColimit.fac hCofan]
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl)
        (fun s m hm1 hm2 => by
          apply Cofan.IsColimit.hom_ext hCofan
          rintro ⟨_ | _⟩
          · erw [Cofan.IsColimit.fac hCofan]
            change homMk (colimitConeLeg (d ≫ G) (discreteVertex ⟨false⟩)) ≫ m =
              eqToHom (congrArg mk (hsrc ⟨false⟩)) ≫ s.inr
            dsimp only [iF] at hm2
            rw [← hm2, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp]
          · erw [Cofan.IsColimit.fac hCofan]
            change homMk (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩)) ≫ m =
              eqToHom (congrArg mk (hsrc ⟨true⟩)) ≫ s.inl
            dsimp only [iT] at hm1
            rw [← hm1, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp])
    -- Identify `homMk (e₀.map G)` with `iT` up to `eqToIso`, and apply `exists_isColimit_cokernelCofork`.
    obtain ⟨_, _⟩ := hE.exists_preadditive
    have : HasFiniteProducts E.HomotopyCategory := hE.hasFiniteProducts_and_nonempty_preadditive.1
    obtain ⟨g, hfg⟩ := hK_fib (e₀.map G)
    have hval : ((ihom (Δ[1] : SSet.{u + 1})).map G).app (op ⦋0⦌) w₀.val =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E (SSet.yonedaEquiv.symm (e₀.map G).edge) := by
      have h1 : SSet.yonedaEquiv.symm (e₀.map G).edge = a₀ ≫ G := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rw [h1, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    have hΦw₀ : Φ.app (op ⦋0⦌) w₀ =
        K.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) E
          (SSet.yonedaEquiv.symm (e₀.map G).edge)) := by
      change K.app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u + 1})).map G).app (op ⦋0⦌) w₀.val) = _
      rw [hval]
    let eS := eqToIso (congrArg mk hsrc_e₀)
    let eA := eqToIso (congrArg mk htgt_e₀)
    have hiT : homMk (e₀.map G) = eS.hom ≫ iT ≫ eA.inv := by
      have hgen : ∀ {x₁ x₂ y₁ y₂ : E _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂)
          (hx : x₁ = x₂) (hy : y₁ = y₂), e₁.edge = e₂.edge →
          homMk e₁ = eqToHom (congrArg mk hx) ≫ homMk e₂ ≫ eqToHom (congrArg mk hy).symm := by
        rintro _ _ _ _ e₁ e₂ rfl rfl he
        simp [Edge.ext he]
      have h1 := hgen (e₀.map G) (colimitConeLeg (d ≫ G) (discreteVertex ⟨true⟩))
        (hsrc_e₀.trans (hsrc ⟨true⟩).symm) htgt_e₀ hGe₀_leg
      dsimp only [iT, eS, eA]
      rw [h1, eqToIso.hom, eqToIso.inv]
      simp only [← Category.assoc, eqToHom_trans]
    have hsplit : IsSplitMono (homMk (e₀.map G)) := by
      have hret : iT ≫ BinaryCofan.IsColimit.desc hBin (𝟙 _) 0 = 𝟙 _ :=
        hBin.fac (BinaryCofan.mk (𝟙 _) 0) ⟨WalkingPair.left⟩
      refine ⟨⟨eA.hom ≫ BinaryCofan.IsColimit.desc hBin (𝟙 _) 0 ≫ eS.inv, ?_⟩⟩
      rw [hiT, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hret,
        Iso.hom_inv_id]
    obtain ⟨σ, z', p', q', hσ, hs⟩ := hfg
    have hrep : RepresentsCofiberSequence σ (homMk (e₀.map G)) (homMk g) :=
      ⟨(hE.isFiberSequence_iff_isCofiberSequence σ).1 hσ,
        ⟨e₀.map G, hs.left, rfl⟩, ⟨g, hs.bottom, rfl⟩⟩
    obtain ⟨w, ⟨hcok⟩⟩ := hE.exists_isColimit_cokernelCofork hrep
    have hBin' : IsColimit (BinaryCofan.mk (homMk (e₀.map G)) (eS.hom ≫ iF ≫ eA.inv)) := by
      rw [hiT]
      refine BinaryCofan.isColimitMk
        (fun s => eA.hom ≫ BinaryCofan.IsColimit.desc hBin (eS.inv ≫ s.inl) (eS.inv ≫ s.inr))
        (fun s => by
          have hl : iT ≫ BinaryCofan.IsColimit.desc hBin (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) =
              eS.inv ≫ s.inl :=
            hBin.fac (BinaryCofan.mk (eS.inv ≫ s.inl) (eS.inv ≫ s.inr)) ⟨WalkingPair.left⟩
          change (eS.hom ≫ iT ≫ eA.inv) ≫ eA.hom ≫ _ = s.inl
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hl, Iso.hom_inv_id_assoc])
        (fun s => by
          have hr : iF ≫ BinaryCofan.IsColimit.desc hBin (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) =
              eS.inv ≫ s.inr :=
            hBin.fac (BinaryCofan.mk (eS.inv ≫ s.inl) (eS.inv ≫ s.inr)) ⟨WalkingPair.right⟩
          change (eS.hom ≫ iF ≫ eA.inv) ≫ eA.hom ≫ _ = s.inr
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hr, Iso.hom_inv_id_assoc])
        (fun s m hm1 hm2 => by
          rw [← Iso.inv_comp_eq]
          apply BinaryCofan.IsColimit.hom_ext hBin
          · have hl : iT ≫ BinaryCofan.IsColimit.desc hBin (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) =
                eS.inv ≫ s.inl :=
              hBin.fac (BinaryCofan.mk (eS.inv ≫ s.inl) (eS.inv ≫ s.inr)) ⟨WalkingPair.left⟩
            change iT ≫ eA.inv ≫ m = iT ≫ BinaryCofan.IsColimit.desc hBin _ _
            rw [hl, Iso.eq_inv_comp]
            simpa only [Category.assoc] using hm1
          · have hr : iF ≫ BinaryCofan.IsColimit.desc hBin (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) =
                eS.inv ≫ s.inr :=
              hBin.fac (BinaryCofan.mk (eS.inv ≫ s.inl) (eS.inv ≫ s.inr)) ⟨WalkingPair.right⟩
            change iF ≫ eA.inv ≫ m = iF ≫ BinaryCofan.IsColimit.desc hBin _ _
            rw [hr, Iso.eq_inv_comp]
            simpa only [Category.assoc] using hm2)
    obtain ⟨hIsoCok⟩ := nonempty_iso_of_cokernel_binaryCofan hBin' hcok
    obtain ⟨hGpt⟩ := hG_pt
    exact ⟨(mapHomotopyCategory Φ).mapIso hzIso ≪≫ eqToIso (congrArg mk hΦw₀) ≪≫
      hIsoCok ≪≫ eS ≪≫ hGpt⟩
  exact ⟨Φ, hΦ_red, hΦ_ex, hΦ_z⟩

/-- Any reduced excisive functor `f : C ⟶ D` from a stable quasicategory `C` to a
quasicategory `D` with a final object and pullbacks lifts along `Ω∞ : Sp(D) ⟶ D`
to an exact functor `F : C ⟶ Sp(D)`. -/
public theorem exists_exact_comp_omegaInfinity {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (ht : ∃ t, IsFinal D t) (hp : AdmitsPullbacks D)
    (z : {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere s})
    {f : C ⟶ D} (hf_red : IsReduced f) (hf_ex : IsExcisive f) :
    ∃ F : C ⟶ (spectrumObjects D : SSet.{u + 1}),
      IsExact F ∧ AreHomotopic (F ≫ omegaInfinity D z) f := by
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let E : SSet.{u + 1} := reducedExcisiveFunctors C D
  let : E.Quasicategory := quasicategory_reducedExcisiveFunctors C D
  let Sp : SSet.{u + 1} := spectrumObjects D
  let : Sp.Quasicategory := quasicategory_spectrumObjects D
  have hE : IsStable E := isStable_reducedExcisiveFunctors hC.1
    (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hC).2.2.1 ht hp
  have hSp : IsStable Sp := isStable_spectrumObjects ht hp
  let vf : E _⦋0⦌ := ⟨functionSpaceVertexEquiv C D f,
    ⟨(mem_fullSubcategory_obj_zero _ _).mpr (by
      change IsExcisive ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D f))
      rw [Equiv.symm_apply_apply]; exact hf_ex),
     (mem_fullSubcategory_obj_zero _ _).mpr (by
      change IsReduced ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D f))
      rw [Equiv.symm_apply_apply]; exact hf_red)⟩⟩
  obtain ⟨Φ, hΦ_red, hΦ_ex, ⟨hΦ_iso⟩⟩ := exists_reducedExcisive_of_isStable hE z vf
  let vΦ : (reducedExcisiveFunctors P E : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv P E Φ,
      ⟨(mem_fullSubcategory_obj_zero _ _).mpr (by
        change IsExcisive ((functionSpaceVertexEquiv P E).symm (functionSpaceVertexEquiv P E Φ))
        rw [Equiv.symm_apply_apply]; exact hΦ_ex),
       (mem_fullSubcategory_obj_zero _ _).mpr (by
        change IsReduced ((functionSpaceVertexEquiv P E).symm (functionSpaceVertexEquiv P E Φ))
        rw [Equiv.symm_apply_apply]; exact hΦ_red)⟩⟩
  let sw := reducedExcisiveSwapIso C P ht hp
  let vF : (reducedExcisiveFunctors C Sp : SSet.{u + 1}) _⦋0⦌ := sw.inv.app (op ⦋0⦌) vΦ
  let F : C ⟶ Sp := (functionSpaceVertexEquiv C Sp).symm vF.val
  have hF_ex : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp vF.property.1
  have hF_red : IsReduced F := (mem_fullSubcategory_obj_zero _ _).mp vF.property.2
  refine ⟨F, (reduced_excisive_iff_isExact hC hSp).1 ⟨hF_red, hF_ex⟩, ?_⟩
  -- Compare `F ≫ Ω∞` with `Φ(z.val)` via `reducedExcisiveSwapIso_hom_evalAtVertex`.
  have hswap := reducedExcisiveSwapIso_hom_evalAtVertex C P ht hp z.val
  have hval := ConcreteCategory.congr_hom (congr_app hswap (op ⦋0⦌)) vF
  have hinv : sw.hom.app (op ⦋0⦌) vF = vΦ := by
    change (sw.inv ≫ sw.hom).app (op ⦋0⦌) vΦ = vΦ
    rw [sw.inv_hom_id]; rfl
  have hlhs : ((reducedExcisiveFunctors C D).ι).app (op ⦋0⦌) (Φ.app (op ⦋0⦌) z.val) =
      functionSpaceVertexEquiv C D (F ≫ omegaInfinity D z) := by
    have hL : (sw.hom ≫ (reducedExcisiveFunctors P E).ι ≫ evalAtVertex z.val E ≫
        (reducedExcisiveFunctors C D).ι).app (op ⦋0⦌) vF =
        (reducedExcisiveFunctors C D).ι.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) z.val) := by
      change (reducedExcisiveFunctors C D).ι.app (op ⦋0⦌)
        ((evalAtVertex z.val E).app (op ⦋0⦌) (sw.hom.app (op ⦋0⦌) vF).val) = _
      rw [hinv]
      exact congrArg ((reducedExcisiveFunctors C D).ι.app (op ⦋0⦌))
        (evalAtVertex_app_functionSpaceVertexEquiv Φ z.val)
    have hR : ((reducedExcisiveFunctors C Sp).ι ≫
        (ihom C).map (omegaInfinity D z)).app (op ⦋0⦌) vF =
        functionSpaceVertexEquiv C D (F ≫ omegaInfinity D z) := by
      change ((ihom C).map (omegaInfinity D z)).app (op ⦋0⦌) vF.val = _
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    exact hL.symm.trans (hval.trans hR)
  have hmapIso := (mapHomotopyCategory (reducedExcisiveFunctors C D).ι).mapIso hΦ_iso
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨eqToIso (congrArg mk hlhs).symm ≪≫ hmapIso⟩

end HigherAlgebra.Spectra
