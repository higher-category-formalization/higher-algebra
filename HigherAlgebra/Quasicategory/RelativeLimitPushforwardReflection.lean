module

public import HigherAlgebra.Quasicategory.RelativeLimitReflection
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Fibrations.LimitClassifiers
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
import HigherAlgebra.Quasicategory.RelativeLimitBoundary
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Relative limits along a reflection over a base

A cone in the pushforward along a correspondence can be tested for being a
limit relative to restriction to a reflective subcomplex. The reflection
homotopy is required to be over the base of the pushforward, and the cone is
over a constant vertex of that base.

We apply the joined-boundary test to the arrows along the reflection unit.
CoCartesian sections over the last cone are homotopic to constant sections
in the fiber. After the arrow lift, coCartesian homotopy extension restores
the prescribed restriction.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

open LeanFormalizations.Quasicategories (leftAnodyneExtensions_simplicialJoinInl_point
  leftAnodyneExtensions_le_anodyneExtensions exists_cylinderExtension_of_anodyne
  anodyneExtensions_coherentIso_forwardEdge kanComplex_equivalenceCore)
open LeanFormalizations.Quasicategories (boundaryLastVertex surjective_vertices_of_isPullback)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (exists_extension_over_joinBoundary)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherAlgebra.Limits (transpose comp_transpose transpose_bijective)

private theorem exists_extension_of_vertical_homotopy
    {W X S : SSet.{u}} [S.Quasicategory] (q : X ⟶ S) [InnerFibration q]
    (A B : W.Subcomplex) (hf : ∀ x : W _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (f : W ⟶ X) (H : B.toSSet ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = B.ι ≫ f)
    (hq : H ≫ q = fst _ _ ≫ B.ι ≫ f ≫ q)
    (hAB : (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) ▷ Δ[1] ≫ H =
      fst _ _ ≫ (A ⊓ B).ι ≫ f) :
    ∃ g : W ⟶ X, A.ι ≫ g = A.ι ≫ f ∧ B.ι ≫ g = ι₁ ≫ H ∧ g ≫ q = f ≫ q := by
  let U := A ⊔ B
  let a : A.toSSet ⟶ U.toSSet := Subcomplex.homOfLE le_sup_left
  let b : B.toSSet ⟶ U.toSSet := Subcomplex.homOfLE le_sup_right
  let c : (A ⊓ B).toSSet ⟶ A.toSSet := Subcomplex.homOfLE inf_le_left
  let d : (A ⊓ B).toSSet ⟶ B.toSSet := Subcomplex.homOfLE inf_le_right
  have hc : c ≫ A.ι = (A ⊓ B).ι := rfl
  have ha : a ≫ U.ι = A.ι := rfl
  have hb : b ≫ U.ι = B.ι := rfl
  have P : IsPushout c d a b :=
    Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : Subcomplex.BicartSq (A ⊓ B) A B U)
  have PT := P.map (tensorRight (Δ[1] : SSet.{u}))
  let F := fst A.toSSet (Δ[1] : SSet.{u}) ≫ A.ι ≫ f
  have hF : F = fst A.toSSet (Δ[1] : SSet.{u}) ≫ A.ι ≫ f := rfl
  have hw : (c ▷ Δ[1]) ≫ F = (d ▷ Δ[1]) ≫ H := by
    rw [hAB, hF, whiskerRight_fst_assoc, reassoc_of% hc]
  let G := PT.desc F H hw
  have haG : (a ▷ Δ[1]) ≫ G = F := PT.inl_desc _ _ _
  have hbG : (b ▷ Δ[1]) ≫ G = H := PT.inr_desc _ _ _
  have hG₀ : ι₀ ≫ G = U.ι ≫ f := by
    apply P.hom_ext
    · rw [← ι₀_comp_assoc, haG, hF, ι₀_fst_assoc, reassoc_of% ha]
    · rw [← ι₀_comp_assoc, hbG, h₀, reassoc_of% hb]
  have hGq : G ≫ q = U.ι ▷ Δ[1] ≫ fst W Δ[1] ≫ f ≫ q := by
    apply PT.hom_ext
    · change (a ▷ Δ[1]) ≫ G ≫ q = (a ▷ Δ[1]) ≫ fst U.toSSet Δ[1] ≫ U.ι ≫ f ≫ q
      rw [reassoc_of% haG, hF, whiskerRight_fst_assoc, reassoc_of% ha]
      rfl
    · change (b ▷ Δ[1]) ≫ G ≫ q = (b ▷ Δ[1]) ≫ fst U.toSSet Δ[1] ≫ U.ι ≫ f ≫ q
      rw [reassoc_of% hbG, hq, whiskerRight_fst_assoc, reassoc_of% hb]
  have hGv (v : U.toSSet _⦋0⦌) :
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ G) := by
    let v' : A.toSSet _⦋0⦌ := ⟨v.1, hf v.1⟩
    have hv : a.app _ v' = v := Subtype.ext rfl
    rw [← hv, ← SSet.const_comp, ← Category.id_comp (𝟙 (Δ[1] : SSet.{u})),
      ← lift_whiskerRight, Category.assoc, haG, hF, lift_fst_assoc, SSet.const_comp]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
  obtain ⟨V, _, hV, hVq, _⟩ := HigherAlgebra.Fibrations.exists_cocartesian_homotopy
    U f G (fst W Δ[1] ≫ f ≫ q) hG₀.symm (by rw [ι₀_fst_assoc]) hGq hGv
      (fun v hv ↦ (hv (Or.inl (hf v))).elim)
  have hrestrict {D : W.Subcomplex} (j : D.toSSet ⟶ U.toSSet) (hj : j ≫ U.ι = D.ι) :
      D.ι ≫ ι₁ ≫ V = ι₁ ≫ j ▷ Δ[1] ≫ G := by
    rw [← ι₁_comp_assoc, ← hj, comp_whiskerRight_assoc, hV]
  refine ⟨ι₁ ≫ V, ?_, ?_, ?_⟩
  · rw [hrestrict a ha, haG, hF, ι₁_fst_assoc]
  · rw [hrestrict b hb, hbG]
  · rw [Category.assoc, hVq, ι₁_fst_assoc]


private theorem correct_arrow_extension {W U V X S : SSet.{u}} [S.Quasicategory]
    (q : X ⟶ S) [InnerFibration q] {a : U ⟶ W} {b : V ⟶ W} [Mono a] [Mono b]
    (hv : Function.Surjective (a.app (op ⦋0⦌)))
    (J : W ⊗ Δ[1] ⟶ X) (H : U ⊗ Δ[1] ⟶ X) (f : V ⟶ X)
    (hA : a ▷ Δ[1] ≫ J = H) (hB : ι₁ ≫ b ▷ Δ[1] ≫ J = f)
    (hq : b ▷ Δ[1] ≫ J ≫ q = fst _ _ ≫ b ≫ ι₀ ≫ J ≫ q)
    (hAB : ∀ {D : SSet.{u}} (x : D ⟶ U) (y : D ⟶ V), x ≫ a = y ≫ b →
      x ▷ Δ[1] ≫ H = fst _ _ ≫ x ≫ ι₀ ≫ H) :
    ∃ F : W ⟶ X, a ≫ F = ι₀ ≫ H ∧ b ≫ F = f ∧ F ≫ q = ι₀ ≫ J ≫ q := by
  let A := Subcomplex.range a
  let B := Subcomplex.range b
  let eA := asIso (Subcomplex.toRange a)
  let eB := asIso (Subcomplex.toRange b)
  have heA : eA.inv ≫ a = A.ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι a).symm
  have heB : eB.inv ≫ b = B.ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι b).symm
  let k : B.toSSet ⊗ Δ[1] ⟶ X := B.ι ▷ Δ[1] ≫ J
  have hk : k = eB.inv ▷ Δ[1] ≫ b ▷ Δ[1] ≫ J := by
    rw [← comp_whiskerRight_assoc, heB]
  have h₀ : ι₀ ≫ k = B.ι ≫ ι₀ ≫ J := by rw [← ι₀_comp_assoc]
  have hkq : k ≫ q = fst _ _ ≫ B.ι ≫ ι₀ ≫ J ≫ q := by
    rw [hk, Category.assoc, Category.assoc, hq, whiskerRight_fst_assoc, reassoc_of% heB]
  let x : (A ⊓ B).toSSet ⟶ U := Subcomplex.homOfLE inf_le_left ≫ eA.inv
  let y : (A ⊓ B).toSSet ⟶ V := Subcomplex.homOfLE inf_le_right ≫ eB.inv
  have hx : x ≫ a = (A ⊓ B).ι := by rw [show x = _ from rfl, Category.assoc, heA]; rfl
  have hy : y ≫ b = (A ⊓ B).ι := by rw [show y = _ from rfl, Category.assoc, heB]; rfl
  have hAB' : Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ▷ Δ[1] ≫ k =
      fst _ _ ≫ (A ⊓ B).ι ≫ ι₀ ≫ J := by
    change Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ▷ Δ[1] ≫
      B.ι ▷ Δ[1] ≫ J = _
    rw [← comp_whiskerRight_assoc]
    change (A ⊓ B).ι ▷ Δ[1] ≫ J = _
    rw [← hx, comp_whiskerRight_assoc, hA, hAB x y (hx.trans hy.symm),
      ← hA, ι₀_comp_assoc, Category.assoc x a]
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := exists_extension_of_vertical_homotopy q A B
    (fun v ↦ hv v) (ι₀ ≫ J) k h₀ (by simpa only [Category.assoc] using hkq)
    (by simpa only [Category.assoc] using hAB')
  refine ⟨F, ?_, ?_, by simpa only [Category.assoc] using hF₃⟩
  · rw [← Subcomplex.toRange_ι a, Category.assoc, hF₁, ← Category.assoc (Subcomplex.toRange a),
      Subcomplex.toRange_ι, ← ι₀_comp_assoc, hA]
  · rw [← Subcomplex.toRange_ι b, Category.assoc, hF₂, hk, ← ι₁_comp_assoc,
      ← comp_whiskerRight_assoc]
    change ι₁ ≫ (eB.hom ≫ eB.inv) ▷ Δ[1] ≫ b ▷ Δ[1] ≫ J = f
    rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, hB]

variable {T T' Y Y₀ Z : SSet.{u}} {i : Y₀ ⟶ Y} {p : Y ⟶ Z}

private def parameterMap {d : T ⟶ Z} {d' : T' ⟶ Z} (j : T ⟶ T') (hj : j ≫ d' = d) :
    pullback d p ⟶ pullback d' p :=
  pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _) (by
    rw [Category.assoc, hj, pullback.condition])

@[local simp, reassoc]
private theorem parameterMap_fst {d : T ⟶ Z} {d' : T' ⟶ Z}
    (j : T ⟶ T') (hj : j ≫ d' = d) :
    parameterMap (p := p) j hj ≫ pullback.fst _ _ = pullback.fst _ _ ≫ j :=
  pullback.lift_fst _ _ _
attribute [local simp] parameterMap_fst_assoc

@[local simp, reassoc]
private theorem parameterMap_snd {d : T ⟶ Z} {d' : T' ⟶ Z}
    (j : T ⟶ T') (hj : j ≫ d' = d) :
    parameterMap (p := p) j hj ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _
attribute [local simp] parameterMap_snd_assoc

private theorem isPullback_parameterMap {d : T ⟶ Z} {d' : T' ⟶ Z}
    (j : T ⟶ T') (hj : j ≫ d' = d) :
    IsPullback (parameterMap (p := p) j hj) (pullback.fst _ _) (pullback.fst _ _) j := by
  refine IsPullback.of_right ?_ (parameterMap_fst j hj) (IsPullback.of_hasPullback d' p).flip
  simpa only [parameterMap_snd, hj] using (IsPullback.of_hasPullback d p).flip

private def subparameterMap (d : T ⟶ Z) : pullback d (i ≫ p) ⟶ pullback d p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i) (by
    rw [Category.assoc, pullback.condition])

@[local simp, reassoc]
private theorem subparameterMap_fst (d : T ⟶ Z) :
    subparameterMap (i := i) (p := p) d ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _
attribute [local simp] subparameterMap_fst_assoc

@[local simp, reassoc]
private theorem subparameterMap_snd (d : T ⟶ Z) :
    subparameterMap (i := i) (p := p) d ≫ pullback.snd _ _ = pullback.snd _ _ ≫ i :=
  pullback.lift_snd _ _ _
attribute [local simp] subparameterMap_snd_assoc

private theorem isPullback_subparameterMap (d : T ⟶ Z) :
    IsPullback (subparameterMap (i := i) (p := p) d) (pullback.snd _ _) (pullback.snd _ _) i := by
  refine IsPullback.of_right ?_ (subparameterMap_snd d) (IsPullback.of_hasPullback d p)
  simpa only [subparameterMap_fst] using IsPullback.of_hasPullback d (i ≫ p)


section

variable (h : ReflectionHomotopy i)
variable (hh : h.homotopy ≫ p = fst _ _ ≫ p)

include hh in
private theorem retraction_over : h.retraction ≫ i ≫ p = p := by
  rw [← Category.assoc, ← h.ι₁_homotopy, Category.assoc, hh, ι₁_fst_assoc]

private def pullbackRetraction (d : T ⟶ Z) :
    pullback d p ⟶ pullback d (i ≫ p) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ h.retraction) (by
    rw [Category.assoc, retraction_over h hh, pullback.condition])

private def pullbackCylinder (d : T ⟶ Z) :
    pullback d p ⊗ Δ[1] ⟶ pullback d p :=
  pullback.lift (fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ▷ Δ[1] ≫ h.homotopy) (by
    rw [Category.assoc, Category.assoc, hh, whiskerRight_fst_assoc, pullback.condition])

@[local simp, reassoc]
private theorem pullbackCylinder_fst (d : T ⟶ Z) :
    pullbackCylinder h hh d ≫ pullback.fst _ _ = fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _
attribute [local simp] pullbackCylinder_fst_assoc

@[local simp, reassoc]
private theorem pullbackCylinder_snd (d : T ⟶ Z) :
    pullbackCylinder h hh d ≫ pullback.snd _ _ = pullback.snd _ _ ▷ Δ[1] ≫ h.homotopy :=
  pullback.lift_snd _ _ _
attribute [local simp] pullbackCylinder_snd_assoc

include hh in
private theorem pullbackCylinder_source (d : T ⟶ Z) :
    ι₀ ≫ pullbackCylinder h hh d = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, pullbackCylinder_snd, ι₀_comp_assoc, h.ι₀_homotopy]
    simp

include hh in
private theorem pullbackCylinder_target (d : T ⟶ Z) :
    ι₁ ≫ pullbackCylinder h hh d = pullbackRetraction h hh d ≫ subparameterMap d := by
  apply pullback.hom_ext
  · simp [pullbackRetraction]
  · rw [Category.assoc, pullbackCylinder_snd, ι₁_comp_assoc, h.ι₁_homotopy]
    simp [pullbackRetraction, Category.assoc]

include hh in
private theorem pullbackCylinder_natural {d : T ⟶ Z} {d' : T' ⟶ Z} (j : T ⟶ T')
    (hj : j ≫ d' = d) :
    parameterMap j hj ▷ Δ[1] ≫ pullbackCylinder h hh d' =
      pullbackCylinder h hh d ≫ parameterMap j hj := by
  apply pullback.hom_ext
  · simp [Category.assoc, whiskerRight_fst_assoc]
  · rw [Category.assoc, pullbackCylinder_snd, ← comp_whiskerRight_assoc, parameterMap_snd,
      Category.assoc, parameterMap_snd, pullbackCylinder_snd]

include hh in
private theorem pullbackCylinder_subparameterMap (d : T ⟶ Z) :
    subparameterMap (i := i) (p := p) d ▷ Δ[1] ≫ pullbackCylinder h hh d =
      fst _ _ ≫ subparameterMap d := by
  apply pullback.hom_ext
  · simp [whiskerRight_fst_assoc]
  · rw [Category.assoc, pullbackCylinder_snd, ← comp_whiskerRight_assoc, subparameterMap_snd,
      comp_whiskerRight_assoc, h.whiskerRight_homotopy, whiskerRight_fst_assoc,
      Category.assoc, subparameterMap_snd]

end

attribute [local simp] pullbackCylinder_fst pullbackCylinder_snd
  pullbackCylinder_fst_assoc pullbackCylinder_snd_assoc

private theorem exists_coherent_core_cylinder {D K : SSet.{u}} [D.Quasicategory]
    (f : simplicialLeftCone K ⟶ D)
    (he : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K,
      Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ f))).InvStruct) :
    ∃ H : simplicialLeftCone K ⊗ coherentIso.{u} ⟶ D,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H =
        SSet.const (f.app _ (simplicialLeftConeVertex K)) ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = f := by
  let L := simplicialLeftCone K
  let M := equivalenceCore D
  have : M.toSSet.KanComplex := kanComplex_equivalenceCore D
  have hM : Subcomplex.range f ≤ M := by
    rintro n _ ⟨v, rfl⟩ θ
    have h := he (SSet.yonedaEquiv.symm (L.map θ.op v))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, f.naturality_apply] at h
    exact h
  let f₀ := Subcomplex.lift f hM
  have hf₀ : f₀ ≫ M.ι = f := Subcomplex.lift_ι _ _
  let v := f₀.app (op ⦋0⦌) (simplicialLeftConeVertex K)
  let j := simplicialLeftConePoint.app K
  have hj : anodyneExtensions j := leftAnodyneExtensions_le_anodyneExtensions _
    (leftAnodyneExtensions_simplicialJoinInl_point K)
  have hv : j ≫ f₀ = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  obtain ⟨G, _, h₀, h₁⟩ := exists_cylinderExtension_of_anodyne j hj
    (SSet.const v) f₀ (SSet.const v) (by simp) (by rw [hv, SSet.comp_const])
  have ht : Fibration (terminal.from M.toSSet) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let k := L ◁ e
  have hs : HasLiftingProperty k (terminal.from M.toSSet) :=
    (anodyneExtensions_coherentIso_forwardEdge.whiskerLeft L) _
      ((HomotopicalAlgebra.fibration_iff _).1 ht)
  let sq : CommSq G k (terminal.from M.toSSet) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have := hs.sq_hasLift sq
  have hfac (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 L) (SSet.const (e.app _ a)) ≫ sq.lift =
        lift (𝟙 L) (SSet.const a) ≫ G := by
    rw [← SSet.const_comp, ← Category.id_comp (𝟙 L), ← lift_whiskerLeft, Category.assoc]
    exact congrArg (_ ≫ ·) sq.fac_left
  have he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ := rfl
  have he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ := rfl
  refine ⟨sq.lift ≫ M.ι, ?_, ?_⟩
  · have hv' : M.ι.app (op ⦋0⦌) v = f.app _ (simplicialLeftConeVertex K) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ _) _
    rw [← Category.assoc, ← he₀, hfac]
    change (ι₀ ≫ G) ≫ M.ι = _
    rw [h₀, SSet.const_comp, hv']
  · rw [← Category.assoc, ← he₁, hfac]
    change (ι₁ ≫ G) ≫ M.ι = _
    rw [h₁, hf₀]

private theorem areHomotopic_of_cocartesian_section_const {Y Z K : SSet.{u}} (p : Y ⟶ Z)
    [InnerFibration p] [K.Quasicategory] (z : Z _⦋0⦌)
    (s : simplicialLeftCone K ⟶ pullback p (SSet.const z : simplicialLeftCone K ⟶ Z))
    (hs : s ≫ pullback.snd _ _ = 𝟙 _)
    (hse : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K,
       IsCocartesianEdge (pullback.snd _ _) (e ≫ s)) :
    ∃ (y : Y _⦋0⦌) (hy : p.app (op ⦋0⦌) y = z),
      AreHomotopic (pullback.lift (SSet.const y) (𝟙 _)
        (by rw [SSet.const_comp, hy, Category.id_comp])) s := by
  let L := simplicialLeftCone K
  let d : L ⟶ Z := SSet.const z
  let t : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const z
  let u := stdSimplex.isTerminalObj₀.from L
  let W := pullback p d
  let D := pullback p t
  let b : W ⟶ D := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ u) (by
    rw [Category.assoc, SSet.comp_const, pullback.condition])
  have hb : b ≫ pullback.fst _ _ = pullback.fst p d := pullback.lift_fst _ _ _
  have PB : IsPullback b (pullback.snd p d) (pullback.snd p t) u := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p t)
    have hu : u ≫ t = d := SSet.comp_const _ _
    simpa only [hb, hu] using IsPullback.of_hasPullback p d
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : L.Quasicategory := by
    change (simplicialJoin (Δ[0] : SSet.{u}) K).Quasicategory
    exact LeanFormalizations.Quasicategories.quasicategory_simplicialJoin _ _
  have : (Δ[0] : SSet.{u}).KanComplex := (kanComplex_iff_hornFilling _).2
    fun _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd p d)
  have : D.Quasicategory := quasicategory_of_innerFibration (pullback.snd p t)
  have hD : IsCocartesianFibration (pullback.snd p t) :=
    isCocartesianFibration_pullback_snd_const p z
  have he (e : (Δ[1] : SSet.{u}) ⟶ L) :
      Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ s ≫ b))).InvStruct := by
    apply (isCocartesianEdge_iff_invStruct_of_kanBase (pullback.snd p t) _).1
    exact (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      hD PB (e ≫ s)).1 (hse e)
  obtain ⟨G, h₀, h₁⟩ := exists_coherent_core_cylinder (s ≫ b) he
  let v := simplicialLeftConeVertex K
  let y := (s ≫ b ≫ pullback.fst p t).app (op ⦋0⦌) v
  have hy : p.app (op ⦋0⦌) y = z := by
    have hy' : (s ≫ b ≫ pullback.fst p t) ≫ p = SSet.const z := by
      rw [Category.assoc, Category.assoc, pullback.condition, pullback.lift_snd_assoc,
        SSet.comp_const, SSet.comp_const]
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hy' (op ⦋0⦌)) v
    simpa [y] using hv
  have : (coherentIso.{u}).KanComplex := coherentIso_kanComplex
  refine ⟨y, hy, (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ?_⟩
  let J : L ⊗ coherentIso.{u} ⟶ W := pullback.lift (G ≫ pullback.fst p t) (fst _ _)
    (by rw [Category.assoc, pullback.condition]; simp [d, t])
  refine ⟨J, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, show J ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        reassoc_of% h₀, pullback.lift_fst, SSet.const_comp]
      rfl
    · rw [Category.assoc, show J ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        lift_fst, pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, show J ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        reassoc_of% h₁, hb]
    · rw [Category.assoc, show J ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        lift_fst, hs]

variable {X S P P₀ K : SSet.{u}}

private theorem parameterMap_comp {d : T ⟶ Z} {d' : T' ⟶ Z} {T'' : SSet.{u}}
    {d'' : T'' ⟶ Z} (a : T ⟶ T') (b : T' ⟶ T'') (ha : a ≫ d' = d)
    (hb : b ≫ d'' = d') :
    parameterMap (p := p) a ha ≫ parameterMap b hb =
      parameterMap (a ≫ b) (by rw [Category.assoc, hb, ha]) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private theorem parameterMap_subparameterMap {d : T ⟶ Z} {d' : T' ⟶ Z} (a : T ⟶ T')
    (ha : a ≫ d' = d) :
    parameterMap (p := i ≫ p) a ha ≫ subparameterMap d' =
      subparameterMap d ≫ parameterMap a ha := by
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- The evaluation of a map to a pushforward on the pullback of its parameter space. -/
def relativePushforwardEval {π : P ⟶ Z} (ev : pullback π p ⟶ X) {d : T ⟶ Z}
    (f : T ⟶ P) (hf : f ≫ π = d) : pullback d p ⟶ X :=
  parameterMap f hf ≫ ev

/-- Evaluation agrees with the realization of the diagram by the usual pullback map. -/
theorem relativePushforwardEval_eq_pullbackMap {π : P ⟶ Z} (ev : pullback π p ⟶ X)
    {d : T ⟶ Z} (f : T ⟶ P) (hf : f ≫ π = d) :
    relativePushforwardEval ev f hf =
      pullback.map d p π p f (𝟙 Y) (𝟙 Z) (by simpa using hf.symm) (by simp) ≫ ev := by
  rfl

private theorem relativePushforwardEval_natural {π : P ⟶ Z} (ev : pullback π p ⟶ X)
    {d : T ⟶ Z} {d' : T' ⟶ Z} (a : T ⟶ T') (f : T' ⟶ P) (ha : a ≫ d' = d) (hf : f ≫ π = d') :
    relativePushforwardEval ev (a ≫ f) (by rw [Category.assoc, hf, ha]) =
      parameterMap a ha ≫ relativePushforwardEval ev f hf := by
  change parameterMap (a ≫ f) _ ≫ ev = parameterMap a ha ≫ parameterMap f hf ≫ ev
  exact (congrArg (· ≫ ev) (parameterMap_comp a f ha hf).symm).trans (Category.assoc _ _ _)

private theorem relativePushforwardEval_congr {π : P ⟶ Z} (ev : pullback π p ⟶ X)
    {d : T ⟶ Z} {a b : T ⟶ P} (ha : a ≫ π = d) (hb : b ≫ π = d) (h : a = b) :
    relativePushforwardEval ev a ha = relativePushforwardEval ev b hb := by
  subst b
  rfl

private theorem relativePushforwardEval_over {q : X ⟶ S} {b : Y ⟶ S} {π : P ⟶ Z}
    {ev : pullback π p ⟶ X} (hev : ev ≫ q = pullback.snd _ _ ≫ b)
    {d : T ⟶ Z} (f : T ⟶ P) (hf : f ≫ π = d) :
    relativePushforwardEval ev f hf ≫ q = pullback.snd _ _ ≫ b := by
  rw [relativePushforwardEval, Category.assoc, hev, parameterMap_snd_assoc]

/-- The evaluation map represents the pushforward along the correspondence Z ← Y → S. -/
@[expose] def IsRelativePushforward {q : X ⟶ S} {b : Y ⟶ S} {π : P ⟶ Z}
    {ev : pullback π p ⟶ X} (hev : ev ≫ q = pullback.snd _ _ ≫ b) : Prop :=
  ∀ (T : SSet.{u}) (d : T ⟶ Z), Function.Bijective
    (fun f : {f : T ⟶ P // f ≫ π = d} ↦
      (⟨relativePushforwardEval ev f.val f.property, by
        rw [relativePushforwardEval_eq_pullbackMap, Category.assoc, hev]
        simp [pullback.map]⟩ :
        {F : pullback d p ⟶ X // F ≫ q = pullback.snd _ _ ≫ b}))

private theorem vertices_joinBoundary (K : SSet.{u}) (n : ℕ) :
    Function.Surjective
      (((simplicialJoinFixedRight K).map (boundary (n + 1)).ι).app (op ⦋0⦌)) := by
  intro v
  rcases simplicialJoin_vertex_mem_range Δ[n + 1] K v with ⟨a, ha⟩ | ⟨k, hk⟩
  · have hm : a ∈ (boundary (n + 1) : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos n)]
      trivial
    refine ⟨(simplicialJoinInl _ K).app _ ⟨a, hm⟩, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialJoinInl_naturality (boundary (n + 1)).ι (𝟙 K)) _) ⟨a, hm⟩).trans ha
  · refine ⟨(simplicialJoinInr _ K).app _ k, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialJoinInr_naturality (boundary (n + 1)).ι (𝟙 K)) _) k).trans hk

set_option maxHeartbeats 1500000 in
/-- A cone over a constant vertex in the base of a pushforward is a relative limit for restriction
to a reflective subcomplex, provided each cone of arrows along the reflection unit is an arrow
limit. The reflection homotopy lies over the base of the pushforward. -/
theorem isRelativeLimitDiagram_of_pushforwardReflection [K.Quasicategory] [InnerFibration p]
    [Mono i] [S.Quasicategory] {q : X ⟶ S} (hq : IsCategoricalFibration q)
    (h : ReflectionHomotopy i) (hh : h.homotopy ≫ p = fst _ _ ≫ p)
    {b : Y ⟶ S} {π : P ⟶ Z} {π₀ : P₀ ⟶ Z}
    {ev : pullback π p ⟶ X} {ev₀ : pullback π₀ (i ≫ p) ⟶ X}
    {hev : ev ≫ q = pullback.snd _ _ ≫ b}
    {hev₀ : ev₀ ≫ q = pullback.snd _ _ ≫ i ≫ b}
    (hP : IsRelativePushforward hev) (hP₀ : IsRelativePushforward hev₀)
    (ρ : P ⟶ P₀) (hρ : ρ ≫ π₀ = π)
    (hρev : relativePushforwardEval ev₀ ρ hρ = pullback.map π (i ≫ p) π p
      (𝟙 P) i (𝟙 Z) (by simp) (by simp) ≫ ev)
    (z : Z _⦋0⦌) (g : simplicialLeftCone K ⟶ P) (hg : g ≫ π = SSet.const z)
    (hG : ∀ (y : Y _⦋0⦌) (hy : p.app (op ⦋0⦌) y = z),
      IsArrowLimitDiagram q
        (pullback.lift (fst (simplicialLeftCone K) Δ[1]) (snd _ Δ[1] ≫ h.unit y) (by
          rw [Category.assoc, ReflectionHomotopy.unit, Category.assoc, hh, lift_fst_assoc,
            SSet.const_comp, hy, SSet.comp_const, SSet.comp_const]) ≫ relativePushforwardEval ev g hg)) :
    IsRelativeLimitDiagram ρ g := by
  have hqI : InnerFibration q := hq.innerFibration
  apply (isRelativeLimitDiagram_iff_boundary_join _ _).2
  intro n a l ha hga
  let T := simplicialJoin (Δ[n + 1] : SSet.{u}) K
  let U := simplicialJoin (∂Δ[n + 1] : SSet.{u}) K
  let L := simplicialLeftCone K
  let j : U ⟶ T := (simplicialJoinFixedRight K).map (boundary (n + 1)).ι
  let μ : L ⟶ U := (simplicialJoinFixedRight K).map
    (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1])
  let ν : L ⟶ T := (simplicialJoinFixedRight K).map
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1])
  have hμ : μ ≫ j = ν := (Functor.map_comp _ _ _).symm.trans
    (congrArg (simplicialJoinFixedRight K).map (SSet.const_comp _ _))
  let d : T ⟶ Z := l ≫ π₀
  let d' : U ⟶ Z := j ≫ d
  let dz : L ⟶ Z := SSet.const z
  have ha' : a ≫ π = d' := by
    change a ≫ π = j ≫ l ≫ π₀
    have h₁ : a ≫ ρ = j ≫ l := ha
    rw [← Category.assoc, ← h₁, Category.assoc, hρ]
  have hdz : μ ≫ d' = dz := by
    have h₁ : μ ≫ a = g := hga
    rw [← ha', ← Category.assoc, h₁]
    exact hg
  let W := pullback d p
  let W' := pullback d' p
  let W₀ := pullback d (i ≫ p)
  let A : W' ⟶ W := parameterMap j rfl
  let B : W₀ ⟶ W := subparameterMap d
  let σ : W ⟶ S := pullback.snd _ _ ≫ b
  let F' : W' ⟶ X := relativePushforwardEval ev a ha'
  let F₀ : W₀ ⟶ X := relativePushforwardEval ev₀ l rfl
  have hF' : F' ≫ q = A ≫ σ := by simp [F', relativePushforwardEval_over hev, σ, A]
  have hF₀ : F₀ ≫ q = B ≫ σ := by simp [F₀, relativePushforwardEval_over hev₀, σ, B]
  have hρev' : relativePushforwardEval ev₀ ρ hρ = subparameterMap π ≫ ev := by
    refine hρev.trans (congrArg (· ≫ ev) ?_)
    apply pullback.hom_ext <;> simp [pullback.map]
  have hcompat :
      subparameterMap d' ≫ F' = parameterMap j rfl ≫ F₀ := by
    change subparameterMap d' ≫ relativePushforwardEval ev a ha' =
      parameterMap j rfl ≫ relativePushforwardEval ev₀ l rfl
    have h₁ : a ≫ ρ = j ≫ l := ha
    rw [← relativePushforwardEval_natural ev₀ j l rfl rfl,
      ← relativePushforwardEval_congr ev₀ (by rw [Category.assoc, hρ, ha']) _ h₁,
      relativePushforwardEval_natural ev₀ a ρ ha' hρ, hρev', ← Category.assoc,
      parameterMap_subparameterMap, Category.assoc]
    rfl
  let R : W ⟶ W₀ := pullbackRetraction h hh d
  let C := pullbackCylinder h hh d
  let C' := pullbackCylinder h hh d'
  have hnat : A ▷ Δ[1] ≫ C = C' ≫ A := pullbackCylinder_natural h hh j rfl
  have htarget : ι₁ ≫ C = R ≫ B := pullbackCylinder_target h hh d
  have hret : A ≫ R = pullbackRetraction h hh d' ≫ parameterMap j rfl := by
    apply pullback.hom_ext <;> simp [A, R, pullbackRetraction, Category.assoc]
  have hRB : B ≫ R = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [R, B, pullbackRetraction]
    · simp [R, B, pullbackRetraction, Category.assoc]
      rw [h.comp_retraction, Category.comp_id]
  let p' := arrowTargetComparison q
  have hp' : IsCategoricalFibration p' := isCategoricalFibration_boundaryFamilyComparison _ hq
  have hσ : (R ≫ F₀) ≫ q = ι₁ ≫ C ≫ σ := by rw [Category.assoc, hF₀, reassoc_of% htarget]
  let G := arrowTargetBase q (R ≫ F₀) (C ≫ σ) hσ
  have hT' : transpose (C' ≫ F') ≫ p' = A ≫ G := by
    change _ = A ≫ arrowTargetBase q (R ≫ F₀) (C ≫ σ) hσ
    rw [comp_arrowTargetBase]
    refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
    · rw [reassoc_of% (pullbackCylinder_target h hh d'), hcompat, ← reassoc_of% hret]
    · rw [Category.assoc, hF', ← reassoc_of% hnat]
  have : (Δ[n + 1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
  have : T.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_simplicialJoin _ _
  have : InnerFibration (pullback.fst d p) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback d p).flip
      (mem_innerFibrations p))
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.fst d p)
  let V := pullback p dz
  let jV : V ⟶ W' := (pullbackSymmetry p dz).hom ≫ parameterMap μ hdz
  let pV : V ⟶ L := pullback.snd p dz
  have hpb := isPullback_parameterMap (p := p) j (d := d') (d' := d) rfl
  have hpw : IsPullback (jV ≫ A) pV (pullback.fst d p) ν := by
    have P₁ := isPullback_parameterMap (p := p) μ hdz
    have P₀ : IsPullback (pullbackSymmetry p dz).hom pV (pullback.fst dz p) (𝟙 L) :=
      IsPullback.of_horiz_isIso ⟨by simp [pV]⟩
    have P := (P₀.paste_horiz P₁).paste_horiz hpb
    simpa only [jV, Category.id_comp, hμ] using P
  have hBase : (boundaryFamilyComparison (stdSimplex.δ (0 : Fin 2)) q).pt.Quasicategory :=
    quasicategory_boundaryFamilyComparison _ q
  have hX : X.Quasicategory := quasicategory_of_innerFibration q
  have hArr : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration p' := hp'.innerFibration
  obtain ⟨t, ht, htG⟩ := exists_extension_over_joinBoundary (pullback.fst d p) hpb pV
    (isCocartesianFibration_pullback_snd_const p z) jV hpw p'
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hp') G _ hT' (fun s hs hse ↦ by
      obtain ⟨y, hy, he⟩ := areHomotopic_of_cocartesian_section_const p z s hs hse
      let s₀ : L ⟶ V := pullback.lift (SSet.const y) (𝟙 _)
        (by rw [SSet.const_comp, hy, Category.id_comp])
      apply isRelativeLimitDiagram_of_areHomotopic p' ?_ (he.comp_right (jV ≫ transpose (C' ≫ F')))
      change IsRelativeLimitDiagram p' (s₀ ≫ jV ≫ transpose (C' ≫ F'))
      rw [← Category.assoc, comp_transpose]
      refine (isArrowLimitDiagram_iff q _).1 ?_
      have hF : parameterMap μ hdz ≫ F' = relativePushforwardEval ev g hg := by
        change parameterMap μ hdz ≫ relativePushforwardEval ev a ha' = _
        rw [← relativePushforwardEval_natural ev μ a hdz ha']
        exact relativePushforwardEval_congr ev _ _ hga
      let s₁ := s₀ ≫ (pullbackSymmetry p dz).hom
      have hjV : s₀ ≫ jV = s₁ ≫ parameterMap μ hdz := (Category.assoc _ _ _).symm
      rw [hjV, comp_whiskerRight_assoc, reassoc_of% (pullbackCylinder_natural h hh μ hdz), hF]
      let E : L ⊗ Δ[1] ⟶ pullback dz p :=
        pullback.lift (fst _ Δ[1]) (snd _ Δ[1] ≫ h.unit y) (by
          rw [Category.assoc, ReflectionHomotopy.unit, Category.assoc, hh, lift_fst_assoc,
            SSet.const_comp, hy, SSet.comp_const, SSet.comp_const])
      have hE : s₁ ▷ Δ[1] ≫ pullbackCylinder h hh dz = E := by
        apply pullback.hom_ext
        · simp [s₁, s₀, E, whiskerRight_fst_assoc, Category.assoc]
        · rw [Category.assoc, pullbackCylinder_snd, ← comp_whiskerRight_assoc]
          have hs₁ : s₁ ≫ pullback.snd dz p = SSet.const y := by simp [s₁, s₀]
          rw [hs₁, show E ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
            ReflectionHomotopy.unit]
          have hw : (SSet.const y : L ⟶ Y) ▷ Δ[1] =
              snd L Δ[1] ≫ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [hw, Category.assoc]
      rw [reassoc_of% hE]
      exact hG y hy)
  obtain ⟨J, rfl⟩ := transpose_bijective.2 t
  rw [comp_transpose] at ht
  have hJ : A ▷ Δ[1] ≫ J = C' ≫ F' := transpose_bijective.1 ht
  obtain ⟨hJt, hJq⟩ := (transpose_comp_arrowTargetComparison_iff hσ).1 htG
  have hj : Mono j := HigherToposTheory.simplicialJoin_map_mono (boundary (n + 1)).ι (𝟙 K)
  have : Mono A := hpb.mono_fst_of_mono hj
  have : Mono B := (isPullback_subparameterMap d).mono_fst_of_mono inferInstance
  have hAvert : Function.Surjective (A.app (op ⦋0⦌)) :=
    surjective_vertices_of_isPullback hpb (vertices_joinBoundary K n)
  have hBt : ι₁ ≫ B ▷ Δ[1] ≫ J = F₀ := by
    rw [ι₁_comp_assoc, hJt, reassoc_of% hRB]
  have hBq : B ▷ Δ[1] ≫ J ≫ q = fst _ _ ≫ B ≫ ι₀ ≫ J ≫ q := by
    rw [hJq, ← Category.assoc ι₀, pullbackCylinder_source, Category.id_comp]
    change B ▷ Δ[1] ≫ pullbackCylinder h hh d ≫ σ = _
    rw [reassoc_of% (pullbackCylinder_subparameterMap h hh d)]
  have hfix {D : SSet.{u}} (x : D ⟶ W') (y : D ⟶ W₀) (hw : x ≫ A = y ≫ B) :
      x ▷ Δ[1] ≫ (C' ≫ F') = fst _ _ ≫ x ≫ ι₀ ≫ (C' ≫ F') := by
    have key : x ▷ Δ[1] ≫ C' = fst _ _ ≫ x := by
      apply (cancel_mono A).1
      rw [Category.assoc, ← hnat, ← comp_whiskerRight_assoc, hw, comp_whiskerRight_assoc,
        show B ▷ Δ[1] ≫ C = fst _ _ ≫ B from pullbackCylinder_subparameterMap h hh d,
        whiskerRight_fst_assoc, Category.assoc, hw]
    rw [reassoc_of% key, ← Category.assoc ι₀, pullbackCylinder_source, Category.id_comp]
  obtain ⟨F, hFA, hFB, hFq⟩ := correct_arrow_extension q hAvert J (C' ≫ F') F₀ hJ hBt hBq hfix
  have hFA' : A ≫ F = F' := by rw [hFA, ← Category.assoc, pullbackCylinder_source, Category.id_comp]
  have hF : F ≫ q = σ := by rw [hFq, hJq, ← Category.assoc, pullbackCylinder_source, Category.id_comp]
  obtain ⟨⟨m, hm⟩, heval⟩ := (hP T d).2 ⟨F, hF⟩
  have heval' : relativePushforwardEval ev m hm = F := congrArg Subtype.val heval
  refine ⟨m, ?_, ?_⟩
  · refine congrArg Subtype.val ((hP U d').1
      (a₁ := ⟨j ≫ m, by rw [Category.assoc, hm]⟩) (a₂ := ⟨a, ha'⟩) (Subtype.ext ?_))
    change relativePushforwardEval ev (j ≫ m) _ = F'
    rw [relativePushforwardEval_natural ev j m rfl hm, heval', hFA']
  · refine congrArg Subtype.val ((hP₀ T d).1
      (a₁ := ⟨m ≫ ρ, by rw [Category.assoc, hρ, hm]⟩) (a₂ := ⟨l, rfl⟩) (Subtype.ext ?_))
    change relativePushforwardEval ev₀ (m ≫ ρ) _ = F₀
    rw [relativePushforwardEval_natural ev₀ m ρ hm hρ, hρev', ← Category.assoc,
      parameterMap_subparameterMap, Category.assoc, ← relativePushforwardEval, heval', hFB]

end
end HigherAlgebra.Quasicategory
