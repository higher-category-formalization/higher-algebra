module

public import HigherAlgebra.DGCategory.Nerve.ConnectiveDegreeZeroInclusion
public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.DGCategory.Nerve.ConnectiveRealizations
import HigherAlgebra.DGCategory.Nerve.DegreeZeroGenerators
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.StrictSquares
import HigherAlgebra.Homology.SplitReplacement
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.CoproductLifting
import HigherAlgebra.Limits.HomotopyCategoryCoproducts
import HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Projective.ProductPreservingPresheaves
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TStructureOpposite
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
-- For the private lemma `exists_areHomotopic_extension_of_mono`.
import all HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter7.LocalizedColimitCones

/-!
# Coproducts and split cofibers in the connective derived ∞-category

Let `B` be a locally `u`-small abelian category with enough projective objects and `u`-small
coproducts, let `M` be the differential graded nerve of the bounded below chain complexes of
projective objects of `B`, and let `ι` be a degree-zero inclusion of the projective objects
into the connective part `fullSubcategory M.toSSet M.connective`.

We prove:
- the connective part has `u`-small coproducts (`hasColimitsOfShape_connective_coproduct`) and
  the degree-zero inclusion preserves them (`preservesCoproducts_degreeZero`),
- every split biproduct `Q ⊞ W ≅ W` of projective objects yields a pushout cone in the
  connective part with apex `ι Q` and base vertices in `{ι W, ι 0}`
  (`exists_splitCofiber_pushout_degreeZero`),
- the connective part is generated under geometric realizations by the degree-zero inclusion
  (`isGeneratedUnderColimits_simplicialObjectShape_degreeZero`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
  (oppositeObjectProperty fullSubcategoryOppositeIso fullSubcategoryOppositeIso_hom_ι)
open HigherAlgebra.DGNerve HigherAlgebra.Homology HigherAlgebra.Quasicategories
open HigherAlgebra.Limits HigherAlgebra.MappingComplex HigherAlgebra.Stable
open HigherAlgebra (fullChainComplexDGCategory fullChainComplexUnderlyingCategory)
open HigherAlgebra.DGCategory (NerveModel degreeZeroComplex)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial ZeroObject CategoryTheory.Prod

local notation "hmk" => SSet.HomotopyCategory.mk

universe u

namespace HigherAlgebra.DGCategory.ConnectivePresheaves

noncomputable section

section FiniteLimits

/-- The second class of a truncation pair on a stable quasicategory admits finite colimits. -/
private theorem admitsFiniteColimits_fullSubcategory_right {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsStable C) {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B) :
    AdmitsFiniteColimits (fullSubcategory C B : SSet.{u + 1}) := by
  intro K _ p
  obtain ⟨c, hc, hc'⟩ := hC.admitsFiniteColimits K (p ≫ (fullSubcategory C B).ι)
  have hm (k : K _⦋0⦌) : B (hmk ((simplicialJoinInl K Δ[0] ≫ c).app _ k)) := by
    rw [hc]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app _ k).2
  obtain ⟨a, t, f, g, hfg, ha, ht⟩ := h.exists_hasFiberSequence (colimitConeApex c)
  have he := h.isLocalizationMorphism hC hfg ha ht
  obtain ⟨r, hr₁, hr₂, -⟩ :=
    exists_isColimitDiagram_fullSubcategory_of_isLocalizationMorphism
    hc' hm g he
  refine ⟨r, ?_, hr₂⟩
  rw [← cancel_mono (fullSubcategory C B).ι, ← hc]
  exact (Category.assoc _ _ _).trans hr₁

variable {B : Type (u + 1)} [Category.{u} B] [Abelian B] [EnoughProjectives B]
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective B).FullSubcategory)).NerveModel)

/-- The connective part of the bounded below derived ∞-category admits finite limits. -/
private theorem admitsFiniteLimits_connective :
    AdmitsFiniteColimits (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).op := by
  have := M.quasicategory
  have hS := M.isStable_of_projective
  have : M.toSSet.op.Quasicategory := quasicategory_op
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).op.Quasicategory :=
    quasicategory_op
  have : (fullSubcategory M.toSSet.op (oppositeObjectProperty M.connective) :
      SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hSop : IsStable M.toSSet.op := isStable_op_iff.2 hS
  have hPop := (IsTStructure.isTruncationPair_left hS M.isTStructure_of_projective).opposite hS
  exact fun K _ ↦ HasColimitsOfShape.of_iso (fullSubcategoryOppositeIso M.connective).symm
    (admitsFiniteColimits_fullSubcategory_right hSop hPop K)

end FiniteLimits

section ChainComplexCoproducts

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [HasCoproducts.{u} C]

/-- `HomotopyCategory.quotient` preserves `u`-small coproducts of chain complexes. -/
private theorem preservesCoproductsOfShape_homotopyCategory_quotient (J : Type u) :
    CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.quotient C (.down ℤ)) := by
  let Q := HomotopyCategory.quotient C (.down ℤ)
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hlift (s : Cocone (K ⋙ Q)) (j : J) :
      ∃ g : K.obj ⟨j⟩ ⟶ s.pt.as, Q.map g = s.ι.app ⟨j⟩ :=
    Q.map_surjective (s.ι.app ⟨j⟩)
  let coconeOf (s : Cocone (K ⋙ Q)) : Cocone K :=
    { pt := s.pt.as
      ι :=
        { app := fun ⟨j⟩ ↦ (hlift s j).choose
          naturality := fun {i j} h ↦ by
            cases i; cases j; cases Discrete.eq_of_hom h; simp } }
  refine
    { desc := fun s ↦ Q.map (hc.desc (coconeOf s))
      fac := fun s ⟨j⟩ ↦ by
        change Q.map (c.ι.app ⟨j⟩) ≫ Q.map (hc.desc (coconeOf s)) = s.ι.app ⟨j⟩
        rw [← Q.map_comp, hc.fac (coconeOf s) ⟨j⟩]
        exact (hlift s j).choose_spec
      uniq := fun s m hm ↦ by
        rcases s with ⟨⟨Y⟩, ι⟩
        obtain ⟨f, rfl⟩ := Q.map_surjective m
        let f₀ : c.pt ⟶ Y := hc.desc (coconeOf ⟨⟨Y⟩, ι⟩)
        have hH (j : J) : Homotopy (c.ι.app ⟨j⟩ ≫ f) (c.ι.app ⟨j⟩ ≫ f₀) := by
          apply HomotopyCategory.homotopyOfEq
          rw [Q.map_comp, Q.map_comp]
          have h1 : Q.map (c.ι.app ⟨j⟩) ≫ Q.map f = ι.app ⟨j⟩ := hm ⟨j⟩
          have h2 : Q.map (c.ι.app ⟨j⟩) ≫ Q.map f₀ = ι.app ⟨j⟩ := by
            rw [← Q.map_comp, hc.fac (coconeOf ⟨⟨Y⟩, ι⟩) ⟨j⟩]
            exact (hlift ⟨⟨Y⟩, ι⟩ j).choose_spec
          exact h1.trans h2.symm
        have hcEval (n : ℤ) : IsColimit ((HomologicalComplex.eval C (.down ℤ) n).mapCocone c) :=
          isColimitOfPreserves (HomologicalComplex.eval C (.down ℤ) n) hc
        let hom_nm (n m : ℤ) : c.pt.X n ⟶ Y.X m :=
          (hcEval n).desc
            { pt := Y.X m
              ι :=
                { app := fun ⟨j⟩ ↦ (hH j).hom n m
                  naturality := fun {i j} h ↦ by
                    cases i; cases j; cases Discrete.eq_of_hom h; simp } }
        have hhom_fac (n m : ℤ) (j : J) :
            (c.ι.app ⟨j⟩).f n ≫ hom_nm n m = (hH j).hom n m :=
          (hcEval n).fac _ ⟨j⟩
        let Htot : Homotopy f f₀ :=
          { hom := hom_nm
            zero := fun n m hnm ↦ (hcEval n).hom_ext fun ⟨j⟩ ↦ by
              change (c.ι.app ⟨j⟩).f n ≫ hom_nm n m = (c.ι.app ⟨j⟩).f n ≫ 0
              rw [hhom_fac, (hH j).zero n m hnm, comp_zero]
            comm := fun n ↦ (hcEval n).hom_ext fun ⟨j⟩ ↦ by
              change (c.ι.app ⟨j⟩).f n ≫ f.f n =
                (c.ι.app ⟨j⟩).f n ≫ (dNext n hom_nm + prevD n hom_nm + f₀.f n)
              have hj := (hH j).comm n
              rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hj
              rw [hj, Preadditive.comp_add, Preadditive.comp_add]
              congr 1
              congr 1
              · rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
                  dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
                  ← Category.assoc]
                have hcomm : (K.obj ⟨j⟩).d n (n - 1) ≫ (c.ι.app ⟨j⟩).f (n - 1) =
                    (c.ι.app ⟨j⟩).f n ≫ c.pt.d n (n - 1) :=
                  ((c.ι.app ⟨j⟩).comm n (n - 1)).symm
                rw [← hcomm, Category.assoc, hhom_fac]
              · rw [prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
                  prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
                  ← Category.assoc, hhom_fac] }
        exact HomotopyCategory.eq_of_homotopy f f₀ Htot }

omit [HasCoproducts.{u} C] in
/-- `HomologicalComplex.single C (.down ℤ) 0` preserves `u`-small coproducts. -/
private theorem preservesCoproductsOfShape_single [HasZeroObject C] (J : Type u) :
    CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.single C (.down ℤ) 0) := by
  let S := HomologicalComplex.single C (.down ℤ) 0
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  refine HomologicalComplex.isColimitOfEval _ _ fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hnat : S ⋙ HomologicalComplex.eval C (.down ℤ) 0 ≅ 𝟭 C :=
      NatIso.ofComponents (fun X ↦ HomologicalComplex.singleObjXSelf (.down ℤ) 0 X)
        fun f ↦ by
          dsimp [S, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            HomologicalComplex.single, eqToIso]
          simp only [Category.id_comp, Category.comp_id]
          change f ≫ eqToHom rfl = eqToHom rfl ≫ f
          simp
    let liftC (s : Cocone ((K ⋙ S) ⋙ HomologicalComplex.eval C (.down ℤ) 0)) : Cocone K :=
      { pt := s.pt
        ι :=
          { app := fun ⟨j⟩ ↦ (hnat.app (K.obj ⟨j⟩)).inv ≫ s.ι.app ⟨j⟩
            naturality := fun {i j} h ↦ by
              cases i; cases j; cases Discrete.eq_of_hom h; simp } }
    exact
      { desc := fun s ↦ (hnat.app c.pt).hom ≫ hc.desc (liftC s)
        fac := fun s ⟨j⟩ ↦ by
          dsimp only [Functor.mapCocone_ι_app]
          rw [← Category.assoc]
          change ((HomologicalComplex.eval C (.down ℤ) 0).map (S.map (c.ι.app ⟨j⟩)) ≫
            hnat.hom.app c.pt) ≫ hc.desc (liftC s) = s.ι.app ⟨j⟩
          have h1 := hnat.hom.naturality (c.ι.app ⟨j⟩)
          dsimp only [Functor.comp_map, Functor.id_map, Functor.const_obj_obj] at h1
          rw [h1, Category.assoc, hc.fac (liftC s) ⟨j⟩]
          dsimp [liftC]
          exact (hnat.app (K.obj ⟨j⟩)).hom_inv_id_assoc (s.ι.app ⟨j⟩)
        uniq := fun s m hm ↦ by
          rw [← Iso.inv_comp_eq (hnat.app c.pt)]
          refine hc.uniq (liftC s) ((hnat.app c.pt).inv ≫ m) fun ⟨j⟩ ↦ ?_
          rw [← Category.assoc]
          change (c.ι.app ⟨j⟩ ≫ hnat.inv.app c.pt) ≫ m = _
          have h1 := hnat.inv.naturality (c.ι.app ⟨j⟩)
          dsimp only [Functor.comp_map, Functor.id_map, Functor.const_obj_obj] at h1
          rw [h1, Category.assoc]
          exact congrArg ((hnat.app (K.obj ⟨j⟩)).inv ≫ ·) (hm ⟨j⟩) }
  · have hzero (X : C) : Limits.IsZero ((S.obj X).X n) :=
      HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 X n hn
    exact
      { desc := fun _ ↦ (hzero c.pt).to_ _
        fac := fun _ ⟨j⟩ ↦ (hzero (K.obj ⟨j⟩)).eq_of_src _ _
        uniq := fun _ _ _ ↦ (hzero c.pt).eq_of_src _ _ }

end ChainComplexCoproducts

section ConnectiveCoproducts

variable {B : Type (u + 1)} [Category.{u} B] [Abelian B] [EnoughProjectives B]
  [HasCoproducts.{u} B]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective B).FullSubcategory)).NerveModel}

/-- The homotopy category of the connective part has all `u`-small coproducts. -/
private theorem hasCoproducts_connective_homotopyCategory :
    HasCoproducts.{u} (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).HomotopyCategory := by
  have : HasCoproducts.{u} (isProjective B).FullSubcategory :=
    HigherAlgebra.ProjectiveObjects.hasCoproducts_isProjective
  have := M.quasicategory
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨F, hFull, hFaith, -, hobj, hmem, -⟩ :=
    M.exists_functor_homotopyCategory_of_chainComplexes
  let hFF_F : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
  obtain ⟨hFF_ι⟩ := (isFullyFaithful_fullSubcategory_ι M.connective).ordinary
  let G : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).HomotopyCategory ⥤
      HomotopyCategory (isProjective B).FullSubcategory (.down ℤ) :=
    mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι ⋙ F
  let hFF_G : G.FullyFaithful := hFF_ι.comp hFF_F
  intro J
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.quotient (isProjective B).FullSubcategory (.down ℤ)) :=
    preservesCoproductsOfShape_homotopyCategory_quotient J
  refine ⟨fun D ↦ ?_⟩
  -- Replace each `D.obj ⟨j⟩` by an isomorphic nonnegative chain complex `p j`.
  have hrep (j : J) : ∃ (p : M.toSSet _⦋0⦌),
      (∀ n < 0, Limits.IsZero ((M.vertex p).obj.X n)) ∧
      Nonempty (hmk p ≅ (mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι).obj
        (D.obj ⟨j⟩)) := by
    let x := SSet.HomotopyCategory.objEquiv (D.obj ⟨j⟩)
    have hx : M.connective (hmk x.1) := (mem_fullSubcategory_obj_zero _ _).1 x.2
    obtain ⟨p, hp, ⟨e⟩⟩ :=
      NerveModel.exists_iso_of_isZero_homology (NerveModel.connective_mk_iff.1 hx)
    have hDx : (mapHomotopyCategory
        (fullSubcategory M.toSSet M.connective).ι).obj (D.obj ⟨j⟩) =
        hmk x.1 := by
      cases h : D.obj ⟨j⟩ using SSet.HomotopyCategory.rec with | mk y =>
      have hy : x = y := by
        dsimp [x]
        rw [h]
        exact SSet.HomotopyCategory.objEquiv.apply_symm_apply y
      subst hy
      rfl
    exact ⟨p, hp, ⟨e ≪≫ eqToIso hDx.symm⟩⟩
  choose p hp he using hrep
  let K : ChainComplex (isProjective B).FullSubcategory ℤ :=
    ∐ fun j : J ↦ (M.vertex (p j)).obj
  have hK_zero (n : ℤ) (hn : n < 0) : Limits.IsZero (K.X n) := by
    let eEval : K.X n ≅ ∐ fun j : J ↦ ((M.vertex (p j)).obj.X n) :=
      PreservesCoproduct.iso (HomologicalComplex.eval _ _ n) fun j : J ↦ (M.vertex (p j)).obj
    refine Limits.IsZero.of_iso ?_ eEval
    exact Limits.IsZero.of_iso (Limits.isZero_zero _)
      { hom := Sigma.desc fun j ↦ (hp j n hn).to_ _
        inv := 0
        hom_inv_id := Sigma.hom_ext _ _ fun j ↦ (hp j n hn).eq_of_src _ _
        inv_hom_id := (Limits.isZero_zero _).eq_of_src _ _ }
  have hK_bb : boundedBelow (isProjective B).FullSubcategory K :=
    (boundedBelow_iff K).2 ⟨0, hK_zero⟩
  obtain ⟨s, hs⟩ := (hmem K).2 hK_bb
  cases s using SSet.HomotopyCategory.rec with | mk s₀ =>
  have hs₀_eq : (M.vertex s₀).obj = K := by
    have h := (hobj s₀).symm.trans hs
    exact congrArg (fun X ↦ X.as) h
  have hs₀_conn : M.connective (hmk s₀) := by
    refine NerveModel.connective_mk_iff.2 fun n hn ↦ ?_
    refine NerveModel.isZero_homology_of_isZero ?_
    rw [hs₀_eq]
    exact hK_zero n hn
  let s_conn : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).HomotopyCategory :=
    hmk ⟨s₀, (mem_fullSubcategory_obj_zero _ _).2 hs₀_conn⟩
  have hGs : G.obj s_conn = (HomotopyCategory.quotient _ _).obj K := by
    change F.obj (hmk s₀) = _
    exact hs
  let Q := HomotopyCategory.quotient (isProjective B).FullSubcategory (.down ℤ)
  have hcQ : IsColimit (Q.mapCocone (Cofan.mk K fun j : J ↦
      Sigma.ι (fun i : J ↦ (M.vertex (p i)).obj) j)) :=
    isColimitOfPreserves Q (coproductIsCoproduct fun j : J ↦ (M.vertex (p j)).obj)
  let leg (j : J) : D.obj ⟨j⟩ ⟶ s_conn :=
    hFF_G.preimage ((F.mapIso (he j).some).inv ≫ (eqToIso (hobj (p j))).hom ≫
      Q.map (Sigma.ι (fun i : J ↦ (M.vertex (p i)).obj) j) ≫ (eqToIso hGs.symm).hom)
  let c : Cocone D :=
    { pt := s_conn
      ι :=
        { app := fun ⟨j⟩ ↦ leg j
          naturality := fun {i j} h ↦ by
            cases i; cases j; cases Discrete.eq_of_hom h; simp } }
  refine ⟨⟨c, ?_⟩⟩
  let liftCocone (u : Cocone D) :
      Cocone (Discrete.functor (fun j : J ↦ (M.vertex (p j)).obj) ⋙ Q) :=
    { pt := G.obj u.pt
      ι :=
        { app := fun ⟨j⟩ ↦ (eqToIso (hobj (p j)).symm).hom ≫ F.map (he j).some.hom ≫
            G.map (u.ι.app ⟨j⟩)
          naturality := fun {i j} h ↦ by
            cases i; cases j; cases Discrete.eq_of_hom h; simp } }
  refine
    { desc := fun u ↦ hFF_G.preimage ((eqToIso hGs).hom ≫ hcQ.desc (liftCocone u))
      fac := fun u ⟨j⟩ ↦ hFF_G.map_injective (by
        rw [G.map_comp, Functor.FullyFaithful.map_preimage]
        dsimp only [c, leg]
        rw [Functor.FullyFaithful.map_preimage]
        simp only [Category.assoc, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hfac : Q.map (Sigma.ι (fun i : J ↦ (M.vertex (p i)).obj) j) ≫
            hcQ.desc (liftCocone u) = (liftCocone u).ι.app ⟨j⟩ :=
          hcQ.fac (liftCocone u) ⟨j⟩
        rw [hfac]
        dsimp only [liftCocone]
        simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          F.mapIso_inv, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp])
      uniq := fun u m hm ↦ hFF_G.map_injective (by
        rw [Functor.FullyFaithful.map_preimage]
        rw [← Iso.inv_comp_eq (eqToIso hGs)]
        refine hcQ.uniq (liftCocone u) ((eqToIso hGs.symm).hom ≫ G.map m) fun ⟨j⟩ ↦ ?_
        have hmj := congrArg G.map (hm ⟨j⟩)
        rw [G.map_comp] at hmj
        dsimp only [c, leg] at hmj
        rw [Functor.FullyFaithful.map_preimage] at hmj
        have h1 := congrArg ((eqToIso (hobj (p j)).symm).hom ≫ F.map (he j).some.hom ≫ ·) hmj
        simp only [Category.assoc, F.mapIso_inv, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
          Category.id_comp, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl] at h1
        exact h1) }

/-- The connective part has all `u`-small coproducts (indexed by `ULift.{u + 1} J`). -/
theorem hasColimitsOfShape_connective_coproduct (J : Type u) :
    HasColimitsOfShape (CategoryTheory.nerve (Discrete (ULift.{u + 1} J)))
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1}) := by
  have := M.quasicategory
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : HasCoproducts.{u}
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).HomotopyCategory :=
    hasCoproducts_connective_homotopyCategory
  have : HasCoproductsOfShape (ULift.{u + 1} J)
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).HomotopyCategory :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.symm)
  exact hasColimitsOfShape_discrete_of_homotopyCategory (admitsFiniteLimits_connective M)

/-- The degree-zero inclusion preserves all `u`-small coproducts. -/
theorem preservesCoproducts_degreeZero
    {j₀ : (CategoryTheory.nerve (isProjective B).FullSubcategory : SSet.{u + 1}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1})}
    (hj : M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι))
    (J : Type u) :
    PreservesColimitsOfShape (CategoryTheory.nerve (Discrete (ULift.{u + 1} J))) j₀ := by
  have : HasCoproducts.{u} (isProjective B).FullSubcategory :=
    HigherAlgebra.ProjectiveObjects.hasCoproducts_isProjective
  have := M.quasicategory
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨F, hFull, hFaith, -, -, -, hF⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  have hcomp : mapHomotopyCategory (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι) ⋙ F =
      nerveHomotopyCategoryFunctor _ ⋙
        HomologicalComplex.single _ (.down ℤ) 0 ⋙ HomotopyCategory.quotient _ _ :=
    hj.mapHomotopyCategory_comp_eq (E := (boundedBelow _).ι ⋙ HomotopyCategory.quotient _ _) hF
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.single (isProjective B).FullSubcategory (.down ℤ) 0) :=
    preservesCoproductsOfShape_single J
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.quotient (isProjective B).FullSubcategory (.down ℤ)) :=
    preservesCoproductsOfShape_homotopyCategory_quotient J
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (HomologicalComplex.single (isProjective B).FullSubcategory (.down ℤ) 0) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.symm) _
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (HomotopyCategory.quotient (isProjective B).FullSubcategory (.down ℤ)) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.symm) _
  have hpres_comp : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (mapHomotopyCategory (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι) ⋙ F) :=
    hcomp ▸ inferInstance
  have hpres_jι : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (mapHomotopyCategory (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι)) :=
    preservesColimitsOfShape_of_reflects_of_preserves _ F
  obtain ⟨hFF_ι⟩ := (isFullyFaithful_fullSubcategory_ι M.connective).ordinary
  have : (mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι).Full := hFF_ι.full
  have : (mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι).Faithful :=
    hFF_ι.faithful
  have hpres_j₀_comp : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (mapHomotopyCategory j₀ ⋙
        mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι) := by
    have heq : mapHomotopyCategory (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι) =
        mapHomotopyCategory j₀ ⋙
          mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
    rw [← heq]
    exact hpres_jι
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u + 1} J))
      (mapHomotopyCategory j₀) :=
    preservesColimitsOfShape_of_reflects_of_preserves (mapHomotopyCategory j₀)
      (mapHomotopyCategory (fullSubcategory M.toSSet M.connective).ι)
  exact preservesColimitsOfShape_discrete_of_homotopyCategory
    (hasColimitsOfShape_connective_coproduct J)

end ConnectiveCoproducts

section SplitCofibers

universe v

private def squareCornerObj {α : Type*} (W Z Q : α) (p : Fin 2 × Fin 2) : α :=
  if p.1 = 0 then (if p.2 = 0 then W else Z) else (if p.2 = 0 then W else Q)

private theorem squareCornerObj_ne_one_one {α : Type*} (W Z Q : α) (a b : Fin 2)
    (hne : (a, b) ≠ (1, 1)) :
    squareCornerObj W Z Q (a, b) = W ∨ squareCornerObj W Z Q (a, b) = Z := by
  fin_cases a <;> fin_cases b
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact (hne rfl).elim

variable {B : Type u} [Category.{v} B] [Abelian B] [EnoughProjectives B]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective B).FullSubcategory)).NerveModel}

/-- A split biproduct `Q ⊞ W ≅ W` of projective objects yields a pushout cone in the connective
part with apex at `Q` and every base vertex at `W` or `0`. -/
theorem exists_splitCofiber_pushout_degreeZero
    {j₀ : (CategoryTheory.nerve (isProjective B).FullSubcategory : SSet.{max u v}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{max u v})}
    (hj : M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι))
    [HasBinaryBiproducts (isProjective B).FullSubcategory]
    (Q W : (isProjective B).FullSubcategory) (e : Q ⊞ W ≅ W) :
    ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{max u v}) ⟶
        (fullSubcategory M.toSSet M.connective : SSet.{max u v}),
      IsColimitDiagram q ∧
      colimitConeApex q = j₀.app (op ⦋0⦌) (nerveVertex Q) ∧
      ∀ k : (Λ[2, 0] : SSet.{max u v}) _⦋0⦌,
        (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{max u v}) ≫ q).app (op ⦋0⦌) k =
            j₀.app (op ⦋0⦌) (nerveVertex W) ∨
        (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{max u v}) ≫ q).app (op ⦋0⦌) k =
            j₀.app (op ⦋0⦌) (nerveVertex (0 : (isProjective B).FullSubcategory)) := by
  have := M.quasicategory
  have hS := M.isStable_of_projective
  have hP := IsTStructure.isTruncationPair_left hS M.isTStructure_of_projective
  let a : W ⟶ W := biprod.inr ≫ e.hom
  let p : W ⟶ Q := e.inv ≫ biprod.fst
  let r : W ⟶ W := e.inv ≫ biprod.snd
  let s : Q ⟶ W := biprod.inl ≫ e.hom
  have hap : a ≫ p = 0 := by simp [a, p]
  have har : a ≫ r = 𝟙 W := by simp [a, r]
  have hsp : s ≫ p = 𝟙 Q := by simp [s, p]
  have hrap : r ≫ a + p ≫ s = 𝟙 W := by
    dsimp only [a, p, r, s]
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc,
      ← Category.assoc,
      ← Preadditive.add_comp, add_comm, biprod.total, Category.id_comp, Iso.inv_hom_id]
  let dz := degreeZeroComplex B
  let da : dz.obj W ⟶ dz.obj W := dz.map a
  let dp : dz.obj W ⟶ dz.obj Q := dz.map p
  let Z : (boundedBelow (isProjective B).FullSubcategory).FullSubcategory := dz.obj 0
  have hZ : Limits.IsZero Z.obj := by
    refine (Limits.IsZero.iff_id_eq_zero Z.obj).2 ?_
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have h0 : Limits.IsZero (Z.obj.X 0) :=
        (Limits.isZero_zero _).of_iso (HomologicalComplex.singleObjXSelf (.down ℤ) 0 0)
      exact h0.eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 0 n hn).eq_of_src _ _
  have hw : da.hom ≫ dp.hom = 0 := by
    change (HomologicalComplex.single (isProjective B).FullSubcategory (.down ℤ) 0).map a ≫
      (HomologicalComplex.single (isProjective B).FullSubcategory (.down ℤ) 0).map p = 0
    rw [← Functor.map_comp, hap, Functor.map_zero]
  have hsplit (n : ℤ) :
      ∃ (r' : (dz.obj W).obj.X n ⟶ (dz.obj W).obj.X n)
        (s' : (dz.obj Q).obj.X n ⟶ (dz.obj W).obj.X n),
        da.hom.f n ≫ r' = 𝟙 _ ∧ s' ≫ dp.hom.f n = 𝟙 _ ∧
        r' ≫ da.hom.f n + dp.hom.f n ≫ s' = 𝟙 _ := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨(dz.map r).hom.f 0, (dz.map s).hom.f 0, ?_, ?_, ?_⟩
      · have h1 : (dz.map a ≫ dz.map r).hom.f 0 = 𝟙 ((dz.obj W).obj.X 0) := by
          rw [← dz.map_comp, har, dz.map_id]; rfl
        exact h1
      · have h1 : (dz.map s ≫ dz.map p).hom.f 0 = 𝟙 ((dz.obj Q).obj.X 0) := by
          rw [← dz.map_comp, hsp, dz.map_id]; rfl
        exact h1
      · let eW := HomologicalComplex.singleObjXSelf (.down ℤ) 0 W
        have hmap (f : W ⟶ W) : (dz.map f).hom.f 0 = eW.hom ≫ f ≫ eW.inv := by
          change ((HomologicalComplex.single _ (.down ℤ) 0).map f).f 0 = eW.hom ≫ f ≫ eW.inv
          dsimp [eW, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            HomologicalComplex.single, eqToIso]
          change eqToHom rfl ≫ f ≫ eqToHom rfl = eqToHom rfl ≫ f ≫ eqToHom rfl
          rfl
        have h1 : (dz.map r).hom.f 0 ≫ (dz.map a).hom.f 0 = (dz.map (r ≫ a)).hom.f 0 :=
          congrArg (fun g : dz.obj W ⟶ dz.obj W ↦ g.hom.f 0) (dz.map_comp r a).symm
        have h2 : (dz.map p).hom.f 0 ≫ (dz.map s).hom.f 0 = (dz.map (p ≫ s)).hom.f 0 :=
          congrArg (fun g : dz.obj W ⟶ dz.obj W ↦ g.hom.f 0) (dz.map_comp p s).symm
        change (dz.map r).hom.f 0 ≫ (dz.map a).hom.f 0 +
          (dz.map p).hom.f 0 ≫ (dz.map s).hom.f 0 = 𝟙 ((dz.obj W).obj.X 0)
        rw [h1, h2, hmap, hmap]
        change eW.hom ≫ (r ≫ a) ≫ eW.inv + eW.hom ≫ (p ≫ s) ≫ eW.inv = 𝟙 _
        rw [← Preadditive.comp_add, ← Preadditive.add_comp, hrap, Category.id_comp,
          Iso.hom_inv_id]
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 W n hn).eq_of_src _ _
      · exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 Q n hn).eq_of_src _ _
      · exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 W n hn).eq_of_src _ _
  have sq : CommSq da (ObjectProperty.homMk 0 : dz.obj W ⟶ Z) dp (ObjectProperty.homMk 0) :=
    ⟨ObjectProperty.hom_ext _ (hw.trans (by simp))⟩
  let U := fullChainComplexUnderlyingCategory (boundedBelow (isProjective B).FullSubcategory)
  let σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet := M.square U sq
  have hmp : U.IsMappingPushout sq :=
    { ext := fun {L q x y} h₁ _ ↦ by
        funext n
        obtain ⟨-, s', -, hs', -⟩ := hsplit n
        have h₃ : dp.hom.f n ≫ (x : MappingComplex.Family (dz.obj Q).obj L.obj q) n =
            dp.hom.f n ≫ (y : MappingComplex.Family (dz.obj Q).obj L.obj q) n :=
          (comp_chainMapEquivZeroCycles_right dp.hom x n).symm.trans ((congrFun h₁ n).trans
            (comp_chainMapEquivZeroCycles_right dp.hom y n))
        have h₄ := s' ≫= h₃
        rwa [← Category.assoc, ← Category.assoc, hs', Category.id_comp,
          Category.id_comp] at h₄
      exists_eq := fun {L q} x y hxy ↦ by
        have hx (n : ℤ) :
            da.hom.f n ≫ (x : MappingComplex.Family (dz.obj W).obj L.obj q) n = 0 :=
          (comp_chainMapEquivZeroCycles_right da.hom x n).symm.trans ((congrFun hxy n).trans
            ((comp_chainMapEquivZeroCycles_right
              (0 : (dz.obj W).obj ⟶ Z.obj) y n).trans zero_comp))
        choose r' s' _ _ hrs using hsplit
        refine ⟨(fun n ↦ s' n ≫ (x : MappingComplex.Family (dz.obj W).obj L.obj q) n :
            MappingComplex.Family (dz.obj Q).obj L.obj q), funext fun n ↦ ?_,
          funext fun n ↦ (isZero_X_of_isZero hZ n).eq_of_src _ _⟩
        refine (comp_chainMapEquivZeroCycles_right dp.hom _ n).trans ?_
        have h₂ := hrs n =≫ (x : MappingComplex.Family (dz.obj W).obj L.obj q) n
        rwa [Preadditive.add_comp, Category.assoc, Category.assoc, hx, comp_zero, zero_add,
          Category.id_comp] at h₂ }
  have hσ_po : IsPushoutSquare σ := by
    refine M.isPushoutSquare_square_of_top U sq hmp fun L q y ↦ ?_
    choose r' _ hr' _ _ using hsplit
    refine ⟨(fun n ↦ r' n ≫ (y : MappingComplex.Family (dz.obj W).obj L.obj q) n :
        MappingComplex.Family (dz.obj W).obj L.obj q), funext fun n ↦ ?_⟩
    exact (comp_chainMapEquivZeroCycles_right da.hom _ n).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hr' n)).trans (Category.id_comp _)))
  -- Identify the 4 vertices of `σ` with images of `j₀ ≫ ι`.
  let cornerObj := squareCornerObj W (0 : (isProjective B).FullSubcategory) Q
  have hvert (a b : Fin 2) :
      σ.app (op ⦋0⦌) (squareShapeVertex a b) =
        (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌)
          (nerveVertex (cornerObj (a, b))) := by
    apply M.vertex_bijective.1
    have hsquare : M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex a b)) =
        (commSquareDiagram.{max u v} da (ObjectProperty.homMk 0 : dz.obj W ⟶ Z) dp
          (ObjectProperty.homMk 0) sq.w).obj ⟨(a, b)⟩ :=
      M.vertex_ofDiagram U _ _
    have hjv : M.vertex ((j₀ ≫ (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌)
        (nerveVertex (cornerObj (a, b)))) = dz.obj (cornerObj (a, b)) :=
      hj.vertex_eq (nerveVertex (cornerObj (a, b)))
    refine hsquare.trans (Eq.trans ?_ hjv.symm)
    fin_cases a <;> fin_cases b <;> rfl
  have hvert_gen (x : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) _⦋0⦌) :
      x = squareShapeVertex (stdSimplex.obj₀Equiv x.1) (stdSimplex.obj₀Equiv x.2) :=
    Prod.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.1).symm
      (stdSimplex.obj₀Equiv.symm_apply_apply x.2).symm
  have hrange : SSet.Subcomplex.range σ ≤ fullSubcategory M.toSSet M.connective :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      rw [hvert_gen x, hvert]
      exact (hj.mem_heart (hmk (nerveVertex _))).1
  let σ' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{max u v}) :=
    SSet.Subcomplex.lift σ hrange
  have hσ' : σ' ≫ (fullSubcategory M.toSSet M.connective).ι = σ :=
    SSet.Subcomplex.lift_ι σ hrange
  let q : simplicialJoin (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{max u v}) :=
    horn20RightConeIsoSquare.hom ≫ σ'
  have hpt : (simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
      horn20RightConeIsoSquare.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      squareShapeVertex 1 1 := by
    apply (squareIsoNerve.{max u v}.app (op ⦋0⦌)).toEquiv.injective
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app horn20RightConeIsoSquare_hom_inr.{max u v} (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨q, ?_, ?_, ?_⟩
  · refine (hP.isColimitDiagram_comp_ι_iff hS q).1 ?_
    have hqι : q ≫ (fullSubcategory M.toSSet M.connective).ι =
        horn20RightConeIsoSquare.hom ≫ σ := by
      dsimp only [q]
      rw [Category.assoc, hσ']
    rw [hqι]
    exact hσ_po
  · apply Subtype.ext
    have hqι : simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
        q ≫ (fullSubcategory M.toSSet M.connective).ι =
        (simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
          horn20RightConeIsoSquare.hom) ≫ σ := by
      dsimp only [q]
      rw [Category.assoc, hσ', Category.assoc]
    have h1 : (colimitConeApex q).1 =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q ≫
        (fullSubcategory M.toSSet M.connective).ι) = _
      rw [hqι, SSet.yonedaEquiv_comp]
      have h0 : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{max u v})) =
          stdSimplex.obj₀Equiv.symm (0 : Fin 1) := by
        apply stdSimplex.obj₀Equiv.injective
        decide
      have hpt' : SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{max u v})
          (Δ[0] : SSet.{max u v}) ≫ horn20RightConeIsoSquare.hom) = squareShapeVertex 1 1 := by
        rw [← Category.id_comp (simplicialJoinInr _ _ ≫ _), SSet.yonedaEquiv_comp, h0]
        exact hpt
      exact congrArg (σ.app (op ⦋0⦌)) hpt'
    exact h1.trans (hvert 1 1)
  · intro k
    obtain ⟨x, hx_def⟩ : ∃ x : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) _⦋0⦌,
        x = (simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
          horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k := ⟨_, rfl⟩
    have hx_ne : (stdSimplex.obj₀Equiv x.1, stdSimplex.obj₀Equiv x.2) ≠ (1, 1) := by
      intro h11
      obtain ⟨h1, h2⟩ := Prod.mk.inj h11
      have hval : (simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
          horn20RightConeIsoSquare.hom).app (op ⦋0⦌) k = squareShapeVertex 1 1 :=
        hx_def.symm.trans ((hvert_gen x).trans (by rw [h1, h2]))
      have hinj := (horn20RightConeIsoSquare.{max u v}.app (op ⦋0⦌)).toEquiv.injective
        (hval.trans hpt.symm)
      let π : simplicialJoin (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ⟶
          (Δ[1] : SSet.{max u v}) :=
        simplicialJoinBifunctor.map
          ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
              (Λ[2, 0] : SSet.{max u v}) ⟶ Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
          (simplicialJoinStdIso 0 0).hom
      have hπ := congrArg (π.app (op ⦋0⦌)) hinj
      have hL : π.app (op ⦋0⦌)
          ((simplicialJoinInl (Λ[2, 0] : SSet.{max u v})
            (Δ[0] : SSet.{max u v})).app (op ⦋0⦌) k) =
          stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        have hcomp : simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫ π =
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
              (Λ[2, 0] : SSet.{max u v}) ⟶ Δ[0]) ≫
              stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
          dsimp only [π]
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            simplicialJoinStdIso_inl]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) k).trans ?_
        apply stdSimplex.obj₀Equiv.injective
        rfl
      have hR : π.app (op ⦋0⦌)
          ((simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v})).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        have hcomp : simplicialJoinInr (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫ π =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
          dsimp only [π]
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            simplicialJoinStdIso_inr]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).trans ?_
        apply stdSimplex.obj₀Equiv.injective
        rfl
      have h01 : (0 : Fin 2) = 1 :=
        stdSimplex.obj₀Equiv.symm.injective (hL.symm.trans (hπ.trans hR))
      exact Fin.zero_ne_one h01
    have hv : ((simplicialRightConeDiagram.app
        (Λ[2, 0] : SSet.{max u v}) ≫ q).app (op ⦋0⦌) k).1 =
        σ.app (op ⦋0⦌) x := by
      have hqι : simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
          q ≫ (fullSubcategory M.toSSet M.connective).ι =
          (simplicialJoinInl (Λ[2, 0] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
            horn20RightConeIsoSquare.hom) ≫ σ := by
        dsimp only [q]
        rw [Category.assoc, hσ', Category.assoc]
      change (simplicialJoinInl _ _ ≫ q ≫
        (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌) k = _
      rw [hqι]
      exact congrArg (σ.app (op ⦋0⦌)) hx_def.symm
    have hmatch : σ.app (op ⦋0⦌) x =
        (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌)
          (nerveVertex (cornerObj (stdSimplex.obj₀Equiv x.1, stdSimplex.obj₀Equiv x.2))) := by
      conv_lhs => rw [hvert_gen x]
      exact hvert _ _
    have hcorner := squareCornerObj_ne_one_one W (0 : (isProjective B).FullSubcategory) Q
      (stdSimplex.obj₀Equiv x.1) (stdSimplex.obj₀Equiv x.2) hx_ne
    rcases hcorner with hc | hc
    · left
      exact Subtype.ext (hv.trans (hmatch.trans
        (congrArg (fun Y ↦ (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌)
          (nerveVertex Y)) hc)))
    · right
      exact Subtype.ext (hv.trans (hmatch.trans
        (congrArg (fun Y ↦ (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι).app (op ⦋0⦌)
          (nerveVertex Y)) hc)))

end SplitCofibers

section Generation

variable {B : Type (u + 1)} [Category.{u} B] [Abelian B] [EnoughProjectives B]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective B).FullSubcategory)).NerveModel}

/-- The connective part is generated under `simplicialObjectShape`-colimits by the degree-zero
inclusion. -/
theorem isGeneratedUnderColimits_simplicialObjectShape_degreeZero
    {j₀ : (CategoryTheory.nerve (isProjective B).FullSubcategory : SSet.{u + 1}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1})}
    (hj : M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι)) :
    IsGeneratedUnderColimits (fun K : SSet.{u + 1} ↦ K = simplicialObjectShape.{u + 1}) j₀ := by
  have := M.quasicategory
  have : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  intro T hT_gen hT_colim x
  induction x using SSet.HomotopyCategory.rec with | mk x =>
  obtain ⟨U, c, hc_col, hhom, ⟨iso⟩⟩ := M.exists_realization_of_connective hj x
  -- Replace `c` by a homotopic cone `c'` whose base is strictly `U ≫ j₀`.
  have : Mono (simplicialJoinInl simplicialObjectShape.{u + 1} (Δ[0] : SSet.{u + 1})) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨c', hbase, hcc'⟩ := exists_areHomotopic_extension_of_mono
    (simplicialJoinInl simplicialObjectShape.{u + 1} (Δ[0] : SSet.{u + 1})) c hhom
  have hc'_col : IsColimitDiagram c' :=
    (isColimitDiagram_iff_of_areHomotopic hcc').1 hc_col
  have hiso' : Nonempty (hmk (colimitConeApex c') ≅ hmk x) := by
    obtain ⟨e⟩ := hcc'.iso_app_zero (simplicialRightConeVertex simplicialObjectShape.{u + 1})
    have h1 : c.app (op ⦋0⦌) (simplicialRightConeVertex _) = colimitConeApex c :=
      (SSet.yonedaEquiv_comp _ _).symm
    have h2 : c'.app (op ⦋0⦌) (simplicialRightConeVertex _) = colimitConeApex c' :=
      (SSet.yonedaEquiv_comp _ _).symm
    exact ⟨eqToIso (congrArg hmk h2.symm) ≪≫ e.symm ≪≫
      eqToIso (congrArg hmk h1) ≪≫ iso⟩
  have hbase' :
      simplicialRightConeDiagram.app simplicialObjectShape.{u + 1} ≫ c' = U ≫ j₀ := hbase
  obtain ⟨q, hq_base, hq_col, hq_apex⟩ :=
    hc'_col.exists_apex_eq (K := simplicialObjectShape.{u + 1}) hiso'.some
  have hTq : T (hmk (colimitConeApex q)) :=
    hT_colim simplicialObjectShape.{u + 1} rfl q hq_col fun k ↦ by
      have hk : (simplicialRightConeDiagram.app
          simplicialObjectShape.{u + 1} ≫ q).app (op ⦋0⦌) k =
          j₀.app (op ⦋0⦌) (U.app (op ⦋0⦌) k) := by
        rw [hq_base, hbase']
        rfl
      rw [hk]
      exact hT_gen _
  rwa [hq_apex] at hTq

end Generation

end

end HigherAlgebra.DGCategory.ConnectivePresheaves
