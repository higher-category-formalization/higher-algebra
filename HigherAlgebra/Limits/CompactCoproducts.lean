module

public import HigherAlgebra.Limits.CoproductLifting
public import HigherAlgebra.Triangulated.CompactGeneration
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter4.FullKappaSmallColimits
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Compact objects, coproducts, and small colimits in the homotopy category

We relate properties of a quasicategory `C` to properties of its homotopy
category `C.HomotopyCategory`:

* Local smallness of `C` implies local smallness of `C.HomotopyCategory`.
* Small colimits in `C` induce small coproducts in `C.HomotopyCategory`.
* Conversely, if `C` admits pushouts and finite limits, then small coproducts
  in `C.HomotopyCategory` lift to all small colimits in `C`
  ([Higher Algebra, Proposition 1.4.4.1(1)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=154)).
* In a quasicategory admitting small colimits, every compact object satisfies
  the finite subcoproduct factorization criterion in `C.HomotopyCategory`
  ([Higher Algebra, Proposition 1.4.4.1(3)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=154),
  forward direction), by decomposing a discrete nerve as the directed union of
  its finite subcomplexes (HTT §4.2.3).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramDecomposition HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiber_kanComplex
  cylinderMappingFiberComponentsEquiv rightMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

section LocalSmallness

attribute [local instance] cylinderMappingFiber_kanComplex

/-- If a quasicategory is locally `u`-small, then its homotopy category is locally `u`-small. -/
theorem locallySmall_homotopyCategory_of_isLocallySmall {C : SSet.{u + 1}} [C.Quasicategory]
    (loc : IsLocallySmallQuasicategory.{u} C) : LocallySmall.{u} C.HomotopyCategory := by
  refine ⟨fun X Y ↦ ?_⟩
  let x := objEquiv X
  let y := objEquiv Y
  obtain ⟨K, hK, _, f, hf⟩ := loc x y
  let e1 : (X ⟶ Y) ≃ (mk x ⟶ mk y) :=
    Iso.homCongr (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply X).symm)
      (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply Y).symm)
  let e2 : (mk x ⟶ mk y) ≃ π₀ (cylinderMappingFiber x y) :=
    (cylinderMappingFiberComponentsEquiv x y).symm
  let h := f ≫ (rightMappingSpaceIso x y).hom ≫ rightMappingSpaceToCylinderFiber x y
  have hh : simplicialGeometricWeakEquivalences h :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)))
  have hbij : Function.Bijective (mapπ₀ h) :=
    bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory h
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map h).1 hh)
  have : Small.{u} (K _⦋0⦌) := hK (op ⦋0⦌)
  have : Small.{u} (π₀ K) := small_of_surjective π₀.mk_surjective
  have : Small.{u} (π₀ (cylinderMappingFiber x y)) := small_of_surjective hbij.2
  exact small_of_injective (e1.trans e2).injective

end LocalSmallness

section Coproducts

/-- Small colimits in a quasicategory induce small coproducts in its homotopy category. -/
theorem hasCoproducts_homotopyCategory_of_admitsSmallColimits {C : SSet.{u + 1}} [C.Quasicategory]
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) :
    HasCoproducts.{u} C.HomotopyCategory := by
  refine fun J ↦ ⟨fun F ↦ ?_⟩
  let X : ULift.{u + 1} J → C _⦋0⦌ := fun j ↦ objEquiv (F.obj ⟨j.down⟩)
  have hsmall : smallShapes.{u, u + 1} (nerve (Discrete (ULift.{u + 1} J))) :=
    fun d ↦ LocalMorphismClasses.small_nerve_discrete _ d
  obtain ⟨q₀, hq, hcol⟩ := col hsmall (discreteDiagram X)
  let q : simplicialJoin (nerve (Discrete (ULift.{u + 1} J))) (Δ[0] : SSet.{u + 1}) ⟶ C := q₀
  have hX (j : ULift.{u + 1} J) :
      (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex j) = X j :=
    (congrArg (fun g ↦ g.app (op ⦋0⦌) (discreteVertex j)) hq).trans (discreteDiagram_app_zero X j)
  have hXmk (j : ULift.{u + 1} J) :
      mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex j)) = F.obj ⟨j.down⟩ := by
    rw [hX j]
    exact HomotopyCategory.objEquiv.symm_apply_apply _
  obtain ⟨hc⟩ := IsCoproductDiagram.nonempty_isColimit_cofan (q := q) hcol
  let c : Cofan (fun j : J ↦ F.obj ⟨j⟩) :=
    Cofan.mk (mk (colimitConeApex q)) fun j ↦
      eqToHom (hXmk (ULift.up j)).symm ≫ homMk (colimitConeLeg q (discreteVertex (ULift.up j)))
  have hcF : IsColimit c := Cofan.IsColimit.mk c
    (fun t ↦ Cofan.IsColimit.desc hc fun j ↦ eqToHom (hXmk j) ≫ t.inj j.down)
    (fun t j ↦ by
      change (eqToHom (hXmk (ULift.up j)).symm ≫
        (Cofan.mk (mk (colimitConeApex q))
          (fun a ↦ homMk (colimitConeLeg q (discreteVertex a)))).inj (ULift.up j)) ≫ _ = _
      rw [Category.assoc, Cofan.IsColimit.fac, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp])
    (fun t m hm ↦ by
      apply Cofan.IsColimit.hom_ext hc
      intro j
      rw [Cofan.IsColimit.fac]
      have hmj := congrArg (eqToHom (hXmk j) ≫ ·) (hm j.down)
      change eqToHom (hXmk j) ≫
        (eqToHom (hXmk (ULift.up j.down)).symm ≫
          (Cofan.mk (mk (colimitConeApex q))
            (fun a ↦ homMk (colimitConeLeg q (discreteVertex a)))).inj (ULift.up j.down)) ≫ m =
        eqToHom (hXmk j) ≫ t.inj j.down at hmj
      simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using hmj)
  let e : Discrete.functor (fun j : J ↦ F.obj ⟨j⟩) ≅ F :=
    Discrete.natIso fun j ↦ eqToIso (by cases j; rfl)
  exact @hasColimit_of_iso _ _ _ _ _ _ ⟨⟨c, hcF⟩⟩ e.symm

private theorem small_nonDegenerate_of_small {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] :
    Small.{u} K.N := by
  have h (n : ℕ) : Small.{u} (K _⦋n⦌) := inferInstance
  have : Small.{u} (Σ n : ℕ, K _⦋n⦌) := inferInstance
  refine small_of_injective (f := fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) ?_
  intro x y hxy
  cases x with | mk d₁ s₁ =>
  cases y with | mk d₂ s₂ =>
  simp only [Sigma.mk.inj_iff] at hxy
  rcases hxy with ⟨rfl, h2⟩
  cases Subtype.ext (eq_of_heq h2)
  rfl

/-- If a quasicategory admits pushouts and finite limits, then small coproducts in its
homotopy category lift to all small colimits in the quasicategory. -/
theorem admitsSmallColimits_of_hasCoproducts_homotopyCategory {C : SSet.{u + 1}} [C.Quasicategory]
    (hPush : AdmitsPushouts C) (hLim : AdmitsFiniteColimits C.op)
    [HasCoproducts.{u} C.HomotopyCategory] :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C := by
  intro K hK p
  let : FunctorToTypes.Small.{u} K := hK
  have : Small.{u} K.N := small_nonDegenerate_of_small
  let κ : Cardinal.{u} := Order.succ (Cardinal.mk (Shrink.{u} K.N))
  have hKκ : HasCardinalLT K.N κ := by
    change Cardinal.lift.{u, u + 1} (Cardinal.mk K.N) < Cardinal.lift.{u + 1, u} κ
    have hEq : Cardinal.lift.{u + 1, u} (Cardinal.mk (Shrink.{u} K.N)) =
        Cardinal.lift.{u, u + 1} (Cardinal.mk K.N) :=
      Cardinal.lift_mk_eq'.2 ⟨(equivShrink.{u} K.N).symm⟩
    rw [← hEq]
    exact Cardinal.lift_lt.mpr (Order.lt_succ _)
  have hCop : AdmitsKappaSmallCoproducts C κ := by
    intro I hI X
    have hSmallI : Small.{u} I := by
      have hlt : Cardinal.lift.{u, u + 1} (Cardinal.mk I) < Cardinal.lift.{u + 1, u} κ := hI
      rw [← Cardinal.mk_out κ] at hlt
      obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp (le_of_lt hlt)
      exact small_of_injective f.injective
    have : HasCoproductsOfShape I C.HomotopyCategory :=
      hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{u} I)).symm
    obtain ⟨c, hc, hcol⟩ := hasColimitsOfShape_discrete_of_homotopyCategory hLim (discreteDiagram X)
    exact ⟨(simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  exact exists_isColimitDiagram_of_admitsKappaSmallCoproducts hPush hCop hKκ p

end Coproducts

section CompactFactorization

/-- The subcomplex of `nerve (Discrete J)` spanned by a finite subset `s : Finset J`. -/
private def discreteSubcomplex {J : Type (u + 1)} (s : Finset J) :
    (nerve (Discrete J)).Subcomplex where
  obj n := Set.ofPred fun σ : ComposableArrows (Discrete J) n.unop.len ↦ (σ.obj 0).as ∈ s
  map {n m} f σ hσ := by
    change (σ.obj (f.unop.toOrderHom 0)).as ∈ s
    have hconst : (σ.obj (f.unop.toOrderHom 0)).as = (σ.obj 0).as :=
      (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le _)))).symm
    exact hconst ▸ hσ

private def discreteSubcomplexIso {J : Type (u + 1)} (s : Finset J) :
    nerve (Discrete ↥s) ≅ (discreteSubcomplex s : SSet.{u + 1}) where
  hom := Subcomplex.lift (nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val)) <| by
    rintro n _ ⟨σ, rfl⟩
    exact (σ.obj 0).as.property
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun σ ↦
        { obj := fun k ↦ Discrete.mk ⟨(σ.val.obj k).as, by
            have hconst : (σ.val.obj k).as = (σ.val.obj 0).as :=
              (Discrete.eq_of_hom (σ.val.map (homOfLE (Fin.zero_le _)))).symm
            rw [hconst]
            exact σ.property⟩
          map := fun {a b} f ↦ eqToHom (by
            congr 1
            apply Subtype.ext
            exact Discrete.eq_of_hom (σ.val.map f)) }
      naturality := fun _ _ _ ↦ by
        ext ⟨σ, hσ⟩
        rfl }
  hom_inv_id := by
    ext n σ
    rfl
  inv_hom_id := by
    ext n ⟨σ, hσ⟩
    apply Subtype.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem discreteSubcomplexIso_hom_comp_ι {J : Type (u + 1)} (s : Finset J) :
    (discreteSubcomplexIso s).hom ≫ (discreteSubcomplex s).ι =
      nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val) := by
  dsimp only [discreteSubcomplexIso]
  exact Subcomplex.lift_ι _ _

private noncomputable abbrev rightConeMap {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoin A (Δ[0] : SSet.{u}) ⟶ simplicialJoin B (Δ[0] : SSet.{u}) :=
  simplicialRightConeFunctor.map f

private theorem rightConeMap_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    rightConeMap (f ≫ g) = rightConeMap f ≫ rightConeMap g :=
  simplicialRightConeFunctor.map_comp f g

private theorem simplicialUndercategoryVertexEquiv_change_val {A K C : SSet.{u}}
    (q : K ⟶ C) {p : A ⟶ C} (i : A ⟶ K) (h : i ≫ q = p)
    (v : (simplicialUndercategory q) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv p
      ((simplicialUndercategoryChange q i (𝟙 C) (by rw [Category.comp_id, h])).app (op ⦋0⦌) v)).val =
      simplicialRightConeFunctor.map i ≫ (simplicialUndercategoryVertexEquiv q v).val := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

/-- In a quasicategory admitting small colimits, every compact object satisfies the finite
subcoproduct factorization criterion in the homotopy category. -/
theorem IsCompactObject.isCompactInCategory {C : SSet.{u + 1}} [C.Quasicategory]
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    {x : C _⦋0⦌} (hx : IsCompactObject.{u + 1, u} x) :
    IsCompactInCategory.{u} (mk x) := by
  classical
  intro J _ Y c ⟨hc⟩ f
  let y : J → C _⦋0⦌ := fun j ↦ objEquiv (Y j)
  let K := nerve (Discrete J)
  let p : K ⟶ C := discreteDiagram y
  -- Index finite subsets of `J` by a `u`-small directed poset in `Type (u + 1)`.
  let I := ULift.{u + 1} (Finset (Shrink.{u} J))
  let : IsDirectedOrder I :=
    ⟨fun a b ↦ ⟨ULift.up (a.down ∪ b.down), Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let toFinset (i : I) : Finset J := i.down.map (equivShrink.{u} J).symm.toEmbedding
  let A : I →o K.Subcomplex :=
    ⟨fun i ↦ discreteSubcomplex (toFinset i), fun a b hab n σ hσ ↦
      show (σ.obj 0).as ∈ toFinset b from Finset.map_subset_map.mpr hab hσ⟩
  have hCover : (⨆ i : I, A i) = ⊤ := by
    ext n σ
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
    refine ⟨ULift.up {equivShrink.{u} J (σ.obj 0).as}, ?_⟩
    change (σ.obj 0).as ∈ toFinset (ULift.up {equivShrink.{u} J (σ.obj 0).as})
    simp [toFinset]
  let F := subcomplexDiagram A
  -- Build a colimit cone on each finite stage `A i`.
  have hStage (i : I) :
      ∃ q : simplicialRightCone (F.obj i).left ⟶ C,
        simplicialRightConeDiagram.app (F.obj i).left ≫ q = (F.obj i).hom ≫ p ∧
        IsColimitDiagram q := by
    have hsm : smallShapes.{u, u + 1} (F.obj i).left := by
      let e := discreteSubcomplexIso (toFinset i)
      have : FunctorToTypes.Small.{u} (nerve (Discrete ↥(toFinset i))) :=
        fun d ↦ LocalMorphismClasses.small_nerve_discrete _ d
      exact fun d ↦ small_of_surjective (ConcreteCategory.bijective_of_isIso (e.hom.app d)).2
    exact col hsm ((F.obj i).hom ≫ p)
  choose stage hstage hcolStage using hStage
  obtain ⟨q, hqPrefix, hqStage⟩ := exists_decomposition_extension F p stage hstage hcolStage
  have hcolQ (i : I) : IsColimitDiagram (coneMap F i ≫ q) := hqStage i ▸ hcolStage i
  have hRight : IsRightAnodyne (nerveInclusion F) := by
    obtain ⟨hnd, hdeg⟩ := (simplexLiftConditions_subcomplexDiagram_iff A).2
      (fun n σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram A hCover σ)
    exact isRightAnodyne_nerveInclusion F hnd hdeg
  -- The nerve `nerve I` is small and filtered, so `nerveInclusion F ≫ q` has a colimit cone.
  have hSmallI : FunctorToTypes.Small.{u} (nerve I) := by
    intro d
    let : Small.{u} I := small_of_injective (f := ULift.down) (fun _ _ h ↦ ULift.ext h)
    refine small_of_injective
      (f := fun σ : ComposableArrows I d.unop.len ↦ fun k : Fin (d.unop.len + 1) ↦ σ.obj k) ?_
    intro σ τ h
    apply ComposableArrows.ext (fun k ↦ congrFun h k)
    intro _ _
    exact Subsingleton.elim _ _
  have hFiltI : HigherToposTheory.IsKappaFiltered (nerve I) Cardinal.aleph0.{0} := by
    have h := (isKappaFiltered_nerve_iff (A := I) Cardinal.isRegular_aleph0).2 (fun S hS ↦ by
      let : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
      obtain ⟨b, hb⟩ := Finite.exists_le (fun a : S ↦ a.val)
      exact ⟨b, fun a ha ↦ hb ⟨a, ha⟩⟩)
    exact (isKappaFiltered_lift_iff.{u + 1, 0, u + 1} (nerve I) Cardinal.aleph0).1 (by
      rwa [Cardinal.lift_aleph0])
  obtain ⟨cNerve, hcNerveDiag, hcNerveCol⟩ := col hSmallI (nerveInclusion F ≫ q)
  -- Lift `cNerve` across the trivial Kan fibration `nerveUndercategoryRestriction F q`.
  let vNerve := (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ q)).symm
    ⟨cNerve, hcNerveDiag⟩
  have hvNerve : SimplicialMap.IsHInitial vNerve :=
    (isInfinityColimit_iff_isHInitial _ _).1
      ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
        rw [Equiv.apply_symm_apply]; exact hcNerveCol))
  obtain ⟨_, hNerveTriv⟩ := trivialKanFibrations_colimitComparison F p q hqPrefix hcolQ hRight
  have hNerveRlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (nerveUndercategoryRestriction F q) := by
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨sec, _, hsec, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hNerveRlp
  let vQ := sec.app (op ⦋0⦌) vNerve
  have hvQ_nerve : (nerveUndercategoryRestriction F q).app (op ⦋0⦌) vQ = vNerve :=
    congrArg (fun g ↦ g.app (op ⦋0⦌) vNerve) hsec
  have hvQ_init : SimplicialMap.IsHInitial vQ :=
    ((isHInitial_colimitComparison_iff F p q hqPrefix hcolQ hRight vQ).2).2
      (hvQ_nerve.symm ▸ hvNerve)
  let vP := (prefixUndercategoryRestriction F p q hqPrefix).app (op ⦋0⦌) vQ
  have hvP_init : SimplicialMap.IsHInitial vP :=
    ((isHInitial_colimitComparison_iff F p q hqPrefix hcolQ hRight vQ).1).1 hvQ_init
  let cQ := (simplicialUndercategoryVertexEquiv q vQ).val
  let cP := (simplicialUndercategoryVertexEquiv p vP).val
  have hcP_col : IsColimitDiagram cP :=
    (isInfinityColimit_iff_isColimitDiagram p vP).1 ((isInfinityColimit_iff_isHInitial p vP).2 hvP_init)
  have hcP_eq : cP = rightConeMap (prefixInclusion F) ≫ cQ :=
    simplicialUndercategoryVertexEquiv_change_val q (prefixInclusion F) hqPrefix vQ
  have hcNerve_eq : cNerve = rightConeMap (nerveInclusion F) ≫ cQ := by
    have h1 : (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ q) vNerve).val = cNerve :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [← h1, ← hvQ_nerve]
    exact simplicialUndercategoryVertexEquiv_change_val q (nerveInclusion F) rfl vQ
  -- Both `cP` and `cNerve` have the same apex `a`.
  let a := colimitConeApex cQ
  have haP : colimitConeApex cP = a := by
    dsimp only [colimitConeApex, a]
    rw [hcP_eq]
    have hInr : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
        simplicialRightConeFunctor.map (prefixInclusion F) =
        simplicialJoinInr (decompositionSSet F) (Δ[0] : SSet.{u + 1}) :=
      (simplicialJoinInr_naturality (prefixInclusion F) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
        (Category.id_comp _)
    apply congrArg SSet.yonedaEquiv
    calc
      simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map (prefixInclusion F) ≫ cQ
          = (simplicialJoinInr K Δ[0] ≫ simplicialRightConeFunctor.map (prefixInclusion F)) ≫ cQ :=
            (Category.assoc _ _ _).symm
      _ = simplicialRightConePoint.app (decompositionSSet F) ≫ cQ := by rw [hInr]; rfl
  have haNerve : simplicialRightConePoint.app (nerve I) ≫ cNerve = SSet.const a := by
    rw [hcNerve_eq]
    have hInr : simplicialJoinInr (nerve I) (Δ[0] : SSet.{u + 1}) ≫
        simplicialRightConeFunctor.map (nerveInclusion F) =
        simplicialJoinInr (decompositionSSet F) (Δ[0] : SSet.{u + 1}) :=
      (simplicialJoinInr_naturality (nerveInclusion F) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
        (Category.id_comp _)
    change simplicialJoinInr (nerve I) Δ[0] ≫ simplicialRightConeFunctor.map (nerveInclusion F) ≫ cQ = _
    rw [show simplicialJoinInr (nerve I) Δ[0] ≫ simplicialRightConeFunctor.map (nerveInclusion F) ≫ cQ =
      (simplicialJoinInr (nerve I) Δ[0] ≫ simplicialRightConeFunctor.map (nerveInclusion F)) ≫ cQ from
        (Category.assoc _ _ _).symm, hInr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  -- Compare `c` with the coproduct cofan of `cP` in `C.HomotopyCategory`.
  have hcP_base : simplicialRightConeDiagram.app K ≫ cP = p :=
    (simplicialUndercategoryVertexEquiv p vP).property
  have hYeq (j : J) : (colimitConeDiagram cP).app (op ⦋0⦌) (discreteVertex j) = y j :=
    (congrArg (fun g ↦ g.app (op ⦋0⦌) (discreteVertex j)) hcP_base).trans
      (discreteDiagram_app_zero y j)
  have hYmk (j : J) : mk ((colimitConeDiagram cP).app (op ⦋0⦌) (discreteVertex j)) = Y j := by
    rw [hYeq j]
    exact HomotopyCategory.objEquiv.symm_apply_apply _
  obtain ⟨hcP_cofan⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hcP_col
  let cP_Y : Cofan Y := Cofan.mk (mk a) fun j ↦
    eqToHom (hYmk j).symm ≫ homMk (colimitConeLeg cP (discreteVertex j)) ≫
      eqToHom (congrArg mk haP)
  have hcP_Y : IsColimit cP_Y := Cofan.IsColimit.mk cP_Y
    (fun t ↦ eqToHom (congrArg mk haP.symm) ≫ Cofan.IsColimit.desc hcP_cofan fun j ↦
      eqToHom (hYmk j) ≫ t.inj j)
    (fun t j ↦ by
      change (eqToHom (hYmk j).symm ≫
        (Cofan.mk (mk (colimitConeApex cP))
          (fun b ↦ homMk (colimitConeLeg cP (discreteVertex b)))).inj j ≫
        eqToHom (congrArg mk haP)) ≫ eqToHom (congrArg mk haP.symm) ≫ _ = _
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Cofan.IsColimit.fac, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
    (fun t m hm ↦ by
      have h1 : eqToHom (congrArg mk haP) ≫ m =
          Cofan.IsColimit.desc hcP_cofan fun j ↦ eqToHom (hYmk j) ≫ t.inj j := by
        apply Cofan.IsColimit.hom_ext hcP_cofan
        intro j
        rw [Cofan.IsColimit.fac]
        have hmj := congrArg (eqToHom (hYmk j) ≫ ·) (hm j)
        change eqToHom (hYmk j) ≫ (eqToHom (hYmk j).symm ≫
          (Cofan.mk (mk (colimitConeApex cP))
            (fun b ↦ homMk (colimitConeLeg cP (discreteVertex b)))).inj j ≫
          eqToHom (congrArg mk haP)) ≫ m = eqToHom (hYmk j) ≫ t.inj j at hmj
        rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.assoc] at hmj
        exact hmj
      rw [← h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
  let isoApex : c.pt ≅ mk a := hc.coconePointUniqueUpToIso hcP_Y
  have hiso_inj (j : J) : c.inj j ≫ isoApex.hom = cP_Y.inj j :=
    hc.comp_coconePointUniqueUpToIso_hom hcP_Y ⟨j⟩
  -- Factor `f ≫ isoApex.hom : mk x ⟶ mk a` through a filtered cone leg at some stage `i : I`.
  obtain ⟨gEdge, hgEdge⟩ := exists_edge_of_homotopyCategory_hom (f ≫ isoApex.hom)
  obtain ⟨k, T, hT0, hT1⟩ := hx.exists_triangle_along_filteredConeLeg hFiltI cNerve hcNerveCol
    haNerve gEdge
  let i : I := k.obj 0
  have hk_eq : k = nerveEquiv.symm i := ComposableArrows.ext₀ rfl
  -- Extract the finite coproduct cofan at stage `i`.
  let s := toFinset i
  let eIso : nerve (Discrete ↥s) ≅ (F.obj i).left := discreteSubcomplexIso s
  let cStage : simplicialJoin (nerve (Discrete ↥s)) (Δ[0] : SSet.{u + 1}) ⟶ C :=
    rightConeMap eIso.hom ≫ coneMap F i ≫ q
  have hcStage_col : IsColimitDiagram cStage :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso eIso.hom) (coneMap F i ≫ q)).1 (hcolQ i)
  have hcStage_base : simplicialJoinInl (nerve (Discrete ↥s)) (Δ[0] : SSet.{u + 1}) ≫ cStage =
      discreteDiagram (fun j : ↥s ↦ y j.val) := by
    have hInl : simplicialJoinInl (nerve (Discrete ↥s)) (Δ[0] : SSet.{u + 1}) ≫
        rightConeMap eIso.hom =
        eIso.hom ≫ simplicialJoinInl (F.obj i).left (Δ[0] : SSet.{u + 1}) :=
      simplicialJoinInl_naturality eIso.hom (𝟙 (Δ[0] : SSet.{u + 1}))
    have hLift : eIso.hom ≫ (F.obj i).hom =
        nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val) :=
      discreteSubcomplexIso_hom_comp_ι s
    have hDiagEq : nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val) ≫ p =
        discreteDiagram (fun j : ↥s ↦ y j.val) := by
      apply (cancel_epi (discreteNerveIsoCoproduct ↥s).inv).1
      apply Limits.Sigma.hom_ext
      intro j
      have hι : Sigma.ι (fun _ : ↥s ↦ (Δ[0] : SSet.{u + 1})) j ≫
          (discreteNerveIsoCoproduct ↥s).inv = discreteNerveVertex ↥s j :=
        Sigma.ι_comp_desc _ _
      rw [← Category.assoc, ← Category.assoc (Sigma.ι _ j), hι,
        discreteNerveVertex_comp_discreteDiagram]
      have hVert : ∀ (A : Type (u + 1)) (a : A),
          SSet.yonedaEquiv (discreteNerveVertex A a) = discreteVertex a := by
        intro A a
        have h1 := congrArg SSet.yonedaEquiv
          (discreteNerveVertex_comp_discreteDiagram (fun k : A ↦ discreteVertex k) a)
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply] at h1
        set v := SSet.yonedaEquiv (discreteNerveVertex A a)
        have hv : v = discreteVertex (v.obj 0).as := ComposableArrows.ext₀ rfl
        have h2 : (discreteDiagram (fun k : A ↦ discreteVertex k)).app (op ⦋0⦌) v = v := by
          conv_lhs => rw [hv]
          exact (discreteDiagram_app_zero (fun k : A ↦ discreteVertex k) (v.obj 0).as).trans hv.symm
        exact h2.symm.trans h1
      have hMap : discreteNerveVertex ↥s j ≫
          nerveMap (Discrete.functor fun k : ↥s ↦ Discrete.mk k.val) =
          discreteNerveVertex J j.val := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, hVert ↥s j, hVert J j.val]
        exact ComposableArrows.ext₀ rfl
      rw [← Category.assoc, hMap, discreteNerveVertex_comp_discreteDiagram]
    have hConeDiag : simplicialJoinInl (F.obj i).left Δ[0] ≫ coneMap F i =
        (F.obj i).hom ≫ prefixInclusion F := simplicialRightConeDiagram_coneMap F i
    calc
      simplicialJoinInl (nerve (Discrete ↥s)) Δ[0] ≫
          (rightConeMap eIso.hom ≫ coneMap F i ≫ q)
          = (simplicialJoinInl (nerve (Discrete ↥s)) Δ[0] ≫
              rightConeMap eIso.hom) ≫ coneMap F i ≫ q := (Category.assoc _ _ _).symm
      _ = (eIso.hom ≫ simplicialJoinInl (F.obj i).left Δ[0]) ≫ coneMap F i ≫ q :=
            congrArg (· ≫ coneMap F i ≫ q) hInl
      _ = eIso.hom ≫ (simplicialJoinInl (F.obj i).left Δ[0] ≫ coneMap F i) ≫ q := by
            let cm : simplicialJoin (F.obj i).left (Δ[0] : SSet.{u + 1}) ⟶ decompositionSSet F :=
              coneMap F i
            exact congrArg (eIso.hom ≫ ·)
              (Category.assoc (simplicialJoinInl (F.obj i).left (Δ[0] : SSet.{u + 1})) cm q).symm
      _ = eIso.hom ≫ ((F.obj i).hom ≫ prefixInclusion F) ≫ q := by rw [hConeDiag]
      _ = eIso.hom ≫ (F.obj i).hom ≫ p := by rw [Category.assoc, hqPrefix]
      _ = (eIso.hom ≫ (F.obj i).hom) ≫ p := (Category.assoc _ _ _).symm
      _ = nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val) ≫ p :=
            congrArg (· ≫ p) hLift
      _ = discreteDiagram (fun j : ↥s ↦ y j.val) := hDiagEq
  have hStageY (j : ↥s) : (colimitConeDiagram cStage).app (op ⦋0⦌) (discreteVertex j) = y j.val :=
    (congrArg (fun g ↦ g.app (op ⦋0⦌) (discreteVertex j)) hcStage_base).trans
      (discreteDiagram_app_zero _ j)
  have hStageMk (j : ↥s) :
      mk ((colimitConeDiagram cStage).app (op ⦋0⦌) (discreteVertex j)) = Y j.val := by
    rw [hStageY j]
    exact HomotopyCategory.objEquiv.symm_apply_apply _
  obtain ⟨hcStage_cofan⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hcStage_col
  -- Identify the apex of `cStage` with the vertex `cNerve(k)`.
  have hConeVertex : simplicialJoinInr (F.obj i).left (Δ[0] : SSet.{u + 1}) ≫ coneMap F i =
      SSet.const k ≫ nerveInclusion F := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, hk_eq]
    exact (SSet.yonedaEquiv_comp _ _).trans (coneMap_vertex F i)
  have hApexStage : colimitConeApex cStage = (nerveInclusion F ≫ q).app (op ⦋0⦌) k := by
    dsimp only [colimitConeApex, cStage]
    have hInr : simplicialJoinInr (nerve (Discrete ↥s)) (Δ[0] : SSet.{u + 1}) ≫
        rightConeMap eIso.hom =
        simplicialJoinInr (F.obj i).left (Δ[0] : SSet.{u + 1}) :=
      (simplicialJoinInr_naturality eIso.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have hStep : simplicialJoinInr (nerve (Discrete ↥s)) Δ[0] ≫
        rightConeMap eIso.hom ≫ coneMap F i ≫ q =
        SSet.const k ≫ nerveInclusion F ≫ q := by
      calc
        simplicialJoinInr (nerve (Discrete ↥s)) Δ[0] ≫
            rightConeMap eIso.hom ≫ coneMap F i ≫ q
            = (simplicialJoinInr (nerve (Discrete ↥s)) Δ[0] ≫
                rightConeMap eIso.hom) ≫ coneMap F i ≫ q :=
              (Category.assoc _ _ _).symm
        _ = (simplicialJoinInr (F.obj i).left Δ[0] ≫ coneMap F i) ≫ q := by
              rw [hInr]; exact (Category.assoc _ _ _).symm
        _ = SSet.const k ≫ nerveInclusion F ≫ q := by rw [hConeVertex, Category.assoc]
    change SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete ↥s)) Δ[0] ≫
      rightConeMap eIso.hom ≫ coneMap F i ≫ q) = _
    rw [hStep, SSet.const_comp, SSet.yonedaEquiv_const]
  -- Build the finite cofan `d` with apex `mk ((nerveInclusion F ≫ q).app (op ⦋0⦌) k)`.
  let bVertex := (nerveInclusion F ≫ q).app (op ⦋0⦌) k
  let d : Cofan (fun j : ↥s ↦ Y j.val) := Cofan.mk (mk bVertex) fun j ↦
    eqToHom (hStageMk j).symm ≫ homMk (colimitConeLeg cStage (discreteVertex j)) ≫
      eqToHom (congrArg mk hApexStage)
  have hd : IsColimit d := Cofan.IsColimit.mk d
    (fun t ↦ eqToHom (congrArg mk hApexStage.symm) ≫ Cofan.IsColimit.desc hcStage_cofan fun j ↦
      eqToHom (hStageMk j) ≫ t.inj j)
    (fun t j ↦ by
      change (eqToHom (hStageMk j).symm ≫
        (Cofan.mk (mk (colimitConeApex cStage))
          (fun b ↦ homMk (colimitConeLeg cStage (discreteVertex b)))).inj j ≫
        eqToHom (congrArg mk hApexStage)) ≫ eqToHom (congrArg mk hApexStage.symm) ≫ _ = _
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Cofan.IsColimit.fac, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
    (fun t m hm ↦ by
      have h1 : eqToHom (congrArg mk hApexStage) ≫ m =
          Cofan.IsColimit.desc hcStage_cofan fun j ↦ eqToHom (hStageMk j) ≫ t.inj j := by
        apply Cofan.IsColimit.hom_ext hcStage_cofan
        intro j
        rw [Cofan.IsColimit.fac]
        have hmj := congrArg (eqToHom (hStageMk j) ≫ ·) (hm j)
        change eqToHom (hStageMk j) ≫ (eqToHom (hStageMk j).symm ≫
          (Cofan.mk (mk (colimitConeApex cStage))
            (fun b ↦ homMk (colimitConeLeg cStage (discreteVertex b)))).inj j ≫
          eqToHom (congrArg mk hApexStage)) ≫ m = eqToHom (hStageMk j) ≫ t.inj j at hmj
        rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.assoc] at hmj
        exact hmj
      rw [← h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
  -- The 2-simplex `T` factors `f ≫ isoApex.hom` through the cone leg `eLeg : mk bVertex ⟶ mk a`.
  let legMap : (Δ[1] : SSet.{u + 1}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫ rightConeMap (SSet.const k) ≫ cNerve
  have hδ1_00 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    refine (Iso.comp_inv_eq _).2 ?_
    rw [simplicialJoinStdIso_inl,
      show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
    rfl
  have hδ0_00 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    refine (Iso.comp_inv_eq _).2 ?_
    rw [simplicialJoinStdIso_inr,
      show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
    rfl
  let eLeg : Edge bVertex a := Edge.mk (SSet.yonedaEquiv legMap) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        rightConeMap (SSet.const k) =
        SSet.const k ≫ simplicialJoinInl (nerve I) (Δ[0] : SSet.{u + 1}) :=
      simplicialJoinInl_naturality (SSet.const k) (𝟙 (Δ[0] : SSet.{u + 1}))
    have hEq : stdSimplex.δ (1 : Fin 2) ≫ legMap = SSet.const bVertex := by
      calc
        stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
            rightConeMap (SSet.const k) ≫ cNerve
            = (stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                rightConeMap (SSet.const k) ≫ cNerve := (Category.assoc _ _ _).symm
        _ = (simplicialJoinInl Δ[0] Δ[0] ≫ rightConeMap (SSet.const k)) ≫
              cNerve := by rw [hδ1_00]; exact (Category.assoc _ _ _).symm
        _ = SSet.const k ≫ simplicialRightConeDiagram.app (nerve I) ≫ cNerve := by
              rw [hInl]; exact Category.assoc _ _ _
        _ = SSet.const bVertex := by rw [hcNerveDiag, SSet.const_comp]
    rw [hEq, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          rightConeMap (SSet.const k) =
          simplicialRightConePoint.app (nerve I) :=
        (simplicialJoinInr_naturality (SSet.const k) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
          (Category.id_comp _)
      have hEq : stdSimplex.δ (0 : Fin 2) ≫ legMap = SSet.const a := by
        calc
          stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const k) ≫ cNerve
              = (stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
                  rightConeMap (SSet.const k) ≫ cNerve :=
                (Category.assoc _ _ _).symm
          _ = (simplicialJoinInr Δ[0] Δ[0] ≫ rightConeMap (SSet.const k)) ≫
                cNerve := by rw [hδ0_00]; exact (Category.assoc _ _ _).symm
          _ = SSet.const a := by rw [hInr]; exact haNerve
      rw [hEq, SSet.yonedaEquiv_const])
  let eFront : Edge x bVertex := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by decide)
    rw [h12, Category.assoc, hT1, stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg (C.δ 1) (Equiv.apply_symm_apply SSet.yonedaEquiv gEdge.edge)).trans
      (gEdge.src_eq.trans (HomotopyCategory.objEquiv.apply_symm_apply x)))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
            stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg stdSimplex.map (by decide)
      rw [h02, Category.assoc, hT0, stdSimplex.yonedaEquiv_δ_comp]
      exact eLeg.src_eq)
  have hTri : homMk eFront ≫ homMk eLeg = f ≫ isoApex.hom := by
    rw [← hgEdge]
    refine SSet.HomotopyCategory.homMk_comp_homMk (.mk (SSet.yonedaEquiv T) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hT0]; rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hT1, Equiv.apply_symm_apply]
  -- Check that `homMk eLeg = Cofan.IsColimit.desc hd (fun j ↦ cP_Y.inj j.val)`.
  have hLegEq : homMk eLeg = Cofan.IsColimit.desc hd (fun j ↦ cP_Y.inj j.val) := by
    apply Cofan.IsColimit.hom_ext hd
    intro j
    rw [Cofan.IsColimit.fac]
    let mid : (Δ[1] : SSet.{u + 1}) ⟶ decompositionSSet F :=
      (simplicialJoinStdIso 0 0).inv ≫
        rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) ≫
        coneMap F i
    let σ2 : (Δ[2] : SSet.{u + 1}) ⟶ simplicialJoin (decompositionSSet F) (Δ[0] : SSet.{u + 1}) :=
      (simplicialJoinStdIso 1 0).inv ≫ rightConeMap mid
    let T2 : (Δ[2] : SSet.{u + 1}) ⟶ C := σ2 ≫ cQ
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
      refine (Iso.comp_inv_eq _).2 ?_
      rw [simplicialJoinStdIso_inl,
        show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) by decide]
      rfl
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫ rightConeMap (stdSimplex.δ (0 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      have h0 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by decide
      rw [h0, CategoryTheory.Functor.map_id] at h
      have h' : (simplicialJoinStdIso 0 0).inv ≫
          rightConeMap (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv := by
        apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        change (simplicialJoinStdIso 0 0).inv ≫
          (simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.map (SimplexCategory.δ 0)) (𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom) = _
        rw [h, Iso.inv_hom_id_assoc]
        rfl
      exact h'.symm
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫ rightConeMap (stdSimplex.δ (1 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      have h1 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (1 : Fin 3) := by decide
      rw [h1, CategoryTheory.Functor.map_id] at h
      have h' : (simplicialJoinStdIso 0 0).inv ≫
          rightConeMap (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
          stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv := by
        apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        change (simplicialJoinStdIso 0 0).inv ≫
          (simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.map (SimplexCategory.δ 1)) (𝟙 Δ[0])) ≫
            (simplicialJoinStdIso 1 0).hom) = _
        rw [h, Iso.inv_hom_id_assoc]
        rfl
      exact h'.symm
    have hT2_2 : stdSimplex.δ (2 : Fin 3) ≫ T2 =
        SSet.yonedaEquiv.symm (colimitConeLeg cStage (discreteVertex j)).edge := by
      rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      have hInlMid : simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] ≫ rightConeMap mid =
          mid ≫ simplicialJoinInl (decompositionSSet F) Δ[0] :=
        simplicialJoinInl_naturality mid (𝟙 (Δ[0] : SSet.{u + 1}))
      have hBaseQ : simplicialJoinInl (decompositionSSet F) Δ[0] ≫ cQ = q :=
        (simplicialUndercategoryVertexEquiv q vQ).property
      calc
        stdSimplex.δ (2 : Fin 3) ≫ ((simplicialJoinStdIso 1 0).inv ≫ rightConeMap mid) ≫ cQ
            = ((stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv) ≫
                rightConeMap mid) ≫ cQ := by
              rw [← Category.assoc, ← Category.assoc]
        _ = (mid ≫ simplicialJoinInl (decompositionSSet F) Δ[0]) ≫ cQ := by
              rw [hδ2, hInlMid]
        _ = mid ≫ q := by rw [Category.assoc, hBaseQ]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const (discreteVertex j)) ≫ cStage := by
              dsimp only [mid, cStage]
              rw [rightConeMap_comp]
              ext n x; rfl
    have hT2_0 : stdSimplex.δ (0 : Fin 3) ≫ T2 = legMap := by
      have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) =
          simplicialJoinInr (F.obj i).left Δ[0] :=
        (simplicialJoinInr_naturality _ (𝟙 _)).trans (Category.id_comp _)
      have hInner : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ mid =
          SSet.const k ≫ nerveInclusion F := by
        calc
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
              (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) ≫ coneMap F i
              = ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                  (simplicialJoinStdIso 0 0).inv) ≫
                  rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) ≫ coneMap F i :=
                (Category.assoc _ _ _).symm
          _ = (simplicialJoinInr Δ[0] Δ[0] ≫
                rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom)) ≫ coneMap F i := by
                rw [hδ0_00]; exact (Category.assoc _ _ _).symm
          _ = simplicialJoinInr (F.obj i).left Δ[0] ≫ coneMap F i :=
                congrArg (· ≫ coneMap F i) hInr
          _ = SSet.const k ≫ nerveInclusion F := hConeVertex
      calc
        stdSimplex.δ (0 : Fin 3) ≫ ((simplicialJoinStdIso 1 0).inv ≫ rightConeMap mid) ≫ cQ
            = (stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv) ≫
                rightConeMap mid ≫ cQ := by rw [← Category.assoc, ← Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              (rightConeMap (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                rightConeMap mid) ≫ cQ := by
              rw [hδ0, Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ mid) ≫ cQ := by
              rw [← rightConeMap_comp]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const k ≫ nerveInclusion F) ≫ cQ := by
              rw [hInner]
        _ = legMap := by
              dsimp only [legMap]
              rw [rightConeMap_comp, Category.assoc, hcNerve_eq]
    have hT2_1 : stdSimplex.δ (1 : Fin 3) ≫ T2 =
        SSet.yonedaEquiv.symm (colimitConeLeg cP (discreteVertex j.val)).edge := by
      rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) =
          (SSet.const (discreteVertex j) ≫ eIso.hom) ≫ simplicialJoinInl (F.obj i).left Δ[0] :=
        simplicialJoinInl_naturality _ (𝟙 _)
      have hLift : eIso.hom ≫ (F.obj i).hom =
          nerveMap (Discrete.functor fun j : ↥s ↦ Discrete.mk j.val) :=
        discreteSubcomplexIso_hom_comp_ι s
      have hConst : ((SSet.const (discreteVertex j) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ eIso.hom) ≫
          (F.obj i).hom = SSet.const (discreteVertex j.val) := by
        rw [Category.assoc, hLift]
        ext n σ; rfl
      have hInner : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ mid =
          SSet.const (discreteVertex j.val) ≫ prefixInclusion F := by
        calc
          (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
              (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) ≫ coneMap F i
              = ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                  (simplicialJoinStdIso 0 0).inv) ≫
                  rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom) ≫ coneMap F i :=
                (Category.assoc _ _ _).symm
          _ = (simplicialJoinInl Δ[0] Δ[0] ≫
                rightConeMap (SSet.const (discreteVertex j) ≫ eIso.hom)) ≫ coneMap F i := by
                rw [hδ1_00]; exact (Category.assoc _ _ _).symm
          _ = (SSet.const (discreteVertex j) ≫ eIso.hom) ≫
                (simplicialRightConeDiagram.app (F.obj i).left ≫ coneMap F i) := by
                rw [hInl]; exact Category.assoc _ _ _
          _ = ((SSet.const (discreteVertex j) ≫ eIso.hom) ≫ (F.obj i).hom) ≫
                prefixInclusion F := by
                rw [simplicialRightConeDiagram_coneMap F i]
                ext n x; rfl
          _ = SSet.const (discreteVertex j.val) ≫ prefixInclusion F := by rw [hConst]
      calc
        stdSimplex.δ (1 : Fin 3) ≫ ((simplicialJoinStdIso 1 0).inv ≫ rightConeMap mid) ≫ cQ
            = (stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv) ≫
                rightConeMap mid ≫ cQ := by rw [← Category.assoc, ← Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              (rightConeMap (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                rightConeMap mid) ≫ cQ := by
              rw [hδ1, Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ mid) ≫ cQ := by
              rw [← rightConeMap_comp]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const (discreteVertex j.val) ≫ prefixInclusion F) ≫ cQ := by
              rw [hInner]
        _ = (simplicialJoinStdIso 0 0).inv ≫
              rightConeMap (SSet.const (discreteVertex j.val)) ≫ cP := by
              rw [rightConeMap_comp, Category.assoc, hcP_eq]
    have hComp : homMk ((colimitConeLeg cStage (discreteVertex j)).ofEq rfl hApexStage) ≫
        homMk eLeg =
        homMk ((colimitConeLeg cP (discreteVertex j.val)).ofEq
          (by rw [hStageY j, hYeq j.val]) haP) := by
      refine SSet.HomotopyCategory.homMk_comp_homMk (.mk (SSet.yonedaEquiv T2) ?_ ?_ ?_)
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hT2_2, Equiv.apply_symm_apply]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hT2_0]; rfl
      · rw [← stdSimplex.yonedaEquiv_δ_comp, hT2_1, Equiv.apply_symm_apply]; rfl
    have hOfEq : ∀ {u₁ u₂ v₁ v₂ : C _⦋0⦌} (e : Edge u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂),
        homMk (e.ofEq hu hv) = eqToHom (congrArg mk hu.symm) ≫ homMk e ≫ eqToHom (congrArg mk hv) := by
      rintro u₁ _ v₁ _ e rfl rfl; cases e; rfl
    change (eqToHom (hStageMk j).symm ≫ homMk (colimitConeLeg cStage (discreteVertex j)) ≫
      eqToHom (congrArg mk hApexStage)) ≫ homMk eLeg =
      eqToHom (hYmk j.val).symm ≫ homMk (colimitConeLeg cP (discreteVertex j.val)) ≫
        eqToHom (congrArg mk haP)
    rw [hOfEq, hOfEq] at hComp
    simp only [eqToHom_refl, Category.id_comp, Category.assoc] at hComp ⊢
    rw [hComp, ← Category.assoc, eqToHom_trans]
  refine ⟨s, d, hd, homMk eFront, ?_⟩
  have hdesc : Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) = homMk eLeg ≫ isoApex.inv := by
    apply Cofan.IsColimit.hom_ext hd
    intro j
    rw [Cofan.IsColimit.fac, hLegEq, Cofan.IsColimit.fac_assoc, ← hiso_inj j.val,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hdesc, ← Category.assoc, hTri, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CompactFactorization

end HigherAlgebra.Limits
