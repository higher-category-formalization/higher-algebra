module

public import HigherAlgebra.ModelCategory.DerivedLocalization
public import HigherAlgebra.Operad.PointedOperadTensorUnit
public import HigherAlgebra.Operad.SmashWeakEquivalences

/-!
# Right tensoring with `𝔼₀♮` induces a localization of ∞-operads

This file proves Higher Algebra, Corollary 2.3.1.8 (p. 246), using the corrected arity-one
unit inclusions of Corollary 2.3.1.7 (`PointedOperadTensorUnit`, Hub erratum #4442) and
HTT Proposition 5.2.7.4 (`localizationUnitCriterion`).

Given any simplicial model structure on `MarkedOver inertEdges` whose cofibrations are the
monomorphisms and whose weak equivalences are detected by mapping spaces into marked ∞-operads:

* Every object is cofibrant.
* Right tensoring with `𝔼₀♮` is a left Quillen functor whose right adjoint is simplicially
  enriched via `MarkedOver.TensorStrength`.
* The point inclusion `{⟨1⟩}♭ ⟶ 𝔼₀♮` yields a natural transformation `η : 𝟭 POp ⟶ - ⊗ 𝔼₀♮`
  whose right mate is simplicially natural (`MarkedOver.rightStrength_unit` and
  `TensorStrength.mate_enriched`).
* Up to strict associativity of lexicographic smash, the two whiskerings `η_X ⊗ 𝟙 𝔼₀♮` and
  `η_{X ⊗ 𝔼₀♮}` are `𝟙 X ⊗ pointedLeftIncl 1` and `𝟙 X ⊗ pointedRightIncl 1`, which are weak
  equivalences by `simplicialGeometricWeakEquivalences_precomp_pointedUnit` and
  `simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_right`.
* Applying `ModelCategory.isLocalizationEndofunctor_bifibrantLeftAdjoint` concludes that every
  derived left adjoint `U` to the bifibrant right nerve map is a localization endofunctor.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.ModelCategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsLocalizationEndofunctor IsQuasicategoryLeftAdjoint IsQuillenAdjunction
  IsSimplicialModelCategory MarkedSSet MarkedSSetOver bifibrantRightNerveMap
  bifibrantSimplicialCategory enrichedUnderlying nerveProdComparison
  simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open SmashPattern (Action POp)

noncomputable section

/-- The canonical lexicographic smash functor satisfies `SmashPattern.Action`. -/
private theorem action_smashFunctor :
    Action FinitePointed.smashFunctor.{u} (fun _ _ ↦ rfl) := by
  intro M M' N N' f g i j
  change (𝟙 _ ≫ FinitePointed.smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ 𝟙 _).toFun
    (some (FinitePointed.smashPair (i, j))) = _
  rw [Category.id_comp, Category.comp_id]
  exact FinitePointed.smashFunctor_map_pair f g i j

/-- Every edge of `Δ[0]` is constant, so `flat.obj Δ[0]` is terminal in `MarkedSSet`. -/
private def isTerminal_flatZero : IsTerminal (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨stdSimplex.isTerminalObj₀.from X.obj, fun {_} _ ↦
      ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
    (fun _ _ ↦ MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The unique map `𝟙_ MarkedSSet ⟶ (pointPreoperad 1).obj.left`. -/
private def unitToFlatZero : 𝟙_ MarkedSSet.{u} ⟶ (pointPreoperad.{u} 1).obj.left :=
  isTerminal_flatZero.from _

/-- Right unit isomorphism `X ⊗ {⟨1⟩}♭ ≅ X` in `POp`. -/
private def smashRightUnitIso (X : POp.{u}) :
    smashPreoperad X (pointPreoperad.{u} 1) ≅ X := by
  have hbase : (smashPreoperad X (pointPreoperad.{u} 1)).obj.hom.hom =
      fst X.obj.left.obj (Δ[0] : SSet.{u}) ≫ X.obj.hom.hom := by
    apply NatTrans.ext; funext n; ext ⟨x, y⟩
    let px : Fin ((unop n).len + 1) ⥤ FinitePointed.{u} := X.obj.hom.hom.app n x
    let py : Fin ((unop n).len + 1) ⥤ FinitePointed.{u} :=
      (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve FinitePointed.{u})
        (ComposableArrows.mk₀ (FinitePointed.obj 1))).app n y
    have happ : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (px, py) =
        Functor.prod' px py :=
      HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n (px, py)
    change ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (px, py)) ⋙
      FinitePointed.smashFunctor = px
    rw [happ]
    have hpy : py = (Functor.const _).obj (FinitePointed.obj 1) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        change (ComposableArrows.mk₀ (FinitePointed.obj 1)).map (𝟙 (0 : Fin 1)) =
          𝟙 (FinitePointed.obj 1) ≫ 𝟙 (FinitePointed.obj 1) ≫ 𝟙 (FinitePointed.obj 1)
        rw [Category.id_comp, Category.comp_id]
        exact (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0
    have hprod : Functor.prod' px py =
        px ⋙ (𝟭 FinitePointed.{u}).prod' ((Functor.const _).obj (FinitePointed.obj 1)) := by
      rw [hpy]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    rw [hprod, CategoryTheory.Functor.assoc, FinitePointed.smashFunctor_strict.2.2]
    rfl
  let homLeft : (smashPreoperad X (pointPreoperad.{u} 1)).obj.left ⟶ X.obj.left :=
    fst X.obj.left (pointPreoperad.{u} 1).obj.left
  let invLeft : X.obj.left ⟶ (smashPreoperad X (pointPreoperad.{u} 1)).obj.left :=
    (ρ_ X.obj.left).inv ≫ (X.obj.left ◁ unitToFlatZero)
  have h1 : invLeft ≫ homLeft = 𝟙 X.obj.left := by
    apply MarkedSSet.hom_ext
    change ((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ≫ fst _ _ = 𝟙 _
    rw [Category.assoc, whiskerLeft_fst]
    exact rightUnitor_inv_fst _
  have h2 : homLeft ≫ invLeft = 𝟙 _ := by
    apply MarkedSSet.hom_ext
    apply CartesianMonoidalCategory.hom_ext
    · change (homLeft.hom ≫ invLeft.hom) ≫ homLeft.hom = 𝟙 _ ≫ homLeft.hom
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (homLeft.hom ≫ ·) (congrArg MarkedSSet.Hom.hom h1)).trans
        (Category.comp_id _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact
    { hom := ObjectProperty.homMk (Over.homMk homLeft (MarkedSSet.hom_ext hbase.symm))
      inv := ObjectProperty.homMk (Over.homMk invLeft (MarkedSSet.hom_ext (by
        change invLeft.hom ≫ (smashPreoperad X (pointPreoperad.{u} 1)).obj.hom.hom = X.obj.hom.hom
        exact (congrArg (invLeft.hom ≫ ·) hbase).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ X.obj.hom.hom) (congrArg MarkedSSet.Hom.hom h1)).trans
              (Category.id_comp _))))))
      hom_inv_id := MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom h2)
      inv_hom_id := MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom h1) }

/-- Strict associativity isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` in `POp`. -/
private def smashAssocIso (A B C : POp.{u}) :
    smashPreoperad (smashPreoperad A B) C ≅ smashPreoperad A (smashPreoperad B C) := by
  have hbase : (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).hom ≫
      (smashPreoperad A (smashPreoperad B C)).obj.hom.hom =
      (smashPreoperad (smashPreoperad A B) C).obj.hom.hom := by
    apply NatTrans.ext; funext n; ext ⟨⟨a, b⟩, c⟩
    let pa : Fin ((unop n).len + 1) ⥤ FinitePointed.{u} := A.obj.hom.hom.app n a
    let pb : Fin ((unop n).len + 1) ⥤ FinitePointed.{u} := B.obj.hom.hom.app n b
    let pc : Fin ((unop n).len + 1) ⥤ FinitePointed.{u} := C.obj.hom.hom.app n c
    have h1 : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (pb, pc) =
        Functor.prod' pb pc :=
      HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n (pb, pc)
    have h2 : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n
        (pa, Functor.prod' pb pc ⋙ FinitePointed.smashFunctor) =
        Functor.prod' pa (Functor.prod' pb pc ⋙ FinitePointed.smashFunctor) :=
      HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n
        (pa, Functor.prod' pb pc ⋙ FinitePointed.smashFunctor)
    have h3 : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (pa, pb) =
        Functor.prod' pa pb :=
      HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n (pa, pb)
    have h4 : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n
        (Functor.prod' pa pb ⋙ FinitePointed.smashFunctor, pc) =
        Functor.prod' (Functor.prod' pa pb ⋙ FinitePointed.smashFunctor) pc :=
      HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n
        (Functor.prod' pa pb ⋙ FinitePointed.smashFunctor, pc)
    change ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n
        (pa, ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (pb, pc)) ⋙
          FinitePointed.smashFunctor)) ⋙ FinitePointed.smashFunctor =
      ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n
        (((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app n (pa, pb)) ⋙
          FinitePointed.smashFunctor, pc)) ⋙ FinitePointed.smashFunctor
    rw [h1, h2, h3, h4]
    have hL : Functor.prod' (Functor.prod' pa pb ⋙ FinitePointed.smashFunctor) pc =
        Functor.prod' (Functor.prod' pa pb) pc ⋙
          (FinitePointed.smashFunctor.prod (𝟭 FinitePointed.{u})) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    have hR : Functor.prod' pa (Functor.prod' pb pc ⋙ FinitePointed.smashFunctor) =
        Functor.prod' (Functor.prod' pa pb) pc ⋙
          CategoryTheory.prod.associator _ _ _ ⋙
          ((𝟭 FinitePointed.{u}).prod FinitePointed.smashFunctor) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    rw [hL, hR, CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc, FinitePointed.smashFunctor_strict.1]
  exact
    { hom := ObjectProperty.homMk (Over.homMk
        (α_ A.obj.left B.obj.left C.obj.left).hom (MarkedSSet.hom_ext hbase))
      inv := ObjectProperty.homMk (Over.homMk
        (α_ A.obj.left B.obj.left C.obj.left).inv (MarkedSSet.hom_ext (by
          change (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).inv ≫
              (smashPreoperad (smashPreoperad A B) C).obj.hom.hom =
            (smashPreoperad A (smashPreoperad B C)).obj.hom.hom
          exact (congrArg (_ ≫ ·) hbase.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).inv_hom_id).trans
                (Category.id_comp _))))))
      hom_inv_id := MarkedOver.hom_ext (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).hom_inv_id
      inv_hom_id := MarkedOver.hom_ext (α_ A.obj.left.obj B.obj.left.obj C.obj.left.obj).inv_hom_id }

/-- The endofunctor `X ↦ X ⊗ 𝔼₀♮` on `POp`. -/
private abbrev pointedRightFunctor : POp.{u} ⥤ POp.{u} :=
  preoperadRightFunctor FinitePointed.smashFunctor action_smashFunctor pointedPreoperad

/-- The natural transformation `η : 𝟭 POp ⟶ - ⊗ 𝔼₀♮` given by `pointIncl 1 : {⟨1⟩}♭ ⟶ 𝔼₀♮`. -/
private def pointedUnitNatTrans : 𝟭 POp.{u} ⟶ pointedRightFunctor.{u} where
  app X := (smashRightUnitIso X).inv ≫ smashPreoperadMap (𝟙 X) (pointIncl 1)
  naturality X Y f := by
    apply MarkedOver.hom_ext
    change f.hom.left.hom ≫ ((ρ_ Y.obj.left.obj).inv ≫ (Y.obj.left.obj ◁ unitToFlatZero.hom)) ≫
        (𝟙 Y.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom) =
      (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ≫
        (𝟙 X.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom)) ≫
        (f.hom.left.hom ⊗ₘ 𝟙 pointedPreoperad.obj.left.obj)
    rw [id_tensorHom, id_tensorHom, Category.assoc, Category.assoc, Category.assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp_assoc]
    rw [← Category.assoc f.hom.left.hom, rightUnitor_inv_naturality, Category.assoc]
    congr 1

/-- **Higher Algebra, Corollary 2.3.1.8.** For any simplicial model structure on `MarkedOver inertEdges`
whose cofibrations are the monomorphisms and whose weak equivalences are detected by mapping spaces
into marked ∞-operads, right tensoring with `𝔼₀♮` is a left Quillen endofunctor with a simplicially
enriched right adjoint whose bifibrant nerve admits a left adjoint, and every such left adjoint `U`
is a localization endofunctor. -/
public theorem unitalOperadLocalization_of_modelCategory [ModelCategory POp.{u}]
    (hC : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hSimp : IsSimplicialModelCategory.{u} POp.{u}) :
    let E := pointedPreoperad.{u}
    let smash := nerveProdComparison _ _ ≫ nerveMap FinitePointed.smashFunctor.{u}
    let tensor (X : POp.{u}) := MarkedSSetOver.mk (X.obj.left ⊗ E.obj.left)
      ((X.obj.hom.hom ⊗ₘ E.obj.hom.hom) ≫ smash)
    let Op := simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} POp.{u})
    Op.Quasicategory ∧
    ∃ (cof : ∀ X : POp.{u}, IsCofibrant X)
      (L : POp.{u} ⥤ POp.{u}) (G : EnrichedFunctor SSet.{u} POp.{u} POp.{u})
      (adj : L ⊣ enrichedUnderlying G) (q : IsQuillenAdjunction adj),
      (∃ e : ∀ X, (L.obj X).obj ≅ tensor X,
        ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), (L.map f).hom.left ≫ (e Y).hom.left =
          (e X).hom.left ≫ (f.hom.left ⊗ₘ 𝟙 E.obj.left)) ∧
      (∀ X Y : POp.{u}, IsIso (G.map (L.obj X) Y ≫
        eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y))) ∧
      let V : Op ⟶ Op := bifibrantRightNerveMap q cof
      (∃ U : Op ⟶ Op, IsQuasicategoryLeftAdjoint U V) ∧
      ∀ U : Op ⟶ Op, IsQuasicategoryLeftAdjoint U V → IsLocalizationEndofunctor U := by
  intro E smash tensor Op
  refine ⟨quasicategory_bifibrantNerve hSimp, ?_⟩
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have : HasFiniteColimits POp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} POp.{u}
  have cof : ∀ X : POp.{u}, IsCofibrant X := fun X ↦
    (isCofibrant_iff X).2 ((hC _).2 (cofibrations_initial const_mem_inertEdges X))
  let L := pointedRightFunctor.{u}
  let := isLeftAdjoint_preoperadRightFunctor FinitePointed.smashFunctor action_smashFunctor E
  let adj₀ := Adjunction.ofIsLeftAdjoint L
  let s := MarkedOver.rightStrength L E.obj.left (fun _ ↦ Iso.refl _)
    (fun f ↦ by
      change 𝟙 _ ≫ (f.hom.left ⊗ₘ 𝟙 E.obj.left) = (f.hom.left ▷ E.obj.left) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, tensorHom_id])
  let G := s.enrichedRight adj₀
  let adj := s.enrichedAdjunction adj₀
  have q : IsQuillenAdjunction adj :=
    isQuillenAdjunction_preoperadRightFunctor FinitePointed.smashFunctor action_smashFunctor
      hC hW E adj
  have hcomp := s.comparison_isIso adj₀
  refine ⟨cof, L, G, adj, q,
    ⟨fun X ↦ Iso.refl _, fun _ _ f ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    hcomp, exists_leftAdjoint_bifibrantRightNerveMap q cof hSimp hcomp, fun U hU ↦ ?_⟩
  let η := pointedUnitNatTrans.{u}
  let p : 𝟙_ MarkedSSet.{u} ⟶ E.obj.left := unitToFlatZero ≫ (pointIncl 1).hom.left
  have hp : ∀ X : POp.{u}, (η.app X).hom.left ≫ (Iso.refl (L.obj X).obj.left).inv =
      (ρ_ X.obj.left).inv ≫ (X.obj.left ◁ p) := by
    intro X
    apply MarkedSSet.hom_ext
    change (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ≫
      (𝟙 X.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom)) ≫ 𝟙 _ =
      (ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ (unitToFlatZero.hom ≫ (pointIncl 1).hom.left.hom))
    rw [Category.comp_id, id_tensorHom, Category.assoc, whiskerLeft_comp]
  have hcompat : ∀ (X : POp.{u}) (K : SSet.{u}),
      ((MarkedOver.tensor inertEdges).map (η.app X)).app K ≫ (s.e X K).hom =
        η.app (((MarkedOver.tensor inertEdges).obj X).obj K) :=
    MarkedOver.rightStrength_unit L E.obj.left (fun _ ↦ Iso.refl _) _ η p hp
  let m := s.mate adj₀ η
  have hm_unit : ∀ X : POp.{u}, adj.unit.app X ≫ m.app (L.obj X) = η.app X := by
    intro X
    rw [s.unit_app adj₀]
    exact s.unit_comp_mate adj₀ η X
  have hm_enr : ∀ X Y : POp.{u}, G.map X Y ≫ eHomWhiskerLeft SSet.{u} (G.obj X) (m.app Y) =
      eHomWhiskerRight SSet.{u} (m.app X) Y :=
    s.mate_enriched adj₀ η hcompat
  obtain ⟨h2317L, h2317R⟩ := simplicialGeometricWeakEquivalences_precomp_pointedUnit.{u}
  have hL : ∀ X : POp.{u}, IsFibrant X → WeakEquivalence (L.map (η.app X)) := by
    intro X _
    -- Identify `L.map (η.app X)` with `𝟙 X ⊗ pointedLeftIncl 1` up to isomorphisms.
    have hfac : L.map (η.app X) =
        L.map (smashRightUnitIso X).inv ≫
          (smashAssocIso X (pointPreoperad 1) E).hom ≫
          preoperadProductMap FinitePointed.smashFunctor
            (fun f g hf hg ↦ isInert_map_of_smash _ (fun _ _ ↦ rfl) action_smashFunctor f g hf hg)
            (𝟙 X) (pointedLeftIncl 1) ≫
          (smashAssocIso X E E).inv := by
      apply MarkedOver.hom_ext
      change (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ≫
          (𝟙 X.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom)) ⊗ₘ 𝟙 E.obj.left.obj =
        (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ⊗ₘ 𝟙 E.obj.left.obj) ≫
          (α_ _ _ _).hom ≫
          (𝟙 X.obj.left.obj ⊗ₘ ((pointIncl 1).hom.left.hom ⊗ₘ 𝟙 E.obj.left.obj)) ≫
          (α_ _ _ _).inv
      have hsplit : (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ≫
          (𝟙 X.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom)) ⊗ₘ 𝟙 E.obj.left.obj =
        (((ρ_ X.obj.left.obj).inv ≫ (X.obj.left.obj ◁ unitToFlatZero.hom)) ⊗ₘ 𝟙 E.obj.left.obj) ≫
          ((𝟙 X.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom) ⊗ₘ 𝟙 E.obj.left.obj) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      rw [hsplit]
      apply congrArg (_ ≫ ·)
      rw [← Category.assoc ((α_ _ _ _).hom), ← associator_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hW1 : WeakEquivalence (preoperadProductMap FinitePointed.smashFunctor
        (fun f g hf hg ↦ isInert_map_of_smash _ (fun _ _ ↦ rfl) action_smashFunctor f g hf hg)
        (𝟙 X) (pointedLeftIncl 1)) :=
      (hW _).2 (simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_right
        FinitePointed.smashFunctor action_smashFunctor (pointedLeftIncl 1) X h2317L)
    rw [hfac]
    have h1 : weakEquivalences POp.{u} (L.map (smashRightUnitIso X).inv) :=
      MorphismProperty.of_isIso _ _
    have h2 : weakEquivalences POp.{u} (smashAssocIso X (pointPreoperad 1) E).hom :=
      MorphismProperty.of_isIso _ _
    have h3 : weakEquivalences POp.{u} (smashAssocIso X E E).inv :=
      MorphismProperty.of_isIso _ _
    exact (weakEquivalence_iff _).2 (MorphismProperty.comp_mem _ _ _ h1
      (MorphismProperty.comp_mem _ _ _ h2
        (MorphismProperty.comp_mem _ _ _ ((weakEquivalence_iff _).1 hW1) h3)))
  have hR : ∀ X : POp.{u}, IsFibrant X → WeakEquivalence (η.app (L.obj X)) := by
    intro X _
    -- Identify `η.app (L.obj X)` with `𝟙 X ⊗ pointedRightIncl 1` up to isomorphisms.
    have hfac : η.app (L.obj X) =
        (smashRightUnitIso (L.obj X)).inv ≫
          (smashAssocIso X E (pointPreoperad 1)).hom ≫
          preoperadProductMap FinitePointed.smashFunctor
            (fun f g hf hg ↦ isInert_map_of_smash _ (fun _ _ ↦ rfl) action_smashFunctor f g hf hg)
            (𝟙 X) (pointedRightIncl 1) ≫
          (smashAssocIso X E E).inv := by
      apply MarkedOver.hom_ext
      change ((ρ_ (X.obj.left.obj ⊗ E.obj.left.obj)).inv ≫
          ((X.obj.left.obj ⊗ E.obj.left.obj) ◁ unitToFlatZero.hom)) ≫
          (𝟙 (X.obj.left.obj ⊗ E.obj.left.obj) ⊗ₘ (pointIncl 1).hom.left.hom) =
        ((ρ_ (X.obj.left.obj ⊗ E.obj.left.obj)).inv ≫
          ((X.obj.left.obj ⊗ E.obj.left.obj) ◁ unitToFlatZero.hom)) ≫
          (α_ _ _ _).hom ≫
          (𝟙 X.obj.left.obj ⊗ₘ (𝟙 E.obj.left.obj ⊗ₘ (pointIncl 1).hom.left.hom)) ≫
          (α_ _ _ _).inv
      congr 1
    have hW1 : WeakEquivalence (preoperadProductMap FinitePointed.smashFunctor
        (fun f g hf hg ↦ isInert_map_of_smash _ (fun _ _ ↦ rfl) action_smashFunctor f g hf hg)
        (𝟙 X) (pointedRightIncl 1)) :=
      (hW _).2 (simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_right
        FinitePointed.smashFunctor action_smashFunctor (pointedRightIncl 1) X h2317R)
    rw [hfac]
    have h1 : weakEquivalences POp.{u} (smashRightUnitIso (L.obj X)).inv :=
      MorphismProperty.of_isIso _ _
    have h2 : weakEquivalences POp.{u} (smashAssocIso X E (pointPreoperad 1)).hom :=
      MorphismProperty.of_isIso _ _
    have h3 : weakEquivalences POp.{u} (smashAssocIso X E E).inv :=
      MorphismProperty.of_isIso _ _
    exact (weakEquivalence_iff _).2 (MorphismProperty.comp_mem _ _ _ h1
      (MorphismProperty.comp_mem _ _ _ h2
        (MorphismProperty.comp_mem _ _ _ ((weakEquivalence_iff _).1 hW1) h3)))
  exact isLocalizationEndofunctor_bifibrantLeftAdjoint q cof hSimp η m hm_unit hm_enr hL hR hU

end

end HigherAlgebra.Operad
