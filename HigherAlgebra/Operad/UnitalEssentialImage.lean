module

public import HigherAlgebra.Operad.PointedSmashEquivalence
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.SplitUnit
import HigherAlgebra.ModelCategory.BifibrantNerve
import HigherAlgebra.ModelCategory.DerivedImage
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.InitialObjects
import HigherAlgebra.Pointed.FinalCylinder
import HigherAlgebra.Pointed.InitialFinal
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.LocalizationReflection
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy

/-!
# Unital ∞-operads and the essential image of the `𝔼₀` localization

This file proves Higher Algebra, Proposition 2.3.1.9: an ∞-operad `p : X ⟶ N(Fin∗)` is unital if
and only if its naturally marked preoperad lies in the essential image of the localization
endofunctor `U` induced by the smash product `(-) ⊗ 𝔼₀♮`
(`unital_iff_essentialImage_pointedLocalization`).

Both directions pass through the natural inclusion `j₁ : A ⟶ A ⊗ (Δ¹)♭` at vertex `1` and the
weak equivalence `k : A ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮` from `PointedSmashEquivalence`:
* (`⇒`) If `p` is unital, then `X` is pointed (`isPointed_iff_isUnital`), so its identity admits a
  cylinder from a constant final vertex (`FinalCylinder`). This gives a strict retraction
  `H : Z ⊗ (Δ¹)♭ ⟶ Z` of `j₁`, which extends along the trivial cofibration `k.app Z` to a
  retraction `L Z ⟶ Z` of `Z ⟶ L Z`. By adjunction, `Z` becomes a retract of `G Z` in `POp`, hence
  in `Ho(Op)`, which forces membership in the essential image of `U` via `SplitUnit`.
* (`⇐`) If `Z` lies in the essential image of `U`, then `DerivedImage` identifies `Z` in the
  ordinary localization of `POp` with `L Y` for some bifibrant `Y`. The canonical retraction
  `smashPointedRetraction` on `L Y ≅ Y ⊗ 𝔼₀♮` transports along the weak equivalence `L Y ⟶ Z` to a
  retraction of `j₁.app Z` in the localization, which upgrades to a strict retraction
  `Z ⊗ (Δ¹)♭ ⟶ Z` by right-homotopy extension (`PathObject.RightHomotopy.homotopy_extension`). This
  produces a cylinder on `X` with final lower end, hence `X` is pointed and `p` is unital.
-/

public section

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.MarkedOver
open HigherAlgebra.ModelCategory HigherAlgebra.Pointed HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory (precomp)
open HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsLocalizationEndofunctor IsQuasicategoryLeftAdjoint IsQuillenAdjunction
  IsSimplicialModelCategory MarkedSSet MarkedSSetOver bifibrantRightNerveMap
  bifibrantSimplicialCategory coherentNerveVertexEquiv enrichedUnderlying essentialImageProperty
  nerveEdge nerveProdComparison simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality)
open LeanFormalizations.Quasicategories (IsPointed IsWeaklyContractible
  exists_edge_of_homotopyCategory_hom)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Unitality and pointedness -/

/-- An ∞-operad is unital if every nullary operation space from an empty sum to a color is weakly
contractible. -/
@[expose] def IsUnital {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∀ (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
    p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    IsWeaklyContractible
      (mappingSpaceOver p x y (FinitePointed.allToOne (FinitePointed.obj 0)) : SSet.{u})

/-- An ∞-operad is unital if and only if its underlying quasicategory is pointed (HA 2.3.1.4). -/
theorem isPointed_iff_isUnital {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (h : IsInfinityOperad p) :
    IsPointed X ↔ IsUnital p := by
  obtain ⟨final_iff, s, hs, hfinal⟩ := finalObjectsOfOperad X p h
  constructor
  · rintro ⟨z, hz, hz'⟩ t y ht hy
    obtain ⟨e, src, tgt⟩ := hz'.exists_hom t
    have ht₀ := isZero_final_of_final_to_initial hz ((final_iff t).2 ht) e src tgt
    exact (isInitial_iff_isWeaklyContractible_nullary h.1 h.2.1 ht).mp ht₀.1 y hy
  · intro hu
    refine ⟨s, ?_, hfinal⟩
    exact (isInitial_iff_isWeaklyContractible_nullary h.1 h.2.1 hs).mpr (fun y hy ↦ hu s y hs hy)

/-! ### Comparing any model structure with the same cofibrations and weak equivalences -/

/-- Any model structure on `MarkedOver inertEdges` with the same cofibrations and weak equivalences
as the preoperad model structure has the marked ∞-operads as its fibrant objects. -/
theorem isFibrant_iff_isMarkedOperad_of_modelCategory
    (M : ModelCategory (MarkedOver inertEdges.{u}))
    (hC : letI := M
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : letI := M
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
        ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
          IsInfinityOperad p →
            simplicialGeometricWeakEquivalences (precomp f (naturalPreoperad p)))
    (Z : MarkedOver inertEdges.{u}) :
    (letI := M; IsFibrant Z) ↔ IsMarkedOperad Z := by
  obtain ⟨M₀, hC₀, hW₀, -, -, -, hF₀, -⟩ := exists_modelCategory.{u}
  have hTC : ∀ ⦃A B : MarkedOver inertEdges.{u}⦄ (g : A ⟶ B),
      (let := M; Cofibration g ∧ WeakEquivalence g) ↔
      (let := M₀; Cofibration g ∧ WeakEquivalence g) := by
    intro A B g
    exact and_congr
      (by rw [hC]; let := M₀; rw [cofibration_iff, hC₀]; rfl)
      (by rw [hW, hW₀]
          exact (forall_isMarkedOperad_iff
            (P := fun Z ↦ simplicialGeometricWeakEquivalences (precomp g Z))).symm)
  have hFib : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y),
      (let := M; Fibration f) ↔ (let := M₀; Fibration f) := by
    intro X Y f
    have h1 : (let := M; Fibration f) ↔
        ∀ ⦃A B : MarkedOver inertEdges.{u}⦄ (g : A ⟶ B),
          (let := M; Cofibration g ∧ WeakEquivalence g) → HasLiftingProperty g f := by
      let := M
      rw [fibration_iff, ← trivialCofibrations_rlp]
      exact ⟨fun h A B g hg ↦ h g ((mem_trivialCofibrations_iff g).2 hg),
        fun h A B g hg ↦ h g ((mem_trivialCofibrations_iff g).1 hg)⟩
    have h2 : (let := M₀; Fibration f) ↔
        ∀ ⦃A B : MarkedOver inertEdges.{u}⦄ (g : A ⟶ B),
          (let := M₀; Cofibration g ∧ WeakEquivalence g) → HasLiftingProperty g f := by
      let := M₀
      rw [fibration_iff, ← trivialCofibrations_rlp]
      exact ⟨fun h A B g hg ↦ h g ((mem_trivialCofibrations_iff g).2 hg),
        fun h A B g hg ↦ h g ((mem_trivialCofibrations_iff g).1 hg)⟩
    rw [h1, h2]
    exact ⟨fun h A B g hg ↦ h g ((hTC g).2 hg), fun h A B g hg ↦ h g ((hTC g).1 hg)⟩
  have h1 : (let := M; IsFibrant Z) ↔ (let := M₀; IsFibrant Z) := by
    change (let := M; Fibration (terminal.from Z)) ↔ (let := M₀; Fibration (terminal.from Z))
    exact hFib (terminal.from Z)
  exact h1.trans (hF₀ Z)

/-! ### Homotopy-category retraction and right-homotopy extension lemmas -/

/-- If `U` is a localization endofunctor with right adjoint `V`, then any object that is a retract
of `V x` in the homotopy category belongs to the essential image of `U`. -/
theorem retract_of_rightAdjoint_mem_essentialImage {C : SSet.{u}} [C.Quasicategory]
    {U V : C ⟶ C} (hUV : IsQuasicategoryLeftAdjoint U V) (hLoc : IsLocalizationEndofunctor U)
    {x : C _⦋0⦌} (s : mk x ⟶ mk (V.app (op ⦋0⦌) x)) (r : mk (V.app (op ⦋0⦌) x) ⟶ mk x)
    (hsr : s ≫ r = 𝟙 (mk x)) :
    essentialImageProperty U (mk x) := by
  obtain ⟨α, hα⟩ := exists_unit_of_isLocalizationEndofunctor hLoc
  obtain ⟨η, hη⟩ := (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    U V).1 hUV
  obtain ⟨ε, -, hε⟩ := HigherToposTheory.SliceClassification.exists_counit η hη
  let αx : Edge x (U.app (op ⦋0⦌) x) := homEdge α x
  let αUx : Edge (U.app (op ⦋0⦌) x) (U.app (op ⦋0⦌) (U.app (op ⦋0⦌) x)) :=
    homEdge α (U.app (op ⦋0⦌) x)
  -- `U` sends `αx` to an isomorphism, because `αx` and `αUx` satisfy naturality into `U(U x)`.
  have hU_mem (z : C _⦋0⦌) : essentialImageProperty U (mk (U.app (op ⦋0⦌) z)) :=
    ⟨mk z, ⟨Iso.refl _⟩⟩
  have hαUx_iso : IsIso (homMk αUx) :=
    HigherToposTheory.IsLocalizationMorphism.isIso_homMk_of_mem (hα (U.app (op ⦋0⦌) x)) (hU_mem x)
  have hnat_α : homMk αx ≫ homMk αUx = homMk αx ≫ (mapHomotopyCategory U).map (homMk αx) := by
    have hn := homEdge_naturality α αx
    rw [← SSet.mapHomotopyCategory_map_homMk U αx] at hn
    exact hn
  have hUα_eq : (mapHomotopyCategory U).map (homMk αx) = homMk αUx :=
    (HigherToposTheory.IsLocalizationMorphism.bijective_homMk_comp (hα x)
      (hU_mem (U.app (op ⦋0⦌) x))).1 hnat_α.symm
  have hUα_iso : IsIso ((mapHomotopyCategory U).map (homMk αx)) := hUα_eq.symm ▸ hαUx_iso
  let uIso : mk (U.app (op ⦋0⦌) x) ≅ mk (U.app (op ⦋0⦌) (U.app (op ⦋0⦌) x)) :=
    @asIso _ _ _ _ ((mapHomotopyCategory U).map (homMk αx)) hUα_iso
  -- Factor `s : x ⟶ V x` through `αx : x ⟶ U x` using the counit bijection `hε`.
  let φ : mk (U.app (op ⦋0⦌) x) ⟶ mk x :=
    (mapHomotopyCategory U).map s ≫ homMk (homEdge ε x)
  obtain ⟨t, ht⟩ := (hε (U.app (op ⦋0⦌) x) x).2 (uIso.inv ≫ φ)
  have ht' : (mapHomotopyCategory U).map t ≫ homMk (homEdge ε x) = uIso.inv ≫ φ := ht
  have hαt : homMk αx ≫ t = s := by
    apply (hε x x).1
    have hstep1 : ((mapHomotopyCategory U).map (homMk αx) ≫ (mapHomotopyCategory U).map t) ≫
        homMk (homEdge ε x) =
        uIso.hom ≫ (mapHomotopyCategory U).map t ≫ homMk (homEdge ε x) :=
      Category.assoc _ _ _
    exact ((congrArg (· ≫ homMk (homEdge ε x)) ((mapHomotopyCategory U).map_comp (homMk αx) t)).trans
      hstep1).trans ((congrArg (uIso.hom ≫ ·) ht').trans (Iso.hom_inv_id_assoc uIso φ))
  -- Hence `t ≫ r` is a retraction of `αx` in `Ho(C)`.
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom (t ≫ r)
  refine (mem_iff_exists_localization_retraction (hα x)).2 ⟨β, nonempty_compStruct_iff.2 ?_⟩
  have hgoal : homMk αx ≫ homMk β = homMk (Edge.id x) :=
    ((congrArg (homMk αx ≫ ·) hβ).trans
      ((Category.assoc (homMk αx) t r).symm.trans
        ((congrArg (· ≫ r) hαt).trans hsr))).trans (SSet.HomotopyCategory.homMk_id (x := x)).symm
  exact hgoal

/-- In a model category, if a cofibration `j : A ⟶ B` between cofibrant objects with `A` fibrant
admits a retraction in the ordinary localization, then it admits a strict retraction in `C`. -/
theorem exists_strict_retraction_of_localization_retraction {C : Type*} [Category* C]
    [ModelCategory C] {A B : C} [IsCofibrant A] [IsFibrant A] [IsCofibrant B]
    (j : A ⟶ B) [Cofibration j]
    (r : (weakEquivalences C).Q.obj B ⟶ (weakEquivalences C).Q.obj A)
    (hr : (weakEquivalences C).Q.map j ≫ r = 𝟙 _) :
    ∃ H : B ⟶ A, j ≫ H = 𝟙 A := by
  let Q := (weakEquivalences C).Q
  obtain ⟨H₀, hH₀⟩ := map_surjective_of_isLocalization Q B A r
  have hQeq : Q.map (j ≫ H₀) = Q.map (𝟙 A) := by
    rw [Q.map_comp, hH₀, hr, Q.map_id]
  -- Compare `j ≫ H₀` and `𝟙 A` in `BifibrantObject.HoCat C` to obtain `RightHomotopyRel`.
  let A_bf : BifibrantObject C := ⟨A, ‹IsCofibrant A›, ‹IsFibrant A›⟩
  let f_bf : A_bf ⟶ A_bf := ObjectProperty.homMk (j ≫ H₀)
  let g_bf : A_bf ⟶ A_bf := ObjectProperty.homMk (𝟙 A)
  let L_bf : BifibrantObject C ⥤ (weakEquivalences C).Localization := BifibrantObject.ι ⋙ Q
  have hL_eq : L_bf.map f_bf = L_bf.map g_bf := hQeq
  let e_loc := Localization.uniq BifibrantObject.toHoCat L_bf
    (weakEquivalences (BifibrantObject C))
  have hHo_eq : BifibrantObject.toHoCat.map f_bf = BifibrantObject.toHoCat.map g_bf := by
    have hcomp : (BifibrantObject.toHoCat ⋙ e_loc.functor).map f_bf =
        (BifibrantObject.toHoCat ⋙ e_loc.functor).map g_bf := by
      have hi := Localization.compUniqFunctor BifibrantObject.toHoCat L_bf
        (weakEquivalences (BifibrantObject C))
      rw [← cancel_mono (hi.hom.app A_bf), hi.hom.naturality, hi.hom.naturality, hL_eq]
    exact e_loc.functor.map_injective hcomp
  have hR : RightHomotopyRel (j ≫ H₀) (𝟙 A) :=
    (BifibrantObject.homRel_iff_rightHomotopyRel).1
      ((BifibrantObject.toHoCat_map_eq_iff f_bf g_bf).1 hHo_eq)
  obtain ⟨P, ⟨hP⟩⟩ := hR
  obtain ⟨P', hP'_good, ⟨h'⟩⟩ := hP.exists_good_pathObject
  have sq : CommSq h'.h j P'.p₀ H₀ := ⟨h'.h₀⟩
  have : sq.HasLift := inferInstance
  exact ⟨sq.lift ≫ P'.p₁, by rw [sq.fac_left_assoc, h'.h₁]⟩

/-! ### Main theorem: Higher Algebra, Proposition 2.3.1.9 -/

/-- **Higher Algebra, Proposition 2.3.1.9**: An ∞-operad is unital if and only if its naturally
marked ∞-preoperad lies in the essential image of the `𝔼₀` localization endofunctor `U`. -/
theorem unital_iff_essentialImage_pointedLocalization
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))
    (action : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let pair {m n : ℕ} (x : ULift.{u} (Fin m)) (y : ULift.{u} (Fin n)) :
          ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (x.down, y.down)⟩
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a)))
    (M : ModelCategory (MarkedOver inertEdges.{u}))
    (hC : letI := M
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : letI := M
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
        ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
          IsInfinityOperad p →
            simplicialGeometricWeakEquivalences (precomp f (naturalPreoperad p)))
    (hSM : letI := M; IsSimplicialModelCategory.{u} (MarkedOver inertEdges.{u}))
    (hOp_qc : letI := M
      (simplicialNerveFunctor.obj
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedOver inertEdges.{u}))).Quasicategory)
    (cof : letI := M; ∀ X : MarkedOver inertEdges.{u}, IsCofibrant X)
    (L : MarkedOver inertEdges.{u} ⥤ MarkedOver inertEdges.{u})
    (G : EnrichedFunctor SSet.{u} (MarkedOver inertEdges.{u}) (MarkedOver inertEdges.{u}))
    (adj : L ⊣ enrichedUnderlying G)
    (q : letI := M; IsQuillenAdjunction adj)
    (he : ∃ e : ∀ X, (L.obj X).obj ≅
        MarkedSSetOver.mk (X.obj.left ⊗ (naturalPreoperad pointedOperadMap.{u}).obj.left)
          ((X.obj.hom.hom ⊗ₘ (naturalPreoperad pointedOperadMap.{u}).obj.hom.hom) ≫
            nerveProdComparison _ _ ≫ nerveMap F),
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y),
        (L.map f).hom.left ≫ (e Y).hom.left =
          (e X).hom.left ≫ (f.hom.left ⊗ₘ 𝟙 (naturalPreoperad pointedOperadMap.{u}).obj.left))
    (hAdj : ∀ X Y : MarkedOver inertEdges.{u},
      IsIso (G.map (L.obj X) Y ≫ eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y)))
    (U : letI := M
      simplicialNerveFunctor.obj
          (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedOver inertEdges.{u})) ⟶
        simplicialNerveFunctor.obj
          (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedOver inertEdges.{u})))
    (hUV : letI := M; IsQuasicategoryLeftAdjoint U (bifibrantRightNerveMap q cof))
    (hLoc : letI := M; IsLocalizationEndofunctor U)
    (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
    (hp : IsInfinityOperad p) :
    letI := M
    ∃ b : IsCofibrant (naturalPreoperad p) ∧ IsFibrant (naturalPreoperad p),
      let x := (coherentNerveVertexEquiv
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedOver inertEdges.{u}))).symm
        ⟨⟨naturalPreoperad p, b⟩⟩
      IsUnital p ↔ essentialImageProperty U (mk x) := by
  let := M
  let := hOp_qc
  let Z : MarkedOver inertEdges.{u} := naturalPreoperad p
  have hZ_operad : IsMarkedOperad Z := isMarkedOperad_naturalPreoperad hp
  have hZ_fib : IsFibrant Z := (isFibrant_iff_isMarkedOperad_of_modelCategory M hC hW Z).2 hZ_operad
  have hZ_cof : IsCofibrant Z := cof Z
  let b : IsCofibrant Z ∧ IsFibrant Z := ⟨hZ_cof, hZ_fib⟩
  refine ⟨b, ?_⟩
  let B_cat := bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (MarkedOver inertEdges.{u})
  let x : (simplicialNerveFunctor.obj B_cat) _⦋0⦌ :=
    (coherentNerveVertexEquiv B_cat).symm ⟨⟨Z, b⟩⟩
  let F₁ := smashRight F h action pointedArrowPreoperad.{u}
  let F₂ := smashRight F h action (naturalPreoperad pointedOperadMap.{u})
  let k := smashPointedArrow F h action
  let j₁ := smashPointedOneInclusion F h action
  -- Package `he` as a natural isomorphism `eIso : L ≅ F₂`.
  obtain ⟨e, he_nat⟩ := he
  let eIso : L ≅ F₂ :=
    natIso_smashRight_of_obj_iso F h action (naturalPreoperad pointedOperadMap.{u}) L e he_nat
  let ι : 𝟭 (MarkedOver inertEdges.{u}) ⟶ L := j₁ ≫ k ≫ eIso.inv
  -- Every component `k.app A` is a weak equivalence and a cofibration (trivial cofibration).
  have hk_weq (A : MarkedOver inertEdges.{u}) : WeakEquivalence (k.app A) :=
    (hW (k.app A)).2 fun O _ r hr ↦
      simplicialGeometricWeakEquivalences_precomp_smashPointedArrow F h action A
        (isMarkedOperad_naturalPreoperad hr)
  have hk_cof (A : MarkedOver inertEdges.{u}) : Cofibration (k.app A) :=
    (hC (k.app A)).2 (mono_smashPointedArrow_left F h action A)
  -- Every component `j₁.app A` is a cofibration (`ι₁ : A ⟶ A ⊗ Δ[1]` is a split mono).
  have hj₁_cof (A : MarkedOver inertEdges.{u}) : Cofibration (j₁.app A) :=
    (hC (j₁.app A)).2 (mono_smashPointedOneInclusion_left F h action A)
  let Q := (weakEquivalences (MarkedOver inertEdges.{u})).Q
  constructor
  · -- Direction (⇒): Unital ⟹ essential image of `U`.
    intro hUnital
    have hPointed : IsPointed X := (isPointed_iff_isUnital hp).2 hUnital
    obtain ⟨z, hz_init, hz_fin⟩ := hPointed
    have hz_zero : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0) :=
      ((finalObjectsOfOperad X p hp).1 z).1 hz_fin
    obtain ⟨cyl, hcyl₀, hcyl₁⟩ :=
      (isInitial_iff_exists_constCylinder_of_isFinal hz_fin).1 hz_init
    obtain ⟨H, hH⟩ :=
      exists_retraction_smashPointedOneInclusion_of_constCylinder F h action p hz_zero cyl hcyl₀ hcyl₁
    -- Extend `H : F₁ Z ⟶ Z` along the trivial cofibration `k.app Z : F₁ Z ⟶ F₂ Z`.
    have : Cofibration (k.app Z) := hk_cof Z
    have : WeakEquivalence (k.app Z) := hk_weq Z
    have sq_lift : CommSq H (k.app Z) (terminal.from Z) (terminal.from (F₂.obj Z)) :=
      ⟨terminal.hom_ext _ _⟩
    have : HasLiftingProperty (k.app Z) (terminal.from Z) :=
      (fibrations_llp (C := MarkedOver inertEdges.{u})).ge _
        ((mem_trivialCofibrations_iff _).2 ⟨hk_cof Z, hk_weq Z⟩) _
        ((fibration_iff _).1 ((isFibrant_iff Z).1 hZ_fib))
    have : sq_lift.HasLift := HasLiftingProperty.sq_hasLift sq_lift
    let h₂ : F₂.obj Z ⟶ Z := sq_lift.lift
    have hh₂ : k.app Z ≫ h₂ = H := sq_lift.fac_left
    -- Transport to `β : L Z ⟶ Z` with `ι.app Z ≫ β = 𝟙 Z`, then transpose to `s : Z ⟶ G Z`.
    let β : L.obj Z ⟶ Z := eIso.hom.app Z ≫ h₂
    have hιβ : ι.app Z ≫ β = 𝟙 Z := by
      simp only [ι, β, NatTrans.comp_app, Category.assoc]
      rw [eIso.inv_hom_id_app_assoc, hh₂, hH]; rfl
    let s_mor : Z ⟶ (enrichedUnderlying G).obj Z := adj.homEquiv Z Z β
    let π_mor : (enrichedUnderlying G).obj Z ⟶ Z :=
      ι.app ((enrichedUnderlying G).obj Z) ≫ adj.counit.app Z
    have hsπ : s_mor ≫ π_mor = 𝟙 Z := by
      calc s_mor ≫ π_mor
        _ = (s_mor ≫ ι.app ((enrichedUnderlying G).obj Z)) ≫ adj.counit.app Z := by
            simp only [π_mor, Category.assoc]
        _ = (ι.app Z ≫ L.map s_mor) ≫ adj.counit.app Z := by
            rw [← ι.naturality s_mor]; rfl
        _ = ι.app Z ≫ (L.map s_mor ≫ adj.counit.app Z) := Category.assoc _ _ _
        _ = ι.app Z ≫ β := by
            congr 1
            dsimp only [s_mor]
            rw [adj.homEquiv_unit, CategoryTheory.Functor.map_comp, Category.assoc]
            change L.map (adj.unit.app Z) ≫ (enrichedUnderlying G ⋙ L).map β ≫ adj.counit.app Z = β
            rw [adj.counit.naturality β]
            change L.map (adj.unit.app Z) ≫ adj.counit.app (L.obj Z) ≫ β = β
            exact ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ β) (adj.left_triangle_components Z))).trans (Category.id_comp β)
        _ = 𝟙 Z := hιβ
    -- Pass `s_mor` and `π_mor` into `Op.HomotopyCategory` via `bifibrantNerveToLocalization hSM`.
    let V := bifibrantRightNerveMap q cof
    let Φ := bifibrantNerveToLocalization hSM
    have hΦx : Φ.obj (mk x) = Q.obj Z := by
      rw [bifibrantNerveToLocalization_obj]
      dsimp only [x]
      erw [Equiv.apply_symm_apply]
    have hΦVx : Φ.obj (mk (V.app (op ⦋0⦌) x)) = Q.obj ((enrichedUnderlying G).obj Z) := by
      rw [bifibrantNerveToLocalization_obj]
      have hv := HigherToposTheory.bifibrantRightNerveMap_vertex q cof x
      dsimp only [V]
      rw [hv]
      dsimp only [x]
      erw [Equiv.apply_symm_apply]
    let s_loc : Φ.obj (mk x) ⟶ Φ.obj (mk (V.app (op ⦋0⦌) x)) :=
      (eqToIso hΦx).hom ≫ Q.map s_mor ≫ (eqToIso hΦVx).inv
    let r_loc : Φ.obj (mk (V.app (op ⦋0⦌) x)) ⟶ Φ.obj (mk x) :=
      (eqToIso hΦVx).hom ≫ Q.map π_mor ≫ (eqToIso hΦx).inv
    let s_ho : mk x ⟶ mk (V.app (op ⦋0⦌) x) := Φ.preimage s_loc
    let r_ho : mk (V.app (op ⦋0⦌) x) ⟶ mk x := Φ.preimage r_loc
    have hsr : s_ho ≫ r_ho = 𝟙 (mk x) := by
      apply Φ.map_injective
      rw [Φ.map_comp, Φ.map_preimage, Φ.map_preimage, Φ.map_id]
      simp only [s_loc, r_loc, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (Q.map s_mor), ← Q.map_comp, hsπ, Q.map_id, Category.id_comp,
        Iso.hom_inv_id]
    exact retract_of_rightAdjoint_mem_essentialImage hUV hLoc s_ho r_ho hsr
  · -- Direction (⇐): Essential image of `U` ⟹ unital.
    intro hEss
    -- By `DerivedImage`, `Q.obj Z ≅ Q.obj (L Y)` for some bifibrant `Y`.
    obtain ⟨Y, ⟨iso⟩⟩ :=
      (essentialImage_bifibrantLeftAdjoint_iff q cof hSM hAdj U hUV x).1 hEss
    dsimp only [x] at iso
    erw [Equiv.apply_symm_apply] at iso
    let Y₀ : MarkedOver inertEdges.{u} := Y.down.obj
    have hLY_cof : IsCofibrant (L.obj Y₀) := cof (L.obj Y₀)
    -- Lift `iso.inv : Q.obj (L Y₀) ⟶ Q.obj Z` to a weak equivalence `f : L Y₀ ⟶ Z`.
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Q (L.obj Y₀) Z iso.inv
    have hQf_iso : IsIso (Q.map f) := hf.symm ▸ inferInstanceAs (IsIso iso.inv)
    have hf_weq : WeakEquivalence f :=
      HigherToposTheory.EnrichedModel.weakEquivalence_of_isIso_modelLocalizationMap Q f
    -- Show `F₁.map f` is a weak equivalence via `L.map f`, `eIso`, and `k`.
    have hLf_weq : WeakEquivalence (L.map f) :=
      q.map_weakEquivalence_of_cofibrant f
    have hF₂f_weq : WeakEquivalence (F₂.map f) := by
      have hcomm : F₂.map f = eIso.inv.app (L.obj Y₀) ≫ L.map f ≫ eIso.hom.app Z := by
        rw [eIso.hom.naturality f, eIso.inv_hom_id_app_assoc]
      rw [hcomm]
      exact (weakEquivalence_iff _).2 <|
        (weakEquivalences _).comp_mem _ _ (MorphismProperty.of_isIso _ _)
          ((weakEquivalences _).comp_mem _ _ ((weakEquivalence_iff _).1 hLf_weq)
            (MorphismProperty.of_isIso _ _))
    have hF₁f_weq : WeakEquivalence (F₁.map f) := by
      have hcomm : F₁.map f ≫ k.app Z = k.app (L.obj Y₀) ≫ F₂.map f := k.naturality f
      have hcomp : weakEquivalences (MarkedOver inertEdges.{u}) (F₁.map f ≫ k.app Z) := by
        rw [hcomm]
        exact (weakEquivalences _).comp_mem _ _
          ((weakEquivalence_iff _).1 (hk_weq (L.obj Y₀)))
          ((weakEquivalence_iff _).1 hF₂f_weq)
      exact (weakEquivalence_iff _).2 <|
        (weakEquivalences _).of_postcomp (F₁.map f) (k.app Z)
          ((weakEquivalence_iff _).1 (hk_weq Z)) hcomp
    have hQF₁f_iso : IsIso (Q.map (F₁.map f)) :=
      Localization.inverts Q (weakEquivalences _) (F₁.map f) ((weakEquivalence_iff _).1 hF₁f_weq)
    -- Transport the strict retraction `smashPointedRetraction Y₀ : F₁ (F₂ Y₀) ⟶ F₂ Y₀` to `L Y₀`.
    let μ' : F₁.obj (L.obj Y₀) ⟶ L.obj Y₀ :=
      F₁.map (eIso.hom.app Y₀) ≫ smashPointedRetraction F h action Y₀ ≫ eIso.inv.app Y₀
    have hμ' : j₁.app (L.obj Y₀) ≫ μ' = 𝟙 (L.obj Y₀) := by
      dsimp only [μ']
      let j₁F₂ : F₂.obj Y₀ ⟶ F₁.obj (F₂.obj Y₀) := j₁.app (F₂.obj Y₀)
      have hnat_e : j₁.app (L.obj Y₀) ≫ F₁.map (eIso.hom.app Y₀) = eIso.hom.app Y₀ ≫ j₁F₂ :=
        (j₁.naturality (eIso.hom.app Y₀)).symm
      have hret : j₁F₂ ≫ smashPointedRetraction F h action Y₀ = 𝟙 (F₂.obj Y₀) :=
        smashPointedOneInclusion_comp_retraction F h action Y₀
      calc j₁.app (L.obj Y₀) ≫ F₁.map (eIso.hom.app Y₀) ≫
            smashPointedRetraction F h action Y₀ ≫ eIso.inv.app Y₀
        _ = (j₁.app (L.obj Y₀) ≫ F₁.map (eIso.hom.app Y₀)) ≫
            smashPointedRetraction F h action Y₀ ≫ eIso.inv.app Y₀ :=
            (Category.assoc _ _ _).symm
        _ = (eIso.hom.app Y₀ ≫ j₁F₂) ≫
            smashPointedRetraction F h action Y₀ ≫ eIso.inv.app Y₀ :=
            congrArg (· ≫ _) hnat_e
        _ = eIso.hom.app Y₀ ≫ (j₁F₂ ≫ smashPointedRetraction F h action Y₀) ≫
            eIso.inv.app Y₀ :=
            (Category.assoc _ _ _).trans (congrArg (eIso.hom.app Y₀ ≫ ·) (Category.assoc _ _ _).symm)
        _ = eIso.hom.app Y₀ ≫ 𝟙 (F₂.obj Y₀) ≫ eIso.inv.app Y₀ :=
            congrArg (eIso.hom.app Y₀ ≫ · ≫ eIso.inv.app Y₀) hret
        _ = eIso.hom.app Y₀ ≫ eIso.inv.app Y₀ := by rw [Category.id_comp]
        _ = 𝟙 (L.obj Y₀) := eIso.hom_inv_id_app Y₀
    -- Build a retraction of `Q.map (j₁.app Z)` in `(weakEquivalences POp).Localization`.
    let j₁Z : Z ⟶ F₁.obj Z := j₁.app Z
    let r_loc : Q.obj (F₁.obj Z) ⟶ Q.obj Z :=
      (asIso (Q.map (F₁.map f))).inv ≫ Q.map μ' ≫ Q.map f
    have hr_loc : Q.map j₁Z ≫ r_loc = 𝟙 (Q.obj Z) := by
      have hnat : Q.map f ≫ Q.map j₁Z = Q.map (j₁.app (L.obj Y₀)) ≫ Q.map (F₁.map f) := by
        change Q.map ((𝟭 _).map f) ≫ Q.map (j₁.app Z) = _
        rw [← Q.map_comp, ← Q.map_comp, j₁.naturality f]
      apply (cancel_epi (Q.map f)).1
      rw [← Category.assoc, hnat, Category.assoc]
      dsimp only [r_loc]
      rw [← Category.assoc (Q.map (F₁.map f)),
        show Q.map (F₁.map f) ≫ (asIso (Q.map (F₁.map f))).inv = 𝟙 _ from
          (asIso (Q.map (F₁.map f))).hom_inv_id,
        Category.id_comp, ← Category.assoc, ← Q.map_comp, hμ', Q.map_id (L.obj Y₀),
        Category.id_comp, Category.comp_id]
    -- Upgrade `r_loc` to a strict retraction `H : F₁ Z ⟶ Z` of `j₁Z`.
    have : IsCofibrant (F₁.obj Z) := cof (F₁.obj Z)
    have : Cofibration j₁Z := hj₁_cof Z
    obtain ⟨H, hH⟩ := exists_strict_retraction_of_localization_retraction j₁Z r_loc hr_loc
    -- Extract a cylinder `X ⊗ Δ¹ ⟶ X` with final lower end, hence `X` is pointed and `p` is unital.
    obtain ⟨cyl, hcyl₁, hcyl₀⟩ :=
      exists_zeroCylinder_of_retraction_smashPointedOneInclusion F h action p H hH
    obtain ⟨final_iff, s, -, -⟩ := finalObjectsOfOperad X p hp
    have hPointed : IsPointed X :=
      (isPointed_iff_exists_finalCylinder s).2 ⟨cyl, hcyl₁, fun y ↦ (final_iff _).2 (hcyl₀ y)⟩
    exact (isPointed_iff_isUnital hp).1 hPointed

end HigherAlgebra.Operad
