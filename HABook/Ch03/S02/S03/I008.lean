module

public import HASpec.Ch03.S02.S03.I008
import HABook.Ch03.S02.S02.I009
import HigherAlgebra.Limits.ProductDiagrams
import all HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter2.InitialSectionEvaluation
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import all HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherAlgebra.Operad.DiagramOperad
import HigherAlgebra.Operad.BaseChange
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all HigherToposTheory.Chapter1.MappingSpaces
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open FinitePointed (ρ)
open scoped Simplicial

universe u

namespace HABook
noncomputable section

private def zeroMap (M N : FinitePointed.{u}) : M ⟶ N :=
  ⟨fun _ ↦ none, rfl⟩

private abbrev AtMostOneInput : MorphismProperty FinitePointed.{u} := fun M N f ↦
  ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
    f.toFun x = some i → f.toFun y = some i → x = y

private theorem atMostOneInput_of_factorization {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : ∃ (_ : AtMostOneInput.IsMultiplicative)
      (r' : O ⟶ nerve (WideSubcategory AtMostOneInput)),
      r' ≫ nerveMap (wideSubcategoryInclusion AtMostOneInput) = r)
    {X Y : O _⦋0⦌} (a : Edge X Y) {M N : FinitePointed.{u}} {f : M ⟶ N}
    (ha : EdgeOver r a f) : AtMostOneInput f := by
  obtain ⟨_, r', rfl⟩ := hr
  let A := ComposableArrows.arrowEquiv (r'.app (op ⦋1⦌) a.edge)
  have hg : ComposableArrows.mk₁ A.hom = r'.app (op ⦋1⦌) a.edge :=
    Equiv.symm_apply_apply ComposableArrows.arrowEquiv _
  have w := congrArg ((nerveMap (wideSubcategoryInclusion AtMostOneInput)).app (op ⦋1⦌))
    hg
  have hArrow : Arrow.mk A.hom.hom = Arrow.mk f :=
    congrArg ComposableArrows.arrowEquiv (w.trans ha)
  exact (congrArg (fun B : Arrow FinitePointed.{u} ↦ AtMostOneInput B.hom) hArrow).mp A.hom.property

private theorem projection_eq_unary_or_zero {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : AtMostOneInput f) (j : ULift.{u} (Fin N.arity)) :
    (∃ i, f ≫ ρ N j = ρ M i) ∨
      f ≫ ρ N j = zeroMap M (FinitePointed.obj 0) ≫ zeroMap _ (FinitePointed.obj 1) := by
  classical
  by_cases hpre : ∃ x, f.toFun x = some j
  · obtain ⟨x, hx⟩ := hpre
    cases x with
    | none =>
        have hnone : f.toFun none = none := f.map_point
        rw [hnone] at hx
        cases hx
    | some i =>
        refine Or.inl ⟨i, ?_⟩
        apply Pointed.Hom.ext
        funext y
        change (if f.toFun y = some j then some _ else none) =
          (if y = some i then some _ else none)
        have hy : f.toFun y = some j ↔ y = some i := ⟨fun hy ↦ h j y (some i) hy hx,
          fun hy ↦ hy ▸ hx⟩
        simp only [hy]
  · refine Or.inr ?_
    apply Pointed.Hom.ext
    funext y
    change (if f.toFun y = some j then some _ else none) = none
    have hy : f.toFun y ≠ some j := fun h ↦ hpre ⟨y, h⟩
    simp [hy]

private theorem zeroMap_to_zero_isInert (M : FinitePointed.{u}) :
    FinitePointed.IsInert (zeroMap M (FinitePointed.obj 0)) :=
  fun i ↦ Fin.elim0 i.down

-- Factor an edge in the operad using the specified first coCartesian edge over Fin_*.
private theorem factorEdge {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {X Y Z : O _⦋0⦌} {b : Edge X Y} {a : Edge X Z}
    {M N R : FinitePointed.{u}} {g : M ⟶ N} {f : N ⟶ R} {k : M ⟶ R}
    (hb : IsCocartesianLift r b g) (ha : EdgeOver r a k) (h : g ≫ f = k) :
    ∃ d : Edge Y Z, EdgeOver r d f ∧ Nonempty (Edge.CompStruct b d a) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g f k).2 h
  exact exists_edge_of_compStruct hb.2 a τ hb.1 ha


private abbrev Admits (K A : SSet.{u}) : Prop :=
  ∀ d : K ⟶ A, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ A,
    simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = d ∧ IsColimitDiagram c

private abbrev Preserves (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)

variable {K O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}

private theorem colimit_iff_inertProjections (hp : IsCocartesianFibration p)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (p ≫ r))
    {N : FinitePointed.{u}} {X : O _⦋0⦌} {Y : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {g : ∀ i, Edge X (Y i)} (hg : IsDirectSum r Y X g)
    {F : ∀ i, strictFiber p X ⟶ strictFiber p (Y i)}
    (hF : ∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p X) :
    IsColimitDiagram c ↔ ∀ i, IsColimitDiagram (c ≫ F i) := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let := quasicategory_strictFiber (p := p)
  let : (∏ᶜ fun i ↦ strictFiber p (Y i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
    (hr.categoricalEquivalences_lift hp hc hg hF) c, isColimitDiagram_pi_iff]
  simp only [Category.assoc, Pi.lift_comp_π]

private theorem reflectsColimitExistence {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) (h : Admits K B) : Admits K A := by
  obtain ⟨g, hg, hg'⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact fun d ↦ exists_colimitDiagram_of_categoricalEquivalence
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg', hg⟩) d h

private theorem admitsFiberColimits (hp : IsCocartesianFibration p)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (p ≫ r))
    (h : ∀ X, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      Admits K (strictFiber p X)) (X : O _⦋0⦌) : Admits K (strictFiber p X) := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let := quasicategory_strictFiber (p := p)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) X)
  obtain ⟨Y, g, -, hg⟩ := hr.1.exists_isDirectSum hN
  choose F H hF using fun i ↦ exists_isEdgeTransport hp (g i)
  let : (∏ᶜ fun i ↦ strictFiber p (Y i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  refine reflectsColimitExistence (hr.categoricalEquivalences_lift hp hc hg
    (fun i ↦ ⟨H i, hF i⟩)) ?_
  intro d
  choose c hbase hcol using fun i ↦ h (Y i) (hg.2 i).1.target (d ≫ Pi.π _ i)
  refine ⟨Pi.lift c, Pi.hom_ext _ _ (fun i ↦ ?_), (isColimitDiagram_pi_iff _).2 (fun i ↦ ?_)⟩
  · simpa only [Category.assoc, Pi.lift_comp_π] using hbase i
  · simpa only [Pi.lift_comp_π] using hcol i

-- The fiber over a nullary object is equivalent to the empty product.
private theorem preservesFromNullary (hp : IsCocartesianFibration p)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (p ≫ r)) (hK : IsWeaklyContractible K)
    {Z : O _⦋0⦌} (hZ : r.app (op ⦋0⦌) Z = ComposableArrows.mk₀ (FinitePointed.obj 0))
    {B : SSet.{u}} [B.Quasicategory] (G : strictFiber p Z ⟶ B)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p Z) : IsColimitDiagram (c ≫ G) := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let := quasicategory_strictFiber (p := p)
  obtain ⟨Y, g, -, hg⟩ := hr.1.exists_isDirectSum hZ
  choose F H hF using fun i ↦ exists_isEdgeTransport hp (g i)
  let : (∏ᶜ fun i ↦ strictFiber p (Y i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  have he := hr.categoricalEquivalences_lift hp hc hg (fun i ↦ ⟨H i, hF i⟩)
  let z := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hz : functionSpaceIsoClass c = functionSpaceIsoClass
      (SSet.const z : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p Z) := by
    apply ((categoricalEquivalences_iff_postcomposition _).1 he _).injective
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass]
    congr 1
    exact Pi.hom_ext _ _ (fun i ↦ Fin.elim0 i.down)
  let y := G.app (op ⦋0⦌) z
  have hconst : IsColimitDiagram (SSet.const y : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ B) := by
    let b : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
    let q := LeanFormalizations.Quasicategories.joinExtensionsProjection b
    have hq : IsLeftFibration q := by
      rw [isLeftFibration_iff_leftFibrations]
      exact LeanFormalizations.Quasicategories.leftFibrations_joinExtensionsProjection b
    let : InnerFibration q := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hq _ i hi⟩
    let : (LeanFormalizations.Quasicategories.joinExtensions b).Quasicategory :=
      quasicategory_of_innerFibration q
    let v := LeanFormalizations.Quasicategories.pointUndercategoryIdentity y
    have hv := LeanFormalizations.Quasicategories.pointUndercategoryIdentity_comp_projection y
    let e : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hproj : (SSet.const v : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ _) ≫ q = SSet.const y := by
      calc
        SSet.const v ≫ q = (e ≫ SSet.const v) ≫ q := by rw [SSet.comp_const]
        _ = SSet.const y := by
          rw [Category.assoc]
          change e ≫ ((SSet.const (LeanFormalizations.Quasicategories.pointUndercategoryIdentity y) :
            (Δ[0] : SSet.{u}) ⟶ _) ≫ LeanFormalizations.Quasicategories.joinExtensionsProjection
              (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)) = _
          rw [hv, SSet.comp_const]
    rw [← hproj]
    exact (isColimitDiagram_iff_comp_of_isLeftFibration q hq hK _).1
      (isColimitDiagram_const_of_isWeaklyContractible hK v)
  have ht := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hz
  apply (isColimitDiagram_iff_of_areHomotopic (ht.comp_right G)).2
  rwa [SSet.const_comp]

private theorem preservesEveryTransport (hp : IsCocartesianFibration p)
    (hr : IsInfinityOperad r) (hc : IsInfinityOperad (p ≫ r)) (hK : IsWeaklyContractible K)
    (hfac : ∃ (_ : AtMostOneInput.IsMultiplicative)
      (r' : O ⟶ nerve (WideSubcategory AtMostOneInput)),
      r' ≫ nerveMap (wideSubcategoryInclusion AtMostOneInput) = r)
    (h : ∀ (X Y : O _⦋0⦌) (a : Edge X Y), EdgeOver r a (𝟙 (FinitePointed.obj 1)) →
      ∀ F H, IsEdgeTransport p a F H → Preserves K F)
    {X Y : O _⦋0⦌} {a : Edge X Y} {F : strictFiber p X ⟶ strictFiber p Y} {H}
    (hF : IsEdgeTransport p a F H) : Preserves K F := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let := quasicategory_strictFiber (p := p)
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) X)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) Y)
  obtain ⟨f, hf⟩ := exists_edgeOver a hM hN
  obtain ⟨X', gX, -, hgX⟩ := hr.1.exists_isDirectSum hM
  obtain ⟨Y', gY, -, hgY⟩ := hr.1.exists_isDirectSum hN
  choose FX HX hX using fun i ↦ exists_isEdgeTransport hp (gX i)
  choose FY HY hY using fun j ↦ exists_isEdgeTransport hp (gY j)
  intro c hd
  have hdX := (colimit_iff_inertProjections hp hr hc hgX
    (fun i ↦ ⟨HX i, hX i⟩) c).1 hd
  refine (colimit_iff_inertProjections hp hr hc hgY
    (fun j ↦ ⟨HY j, hY j⟩) (c ≫ F)).2 (fun j ↦ ?_)
  obtain ⟨b, ⟨τ⟩⟩ := exists_compStruct a (gY j)
  obtain ⟨HB, hB⟩ := hF.exists_comp τ (hY j)
  have hb := hf.comp τ (hgY.2 j).1
  rw [Category.assoc]
  rcases projection_eq_unary_or_zero (atMostOneInput_of_factorization hfac a hf) j with
    ⟨i, hi⟩ | hj
  · have he : ρ M i ≫ 𝟙 (FinitePointed.obj 1) = f ≫ ρ N j :=
      (Category.comp_id _).trans hi.symm
    obtain ⟨d, hd, ⟨σ⟩⟩ := factorEdge (hgX.2 i) hb he
    obtain ⟨D, HD, hD⟩ := exists_isEdgeTransport hp d
    obtain ⟨_, hBD⟩ := (hX i).exists_comp σ hD
    exact (isColimitDiagram_iff_of_areHomotopic ((hBD.areHomotopic hp hB).comp_left c)).1
      (by rw [← Category.assoc]; exact h _ _ d hd D HD hD _ (hdX i))
  · obtain ⟨Z, g, hg⟩ := hr.1 M _ (zeroMap M (FinitePointed.obj 0))
      (zeroMap_to_zero_isInert M) X hM
    obtain ⟨d, -, ⟨σ⟩⟩ := factorEdge hg hb hj.symm
    obtain ⟨A, HA, hA⟩ := exists_isEdgeTransport hp g
    obtain ⟨D, HD, hD⟩ := exists_isEdgeTransport hp d
    obtain ⟨_, hAD⟩ := hA.exists_comp σ hD
    exact (isColimitDiagram_iff_of_areHomotopic ((hAD.areHomotopic hp hB).comp_left c)).1
      (by rw [← Category.assoc]; exact preservesFromNullary hp hr hc hK hg.1.target D (c ≫ A))


open RelativeColimitEdgeTransport
open CartesianMonoidalCategory (fst lift snd)
open LeanFormalizations.Quasicategories
  (ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)

-- Identify HTT's transport by coCartesian sections with the vertex-fiber
-- cylinder used in the statement of HA 3.2.3.8.
omit [C.Quasicategory] in
private theorem transportCylinder {e : (Δ[1] : SSet.{u}) ⟶ O}
    (hp : IsCocartesianFibration p)
    {X Y : O _⦋0⦌} (a : Edge X Y) (ha : SSet.yonedaEquiv.symm a.edge = e)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const X)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const Y)
    (t : Transport p e (𝟙 (endpointFiber p e 1))) :
    ∃ H, IsEdgeTransport p a
      ((pullback.congrHom rfl h₁).inv ≫ t.diagram ≫ (pullback.congrHom rfl h₀).hom) H := by
  let s := pullback.congrHom (f₁ := p) rfl h₁
  let d := pullback.congrHom (f₁ := p) rfl h₀
  let E := endpointFiber p e 1
  let k := s.inv ▷ (Δ[1] : SSet.{u})
  let w := (β_ E (Δ[1] : SSet.{u})).hom
  let q := pullback.fst p e
  have hsrc : ι₀ ≫ k ≫ w = s.inv ≫ parameterEndpoint E 1 := by
    change ι₀ ≫ (s.inv ▷ _) ≫ (β_ E (Δ[1] : SSet.{u})).hom = _
    rw [SSet.ι₀_comp_assoc, ι₀_braiding_eq_leftCylinderEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, parameterEndpoint,
      stdSimplex.δ_one_eq_const]
    exact congrArg (lift _) (Category.comp_id s.inv).symm
  have htgt : ι₁ ≫ k ≫ w = s.inv ≫ parameterEndpoint E 0 := by
    change ι₁ ≫ (s.inv ▷ _) ≫ (β_ E (Δ[1] : SSet.{u})).hom = _
    rw [SSet.ι₁_comp_assoc, ι₁_braiding_eq_leftCylinderEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, parameterEndpoint,
      stdSimplex.δ_zero_eq_const]
    exact congrArg (lift _) (Category.comp_id s.inv).symm
  refine ⟨k ≫ w ≫ t.family ≫ q, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [reassoc_of% hsrc, reassoc_of% t.family_source]
    change s.inv ≫ _ ≫ pullback.fst p e = _
    rw [endpointInclusion_fst]
    simp [s]
  · rw [reassoc_of% htgt, reassoc_of% t.family_target]
    change s.inv ≫ t.diagram ≫ _ ≫ pullback.fst p e =
      (s.inv ≫ t.diagram ≫ d.hom) ≫ pullback.fst p (SSet.const Y)
    rw [endpointInclusion_fst]
    simp [d, Category.assoc]
  · have ht : t.family ≫ pullback.snd p e = fst _ _ := by
      simpa [Transport.family] using
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
          (pullback.snd p e) (𝟙 _) E (t.val ≫ (edgeSections p e).ι)).property
    rw [ha, Category.assoc, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc t.family,
      ht, ← Category.assoc w, CartesianMonoidalCategory.braiding_hom_fst, ← Category.assoc k,
      CartesianMonoidalCategory.whiskerRight_snd]
  · intro x
    have hh : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ k ≫ w =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (s.inv.app (op ⦋0⦌) x)) := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
        CartesianMonoidalCategory.lift_braiding_hom, SSet.const_comp]
    rw [reassoc_of% hh]
    let b := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (s.inv.app (op ⦋0⦌) x)) ≫ t.family
    have hb := t.isCocartesianEdge_family (s.inv.app (op ⦋0⦌) x)
    let j := Edge.mk' (SSet.yonedaEquiv b)
    let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
    obtain ⟨y, a', ha', hco⟩ := exists_cocartesian_edge hp
      ((j.map (pullback.snd p e)).map e) (x := q.app (op ⦋0⦌) _) (by
        change (q ≫ p).app _ _ = (pullback.snd p e ≫ e).app _ _
        rw [pullback.condition])
    have hj : SSet.yonedaEquiv.symm j.edge = b := Equiv.symm_apply_apply _ _
    have hc := isCocartesianEdge_map_of_isPullback (IsPullback.of_hasPullback p e) j
      (hj.symm ▸ hb) a' hco ha'
    change IsCocartesianEdge p (b ≫ q)
    rwa [show SSet.yonedaEquiv.symm (j.map q).edge = b ≫ q by
      change SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) j.edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, hj]] at hc

omit [C.Quasicategory] in
private theorem fiberColimit_iff_relative (hp : IsCocartesianFibration p)
    (h : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport p a F H → Preserves K F)
    {X : O _⦋0⦌} (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p X) :
    IsColimitDiagram c ↔ IsRelativeColimitDiagram p (c ≫ pullback.fst p (SSet.const X)) := by
  let ip : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : ∀ X : O _⦋0⦌, (strictFiber p X).Quasicategory := quasicategory_strictFiber (p := p)
  have hloc : IsLocallyCocartesianFibration p := ⟨ip, fun e ↦
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp⟩
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · apply (isRelativeColimitDiagram_iff_isColimitDiagram_pushforward hloc c).2
    intro e he t
    let a := Edge.mk (SSet.yonedaEquiv e) rfl rfl
    have hae : SSet.yonedaEquiv.symm a.edge = e := Equiv.symm_apply_apply _ _
    have hX : _ = X := SSet.yonedaEquiv.symm.injective
      (by rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hae, he, SSet.yonedaEquiv_symm_zero])
    rcases hX with rfl
    have hY : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (O.δ 0 (SSet.yonedaEquiv e)) :=
      by rw [← hae, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        Equiv.apply_symm_apply]
    obtain ⟨H, hH⟩ := transportCylinder hp a hae he hY t
    have hc' := h hH c hc
    let d := pullback.congrHom (f₁ := p) rfl hY
    let s := pullback.congrHom (f₁ := p) rfl he
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) (mem_innerFibrations p))
    let : (endpointFiber p e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    have hd : categoricalEquivalences d.hom := categoricalEquivalences.of_isIso _
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences hd _).1
    change IsColimitDiagram ((c ≫ s.inv ≫ t.diagram) ≫ d.hom)
    rw [Category.assoc]
    exact hc'
  · exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      stdSimplex.isTerminalObj₀ _ c).1
        (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p _) c hc)


open MonoidalClosed
open HigherAlgebra.Limits (transpose comp_transpose transpose_evalAtVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv functionSpaceDiagramPoint)

private abbrev Sections (q : C ⟶ O) := sectionSpace q (𝟙 O)

private def sectionFamily {D : SSet.{u}} (q : C ⟶ O) (f : D ⟶ Sections q) :
    D ⊗ O ⟶ C :=
  (β_ D O).hom ≫ (sectionSpaceHomEquiv q (𝟙 O) D f).val

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sectionFamily_comp {D E : SSet.{u}} (q : C ⟶ O) (j : D ⟶ E)
    (f : E ⟶ Sections q) : sectionFamily q (j ≫ f) = j ▷ O ≫ sectionFamily q f := by
  unfold sectionFamily
  change (β_ D O).hom ≫ uncurry ((j ≫ f) ≫ pullback.fst _ _) = _
  rw [Category.assoc, uncurry_natural_left, ← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]
  rfl

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sectionFamily_base {D : SSet.{u}} (q : C ⟶ O) (f : D ⟶ Sections q) :
    sectionFamily q f ≫ q = snd D O := by
  unfold sectionFamily
  rw [Category.assoc, (sectionSpaceHomEquiv q (𝟙 O) D f).property, Category.comp_id]
  exact CartesianMonoidalCategory.braiding_hom_fst D O

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sectionFamily_vertex {D : SSet.{u}} (q : C ⟶ O) (f : D ⟶ Sections q)
    (x : O _⦋0⦌) :
    lift (𝟙 D) (SSet.const x) ≫ sectionFamily q f =
      f ≫ strictFiberSectionEvaluation q x ≫ pullback.fst q (SSet.const x) := by
  rw [comp_strictFiberSectionEvaluation_fst, sectionFamily, ← Category.assoc,
    CartesianMonoidalCategory.lift_braiding_hom]

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sectionFamily_transpose {D : SSet.{u}} (q : C ⟶ O) (f : D ⟶ Sections q) :
    transpose (sectionFamily q f) = f ≫ pullback.fst _ _ := by
  rw [transpose, sectionFamily, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp]
  exact curry_uncurry _

omit [O.Quasicategory] [C.Quasicategory] in
private theorem packSectionFamily {D : SSet.{u}} (q : C ⟶ O)
    (g : D ⊗ O ⟶ C) (hg : g ≫ q = snd D O) :
    ∃ f : D ⟶ Sections q, sectionFamily q f = g := by
  let R := sectionSpaceHomEquiv q (𝟙 O) D
  refine ⟨R.symm ⟨(β_ O D).hom ≫ g, ?_⟩, ?_⟩
  · rw [Category.assoc, hg, Category.comp_id]
    exact CartesianMonoidalCategory.braiding_hom_snd O D
  · unfold sectionFamily
    change (β_ D O).hom ≫ (R (R.symm _)).val = _
    rw [Equiv.apply_symm_apply, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private theorem sectionLimitsOfFiberLimits (q : C ⟶ O)
    (hq : HigherToposTheory.SimplicialMap.IsCategoricalFibration q)
    (h : ∀ (x : O _⦋0⦌) (d : K ⟶ strictFiber q x), ∃ c : simplicialLeftCone K ⟶ strictFiber q x,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hrel : ∀ (x : O _⦋0⦌) (c : simplicialLeftCone K ⟶ strictFiber q x),
      IsLimitDiagram c ↔ IsRelativeLimitDiagram q (c ≫ pullback.fst q (SSet.const x))) :
    (∀ d : K ⟶ Sections q, ∃ c : simplicialLeftCone K ⟶ Sections q,
      simplicialLeftConeDiagram.app K ≫ c = d ∧
      ∀ x, IsLimitDiagram (c ≫ strictFiberSectionEvaluation q x)) ∧
    ∀ c : simplicialLeftCone K ⟶ Sections q,
      (∀ x, IsLimitDiagram (c ≫ strictFiberSectionEvaluation q x)) → IsLimitDiagram c := by
  let L := simplicialLeftCone K
  let i := simplicialLeftConeDiagram.app K
  have hv (c : L ⟶ Sections q) (x : O _⦋0⦌) :
      IsLimitDiagram (c ≫ strictFiberSectionEvaluation q x) ↔
        IsRelativeLimitDiagram q (lift (𝟙 L) (SSet.const x) ≫ sectionFamily q c) := by
    rw [sectionFamily_vertex, ← Category.assoc]
    exact hrel x _
  have hb {D : SSet.{u}} (x : O _⦋0⦌) (d : D ⟶ strictFiber q x) :
      d ≫ pullback.fst q (SSet.const x) ≫ q = SSet.const x := by
    rw [pullback.condition, ← Category.assoc, SSet.comp_const]
  have out (d : K ⟶ Sections q) :=
    HABook.relativeLimitsInFunctorCategories C O q hq O K (sectionFamily q d) (snd L O)
      ((sectionFamily_base q d).trans (CartesianMonoidalCategory.whiskerRight_snd _ _).symm)
      (fun x ↦ by
        obtain ⟨c, hc, hl⟩ := h x (d ≫ strictFiberSectionEvaluation q x)
        refine ⟨c ≫ pullback.fst q (SSet.const x), ?_, ?_, (hrel x c).1 hl⟩
        · rw [← Category.assoc, hc, sectionFamily_vertex, Category.assoc]
        · rw [Category.assoc, hb, CartesianMonoidalCategory.lift_snd])
  constructor
  · intro d
    obtain ⟨g, ⟨hg, hgp⟩, hgl⟩ := (out d).1
    obtain ⟨c, hcg⟩ := packSectionFamily q g hgp
    refine ⟨c, ?_, fun x ↦ (hv c x).2 (hcg.symm ▸ hgl x)⟩
    have hf : sectionFamily q (i ≫ c) = sectionFamily q d := by
      rw [sectionFamily_comp, hcg, hg]
    apply pullback.hom_ext
    · simpa only [sectionFamily_transpose] using congrArg transpose hf
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro c hc
    have ht := ((out (i ≫ c)).2 (sectionFamily q c)
      ⟨(sectionFamily_comp q i c).symm, sectionFamily_base q c⟩).1 (fun x ↦ (hv c x).1 (hc x))
    change IsRelativeLimitDiagram _ (transpose (sectionFamily q c)) at ht
    rw [sectionFamily_transpose] at ht
    let : InnerFibration q := hq.innerFibration
    have hpull : IsRelativeLimitDiagram
        (pullback.snd ((ihom O).map q) (functionSpaceDiagramPoint (𝟙 O))) c :=
      isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _) ht
    rw [isRelativeLimitDiagram_iff_op] at hpull
    exact (isLimitDiagram_iff_isColimitDiagram_opposite c).2
      ((isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
        (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor) _ _).1 hpull)

open LeanFormalizations.Quasicategories
  (leftJoinExtensionsRelativeComparisonIsoOfReindex oppositeUnderJoinSimplexIso
   rlp_monomorphisms_relativeComparison_op_iff quasicategory_op)

omit [O.Quasicategory] [C.Quasicategory] in
private theorem relativeColimit_iff_limit_op (q : C ⟶ O)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsRelativeColimitDiagram q c ↔
      IsRelativeLimitDiagram (opFunctor.map q) (oppositeCoconeDiagram c) := by
  refine (isRelativeColimitDiagram_iff_shared q c).trans
    ((rlp_monomorphisms_relativeComparison_op_iff _ c q).trans ?_)
  refine Iff.trans ?_ ((isRelativeLimitDiagram_iff (opFunctor.map q)
    (I := K.op) (oppositeCoconeDiagram c))).symm
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  let e := oppositeUnderJoinSimplexIso K ⦋0⦌
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K.op
  let j : K.op ⟶ (simplicialJoin K (Δ[0] : SSet.{u})).op := opFunctor.map (simplicialJoinInl K _)
  have h' : j ≫ e.hom = i :=
    LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌
  have h : (𝟙 K.op) ≫ j = i ≫ e.inv :=
    (Category.id_comp j).trans (((Category.assoc j e.hom e.inv).trans
      ((congrArg (j ≫ ·) e.hom_inv_id).trans (Category.comp_id j))).symm.trans
      (congrArg (· ≫ e.inv) h'))
  let f := oppositeCoconeDiagram c
  let comparison := leftJoinExtensionsRelativeComparisonIsoOfReindex (𝟙 _) e.inv i j h
    f (opFunctor.map c) rfl (opFunctor.map q)
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (comparison ≪≫ (simplicialOvercategoryRelativeComparisonIsoShared i f _).symm)

omit [O.Quasicategory] [C.Quasicategory] in
private theorem oppositeCocone_bijective (A : SSet.{u}) :
    Function.Bijective (oppositeCoconeDiagram (K := K) (X := A)) := by
  let e := oppositeUnderJoinSimplexIso K ⦋0⦌
  let ff := opEquivalence.{u}.fullyFaithfulFunctor
  constructor
  · intro a b h
    apply ff.map_injective
    exact (cancel_epi e.inv).1 h
  · intro b
    refine ⟨ff.preimage (e.hom ≫ b), ?_⟩
    change e.inv ≫ opEquivalence.functor.map (ff.preimage (e.hom ≫ b)) = _
    rw [ff.map_preimage]
    exact (Iso.inv_hom_id_assoc e b)

private theorem sectionColimitsOfFiberColimits (hp : IsCocartesianFibration p)
    (hf : ∀ x, Admits K (strictFiber p x))
    (hrel : ∀ (x : O _⦋0⦌) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p x),
      IsColimitDiagram c ↔ IsRelativeColimitDiagram p (c ≫ pullback.fst p (SSet.const x))) :
    Admits K (Sections p) ∧ ∀ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections p,
      IsColimitDiagram c ↔ ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x) := by
  let q := opFunctor.map p
  let S := Sections p
  let e := sectionSpaceOpIdIso p
  let Cₓ (x : O _⦋0⦌) := strictFiber p x
  let eₓ (x : O _⦋0⦌) := strictFiberOpIso p x
  let j := simplicialLeftConeDiagram.app K.op
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : O.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hq : HigherToposTheory.SimplicialMap.IsCategoricalFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.of_categoricalFibrations ((categoricalFibrations_op_iff p).2
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1
        hp.isCategoricalFibration))
  have hr (x : O _⦋0⦌) (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Cₓ x) :
      oppositeCoconeDiagram a ≫ (eₓ x).hom ≫ pullback.fst q (SSet.const (opObjEquiv.symm x)) =
        oppositeCoconeDiagram (a ≫ pullback.fst p (SSet.const x)) := by
    rw [strictFiberOpIso_hom_fst, oppositeCoconeDiagram_postcomp]
  have relOp (x : O.op _⦋0⦌) (c : simplicialLeftCone K.op ⟶ strictFiber q x) :
      IsLimitDiagram c ↔ IsRelativeLimitDiagram q (c ≫ pullback.fst q (SSet.const x)) := by
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    obtain ⟨a, ha⟩ := (oppositeCocone_bijective (Cₓ x)).surjective (c ≫ (eₓ x).inv)
    have hca : oppositeCoconeDiagram a ≫ (eₓ x).hom = c := by
      rw [ha]
      exact (Category.assoc c (eₓ x).inv (eₓ x).hom).trans ((congrArg (c ≫ ·) (eₓ x).inv_hom_id).trans (Category.comp_id c))
    have hh := hrel x a
    rw [relativeColimit_iff_limit_op, ← hr, ← Category.assoc, hca] at hh
    rwa [isColimitDiagram_iff_isLimitDiagram_opposite, ← isLimitDiagram_comp_iso_iff (eₓ x),
      hca] at hh
  have limitsOp (x : O.op _⦋0⦌) (d : K.op ⟶ strictFiber q x) :
      ∃ c : simplicialLeftCone K.op ⟶ strictFiber q x, j ≫ c = d ∧ IsLimitDiagram c := by
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    have ff := opEquivalence.{u}.fullyFaithfulFunctor
    let a := ff.preimage (d ≫ (eₓ x).inv)
    obtain ⟨c, hc, hl⟩ := hf x a
    refine ⟨oppositeCoconeDiagram c ≫ (eₓ x).hom, ?_,
      (isLimitDiagram_comp_iso_iff (eₓ x) _).2 ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hl)⟩
    change simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫ oppositeCoconeDiagram c ≫ (eₓ x).hom = d
    rw [oppositeCoconeDiagram_restrict_assoc, hc]
    change opEquivalence.functor.map (ff.preimage _) ≫ (eₓ x).hom = _
    rw [ff.map_preimage]
    exact (Category.assoc d (eₓ x).inv (eₓ x).hom).trans ((congrArg (d ≫ ·) (eₓ x).inv_hom_id).trans (Category.comp_id d))
  obtain ⟨hex, htest⟩ := sectionLimitsOfFiberLimits q hq limitsOp relOp
  have eval (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) (x : O _⦋0⦌) :
      IsLimitDiagram ((oppositeCoconeDiagram c ≫ e.hom) ≫
        strictFiberSectionEvaluation q (opObjEquiv.symm x)) ↔
      IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x) := by
    rw [Category.assoc, sectionSpaceOpIdIso_hom_strictFiberSectionEvaluation, ← Category.assoc,
      ← oppositeCoconeDiagram_postcomp, isLimitDiagram_comp_iso_iff,
      ← isColimitDiagram_iff_isLimitDiagram_opposite]
  have suff (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S)
      (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x)) : IsColimitDiagram c :=
    (isColimitDiagram_iff_isLimitDiagram_opposite c).2
      ((isLimitDiagram_comp_iso_iff e _).1
        (htest (oppositeCoconeDiagram c ≫ e.hom) (fun x ↦ by
          obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
          exact (eval c x).2 (hc x))))
  have existsPointwise (d : K ⟶ S) : ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S,
      i ≫ c = d ∧ ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x) := by
    obtain ⟨l, hl, hL⟩ := hex (opFunctor.map d ≫ e.hom)
    obtain ⟨c, hc⟩ := (oppositeCocone_bijective S).surjective (l ≫ e.inv)
    have w : oppositeCoconeDiagram c ≫ e.hom = l := by
      rw [hc]
      exact (Category.assoc l e.inv e.hom).trans ((congrArg (l ≫ ·) e.inv_hom_id).trans (Category.comp_id l))
    refine ⟨c, ?_, fun x ↦ (eval c x).1 (w.symm ▸ hL (opObjEquiv.symm x))⟩
    apply opEquivalence.{u}.fullyFaithfulFunctor.map_injective
    change opFunctor.map (i ≫ c) = opFunctor.map d
    rw [← oppositeCoconeDiagram_restrict, hc]
    change j ≫ (l ≫ e.inv) = _
    calc
      j ≫ l ≫ e.inv = (j ≫ l) ≫ e.inv := (Category.assoc j l e.inv).symm
      _ = (opFunctor.map d ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) hl
      _ = _ := (Category.assoc (opFunctor.map d) e.hom e.inv).trans
        ((congrArg (opFunctor.map d ≫ ·) e.hom_inv_id).trans (Category.comp_id _))
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : S.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  let := quasicategory_strictFiber (p := p)
  refine ⟨fun d ↦ ?_, fun c ↦ ⟨fun hc x ↦ ?_, suff c⟩⟩
  · obtain ⟨c, hd, hk⟩ := existsPointwise d
    exact ⟨c, hd, suff c hk⟩
  · obtain ⟨a, ha, hk⟩ := existsPointwise (i ≫ c)
    have ht := areHomotopic_of_isColimitDiagram_same_base (suff a hk) hc ha
    exact (isColimitDiagram_iff_of_areHomotopic (ht.comp_right (strictFiberSectionEvaluation p x))).1 (hk x)

open LeanFormalizations.Quasicategories (sectionEdge cocartesianEdgeSections edgeSectionEvaluation
  mem_cocartesianEdgeSections_obj_zero cocartesianEdgeSectionSource
  rlp_monomorphisms_cocartesianEdgeSectionSource)

omit [O.Quasicategory] [C.Quasicategory] in
private theorem edgeSectionEvaluation_eq_vertex {A : SSet.{u}} (q : A ⟶ (Δ[1] : SSet.{u}))
  (j : Fin 2) :
    edgeSectionEvaluation q (𝟙 _) j =
      strictFiberSectionEvaluation q (stdSimplex.obj₀Equiv.symm j.rev) ≫
        (pullback.congrHom (f₁ := q) rfl (by
          rw [Category.comp_id]
          fin_cases j
          · exact stdSimplex.δ_zero_eq_const.symm
          · exact stdSimplex.δ_one_eq_const.symm)).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
    have h₀ := LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family q (𝟙 _) j
      (𝟙 (Sections q))
    have h₁ := comp_strictFiberSectionEvaluation_fst q (stdSimplex.obj₀Equiv.symm j.rev)
      (𝟙 (Sections q))
    rw [Category.id_comp] at h₀ h₁
    rw [h₀, h₁, ← Category.assoc]
    congr 1
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    congr 1
    fin_cases j <;> rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

omit [O.Quasicategory] [C.Quasicategory] in
private theorem colimitAlongBaseChange (hp : IsCocartesianFibration p)
    (hf : ∀ x, Admits K (strictFiber p x))
    (hrel : ∀ (x : O _⦋0⦌) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p x),
      IsColimitDiagram c ↔ IsRelativeColimitDiagram p (c ≫ pullback.fst p (SSet.const x)))
    (b : (Δ[1] : SSet.{u}) ⟶ O)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections (pullback.snd p b))
    (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation (pullback.snd p b) x)) :
    IsColimitDiagram c := by
  let q := pullback.snd p b
  let bₓ (x : (Δ[1] : SSet.{u}) _⦋0⦌) := strictFiberPullbackIso p b x
  have hq : IsCocartesianFibration q :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (pullback p b).Quasicategory := quasicategory_of_innerFibration q
  let := quasicategory_strictFiber (p := p)
  let := quasicategory_strictFiber (p := q)
  have rel (x : (Δ[1] : SSet.{u}) _⦋0⦌) (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber q x) :
      IsColimitDiagram a ↔ IsRelativeColimitDiagram q (a ≫ pullback.fst q (SSet.const x)) := by
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · apply isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p b)
      have H := (hrel (b.app (op ⦋0⦌) x) (a ≫ (bₓ x).hom)).1
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso (bₓ x).hom) a).2 ha)
      rw [Category.assoc, strictFiberPullbackIso_hom_fst, ← Category.assoc] at H
      exact H
    · exact (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
        stdSimplex.isTerminalObj₀ _ a).1
          (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback q _) a ha)
  exact ((sectionColimitsOfFiberColimits hq (fun x ↦
    reflectsColimitExistence (categoricalEquivalences.of_isIso (bₓ x).hom)
      (hf (b.app (op ⦋0⦌) x))) rel).2 c).2 hc

omit [O.Quasicategory] [C.Quasicategory] in
private theorem colimitOfCocartesianSections (hp : IsCocartesianFibration p)
    (hf : ∀ x, Admits K (strictFiber p x))
    (hrel : ∀ (x : O _⦋0⦌) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p x),
      IsColimitDiagram c ↔ IsRelativeColimitDiagram p (c ≫ pullback.fst p (SSet.const x)))
    (b : (Δ[1] : SSet.{u}) ⟶ O)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections (pullback.snd p b))
    (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation (pullback.snd p b) x))
    (hi : ∀ x : K _⦋0⦌, IsCocartesianEdge (pullback.snd p b)
      (sectionEdge (pullback.snd p b) (𝟙 _) ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) x))) :
    IsCocartesianEdge (pullback.snd p b)
      (sectionEdge (pullback.snd p b) (𝟙 _) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let q := pullback.snd p b
  let B := RelativeColimitEdgeTransport.edgeSections p b
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let i : K ⟶ L := simplicialJoinInl K Δ[0]
  let P : ObjectProperty (Sections q).HomotopyCategory := fun z ↦
    LeanFormalizations.Quasicategories.IsCocartesianEdge q (sectionEdge q (𝟙 _) (HomotopyCategory.objEquiv z))
  have hB : B = fullSubcategory _ P := rfl
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl _ _
  have hq : IsCocartesianFibration q :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let : (Sections q).Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  have hloc : IsLocallyCocartesianFibration p := ⟨inferInstance, fun e ↦
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp⟩
  let d : K ⟶ (B : SSet.{u}) := Subcomplex.lift (i ≫ c) (by
    rw [hB]
    exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (isCocartesianEdge_iff_shared _ _).1 (hi x))
  have hd : d ≫ B.ι = i ≫ c := Subcomplex.lift_ι _ _
  let f := cocartesianEdgeSectionSource q (𝟙 _)
  have hLift : HasLiftingProperty i f :=
    rlp_monomorphisms_cocartesianEdgeSectionSource q ((isCocartesianFibration_iff_shared q).1 hq) _
      i (by infer_instance)
  let sq : CommSq d i f (c ≫ edgeSectionEvaluation q (𝟙 _) 1) :=
    ⟨by exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hd) |>.trans (Category.assoc _ _ _)⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sq).exists_lift
  let a := l.l ≫ B.ι
  have ha : i ≫ a = i ≫ c := by rw [← Category.assoc, l.fac_left, hd]
  have hw : a ≫ edgeSectionEvaluation q (𝟙 _) 1 = c ≫ edgeSectionEvaluation q (𝟙 _) 1 := by
    rw [Category.assoc]
    exact l.fac_right
  let : ∀ j : Fin 2, (pullback q (stdSimplex.δ j ≫ 𝟙 _)).Quasicategory := fun j ↦ by
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd q (stdSimplex.δ j ≫ 𝟙 _)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) (mem_innerFibrations q))
    exact quasicategory_of_innerFibration (pullback.snd _ _)
  let : ∀ j : Fin 2, (endpointFiber p b j).Quasicategory := fun j ↦ by
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd p (stdSimplex.δ j ≫ b)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) (mem_innerFibrations p))
    exact quasicategory_of_innerFibration (pullback.snd _ _)
  let := quasicategory_strictFiber (p := q)
  let := quasicategory_strictFiber (p := p)
  have hsrc : IsColimitDiagram (a ≫ edgeSectionEvaluation q (𝟙 _) 1) := by
    rw [hw, edgeSectionEvaluation_eq_vertex, ← Category.assoc]
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso _) _).2
    exact hc _
  let k := l.l ≫ RelativeColimitEdgeTransport.source p b
  let t : Transport p b k := ⟨l.l, rfl⟩
  have hk : IsColimitDiagram k := by
    change IsColimitDiagram (l.l ≫ (B.ι ≫ edgeSectionEvaluation q (𝟙 _) 1) ≫
      (edgeEndpointFiberIso p b 1).hom)
    rw [← Category.assoc l.l (B.ι ≫ edgeSectionEvaluation q (𝟙 _) 1),
      ← Category.assoc l.l B.ι]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (edgeEndpointFiberIso p b 1).hom) _).2 hsrc
  let x := b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have hcast : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const x := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
  let u := pullback.congrHom (f₁ := p) rfl hcast
  have hkc : IsColimitDiagram (k ≫ u.hom) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso u.hom) _).2 hk
  have hkcRel := (hrel x _).1 hkc
  have hu : sourceDiagramOfEdge p (k ≫ u.hom) hcast = k := by
    change (k ≫ u.hom) ≫ u.inv = k
    exact (Category.assoc k u.hom u.inv).trans
      ((congrArg (k ≫ ·) u.hom_inv_id).trans (Category.comp_id k))
  have htr : IsColimitDiagram t.diagram := by
    let v : Transport p b (sourceDiagramOfEdge p (k ≫ u.hom) hcast) := ⟨l.l, hu.symm⟩
    exact isColimitDiagram_transport_of_isRelativeColimitDiagram hloc (k ≫ u.hom) hkcRel hcast v
  have htgt : IsColimitDiagram (a ≫ edgeSectionEvaluation q (𝟙 _) 0) := by
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (edgeEndpointFiberIso p b 0).hom) _).1
    simpa only [Transport.diagram, target, Category.assoc, t, a] using htr
  have haxis (j : Fin 2) : IsColimitDiagram
      (a ≫ strictFiberSectionEvaluation q (stdSimplex.obj₀Equiv.symm j.rev)) := by
    have h (j : Fin 2) : IsColimitDiagram (a ≫ edgeSectionEvaluation q (𝟙 _) j) := by
      fin_cases j
      · exact htgt
      · exact hsrc
    have h' := h j
    rw [edgeSectionEvaluation_eq_vertex, ← Category.assoc] at h'
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso _) _).1 h'
  have hac : IsColimitDiagram a := colimitAlongBaseChange hp hf hrel b a fun x ↦ by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have h := haxis j.rev
    rwa [Fin.rev_rev] at h
  have hc' := colimitAlongBaseChange hp hf hrel b c hc
  have hhom := areHomotopic_of_isColimitDiagram_same_base hac hc' ha
  have iso : Nonempty (HomotopyCategory.mk (a.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    -- Evaluation at the apex takes the equivalence of the two cones to an equivalence of sections.
    exact hhom.nonempty_iso_app _
  apply (isCocartesianEdge_iff_shared _ _).2
  exact isCocartesianEdge_sectionEdge_of_iso q iso.some
    ((mem_cocartesianEdgeSections_obj_zero q _ _).1 (l.l.app _ _).property)

open HigherToposTheory (sectionSpaceRestrictTo)

private def edgeRestriction (q : C ⟶ O) (b : (Δ[1] : SSet.{u}) ⟶ O) :
    Sections q ⟶ Sections (pullback.snd q b) :=
  sectionSpaceRestrictTo q b (Category.comp_id b) ≫ (sectionSpaceBaseChangeIso q b).hom

omit [O.Quasicategory] [C.Quasicategory] in
private theorem edgeRestriction_eval (q : C ⟶ O) (b : (Δ[1] : SSet.{u}) ⟶ O)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    edgeRestriction q b ≫ strictFiberSectionEvaluation (pullback.snd q b) x ≫
      (strictFiberPullbackIso q b x).hom =
      strictFiberSectionEvaluation q (b.app (op ⦋0⦌) x) := by
  rw [edgeRestriction, Category.assoc, sectionSpaceBaseChangeIso_hom_strictFiberSectionEvaluation]
  apply pullback.hom_ext
  · rw [Category.assoc, comp_sectionEvaluation_fst]
    rw [← Category.id_comp (strictFiberSectionEvaluation q _), Category.assoc, comp_strictFiberSectionEvaluation_fst,
      ← Category.id_comp (sectionSpaceRestrictTo q b (Category.comp_id b)),
      sectionSpaceHomEquiv_restrictTo, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

omit [O.Quasicategory] [C.Quasicategory] in
private theorem edgeRestriction_section (q : C ⟶ O) (b : (Δ[1] : SSet.{u}) ⟶ O)
    (x : (Sections q) _⦋0⦌) :
    sectionEdge (pullback.snd q b) (𝟙 _) ((edgeRestriction q b).app (op ⦋0⦌) x) =
      HigherToposTheory.sectionEdge q x b := by
  exact sectionEdge_eq_restrict_baseChange q x b

omit [O.Quasicategory] [C.Quasicategory] in
private theorem sectionOfVertex_over (q : C ⟶ O) (x : (Sections q) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) x).left = sectionOfVertex q x := by
  unfold sectionOfVertex overMappingSpaceVertexEquiv
  rfl

omit [C.Quasicategory] in
private theorem sectionEdge_isCocartesian_iff (hp : IsCocartesianFibration p)
    (b : (Δ[1] : SSet.{u}) ⟶ O) (x : (Sections p) _⦋0⦌) :
    IsCocartesianEdge (pullback.snd p b)
      (sectionEdge (pullback.snd p b) (𝟙 _) ((edgeRestriction p b).app (op ⦋0⦌) x)) ↔
      IsCocartesianEdge p (b ≫ sectionOfVertex p x) := by
  rw [edgeRestriction_section]
  let q := pullback.snd p b
  let l := pullback.fst p b
  let d := HigherToposTheory.sectionEdge p x b
  have hd : d ≫ l = b ≫ sectionOfVertex p x := pullback.lift_fst _ _ _
  have h := IsPullback.of_hasPullback p b
  refine ⟨fun hc ↦ ?_, fun hc ↦ isCocartesianEdge_of_isPullback h d (hd.symm ▸ hc)⟩
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let g := Edge.mk' (SSet.yonedaEquiv d)
  have hg : SSet.yonedaEquiv.symm g.edge = d := Equiv.symm_apply_apply _ _
  obtain ⟨_, a, ha, hA⟩ := exists_cocartesian_edge hp ((g.map q).map b)
    (x := l.app (op ⦋0⦌) _) (by change (l ≫ p).app _ _ = (q ≫ b).app _ _; rw [pullback.condition])
  have hgl : SSet.yonedaEquiv.symm (g.map l).edge = b ≫ sectionOfVertex p x := by
    change SSet.yonedaEquiv.symm (l.app (op ⦋1⦌) g.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, hg, hd]
  exact hgl ▸ isCocartesianEdge_map_of_isPullback h g (hg.symm ▸ hc) a hA ha

omit [O.Quasicategory] [C.Quasicategory] in
private theorem edgeRestriction_colimit (hp : IsCocartesianFibration p)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections p) (b : (Δ[1] : SSet.{u}) ⟶ O)
    (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x)) :
    ∀ x, IsColimitDiagram ((c ≫ edgeRestriction p b) ≫
      strictFiberSectionEvaluation (pullback.snd p b) x) := by
  intro x
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration (pullback.snd p b) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (mem_innerFibrations p))
  let := quasicategory_strictFiber (p := p)
  let := quasicategory_strictFiber (p := pullback.snd p b)
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (strictFiberPullbackIso p b x).hom) _).1
  rw [Category.assoc, Category.assoc, edgeRestriction_eval]
  exact hc _

omit [C.Quasicategory] in
private theorem cocartesianProperty_of_pointwiseColimit (hp : IsCocartesianFibration p)
    (hf : ∀ x, Admits K (strictFiber p x))
    (hrel : ∀ (x : O _⦋0⦌) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ strictFiber p x),
      IsColimitDiagram c ↔ IsRelativeColimitDiagram p (c ≫ pullback.fst p (SSet.const x)))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections p)
    (hc : ∀ x, IsColimitDiagram (c ≫ strictFiberSectionEvaluation p x))
    (b : (Δ[1] : SSet.{u}) ⟶ O)
    (hb : ∀ x : K _⦋0⦌, IsCocartesianEdge p
      (b ≫ sectionOfVertex p ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) x))) :
    IsCocartesianEdge p
      (b ≫ sectionOfVertex p (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  apply (sectionEdge_isCocartesian_iff hp b _).1
  apply colimitOfCocartesianSections hp hf hrel b (c ≫ edgeRestriction p b)
    (edgeRestriction_colimit hp c b hc)
  intro x
  rw [← Category.assoc]
  exact (sectionEdge_isCocartesian_iff hp b _).2 (hb x)

set_option backward.isDefEq.respectTransparency false in
omit [O.Quasicategory] [C.Quasicategory] in
private theorem edgeRestriction_endpoint (q : C ⟶ O) (b : (Δ[1] : SSet.{u}) ⟶ O) (j : Fin 2)
    (x : O _⦋0⦌) (h : stdSimplex.δ j ≫ b = SSet.const x) :
    edgeRestriction q b ≫ edgeSectionEvaluation (pullback.snd q b) (𝟙 _) j ≫
      (edgeEndpointFiberIso q b j).hom ≫ (pullback.congrHom (f₁ := q) rfl h).hom =
      strictFiberSectionEvaluation q x := by
  have hx : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j.rev) = x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← h]
    fin_cases j
    · change _ = stdSimplex.δ (0 : Fin 2) ≫ b
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
      rfl
    · change _ = stdSimplex.δ (1 : Fin 2) ≫ b
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
      rfl
  subst x
  rw [edgeSectionEvaluation_eq_vertex, ← Category.assoc]
  have hcast :
      (pullback.congrHom (f₁ := pullback.snd q b) rfl (by
        rw [Category.comp_id]
        fin_cases j
        · exact stdSimplex.δ_zero_eq_const.symm
        · exact stdSimplex.δ_one_eq_const.symm)).hom ≫
        (edgeEndpointFiberIso q b j).hom ≫ (pullback.congrHom (f₁ := q) rfl h).hom =
      (strictFiberPullbackIso q b (stdSimplex.obj₀Equiv.symm j.rev)).hom := by
    apply pullback.hom_ext
    · have hfst : (edgeEndpointFiberIso q b j).hom ≫ pullback.fst q (stdSimplex.δ j ≫ b) =
          pullback.fst (pullback.snd q b) (stdSimplex.δ j ≫ 𝟙 _) ≫ pullback.fst q b := by
        have H := congrArg ((edgeEndpointFiberIso q b j).hom ≫ ·) (endpointInclusion_fst q b j)
        simpa only [endpointInclusion, Category.assoc, Iso.hom_inv_id_assoc] using H.symm
      rw [strictFiberPullbackIso_hom_fst, Category.assoc, Category.assoc]
      simp only [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
      rw [hfst]
      simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [Category.assoc, hcast, edgeRestriction_eval]

omit [C.Quasicategory] in
private theorem inertTransportEvaluation (hp : IsCocartesianFibration p)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Sections p)
    {X Y : O _⦋0⦌} (a : Edge X Y)
    (hc : ∀ x, IsCocartesianEdge p (SSet.yonedaEquiv.symm a.edge ≫
      sectionOfVertex p (c.app (op ⦋0⦌) x))) :
    ∃ F H, IsEdgeTransport p a F H ∧
      (IsColimitDiagram (c ≫ strictFiberSectionEvaluation p Y) ↔
        IsColimitDiagram (c ≫ strictFiberSectionEvaluation p X ≫ F)) := by
  let b := SSet.yonedaEquiv.symm a.edge
  let q := pullback.snd p b
  let B := RelativeColimitEdgeTransport.edgeSections p b
  let P : ObjectProperty (Sections q).HomotopyCategory := fun z ↦
    LeanFormalizations.Quasicategories.IsCocartesianEdge q (sectionEdge q (𝟙 _) (HomotopyCategory.objEquiv z))
  have hB : B = fullSubcategory _ P := rfl
  let v : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (c ≫ edgeRestriction p b) (by
    rw [hB]
    apply range_le_fullSubcategory_of_vertices
    intro z
    exact (isCocartesianEdge_iff_shared _ _).1 ((sectionEdge_isCocartesian_iff hp b _).2 (hc z)))
  have hv : v ≫ B.ι = c ≫ edgeRestriction p b := Subcomplex.lift_ι _ _
  let d := v ≫ RelativeColimitEdgeTransport.source p b
  let t : Transport p b d := ⟨v, rfl⟩
  let ip : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let := quasicategory_strictFiber (p := p)
  have hloc : IsLocallyCocartesianFibration p := ⟨ip, fun e ↦
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp⟩
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ b = SSet.const X := by
    rw [show b = SSet.yonedaEquiv.symm a.edge from rfl, a.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ b = SSet.const Y := by
    rw [show b = SSet.yonedaEquiv.symm a.edge from rfl, a.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  let s := pullback.congrHom (f₁ := p) rfl h₁
  let u := pullback.congrHom (f₁ := p) rfl h₀
  obtain ⟨T⟩ := nonempty_transport hloc b (𝟙 (endpointFiber p b 1))
  obtain ⟨H, hH⟩ := transportCylinder hp a rfl h₁ h₀ T
  refine ⟨_, H, hH, ?_⟩
  have hx : d ≫ s.hom = c ≫ strictFiberSectionEvaluation p X := by
    change (v ≫ (B.ι ≫ edgeSectionEvaluation q (𝟙 _) 1) ≫ (edgeEndpointFiberIso p b 1).hom) ≫ s.hom = _
    simp only [← Category.assoc v B.ι, hv, Category.assoc]
    exact congrArg (c ≫ ·) (edgeRestriction_endpoint p b 1 X h₁)
  have hy : t.diagram ≫ u.hom = c ≫ strictFiberSectionEvaluation p Y := by
    change (v ≫ B.ι ≫ edgeSectionEvaluation q (𝟙 _) 0 ≫ (edgeEndpointFiberIso p b 0).hom) ≫ u.hom = _
    simp only [← Category.assoc v B.ι, hv, Category.assoc]
    exact congrArg (c ≫ ·) (edgeRestriction_endpoint p b 0 Y h₀)
  have hY : IsColimitDiagram (c ≫ strictFiberSectionEvaluation p Y) ↔ IsColimitDiagram t.diagram := by
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ b)) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (mem_innerFibrations p))
    let : (endpointFiber p b 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
    rw [← hy]
    exact isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso u.hom) _
  let w : Transport p b d := ⟨d ≫ T.val, by rw [Category.assoc, T.property, Category.comp_id]⟩
  have hw : w.diagram ≫ u.hom =
      c ≫ strictFiberSectionEvaluation p X ≫ s.inv ≫ T.diagram ≫ u.hom := by
    have hx' : (c ≫ strictFiberSectionEvaluation p X) ≫ s.inv = d :=
      (Iso.comp_inv_eq s).2 hx.symm
    calc
      w.diagram ≫ u.hom = d ≫ T.diagram ≫ u.hom := by
        simp only [Transport.diagram, Category.assoc, w]
      _ = _ := by rw [← hx', Category.assoc, Category.assoc]
  refine hY.trans ((t.isColimitDiagram_iff hloc w).trans ?_)
  rw [← hw]
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ b)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations p))
  let : (endpointFiber p b 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso u.hom) _).symm

/-- HA Proposition 3.2.3.8. Weakly contractible colimits of sections are computed
in the operadic fibers, and the unary fibers detect colimits of algebras. -/
public theorem weaklyContractibleColimitsOfE0Algebras :
    HASpec.weaklyContractibleColimitsOfE0Algebras.{u} := by
  unfold HASpec.weaklyContractibleColimitsOfE0Algebras
  intro inert projection W operad inertEdge operadMap operadFibration admits preserves
    K O C _ _ r p hK hO hp hfac fiber induced FunO secMap AlgProp MonProp AlgO MonO evalAt StableUnder
    hExists hUnary
  have hO' : IsInfinityOperad r := hO
  have hC' : IsInfinityOperad (p ≫ r) := hp.2
  have hp' : IsCocartesianFibration p := hp.1
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp').1
  let : FunO.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  let := quasicategory_strictFiber (p := p)
  have hf := admitsFiberColimits (K := K) hp' hO' hC' hExists
  have hTransport {X Y : O _⦋0⦌} {a : Edge X Y} {F H} (h : IsEdgeTransport p a F H) :
      Preserves K F := preservesEveryTransport hp' hO' hC' hK hfac
        (fun X Y a ha F H h ↦ hUnary X Y a ha F ⟨H, h.ι₀_comp, h.ι₁_comp, h.comp_eq,
          h.isCocartesianEdge⟩) h
  have hfRel (x) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ fiber x) :=
    fiberColimit_iff_relative hp' (fun h ↦ hTransport h) c
  obtain ⟨hSec, hPoint⟩ := sectionColimitsOfFiberColimits hp' hf hfRel
  have heval (x) : evalAt x = strictFiberSectionEvaluation p x := by
    apply pullback.hom_ext
    · have hh := comp_strictFiberSectionEvaluation_fst p x (𝟙 (Sections p))
      rw [Category.id_comp] at hh
      exact (pullback.lift_fst _ _ _).trans hh.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have sec_eq (x) : secMap x = sectionOfVertex p x := sectionOfVertex_over p x
  have alg_iff (x : FunO _⦋0⦌) : AlgProp (HomotopyCategory.mk x) ↔
      ∀ b, IsInertEdge r b → IsCocartesianEdge p (b ≫ sectionOfVertex p x) := by
    let F := sectionOfVertex p x
    have hFp : F ≫ p = 𝟙 O := sectionOfVertex_comp p x
    change operadMap r (p ≫ r) (secMap x) ↔ _
    rw [sec_eq]
    change IsOperadMap r (p ≫ r) F ↔ _
    refine ⟨fun h e he ↦ (hO'.1.isInertEdge_comp_iff hp').1 (h.2 e he) |>.2, ?_⟩
    intro h
    refine ⟨by rw [← Category.assoc, hFp, Category.id_comp], fun e he ↦ ?_⟩
    refine (hO'.1.isInertEdge_comp_iff hp').2 ⟨?_, h e he⟩
    rwa [Category.assoc, hFp, Category.comp_id]
  have mon_iff (x : FunO _⦋0⦌) : MonProp (HomotopyCategory.mk x) ↔
      AlgProp (HomotopyCategory.mk x) ∧ ∀ b, IsCocartesianEdge (𝟙 O) b →
        IsCocartesianEdge p (b ≫ sectionOfVertex p x) := by
    change (AlgProp (HomotopyCategory.mk x) ∧ ∀ b, IsCocartesianEdge (𝟙 O) b →
      IsCocartesianEdge p (b ≫ secMap x)) ↔ _
    rw [sec_eq]
  have apexAlg (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ FunO) (hc : IsColimitDiagram c)
      (hb : ∀ x : K _⦋0⦌, AlgProp (HomotopyCategory.mk
        ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) x))) :
      AlgProp (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    refine (alg_iff _).2 fun e he ↦ cocartesianProperty_of_pointwiseColimit hp' hf hfRel c
      ((hPoint c).1 hc) e fun x ↦ ?_
    exact (alg_iff _).1 (hb x) e he
  have apexMon (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ FunO) (hc : IsColimitDiagram c)
      (hb : ∀ x : K _⦋0⦌, MonProp (HomotopyCategory.mk
        ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) x))) :
      MonProp (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    refine (mon_iff _).2 ⟨apexAlg c hc (fun x ↦ ((mon_iff _).1 (hb x)).1), ?_⟩
    exact fun e he ↦ cocartesianProperty_of_pointwiseColimit hp' hf hfRel c ((hPoint c).1 hc) e
      fun x ↦ ((mon_iff _).1 (hb x)).2 e he
  have liftColimit (P : ObjectProperty FunO.HomotopyCategory)
      (hP : ∀ (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ FunO), IsColimitDiagram c →
        (∀ x : K _⦋0⦌, P (HomotopyCategory.mk ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) x))) →
          P (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) :
      ∀ (d : K ⟶ (fullSubcategory FunO P : SSet.{u}))
        (c : simplicialRightCone K ⟶ FunO),
        simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory FunO P).ι →
        IsColimitDiagram c → ∃ a : simplicialRightCone K ⟶ (fullSubcategory FunO P : SSet.{u}),
          simplicialRightConeDiagram.app K ≫ a = d ∧ a ≫ (fullSubcategory FunO P).ι = c ∧
            IsColimitDiagram a := by
    intro d c hd hc
    have hb (x : K _⦋0⦌) : P (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x)) := by
      rw [hd]
      exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) x).property
    obtain ⟨a, ha, hCol⟩ := hc.exists_lift_fullSubcategory hb (hP c hc hb)
    refine ⟨a, (cancel_mono (fullSubcategory FunO P).ι).1 ?_, ha, hCol⟩
    rw [Category.assoc, ha, hd]
  have hMonAlg : MonO ≤ AlgO := by
    intro d y hy v
    exact (hy v).1
  have detectAlg (c : simplicialRightCone K ⟶ (AlgO : SSet.{u})) :
      IsColimitDiagram (c ≫ AlgO.ι) ↔
        ∀ (X : O _⦋0⦌), r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          IsColimitDiagram (c ≫ AlgO.ι ≫ strictFiberSectionEvaluation p X) := by
    let d := c ≫ AlgO.ι
    have hAlg (x : (simplicialRightCone K) _⦋0⦌) : AlgProp (HomotopyCategory.mk (d.app (op ⦋0⦌) x)) :=
      (mem_fullSubcategory_obj_zero AlgProp _).1 (c.app (op ⦋0⦌) x).property
    refine ⟨fun hd X _ ↦ (hPoint d).1 hd X, fun h ↦ (hPoint d).2 (fun X ↦ ?_)⟩
    obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) X)
    obtain ⟨Y, g, -, hg⟩ := hO'.1.exists_isDirectSum hN
    have hInert (j) : IsInertEdge r (SSet.yonedaEquiv.symm (g j).edge) :=
      isInertEdge_iff.2 ⟨N, _, ρ N j, FinitePointed.isInert_ρ N j, hg.2 j⟩
    choose F H hF hcomp using fun j ↦ inertTransportEvaluation hp' d (g j)
      (fun x ↦ (alg_iff _).1 (hAlg x) _ (hInert j))
    apply (colimit_iff_inertProjections hp' hO' hC' hg (fun j ↦ ⟨H j, hF j⟩) _).2
    intro j
    change IsColimitDiagram ((d ≫ strictFiberSectionEvaluation p X) ≫ F j)
    exact (congrArg (IsColimitDiagram (K := K))
      (Category.assoc d (strictFiberSectionEvaluation p X) (F j))).mpr
        ((hcomp j).1 (h (Y j) (hg.2 j).1.target))
  refine ⟨hSec, ?_, ⟨hMonAlg, ?_, ?_⟩, ?_⟩
  · intro c
    simpa only [heval] using hPoint c
  · intro d c hd hc
    obtain ⟨a, ha, hι, _⟩ := liftColimit MonProp apexMon d c hd hc
    exact ⟨a, ha, hι⟩
  · intro d c hd hc
    obtain ⟨a, ha, hι, _⟩ := liftColimit AlgProp apexAlg d c hd hc
    exact ⟨a, ha, hι⟩
  · intro c
    simp only [heval]
    rw [← detectAlg c]
    constructor
    · intro hc
      let d := simplicialRightConeDiagram.app K ≫ c
      obtain ⟨k, hk, hkCol⟩ := hSec (d ≫ AlgO.ι)
      obtain ⟨a, ha, hι, haCol⟩ := liftColimit AlgProp apexAlg d k hk hkCol
      let : (AlgO : SSet.{u}).Quasicategory := fullSubcategory_quasicategory AlgProp
      have ht := areHomotopic_of_isColimitDiagram_same_base haCol hc ha
      exact (isColimitDiagram_iff_of_areHomotopic (ht.comp_right AlgO.ι)).1 (hι.symm ▸ hkCol)
    · intro hc
      let d := simplicialRightConeDiagram.app K ≫ c
      obtain ⟨a, ha, hι, haCol⟩ := liftColimit AlgProp apexAlg d (c ≫ AlgO.ι)
        (Category.assoc _ _ _).symm hc
      have e : a = c := (cancel_mono AlgO.ι).1 hι
      exact e ▸ haCol


end
end HABook
