module

public import HASpec.Ch03.S02.S03.I008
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
  let A := strictFiber p X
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

end
end HABook
