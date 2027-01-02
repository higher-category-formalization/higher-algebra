module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondencePrecomposition
public import HigherAlgebra.Operad.ConstantDiagrams
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceMappingFibers
import HigherAlgebra.Operad.ActiveEquivalenceCriterion
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.MarkedOperadPostcomposition
import HigherAlgebra.Quasicategory.MappingSpacesOverEdges
import HigherAlgebra.Quasicategory.ProductFiberSquares
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
# Comparison of diagrams with constant diagrams

Let `Y` be an ∞-operad. The ∞-operads that corepresent, for a block sum `Φ`, maps from wreath
products with `Y` and maps from products with `Y` are related by restriction to constant diagrams.
We show that this restriction is a categorical equivalence. It suffices to compare the spaces of
active operations into an object over `⟨1⟩`. There the family of diagrams is a Cartesian fibration,
the constant diagrams are families of Cartesian edges, and every diagram over `⟨1⟩` is constant.

As a consequence the map from products with `Y` to wreath products with `Y` is a weak equivalence
on mapping spaces into ∞-operads (`simplicialGeometricWeakEquivalences_precomp_constant`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Quasicategory
open HigherToposTheory (IsCartesianFibration IsCartesianEdge MarkedSSet)
open HigherToposTheory.NerveSimplices (point edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert allToOne)
open FinitePointed.ChosenInput

variable {Y : SSet.{u}}

variable (Y) in
/-- The fiber of `Y × N(Fin⁎)` over `⟨1⟩`. -/
private noncomputable abbrev overOne : Y ⟶ Y ⊗ FinitePointed.nerve.{u} :=
  lift (𝟙 Y) (stdSimplex.isTerminalObj₀.from Y ≫ point.{u, u} (FinitePointed.obj 1))

/-- Diagrams over `⟨1⟩` are constant. -/
private theorem isPullback_constant_point :
    IsPullback (overOne Y ≫ constant Y) (stdSimplex.isTerminalObj₀.from Y) (family Y).hom
      (point (FinitePointed.obj 1)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ nerve ChosenInput.{u} := vertex (FinitePointed.obj 1) ⟨0⟩
  have hv : v ≫ nerveMap projection = point (FinitePointed.obj 1) := vertex_projection _ _
  let c := overOne Y ≫ constant Y
  have hT {U W : SSet.{u}} (k : U ⟶ W) (l : Δ[0] ⟶ FinitePointed.nerve.{u}) :
      k ≫ stdSimplex.isTerminalObj₀.from W ≫ l = stdSimplex.isTerminalObj₀.from U ≫ l :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hc : c ≫ (family Y).hom =
      stdSimplex.isTerminalObj₀.from Y ≫ point (FinitePointed.obj 1) := by
    rw [Category.assoc, constant_comp_hom, lift_snd]
  have key {U : SSet.{u}} (k : U ⟶ Y) (γ : U ⟶ nerve ChosenInput.{u}) (h) :
      component (k ≫ c) γ h = k := by
    rw [component_congr (Category.assoc _ _ _).symm rfl, component_constant, Category.assoc,
      lift_fst, Category.comp_id]
  refine IsPullback.mk' hc (fun U f g h _ ↦ ?_) fun U f g h ↦ ?_
  · have h₀ : (f ≫ c) ≫ (family Y).hom =
        (stdSimplex.isTerminalObj₀.from U ≫ v) ≫ nerveMap projection := by
      rw [Category.assoc, hc, hT, Category.assoc, hv]
    rw [← key f _ h₀, component_congr h rfl, key]
  · have h₀ : f ≫ (family Y).hom =
        (stdSimplex.isTerminalObj₀.from U ≫ v) ≫ nerveMap projection := by
      rw [h, Category.assoc, hv, stdSimplex.isTerminalObj₀.hom_ext g]
    refine ⟨component f _ h₀, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine hom_ext ?_ fun n x γ hγ ↦ ?_
    · rw [Category.assoc, hc, hT, h, stdSimplex.isTerminalObj₀.hom_ext g]
    · let t : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
      obtain ⟨g', ⟨hg, rfl⟩, -⟩ := existsUnique_section (point.{u, u} (FinitePointed.obj 1))
        t (Subsingleton.elim (α := Fin 1) _ _) (by
          rw [Subsingleton.elim (α := Fin 1) (SSet.yonedaEquiv t 0) 0]
          exact isInert_initialArrow_zero _) γ
        (by rw [← hγ, Category.assoc, Category.assoc, hc, hT, hT])
      obtain ⟨⟨i⟩, rfl⟩ := exists_eq_vertex hg
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [component_congr (Category.assoc _ _ _).symm rfl, key, comp_component]
      refine component_congr rfl ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _))) _

variable [Y.Quasicategory] {q : Y ⟶ FinitePointed.nerve.{u}}
  {Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}} (S : BlockSum Φ)

variable (q) in
/-- The ∞-operad that corepresents maps from wreath products with `Y`. -/
private noncomputable abbrev wreathHom (O : MarkedOver inertEdges.{u}) :
    MarkedOver inertBase.{u}.marked :=
  (correspondenceRightFunctor (inertFamilyProjection q) (inertFamilySum q S)).obj O

variable (q) in
/-- The ∞-operad that corepresents maps from products with `Y`. -/
private noncomputable abbrev productHom (O : MarkedOver inertEdges.{u}) :
    MarkedOver inertBase.{u}.marked :=
  (correspondenceRightFunctor (constantFamilyProjection q)
    (constantFamilyMap q ≫ inertFamilySum q S)).obj O

variable (q) in
/-- The restriction to constant diagrams. -/
private noncomputable abbrev constantRestriction (O : MarkedOver inertEdges.{u}) :
    wreathHom q S O ⟶ productHom q S O :=
  correspondenceRightMap (constantFamilyMap q) (constantFamilyMap_comp_projection q)
    (Eq.refl (constantFamilyMap q ≫ inertFamilySum q S)) O

variable {O : MarkedOver inertEdges.{u}}

private theorem isCartesianEdge_constant {M N : FinitePointed.{u}} {α : M ⟶ N}
    (hα : ∀ i, α.toFun (some i) ≠ none) (y : Y _⦋0⦌) :
    IsCartesianEdge (family Y).hom (lift (SSet.const y) (edge.{u, u} α) ≫ constant Y) := by
  let e : (Δ[1] : SSet.{u}) ⟶ (family Y).left :=
    lift (SSet.const y) (edge.{u, u} α) ≫ constant Y
  have he : e ≫ (family Y).hom = edge.{u, u} α := by
    rw [Category.assoc, constant_comp_hom, lift_snd]
  exact isCartesianEdge_of_components e he (fun g hg ↦ by
    rw [component_constant, lift_fst]
    exact HigherToposTheory.isEquivalenceEdge_const y) fun i hi ↦ (hα i hi).elim

private theorem allToOne_ne_none (N : FinitePointed.{u}) (i) :
    (allToOne N).toFun (some i) ≠ none := fun h ↦ by
  have := (FinitePointed.preimage_none_eq_iff (allToOne N)).2 rfl
  exact Option.some_ne_none i (this.subset h)

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap)
open HigherToposTheory (baseChangeMap)

private theorem constantRestriction_comp (O : MarkedOver inertEdges.{u}) :
    (constantRestriction q S O).hom.left.hom ≫ (productHom q S O).obj.hom.hom =
      (wreathHom q S O).obj.hom.hom :=
  correspondenceRightMap_comp (constantFamilyMap_comp_projection q)
    (Eq.refl (constantFamilyMap q ≫ inertFamilySum q S)) O

/-- The restriction to constant diagrams is an equivalence on the mapping spaces over the active
map `N ⟶ ⟨1⟩`. -/
private theorem hasSimplicialHomotopyInverse_constantRestriction (hq : IsInfinityOperad q)
    (hO : IsMarkedOperad O) (N : FinitePointed.{u})
    {x y : (pullback (wreathHom q S O).obj.hom.hom (edge.{u, u} (allToOne N))) _⦋0⦌}
    (hx : (pullback.snd _ (edge.{u, u} (allToOne N))).app _ x = stdSimplex.obj₀Equiv.symm 0)
    (hy : (pullback.snd _ (edge.{u, u} (allToOne N))).app _ y = stdSimplex.obj₀Equiv.symm 1) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (baseChangeMap
      (constantRestriction_comp S O) (edge.{u, u} (allToOne N))) x y) := by
  let φ : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := edge.{u, u} (allToOne N)
  obtain ⟨w, -, hw⟩ := (finalObjectsOfOperad Y q hq).2
  have hE := isMarkedOperad_wreathRightFunctor S hq hO
  have hE' := isMarkedOperad_constantRightFunctor (q := q) S hO
  have := hO.choose
  have : inertBase.{u}.obj.Quasicategory :=
    inferInstanceAs (CategoryTheory.nerve FinitePointed.{u}).Quasicategory
  have hb {Z : SSet.{u}} [Z.Quasicategory] (r : Z ⟶ FinitePointed.nerve.{u}) : innerFibrations r :=
    ((HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance).mem
  have := hE.choose
  have := hE'.choose
  have sq : IsPullback (pullback.snd (family Y).hom φ) (pullback.fst _ _) φ (family Y).hom :=
    (IsPullback.of_hasPullback _ _).flip
  let c : Y ⊗ Δ[1] ⟶ pullback (family Y).hom φ := pullback.lift (Y ◁ φ ≫ constant Y) (snd _ _)
    (by rw [Category.assoc, constant_comp_hom, whiskerLeft_snd])
  have sq' : IsPullback (snd Y Δ[1]) (Y ◁ φ) φ (snd Y FinitePointed.nerve) :=
    isPullback_snd_whiskerLeft Y φ
  have hV : IsCartesianFibration (pullback.snd (family Y).hom φ) :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_family hw)
  refine hasSimplicialHomotopyInverse_rightMap_of_cylinder
    (constantFamilyMap_comp_projection q) (Eq.refl (constantFamilyMap q ≫ inertFamilySum q S))
      sq hx hy
      (categoricalFibrations_le_quasicategoryIsofibrations _
        (IsInfinityOperad.categoricalFibrations hO.choose_spec.1)) (hb _) (hb _) hV sq' (c := c)
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) ?_ ?_
  · intro z
    refine ((isCartesianFibration_family hw).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback _ _) _).2 ?_
    have h := isCartesianEdge_constant (allToOne_ne_none N) z
    have h' : (lift (SSet.const z) (𝟙 _) ≫ c) ≫ pullback.fst _ _ =
        lift (SSet.const z) φ ≫ constant Y := by
      rw [Category.assoc, pullback.lift_fst, lift_whiskerLeft_assoc, Category.id_comp]
    exact h' ▸ h
  · have hpt : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ φ =
        (point (FinitePointed.obj 1) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) := by
      rw [← stdSimplex.δ_zero_eq_const]
      exact HigherToposTheory.NerveSimplices.edge_target _
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback (family Y).hom φ)
    · have h := isPullback_constant_point (Y := Y)
      rw [← hpt] at h
      have h' : (lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) ≫ pullback.fst _ _ =
          lift (𝟙 Y) (stdSimplex.isTerminalObj₀.from Y ≫
            SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ φ) ≫ constant Y := by
        rw [Category.assoc, pullback.lift_fst, lift_whiskerLeft_assoc, ← Category.assoc,
          SSet.comp_const]
      rw [h']
      exact h
    · rw [Category.assoc, pullback.lift_snd, lift_snd, SSet.comp_const]

/-- The marked edges of the fibers over `⟨1⟩` agree. -/
private theorem mem_marked_of_hasInertComponents (e : (Δ[1] : SSet.{u}) ⟶ Y)
    (h : HasInertComponents q ((e ≫ overOne Y) ≫ constant Y)) :
    e ≫ overOne Y ∈ (constantFamily q).marked := by
  have hs : ((e ≫ overOne Y) ≫ constant Y) ≫ (family Y).hom = (e ≫ overOne Y) ≫ snd _ _ := by
    rw [Category.assoc, constant_comp_hom]
  refine (mem_constantFamily_marked_iff q _).2 ⟨?_, hs ▸ h.1⟩
  have h' := h.2 ((e ≫ stdSimplex.isTerminalObj₀.from Y) ≫ vertex (FinitePointed.obj 1) ⟨0⟩) (by
    rw [hs, Category.assoc, Category.assoc, Category.assoc, lift_snd, vertex_projection])
  rwa [component_constant] at h'

/-- Over `⟨1⟩` the restriction to constant diagrams is surjective on vertices. -/
private theorem exists_constantRestriction_eq
    (k : (Δ[0] : SSet.{u}) ⟶ (productHom q S O).obj.left.obj)
    (hk : k ≫ (productHom q S O).obj.hom.hom = point (FinitePointed.obj 1)) :
    ∃ l, l ≫ (constantRestriction q S O).hom.left.hom = k := by
  let t := stdSimplex.isTerminalObj₀.from Y
  let b : Y ⟶ (constantFamily q).obj := overOne Y
  have sq : IsPullback t b (point (FinitePointed.obj 1)) (constantFamilyProjection q).hom := by
    have h := isPullback_lift_const Y (B := FinitePointed.nerve.{u})
      (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))
    have hp : t ≫ point (FinitePointed.obj 1) =
      SSet.const (Y := FinitePointed.nerve.{u}) (ComposableArrows.mk₀ (FinitePointed.obj 1)) := rfl
    exact (hp ▸ h).flip
  have sq' : IsPullback t (b ≫ constant Y) (point (FinitePointed.obj 1))
      (inertFamilyProjection q).hom := isPullback_constant_point.flip
  let f := correspondenceTranspose sq ⟨k, hk⟩
  have hf : IsTranspose (inertFamilySum q S) O t (b ≫ constant Y) f.1 :=
    ⟨f.2.over, fun e w h h' ↦ f.2.map_mem e w h (mem_marked_of_hasInertComponents e h')⟩
  let l := (correspondenceTranspose (π := inertFamilyProjection q) (π' := inertFamilySum q S)
    (O := O) sq').symm ⟨f.1, hf⟩
  refine ⟨l.1, ?_⟩
  have h := correspondenceTranspose_comp_rightMap (constantFamilyMap_comp_projection q)
    (Eq.refl (constantFamilyMap q ≫ inertFamilySum q S)) sq sq' (t := 𝟙 Y)
    (Category.id_comp _) (Category.id_comp _) l
    ⟨l.1 ≫ (constantRestriction q S O).hom.left.hom, by
      rw [Category.assoc, constantRestriction_comp, l.2]⟩ rfl
  rw [Equiv.apply_symm_apply, Category.id_comp] at h
  exact congrArg Subtype.val ((correspondenceTranspose sq).injective (Subtype.ext h))

private theorem isOperadMap_constantRestriction (hq : IsInfinityOperad q) (hO : IsMarkedOperad O) :
    IsOperadMap (wreathHom q S O).obj.hom.hom (productHom q S O).obj.hom.hom
      (constantRestriction q S O).hom.left.hom := by
  refine ⟨constantRestriction_comp S O, fun e he ↦ ?_⟩
  have h := (isMarkedOperad_wreathRightFunctor S hq hO).choose_spec.2
  have h' := (isMarkedOperad_constantRightFunctor (q := q) S hO).choose_spec.2
  exact (Set.ext_iff.1 h' _).1
    ((constantRestriction q S O).hom.left.map_mem ((Set.ext_iff.1 h e).2 he))

/-- The restriction to constant diagrams is a categorical equivalence. -/
private theorem categoricalEquivalences_constantRestriction (hq : IsInfinityOperad q)
    (hO : IsMarkedOperad O) :
    categoricalEquivalences (constantRestriction q S O).hom.left.hom := by
  have hE := isMarkedOperad_wreathRightFunctor S hq hO
  have hE' := isMarkedOperad_constantRightFunctor (q := q) S hO
  have := hE.choose
  have := hE'.choose
  have hF := isOperadMap_constantRestriction S hq hO
  refine hF.categoricalEquivalences_of_active hE.choose_spec.1 hE'.choose_spec.1
    (fun N x y _ _ ↦ ?_) fun y hy ↦ ?_
  · have h₁ := (HigherToposTheory.innerFibration_nerve_iff_quasicategory
      (wreathHom q S O).obj.hom.hom).2 inferInstance
    have h₂ := (HigherToposTheory.innerFibration_nerve_iff_quasicategory
      (productHom q S O).obj.hom.hom).2 inferInstance
    refine hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_edges (r := 𝟙 _) hF.1 hF.1 x y
      (allToOne N) fun φ x' y' hφ _ _ hx hy ↦ ?_
    obtain rfl : φ = edge.{u, u} (allToOne N) := hφ
    exact hasSimplicialHomotopyInverse_constantRestriction S hq hO N hx hy
  · obtain ⟨l, hl⟩ := exists_constantRestriction_eq S (SSet.yonedaEquiv.symm y)
      ((SSet.yonedaEquiv_symm_comp y _).trans (congrArg SSet.yonedaEquiv.symm hy))
    have hl' : (constantRestriction q S O).hom.left.hom.app (op ⦋0⦌) (SSet.yonedaEquiv l) = y := by
      rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    subst hl'
    refine ⟨SSet.yonedaEquiv l, .id _, ?_, ⟨Edge.InvStruct.invStructId _⟩, .id hy⟩
    exact (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) _).symm.trans hy

/-- Let `A` be the product of an ∞-preoperad `X` and an ∞-operad `Y`, and let `B` be the wreath
product, whose objects are an object of `X` over `M` and a diagram in `Y` indexed by the ordinary
elements of `M`. Precomposition with the map `A ⟶ B` that forms constant diagrams is a weak
equivalence on the mapping spaces into every ∞-operad. -/
theorem simplicialGeometricWeakEquivalences_precomp_constant (hq : IsInfinityOperad q)
    (hO : IsMarkedOperad O) {X : MarkedOver inertBase.{u}.marked} {A B : MarkedOver inertEdges.{u}}
    {a : A.obj.left ⟶ X.obj.left} {b : A.obj.left ⟶ constantFamily q}
    (sq : IsPullback a b ((toOver inertBase).obj X).hom (constantFamilyProjection q))
    (hA : ((toOver inertBase).obj A).hom = b ≫ constantFamilyMap q ≫ inertFamilySum q S)
    {a' : B.obj.left ⟶ X.obj.left} {b' : B.obj.left ⟶ inertFamily q}
    (sq' : IsPullback a' b' ((toOver inertBase).obj X).hom (inertFamilyProjection q))
    (hB : ((toOver inertBase).obj B).hom = b' ≫ inertFamilySum q S) (m : A ⟶ B)
    (h₁ : m.hom.left ≫ a' = a) (h₂ : m.hom.left ≫ b' = b ≫ constantFamilyMap q) :
    HigherToposTheory.simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} m O) :=
  simplicialGeometricWeakEquivalences_precomp_of_rightMap
    (constantFamilyMap_comp_projection q) (Eq.refl (constantFamilyMap q ≫ inertFamilySum q S))
    sq hA sq' hB m h₁ h₂
    ((isMarkedOperad_wreathRightFunctor S hq hO).simplicialGeometricWeakEquivalences_postcomp
      (isMarkedOperad_constantRightFunctor S hO) X (constantRestriction q S O)
        (categoricalEquivalences_constantRestriction S hq hO))

end HigherAlgebra.Operad.CoproductDiagrams
