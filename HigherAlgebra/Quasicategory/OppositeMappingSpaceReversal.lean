module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import LeanFormalizations.Quasicategories.FibrationDuality
import HigherAlgebra.SimplicialSet.FullSubcomplexEquivalence
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Reversing mapping spaces over a morphism

For a map to the nerve of a category, reversal identifies the summand over an
opposite morphism with the ordinary summand up to simplicial homotopy.
Under this identification, postcomposition by the opposite edge represents
enriched precomposition. The theorem `exists_ordinary_comparison` detects when
this comparison is a homotopy equivalence without assuming a coCartesian lift.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory hiding rightMappingSpace rightMappingSpaceMap
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan isTerminal_rightMappingSpace_stdSimplex
  rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal

/-- Any two edges with the same endpoints agree if their right mapping space is terminal. -/
theorem edge_eq_of_isTerminal_mappingSpace {P : SSet.{u}} {x y : P _⦋0⦌}
    (h : IsTerminal (rightMappingSpace x y)) (e e' : Edge x y) : e = e' := by
  let E := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
  apply E.symm.injective
  have w := h.hom_ext (SSet.const (E.symm e) : (Δ[0] : SSet.{u}) ⟶ _)
    (SSet.const (E.symm e'))
  rw [← SSet.yonedaEquiv_const (E.symm e), ← SSet.yonedaEquiv_const (E.symm e'), w]

/-- The projection from the opposite simplicial set to the nerve of the opposite category. -/
abbrev oppositeNerveProjection {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) : C.op ⟶ nerve Bᵒᵖ :=
  opFunctor.map q ≫ (nerveOpIso B).inv

private theorem nerveOpIso_edge {B : Type u} [SmallCategory B] {S T : B} (f : S ⟶ T) :
    (nerveOpIso B).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) =
      opObjEquiv.symm (ComposableArrows.mk₁ f) := by
  apply opObjEquiv.injective
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

/-- An edge lies over the opposite arrow precisely when its reversal lies over the original arrow. -/
theorem edgeOver_oppositeNerveProjection {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) {S T : B} (f : S ⟶ T) {x y : C.op _⦋0⦌} (e : Edge x y) :
    EdgeOver (oppositeNerveProjection q) e f.op ↔
      q.app (op ⦋1⦌) (opObjEquiv e.edge) = ComposableArrows.mk₁ f := by
  let ν := (nerveOpIso B).app (op ⦋1⦌)
  have ht : ν.inv (opObjEquiv.symm (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ f.op := by
    rw [← nerveOpIso_edge f]
    exact ConcreteCategory.congr_hom ν.hom_inv_id _
  change ν.inv (opObjEquiv.symm (q.app (op ⦋1⦌) (opObjEquiv e.edge))) = _ ↔ _
  rw [← ht]
  exact (CategoryTheory.mono_iff_injective ν.inv).1 inferInstance |>.eq_iff.trans opObjEquiv.symm.injective.eq_iff

/-- The summand of the opposite mapping space whose vertices reverse to edges over `f`. -/
def moduleMappingSpace {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) (y x : C _⦋0⦌) {S T : B} (f : S ⟶ T) :
    (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)).Subcomplex :=
  { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        q.app (op ⦋1⦌) (opObjEquiv
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
            (opObjEquiv.symm y) (opObjEquiv.symm x)
            ((rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)).map v.op s)).edge) =
          ComposableArrows.mk₁ f}
    map g s hs v := by simpa using hs (v ≫ g.unop) }

/-- Identify the vertexwise description with the summand over `f.op`. -/
theorem moduleMappingSpace_eq {B : Type u} [SmallCategory B] {C : SSet.{u}}
    (q : C ⟶ nerve B) (y x : C _⦋0⦌) {S T : B} (f : S ⟶ T) :
    moduleMappingSpace q y x f =
      mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y) (opObjEquiv.symm x) f.op := by
  ext n s
  change (∀ v : ⦋0⦌ ⟶ n.unop, _) ↔ (∀ v : ⦋0⦌ ⟶ n.unop, _)
  exact forall_congr' fun _ ↦ (edgeOver_oppositeNerveProjection q f _).symm

section ReverseMappingSpaces

local notation "G" => toSimplicialGeometricHomotopyCategory

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

/-- Reversal of right mapping spaces in the geometric homotopy category. -/
noncomputable def reversalIso (x y : X _⦋0⦌) :
    (G).obj (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)) ≅
      (G).obj (rightMappingSpace x y) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact rightMappingSpaceHomotopyIso _ _ ≪≫ geometricHomOppositeIso x y ≪≫
    (rightMappingSpaceHomotopyIso x y).symm

/-- Realize reversal by a simplicial map with a simplicial homotopy inverse. -/
theorem exists_reversal (x y : X _⦋0⦌) :
    ∃ R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y,
      (G).map R = (reversalIso x y).hom ∧ HasSimplicialHomotopyInverse R := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (opObjEquiv.symm y) (opObjEquiv.symm x)
  obtain ⟨R, hR⟩ := surjective_map_into_kan_of_geometric_localization G (reversalIso x y).hom
  obtain ⟨S, hS⟩ := surjective_map_into_kan_of_geometric_localization G (reversalIso x y).inv
  refine ⟨R, hR, S, ?_, ?_⟩
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      hR, hS, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      hS, hR, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- Reversal commutes with maps of quasicategories in the geometric homotopy category. -/
theorem reversal_naturality (p : X ⟶ Y) (x y : X _⦋0⦌) :
    (G).map (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y) (opObjEquiv.symm x)) ≫
      (reversalIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom =
    (reversalIso x y).hom ≫ (G).map (rightMappingSpaceMap p x y) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [← cancel_mono (rightMappingSpaceHomotopyIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom]
  simp only [reversalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightMappingSpaceHomotopyIso_naturality p x y, Iso.inv_hom_id_assoc]
  refine (rightMappingSpaceHomotopyIso_naturality_assoc (opFunctor.map p) (opObjEquiv.symm y)
    (opObjEquiv.symm x) (geometricHomOppositeIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom).trans ?_
  exact congrArg ((rightMappingSpaceHomotopyIso (opObjEquiv.symm y) (opObjEquiv.symm x)).hom ≫ ·)
    (geometricHomOppositeIso_naturality p x y)

set_option backward.isDefEq.respectTransparency false in
private theorem reversal_edgeOver_map {B : Type u} [SmallCategory B] (q : Y ⟶ nerve B)
    {M N : B} (f : M ⟶ N) (p : X ⟶ Y) (x y : X _⦋0⦌)
    (ht : IsTerminal (rightMappingSpace x y)) (a : Edge x y)
    {R : rightMappingSpace (opObjEquiv.symm (p.app (op ⦋0⦌) y))
      (opObjEquiv.symm (p.app (op ⦋0⦌) x)) ⟶ rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)}
    (hR : (G).map R = (reversalIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).hom)
    (s : (rightMappingSpace (opObjEquiv.symm (p.app (op ⦋0⦌) y))
        (opObjEquiv.symm (p.app (op ⦋0⦌) x))) _⦋0⦌)
    (hs : (rightMappingSpaceVertexEquiv _ _ s).edge = (opEdge (a.map p)).edge) :
    EdgeOver q (a.map p) f ↔ EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R.app _ s)) f := by
  obtain ⟨T, hT, -⟩ := exists_reversal x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have H : Nonempty (SSet.Homotopy
      (T ≫ rightMappingSpaceMap p x y)
      (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y) (opObjEquiv.symm x) ≫ R)) := by
    rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G, Functor.map_comp,
      Functor.map_comp, hT, hR]
    exact (reversal_naturality p x y).symm
  let t := (rightMappingSpaceVertexEquiv _ _).symm (opEdge a)
  have ht' : (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm y)
      (opObjEquiv.symm x)).app _ t = s := by
    apply (rightMappingSpaceVertexEquiv _ _).injective
    rw [StrictCompositeObstruction.vertexEquiv_map]
    simp only [t, Equiv.apply_symm_apply]
    exact Edge.ext hs.symm
  have ha := edge_eq_of_isTerminal_mappingSpace ht (rightMappingSpaceVertexEquiv x y (T.app _ t)) a
  have h := edgeOver_iff_of_edge (p := q) (f := f)
    (Edge.ofSimplicialObjectHomotopy H.some.toSimplicialObjectHomotopy t)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ht',
    StrictCompositeObstruction.vertexEquiv_map, ha] at h
  exact h

/-- Any representative of reversal preserves and reflects the specified base arrow. -/
theorem reversal_edgeOver {B : Type u} [SmallCategory B] (q : X ⟶ nerve B)
    {M N : B} (f : M ⟶ N) {x y : X _⦋0⦌}
    {R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y}
    (hR : (G).map R = (reversalIso x y).hom)
    (s : (rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x)) _⦋0⦌) :
    EdgeOver (oppositeNerveProjection q) (rightMappingSpaceVertexEquiv _ _ s) f.op ↔
      EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R.app _ s)) f := by
  let e := rightMappingSpaceVertexEquiv _ _ s
  let d : Edge x y := Edge.mk (opObjEquiv e.edge) (by
    have h := e.tgt_eq
    rw [SSet.op_δ, show (0 : Fin 2).rev = 1 from rfl] at h
    exact opObjEquiv.symm.injective h) (by
    have h := e.src_eq
    rw [SSet.op_δ, show (1 : Fin 2).rev = 0 from rfl] at h
    exact opObjEquiv.symm.injective h)
  let I := (Δ[1] : SSet.{u})
  let p := SSet.yonedaEquiv.symm d.edge
  let a : Edge (X := I) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 I)) (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
      stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
        stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const])
  have h : (a.map p).edge = opObjEquiv e.edge := by
    change p.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 I)) = d.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hx := HigherToposTheory.edgeYoneda_source d
  have hy := HigherToposTheory.edgeYoneda_target d
  rw [edgeOver_oppositeNerveProjection]
  change q.app (op ⦋1⦌) (opObjEquiv e.edge) = _ ↔ _
  have aux {x' y' : X _⦋0⦌} (hx' : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x')
      (hy' : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y')
      (R' : rightMappingSpace (opObjEquiv.symm y') (opObjEquiv.symm x') ⟶ rightMappingSpace x' y')
      (hR' : (G).map R' = (reversalIso x' y').hom)
      (t : (rightMappingSpace (opObjEquiv.symm y') (opObjEquiv.symm x')) _⦋0⦌)
      (ht : (rightMappingSpaceVertexEquiv _ _ t).edge = (opEdge (a.map p)).edge) :
      EdgeOver q (a.map p) f ↔ EdgeOver q (rightMappingSpaceVertexEquiv _ _ (R'.app _ t)) f := by
    subst x' y'
    exact reversal_edgeOver_map q f p _ _ (isTerminal_rightMappingSpace_stdSimplex
      (by decide : (0 : Fin 2) ≤ 1)) a hR' t ht
  rw [← h]
  exact aux hx hy R hR s (by rw [opEdge_edge, h, Equiv.symm_apply_apply])

/-- Reverse a whole mapping space and its specified operation summand together.
Testing on the walking arrow ensures that the reversal selects the same operation. -/
theorem exists_reversal_over {B : Type u} [SmallCategory B] (q : X ⟶ nerve B)
    {M N : B} (f : M ⟶ N) (x y : X _⦋0⦌) :
    ∃ (R : rightMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) ⟶ rightMappingSpace x y)
      (r : (moduleMappingSpace q y x f : SSet.{u}) ⟶ (mappingSpaceOver q x y f : SSet.{u})),
      (G).map R = (reversalIso x y).hom ∧
      r ≫ (mappingSpaceOver q x y f).ι = (moduleMappingSpace q y x f).ι ≫ R ∧
      HasSimplicialHomotopyInverse r := by
  obtain ⟨R, hR, hi⟩ := exists_reversal x y
  rw [moduleMappingSpace_eq]
  have h : ∃ r : (mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y)
      (opObjEquiv.symm x) f.op : SSet.{u}) ⟶ (mappingSpaceOver q x y f : SSet.{u}),
      r ≫ (mappingSpaceOver q x y f).ι =
        (mappingSpaceOver (oppositeNerveProjection q) (opObjEquiv.symm y)
          (opObjEquiv.symm x) f.op).ι ≫ R ∧ HasSimplicialHomotopyInverse r :=
    HigherAlgebra.SimplicialSet.exists_fullSubcategory_hasSimplicialHomotopyInverse hi
      (fun _ _ e ↦ edgeOver_iff_of_edge (p := q) (f := f) e) (reversal_edgeOver q f hR)
  obtain ⟨r, hr, hi'⟩ := h
  exact ⟨R, r, hR, hr, hi'⟩

end ReverseMappingSpaces

/-- The exact comparison, allowing the composite operation to be given by an equality. -/
def compares {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) (z : C _⦋0⦌) {x y : C _⦋0⦌} (e : Edge x y)
    {S T U : B} (f : T ⟶ U) (h : S ⟶ U) : Prop :=
  letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x h : SSet.{u}),
    γ ≫ (moduleMappingSpace q z x h).ι = (moduleMappingSpace q z y f).ι ≫
      rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) ∧ HasSimplicialHomotopyInverse γ

section Ordinary

local notation "G" => toSimplicialGeometricHomotopyCategory
local notation "V" => HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex

variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
  {L M N : B} {x y z : C _⦋0⦌} {e : Edge x y} {a : L ⟶ M}

/-- Reversal carries postcomposition by the opposite edge to enriched precomposition. -/
theorem reversal_postcompose (e : Edge x y) (z : C _⦋0⦌) :
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    (G).map (rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e)) ≫
      (reversalIso x z).hom ≫ (rightMappingSpaceHomotopyIso x z).hom =
    (reversalIso y z).hom ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C z) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at h
  simp only [reversalIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  rw [rightMappingSpaceHomotopyIso_postcompose_assoc, h]

/-- Postcomposition by the opposite edge restricts strictly to the prescribed summands. -/
theorem exists_restricted_map (he : EdgeOver q e a) (f : M ⟶ N) (z : C _⦋0⦌) :
    letI : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    ∃ γ : (moduleMappingSpace q z y f : SSet.{u}) ⟶ (moduleMappingSpace q z x (a ≫ f) : SSet.{u}),
      γ ≫ (moduleMappingSpace q z x (a ≫ f)).ι = (moduleMappingSpace q z y f).ι ≫
        rightMappingSpacePostcompose (opObjEquiv.symm z) (opEdge e) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have he' : EdgeOver (oppositeNerveProjection q) (opEdge e) a.op :=
    (edgeOver_oppositeNerveProjection q a _).2 (by rw [opEdge_edge, Equiv.apply_symm_apply]; exact he)
  rw [moduleMappingSpace_eq, moduleMappingSpace_eq]
  exact ⟨_, mappingSpaceOverPostcompose_ι (opObjEquiv.symm z) (opEdge e) he'
    (show f.op ≫ a.op = (a ≫ f).op from rfl)⟩

/-- The comparison over a prescribed operation is ordinary enriched precomposition
on that summand, with equivalence detected on the opposite map. -/
theorem exists_ordinary_comparison (he : EdgeOver q e a) (f : M ⟶ N) (z : C _⦋0⦌) :
    ∃ θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z (a ≫ f) : SSet.{u}),
      (G).map θ ≫ (G).map (mappingSpaceOver q x z (a ≫ f)).ι ≫
          (rightMappingSpaceHomotopyIso x z).hom =
        (G).map (mappingSpaceOver q y z f).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V C z) ∧
      (compares q z e f (a ≫ f) ↔ HasSimplicialHomotopyInverse θ) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have kan {A D : B} (g : A ⟶ D) (w : C _⦋0⦌) :
      (moduleMappingSpace q z w g : SSet.{u}).KanComplex := by
    rw [moduleMappingSpace_eq]
    infer_instance
  obtain ⟨γ, hγ⟩ := exists_restricted_map he f z
  obtain ⟨R, r, hR, hr, hi⟩ := exists_reversal_over q f y z
  obtain ⟨S, s, hS, hs, hj⟩ := exists_reversal_over q (a ≫ f) x z
  obtain ⟨i, hi₁, hi₂⟩ := hi
  refine ⟨i ≫ γ ≫ s, ?_, ?_⟩
  · have hi' := (map_into_kan_eq_iff_homotopy_of_geometric_localization G _ _).2 hi₂
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at hi'
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← (G).map_comp_assoc s _,
      hs, Functor.map_comp, hS, Category.assoc, ← (G).map_comp_assoc γ _, hγ, Functor.map_comp,
      Category.assoc, reversal_postcompose, ← hR, ← (G).map_comp_assoc _ R, ← hr,
      Functor.map_comp, Category.assoc, ← Category.assoc ((G).map i) ((G).map r), hi', Category.id_comp]
  · have hI := (isIso_toKanHomotopyCategory_map_iff_of_kan i).2 ⟨r, hi₂, hi₁⟩
    have hJ := (isIso_toKanHomotopyCategory_map_iff_of_kan s).2 hj
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp, Functor.map_comp,
      isIso_comp_left_iff, isIso_comp_right_iff, isIso_toKanHomotopyCategory_map_iff_of_kan]
    constructor
    · rintro ⟨δ, hδ, h⟩
      have hEq := (cancel_mono (moduleMappingSpace q z x (a ≫ f)).ι).1 (hδ.trans hγ.symm)
      exact hEq ▸ h
    · exact fun h ↦ ⟨γ, hγ, h⟩

end Ordinary

end HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal
