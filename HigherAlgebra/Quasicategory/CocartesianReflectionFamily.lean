module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
-- The proof uses the private lemmas on disjoint unions of subcomplexes with initial vertices.
import all HigherAlgebra.Quasicategory.CocartesianCommaObject
-- The proof uses the private map of comma objects induced by `r` and two private lemmas on it,
-- `prop_fullSubcategory` and `edgeCone_joinStdIso_inv_comp`.
import all HigherAlgebra.Quasicategory.CocartesianReflection
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# CoCartesian lifts of left anodyne families

Let `r : B ⟶ S` be a map to a quasicategory, and let `T` consist of the objects of `B` over a class
`T'` of objects of `S`. Let `e i` be `r`-coCartesian edges with source `x`. We show that the edges
`e i` form a left anodyne family if their images in `S` do. The case of one edge is
`IsLeftAnodyneFamily.of_comp_of_isCocartesianEdge`.

A left anodyne map from a discrete simplicial set to a quasicategory decomposes the target into
parts with initial vertices. So the comma object of `B` is the union of the preimages of these
parts, and it is enough that the vertices `e i` are initial in them.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge boundaryConeInitialEdge
  boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso fullSubcategory
  isCocartesianEdge_iff_hasLift_firstOuterHorn simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (rightCommaLink)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary
  leftAnodyneExtensions leftFibrations prefixPointJoinBoundaryIso prefixPointJoinBoundaryIso_hom_ι
  prefixPointJoinStdIso simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B S X : SSet.{u}} {I : Type u}

private theorem discreteVertex_hom_ext {f g : nerve (Discrete I) ⟶ X}
    (h : ∀ i, discreteVertex i ≫ f = discreteVertex i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex I).some _ _ h

/-- A left anodyne map from a discrete simplicial set decomposes a quasicategory into subcomplexes
with initial vertices. -/
private theorem exists_initial_decomposition [X.Quasicategory] {j : nerve (Discrete I) ⟶ X}
    (hj : leftAnodyneExtensions j) : ∃ A : I → X.Subcomplex,
      (∀ (n : ℕ) (x : X _⦋n⦌), ∃! i, x ∈ (A i).obj (op ⦋n⦌)) ∧
        ∀ i, ∃ a : (A i : SSet.{u}) _⦋0⦌, IsInitial (A i : SSet.{u}) a ∧
          discreteVertex i ≫ j = SSet.const a.1 := by
  classical
  let D := (HigherToposTheory.discreteKan I).obj
  have : D.KanComplex := (HigherToposTheory.discreteKan I).property
  let c : nerve (Discrete I) ⟶ D :=
    Cofan.IsColimit.desc (nonempty_isColimit_discreteVertex I).some fun i ↦
      SSet.const (i : D _⦋0⦌)
  have hc (i) : discreteVertex i ≫ c = SSet.const (i : D _⦋0⦌) :=
    Cofan.IsColimit.fac (nonempty_isColimit_discreteVertex I).some _ i
  have sq : CommSq c j (stdSimplex.isTerminalObj₀.from D) (stdSimplex.isTerminalObj₀.from X) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hD : leftFibrations (stdSimplex.isTerminalObj₀.from D) := by
    rintro _ _ _ ⟨l, hl⟩
    refine ⟨fun {f _} _ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := ‹D.KanComplex›.hornFilling f
    exact ⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have : sq.HasLift := (hj _ hD).sq_hasLift sq
  let k : X ⟶ D := sq.lift
  let A (i : I) : X.Subcomplex :=
    { obj n := {x | k.app n x = i}
      map g x hx := Set.mem_preimage.2 ((NatTrans.naturality_apply k g x).trans hx) }
  have hA (n : ℕ) (x : X _⦋n⦌) : ∃! i, x ∈ (A i).obj (op ⦋n⦌) := ⟨_, rfl, fun _ h ↦ h.symm⟩
  let v (i : I) : X _⦋0⦌ := SSet.yonedaEquiv (discreteVertex i ≫ j)
  have hv' (i) : discreteVertex i ≫ j = SSet.const (v i) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hv (i) : v i ∈ (A i).obj (op ⦋0⦌) := by
    have h : (SSet.const (k.app _ (v i)) : (Δ[0] : SSet.{u}) ⟶ D) = SSet.const (i : D _⦋0⦌) := by
      rw [← SSet.const_comp, ← hv', Category.assoc, sq.fac_left, hc]
    exact SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans (h.trans (SSet.yonedaEquiv_symm_zero _).symm))
  let w (i : I) : (A i : SSet.{u}) _⦋0⦌ := ⟨v i, hv i⟩
  refine ⟨A, hA, fun i ↦ ⟨w i, ?_, hv' i⟩⟩
  -- the other parts can be collapsed to the vertex
  obtain ⟨L, hL⟩ := exists_glue A hA fun l ↦ if h : l = i then
    eqToHom (by rw [h]) else (SSet.const (w i) : (A l : SSet.{u}) ⟶ (A i : SSet.{u}))
  have hL₁ : (A i).ι ≫ L = 𝟙 _ := by rw [hL, dite_eq_left rfl, eqToHom_refl]
  have hL₂ (l) : discreteVertex l ≫ j ≫ L = SSet.const (w i) := by
    have h : discreteVertex l ≫ j = SSet.const (w l) ≫ (A l).ι := hv' l
    rw [reassoc_of% h, hL]
    split_ifs with h
    · subst h
      rw [eqToHom_refl, Category.comp_id]
    · rw [SSet.comp_const]
  have : (A i : SSet.{u}).Quasicategory := ⟨fun n l σ h₀ h₁ ↦ by
    obtain ⟨τ, hτ⟩ := ‹X.Quasicategory›.hornFilling' (σ ≫ (A i).ι) h₀ h₁
    exact ⟨τ ≫ L, by rw [← Category.assoc, ← hτ, Category.assoc, hL₁, Category.comp_id]⟩⟩
  refine isInitial_of_leftAnodyneExtensions_point fun Y Z q hq ↦ ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (stdSimplex.isTerminalObj₀.from _ ≫ f) j q (L ≫ g) := ⟨by
    rw [Category.assoc, sq.w]
    refine discreteVertex_hom_ext fun l ↦ ?_
    rw [reassoc_of% (hL₂ l), ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (discreteVertex l ≫ _) (𝟙 _), Category.id_comp]⟩
  have : sq'.HasLift := (hj q hq).sq_hasLift sq'
  refine ⟨⟨(A i).ι ≫ sq'.lift, ?_, ?_⟩⟩
  · have h : (SSet.const (w i) : (Δ[0] : SSet.{u}) ⟶ (A i : SSet.{u})) ≫ (A i).ι =
        discreteVertex i ≫ j := (hv' i).symm
    rw [reassoc_of% h, sq'.fac_left, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (discreteVertex i ≫ _) (𝟙 _), Category.id_comp]
  · rw [Category.assoc, sq'.fac_right, reassoc_of% hL₁]

variable {T : ObjectProperty B.HomotopyCategory} {T' : ObjectProperty S.HomotopyCategory}
  {r : B ⟶ S} {x : B _⦋0⦌} {x' : S _⦋0⦌}

/-- A map from the boundary of a simplex to the comma object of `B` extends to the simplex if its
first vertex is a coCartesian edge and its image in the comma object of `S` extends. -/
private theorem exists_boundary_extension
    (hT : ∀ b : B _⦋0⦌, T (HomotopyCategory.mk b) ↔ T' (HomotopyCategory.mk (r.app (op ⦋0⦌) b)))
    {R : rightCommaLink T x ⟶ rightCommaLink T' x'}
    (hR : ∀ {Y : SSet.{u}} (f : Y ⟶ rightCommaLink T x),
      simplicialLeftConeFunctor.map (f ≫ R) ≫ rightCommaCone T' x' =
        simplicialLeftConeFunctor.map f ≫ rightCommaCone T x ≫ r)
    {m : ℕ} (f : (∂Δ[0 + m + 1] : SSet.{u}) ⟶ rightCommaLink T x)
    {v : (Δ[0] : SSet.{u}) ⟶ rightCommaLink T x}
    (hf : f.app (op ⦋0⦌) (boundaryFirstVertex (0 + m)) = SSet.yonedaEquiv v)
    (hc : IsCocartesianEdge r ((simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map v ≫ rightCommaCone T x))
    (b : Δ[0 + m + 1] ⟶ rightCommaLink T' x') (hb : ∂Δ[0 + m + 1].ι ≫ b = f ≫ R) :
    ∃ t : Δ[0 + m + 1] ⟶ rightCommaLink T x, ∂Δ[0 + m + 1].ι ≫ t = f ∧ t ≫ R = b := by
  let φ := simplicialLeftConeFunctor.map f ≫ rightCommaCone T x
  let ψ := simplicialLeftConeFunctor.map b ≫ rightCommaCone T' x'
  have hv : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + m)) ≫ f = v := by
    rw [SSet.yonedaEquiv_symm_comp, hf, Equiv.symm_apply_apply]
  have hφ : φ ≫ r = simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ ψ := by
    rw [Category.assoc, ← hR, ← hb, Functor.map_comp_assoc]
  -- the cone over the boundary is an outer horn whose first edge is coCartesian
  let e : simplicialLeftCone (∂Δ[0 + m + 1] : SSet.{u}) ≅ (Λ[0 + m + 2, 0] : SSet.{u}) :=
    prefixPointJoinBoundaryIso.{u} (0 + m + 1)
  let e' : simplicialLeftCone (Δ[0 + m + 1] : SSet.{u}) ≅ Δ[0 + m + 2] :=
    prefixPointJoinStdIso (0 + m + 1)
  have he : e.hom ≫ (horn (0 + m + 2) 0).ι =
      simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ e'.hom :=
    prefixPointJoinBoundaryIso_hom_ι _
  have sq : CommSq (e.inv ≫ φ) (horn (0 + m + 2) 0).ι r (e'.inv ≫ ψ) := ⟨by
    rw [← cancel_epi e.hom, reassoc_of% he, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hφ]⟩
  have hs : IsCocartesianEdge r (HigherToposTheory.firstOuterHornInitialEdge m ≫ e.inv ≫ φ) := by
    rw [← hv] at hc
    rw [← boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso m, Category.assoc]
    refine cast (congrArg (IsCocartesianEdge r) ?_) hc
    refine Eq.trans ?_ (congrArg (boundaryConeInitialEdge m ≫ ·) (e.hom_inv_id_assoc φ)).symm
    exact (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
      (Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _)).trans (Category.assoc _ _ _).symm
  have := (isCocartesianEdge_iff_hasLift_firstOuterHorn r _).1 hs m sq (by
    congr 1
    rw [← cancel_mono (horn (0 + m + 2) 0).ι, HigherToposTheory.firstOuterHornInitialEdge_ι]
    exact LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι m)
  let c := e'.hom ≫ sq.lift
  have h₁ : simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ c = φ := by
    rw [← Category.assoc, ← he, Category.assoc, sq.fac_left, Iso.hom_inv_id_assoc]
  have h₂ : c ≫ r = ψ := by rw [Category.assoc, sq.fac_right, Iso.hom_inv_id_assoc]
  have h₃ : (simplicialLeftConeDiagram.app _ ≫ c) ≫ r =
      (b ≫ rightCommaTarget T' _) ≫ (fullSubcategory S T').ι := by
    rw [Category.assoc, h₂, ← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone,
      Category.assoc]
    rfl
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (simplicialLeftConeDiagram.app _ ≫ c)
    fun y ↦ (hT _).2 (by
      have h := prop_fullSubcategory (b ≫ rightCommaTarget T' _) y
      rwa [← h₃] at h)
  obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone c g (by
    rw [← point_comp_map_rightCommaCone f]
    change _ = _ ≫ φ
    rw [← h₁, ← simplicialLeftConePoint.naturality_assoc]
    exact (Category.id_comp _).symm) hg.symm
  refine ⟨t, rightCommaLink_hom_ext ?_, rightCommaLink_hom_ext ?_⟩
  · rw [Functor.map_comp, Category.assoc, ht, h₁]
  · rw [hR, reassoc_of% ht, h₂]

/-- **CoCartesian lifts of left anodyne families.** Let `T` consist of the objects of `B` over the
class `T'` of objects of `S`. A family of `r`-coCartesian edges with source `x` is left anodyne if
its image in `S` is left anodyne. -/
theorem IsLeftAnodyneFamily.of_comp [S.Quasicategory] (hx' : r.app (op ⦋0⦌) x = x')
    (hT : ∀ b : B _⦋0⦌, T (HomotopyCategory.mk b) ↔ T' (HomotopyCategory.mk (r.app (op ⦋0⦌) b)))
    {e : I → ((Δ[1] : SSet.{u}) ⟶ B)} (hx : ∀ i, stdSimplex.δ 1 ≫ e i = SSet.const x)
    (hc : ∀ i, IsCocartesianEdge r (e i)) (h : IsLeftAnodyneFamily T' x' fun i ↦ e i ≫ r) :
    IsLeftAnodyneFamily T x e := by
  obtain ⟨j, hj, he⟩ := h
  have : (rightCommaLink T' x').Quasicategory := by
    have : (fullSubcategory S T' : SSet.{u}).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory T'
    exact (SSet.quasicategory_and_isofibration_of_isPullback
      (IsPullback.of_hasPullback (HigherToposTheory.simplicialUndercategoryProjection _) _)
      (HigherToposTheory.quasicategoryIsofibrations_of_isLeftFibration
        (HigherToposTheory.isLeftFibration_simplicialUndercategoryProjection _))).1
  obtain ⟨R, hR⟩ := exists_commaMap (T := T) (T' := T') hx' fun b ↦ (hT b).1
  have hij (i) : simplicialLeftConeFunctor.map (discreteVertex i ≫ j) ≫ rightCommaCone T' x' =
      edgeCone (e i ≫ r) (Δ[0] : SSet.{u}) := by
    refine (edgeCone_joinStdIso_inv_comp _).symm.trans (congrArg (edgeCone · _) ?_)
    refine (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
      (Functor.map_comp_assoc simplicialLeftConeFunctor _ j _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (he i)
  -- the vertices of the comma object of `B` given by the edges
  have ht (i) : ∃ t : (Δ[0] : SSet.{u}) ⟶ rightCommaLink T x,
      simplicialLeftConeFunctor.map t ≫ rightCommaCone T x = edgeCone (e i) _ ∧
        t ≫ R = discreteVertex i ≫ j := by
    obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (stdSimplex.δ 0 ≫ e i) fun y ↦
      (hT _).2 <| by
        have h := prop_fullSubcategory (discreteVertex i ≫ j ≫ rightCommaTarget T' x') y
        have h₁ := congrArg (simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ ·) (hij i)
        rw [diagram_comp_edgeCone, ← simplicialLeftConeDiagram.naturality_assoc,
          diagram_rightCommaCone, stdSimplex.isTerminalObj₀.hom_ext
            (stdSimplex.isTerminalObj₀.from _) (𝟙 _)] at h₁
        have h' : (discreteVertex i ≫ j ≫ rightCommaTarget T' x') ≫ (fullSubcategory S T').ι =
            (stdSimplex.δ 0 ≫ e i) ≫ r := by
          simp only [Category.assoc]
          exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.id_comp _))
        rwa [h'] at h
    obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone (edgeCone (e i) Δ[0]) g
      ((point_comp_edgeCone _ _).trans (hx i)) (by
        rw [diagram_comp_edgeCone, hg, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
        exact Category.id_comp _)
    exact ⟨t, ht, rightCommaLink_hom_ext (by rw [hR, reassoc_of% ht, edgeCone_comp, hij])⟩
  choose t ht htR using ht
  obtain ⟨A, hA, hA'⟩ := exists_initial_decomposition hj
  choose a ha hja using hA'
  have hta (i) : R.app (op ⦋0⦌) (SSet.yonedaEquiv (t i)) = (a i).1 := by
    rw [← SSet.yonedaEquiv_comp, htR, hja, SSet.yonedaEquiv_const]
  let k : nerve (Discrete I) ⟶ rightCommaLink T x :=
    Cofan.IsColimit.desc (nonempty_isColimit_discreteVertex I).some t
  have hk (i) : discreteVertex i ≫ k = t i :=
    Cofan.IsColimit.fac (nonempty_isColimit_discreteVertex I).some t i
  refine ⟨k, leftAnodyneExtensions_of_isInitial (fun i ↦ (A i).preimage R)
    (fun n s ↦ hA n (R.app _ s))
    (fun i ↦ ⟨SSet.yonedaEquiv (t i), by
      change R.app (op ⦋0⦌) (SSet.yonedaEquiv (t i)) ∈ (A i).obj (op ⦋0⦌)
      rw [hta]
      exact (a i).2⟩) (fun i ↦ ?_) fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := ha i
    rw [isInitial_iff_boundary] at hi ⊢
    intro n f hf
    obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
    let B' := (A i).preimage R
    obtain ⟨g, hg⟩ : ∃ g : (∂Δ[0 + m + 1] : SSet.{u}) ⟶ (A i : SSet.{u}),
        g ≫ (A i).ι = (f ≫ B'.ι) ≫ R :=
      ⟨Subcomplex.lift _ (by rintro _ _ ⟨y, rfl⟩; exact (f.app _ y).2), Subcomplex.lift_ι _ _⟩
    have hv : (f ≫ B'.ι).app (op ⦋0⦌) (boundaryFirstVertex (0 + m)) = SSet.yonedaEquiv (t i) :=
      congrArg Subtype.val hf
    obtain ⟨b, hb⟩ := hi _ g (Subtype.ext ((ConcreteCategory.congr_hom (congr_app hg _) _).trans
      ((congrArg (R.app _) hv).trans (hta i))))
    obtain ⟨s, hs, hsR⟩ := exists_boundary_extension hT hR (f ≫ B'.ι) hv
      (((congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) (ht i)).trans
        (joinStdIso_inv_comp_edgeCone (e i))).symm ▸ hc i) (b ≫ (A i).ι)
          (by rw [← hg, ← hb, Category.assoc])
    refine ⟨Subcomplex.lift s ?_, ?_⟩
    · rintro _ _ ⟨y, rfl⟩
      have h : R.app _ (s.app _ y) = (b.app _ y).1 :=
        ConcreteCategory.congr_hom (congr_app hsR _) y
      exact Set.mem_preimage.2 (h ▸ (b.app _ y).2)
    · rw [← cancel_mono B'.ι, Category.assoc]
      exact (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hs
  · rw [hk]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv (t i)).symm.trans (SSet.yonedaEquiv_symm_zero _)
  · refine Eq.trans ?_ (joinStdIso_inv_comp_edgeCone (e i))
    rw [← ht, ← hk, Functor.map_comp, Category.assoc]
    exact Category.assoc _ _ _

end HigherAlgebra.Quasicategory
