module

public import HigherAlgebra.SimplicialCategory.TopologicalNerve
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
public import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentability
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Singular complexes of restrictions on discrete mapping data

This comparison lets a wide restriction of a topological category be recognized in its
coherent nerve by the allowed edges. The little-cubes wreath overcategory uses it for
the active and bijective pointed-map conditions.
-/

@[expose] public section


open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singEval_continuous
  singEval_discrete_const singEval_ext singEval_map singEval_simplicialMap singEval_singMk singMk)
open HigherToposTheory.TopologicalCategory (discreteSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology
noncomputable section

private def subspaceSimplex {X : CompactlyGeneratedWeakHausdorff.{u}} {s : Set X.obj}
    {n : SimplexCategoryᵒᵖ} (x : (cgSingular.obj X).obj n)
    (hx : ∀ t, singEval x t ∈ s) : (cgSingular.obj (cgSubspace X s)).obj n :=
  let f : C(SimplexCategory.toTop.{u}.obj n.unop, ↥s) :=
    ⟨fun t ↦ ⟨singEval x t, hx t⟩, (singEval_continuous x).codRestrict hx⟩
  haveI : T2Space (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  haveI : UCompactlyGeneratedSpace.{u} (SimplexCategory.toTop.{u}.obj n.unop) :=
    inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)))))
  singMk ⟨f, continuous_into_compactGeneration f⟩

private theorem subspaceSimplex_map {X : CompactlyGeneratedWeakHausdorff.{u}} {s : Set X.obj}
    {n : SimplexCategoryᵒᵖ} (x : (cgSingular.obj X).obj n)
    (hx : ∀ t, singEval x t ∈ s) :
    (cgSingular.map (cgSubspaceInclusion X s)).app n (subspaceSimplex x hx) = x := by
  apply singEval_ext
  intro t
  rw [singEval_map]
  change (singEval (subspaceSimplex x hx) t).val = singEval x t
  unfold subspaceSimplex
  rw [singEval_singMk]
  rfl

/-- Inclusion of a CGWH subspace induces a monomorphism on `cgSingular`. -/
instance mono_cgSingular_subspaceInclusion {X : CompactlyGeneratedWeakHausdorff.{u}} (s : Set X.obj) :
    Mono (cgSingular.map (cgSubspaceInclusion X s)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b h
  apply singEval_ext
  intro t
  have ht := congrArg (fun v ↦ singEval v t) h
  rw [singEval_map, singEval_map] at ht
  exact Subtype.ext ht

/-- A predicate on singular points that is constant on each simplex determines a vertex-spanned
subcomplex. This identifies that subcomplex with the singular complex of the CGWH subspace. -/
theorem singularRange_eq_vertexSpanned {X : CompactlyGeneratedWeakHausdorff.{u}} (s : Set X.obj)
    (hs : ∀ {n : SimplexCategoryᵒᵖ} (x : (cgSingular.obj X).obj n) (a b),
      singEval x a ∈ s → singEval x b ∈ s) :
    Subcomplex.range (cgSingular.map (cgSubspaceInclusion X s)) =
      vertexSpannedSubcomplex (fun x ↦ singEval x (simplexBasepoint ⦋0⦌) ∈ s) := by
  ext n x
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [singEval_simplicialMap, singEval_map]
    exact (singEval y _).property
  · intro hx
    let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ 0
    have h : singEval ((cgSingular.obj X).map i.op x) (simplexBasepoint ⦋0⦌) ∈ s := hx i
    rw [singEval_simplicialMap] at h
    have hx' : ∀ t, singEval x t ∈ s := fun _ ↦ hs x _ _ h
    exact ⟨subspaceSimplex x hx', subspaceSimplex_map x hx'⟩

/-- Lift an ordinary singular simplex of `S ⊆ X` to a singular simplex of the CGWH subspace
refinement `cgSubspace X S`. -/
def cgSubspaceSingularIn (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj (TopCat.of S)).obj n) : (cgSingular.obj (cgSubspace X S)).obj n := by
  have : T2Space (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have : UCompactlyGeneratedSpace.{u} (SimplexCategory.toTop.{u}.obj n.unop) :=
    inferInstanceAs (UCompactlyGeneratedSpace.{u}
      (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)))))
  let f : C(SimplexCategory.toTop.{u}.obj n.unop, S) := σ.down.hom
  exact singMk (X := cgSubspace X S) (n := n) ⟨f, continuous_into_compactGeneration f⟩

/-- The CG refinement of a subspace has exactly its ordinary singular simplices. -/
def cgSubspaceSingularIso (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) :
    cgSingular.obj (cgSubspace X S) ≅ TopCat.toSSet.obj (TopCat.of S) where
  hom := (cgSingularIso.app (cgSubspace X S)).hom ≫ TopCat.toSSet.map
    (@TopCat.ofHom _ _ (TopologicalSpace.compactlyGenerated.{u} S) inferInstance
      (cgSubspaceComparison X S))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom (cgSubspaceSingularIn X S)
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro σ
        apply singEval_ext
        intro t
        change singEval (cgSubspaceSingularIn X S ((TopCat.toSSet.obj (TopCat.of S)).map f σ)) t =
          singEval ((cgSingular.obj (cgSubspace X S)).map f (cgSubspaceSingularIn X S σ)) t
        rw [singEval_simplicialMap]
        unfold cgSubspaceSingularIn
        rw [singEval_singMk, singEval_singMk]
        rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply singEval_ext
    intro t
    change singEval (singMk _) t = singEval σ t
    rw [singEval_singMk]
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change singEval (cgSubspaceSingularIn X S σ) t = σ.down.hom t
    unfold cgSubspaceSingularIn
    rw [singEval_singMk]
    rfl

/-- Pointwise evaluation of `(cgSubspaceSingularIso X S).hom` agrees with `singEval`. -/
theorem cgSubspaceSingularIso_apply (X : CompactlyGeneratedWeakHausdorff.{u}) (S : Set X.obj) (n : SimplexCategoryᵒᵖ)
    (σ : (cgSingular.obj (cgSubspace X S)).obj n) (t : SimplexCategory.toTop.{u}.obj n.unop) :
    ((cgSubspaceSingularIso X S).hom.app n σ).down.hom t = singEval σ t :=
  rfl

section SingularFibrationAndCartesianSquares

open HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

/-- Any map of CGWH spaces into a discrete target induces a Kan fibration on `cgSingular`. -/
theorem fibration_cgSingular_map_of_discrete {A B : CompactlyGeneratedWeakHausdorff.{u}}
    [DiscreteTopology B.obj] (f : A ⟶ B) : Fibration (cgSingular.map f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  let : (cgSingular.obj A).KanComplex := CWSpacesModelEquivalence.cgSingular_kanComplex A
  obtain ⟨l, hl⟩ := KanComplex.hornFilling top
  refine CommSq.HasLift.mk' ⟨l, hl.symm, ?_⟩
  let v : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i] := SSet.const (horn.distinguishedVertex i)
  have hv : v ≫ Λ[n + 1, i].ι = SSet.stdSimplex.map (⦋0⦌.const ⦋n + 1⦌ i) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have he : (v ≫ Λ[n + 1, i].ι) ≫ (l ≫ cgSingular.map f) =
      (v ≫ Λ[n + 1, i].ι) ≫ bottom := by
    calc
      _ = v ≫ (Λ[n + 1, i].ι ≫ l) ≫ cgSingular.map f := by
        rw [Category.assoc, Category.assoc]
      _ = v ≫ top ≫ cgSingular.map f := by rw [← hl]
      _ = _ := by rw [sq.w, Category.assoc]
  let a := SSet.yonedaEquiv (l ≫ cgSingular.map f)
  let b := SSet.yonedaEquiv bottom
  have hs : (cgSingular.obj B).map (⦋0⦌.const ⦋n + 1⦌ i).op a =
      (cgSingular.obj B).map (⦋0⦌.const ⦋n + 1⦌ i).op b := by
    rw [hv] at he
    have e := congrArg SSet.yonedaEquiv he
    dsimp only [a, b]
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
    exact e
  let t := simplexBasepoint.{u} ⦋0⦌
  have e := congrArg (fun x ↦ singEval x t) hs
  rw [singEval_simplicialMap, singEval_simplicialMap] at e
  apply SSet.yonedaEquiv.injective
  apply singEval_ext
  intro y
  let q := SimplexCategory.toTop.{u}.map (⦋0⦌.const ⦋n + 1⦌ i) t
  have hconst (x : (cgSingular.obj B).obj (op ⦋n + 1⦌))
      (s r : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌) : singEval x s = singEval x r := by
    obtain ⟨s⟩ := s
    obtain ⟨r⟩ := r
    let g : Convexity.StdSimplex ℝ (Fin (n + 2)) → B.obj :=
      fun z ↦ singEval x (ULift.up z)
    have hg : Continuous g := (singEval_continuous x).comp continuous_uliftUp
    exact (isPreconnected_range hg).subsingleton (Set.mem_range_self s) (Set.mem_range_self r)
  exact (hconst a y q).trans (e.trans (hconst b y q).symm)

/-- Lift each horn in a chart containing its base simplex. The pullback square
puts the entire given horn in the chosen chart. -/
private theorem fibration_of_simplexCharts {I : Type u} {X Y : SSet.{u}} (f : X ⟶ Y)
    (X₀ Y₀ : I → SSet.{u}) (i : ∀ t, X₀ t ⟶ X) (j : ∀ t, Y₀ t ⟶ Y)
    (q : ∀ t, X₀ t ⟶ Y₀ t) (hq : ∀ t, Fibration (q t))
    (hs : ∀ t, IsPullback (i t) (q t) f (j t))
    (hc : ∀ (n : ℕ) (σ : Δ[n] ⟶ Y), ∃ t, ∃ σ₀ : Δ[n] ⟶ Y₀ t, σ₀ ≫ j t = σ) :
    Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  obtain ⟨t, bottom₀, hb⟩ := hc (n + 1) bottom
  let top₀ := (hs t).lift top (Λ[n + 1, k].ι ≫ bottom₀) (by
    rw [Category.assoc, hb]
    exact sq.w)
  have sq₀ : CommSq top₀ Λ[n + 1, k].ι (q t) bottom₀ :=
    ⟨(hs t).lift_snd _ _ _⟩
  let : HasLiftingProperty Λ[n + 1, k].ι (q t) :=
    (SSet.modelCategoryQuillen.fibration_iff (q t)).1 (hq t) _ (by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨n, ⟨k⟩⟩)
  refine CommSq.HasLift.mk' ⟨sq₀.lift ≫ i t, ?_, ?_⟩
  · rw [← Category.assoc, sq₀.fac_left, (hs t).lift_fst]
  · rw [Category.assoc, (hs t).w, ← Category.assoc, sq₀.fac_right, hb]

/-- The first projection from a product of simplicial sets is a Kan fibration
when the second factor is Kan. -/
private theorem fibration_prod_fst_of_kan (A B : SSet.{u}) [B.KanComplex] :
    Fibration (Limits.prod.fst : A ⨯ B ⟶ A) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  obtain ⟨v, hv⟩ := KanComplex.hornFilling (top ≫ Limits.prod.snd)
  refine CommSq.HasLift.mk' ⟨Limits.prod.lift bottom v, ?_, Limits.prod.lift_fst _ _⟩
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, sq.w]
  · rw [Category.assoc, Limits.prod.lift_snd, hv]

private theorem isPullback_topChart {X Y : TopCat.{u}} (f : X ⟶ Y) (s : Set Y) :
    IsPullback (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥(f ⁻¹' s) ⟶ X)
      (TopCat.ofHom ⟨fun x ↦ ⟨f x.val, x.property⟩,
        (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        TopCat.of ↥(f ⁻¹' s) ⟶ TopCat.of ↥s)
      f (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥s ⟶ Y) := by
  let i : TopCat.of ↥(f ⁻¹' s) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of ↥s ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of ↥(f ⁻¹' s) ⟶ TopCat.of ↥s :=
    TopCat.ofHom ⟨fun x ↦ ⟨f x.val, x.property⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have w : i ≫ f = q ≫ j := rfl
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun c ↦ ?_) ?_ ?_ ?_⟩⟩
  · have hm (x : c.pt) : c.fst x ∈ f ⁻¹' s := by
      change f (c.fst x) ∈ s
      exact (ConcreteCategory.congr_hom c.condition x).symm ▸ (c.snd x).property
    exact TopCat.ofHom ⟨fun x ↦ ⟨c.fst x, hm x⟩, c.fst.hom.continuous.subtype_mk hm⟩
  · intro _
    rfl
  · intro c
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom c.condition x
  · intro c a hi _
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hi x

/-- An open partition of the target can be tested one stratum at a time. -/
theorem fibration_topSingular_of_openPartition {I : Type u} {X Y : TopCat.{u}} (f : X ⟶ Y)
    (s : I → Set Y) (hs : ∀ i, IsOpen (s i)) (hcover : ∀ y, ∃ i, y ∈ s i)
    (hdisjoint : ∀ i j y, y ∈ s i → y ∈ s j → i = j)
    (h : ∀ i, Fibration (TopCat.toSSet.map
      (TopCat.ofHom ⟨fun x : ↥(f ⁻¹' s i) ↦ (⟨f x.val, x.property⟩ : ↥(s i)),
        (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        TopCat.of ↥(f ⁻¹' s i) ⟶ TopCat.of ↥(s i)))) :
    Fibration (TopCat.toSSet.map f) := by
  let X₀ (i : I) := TopCat.of ↥(f ⁻¹' s i)
  let Y₀ (i : I) := TopCat.of ↥(s i)
  let i (a : I) : X₀ a ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j (a : I) : Y₀ a ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q (a : I) : X₀ a ⟶ Y₀ a := TopCat.ofHom
    ⟨fun x ↦ ⟨f x.val, x.property⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply fibration_of_simplexCharts (TopCat.toSSet.map f) (TopCat.toSSet.obj ∘ X₀)
    (TopCat.toSSet.obj ∘ Y₀) (fun a ↦ TopCat.toSSet.map (i a))
    (fun a ↦ TopCat.toSSet.map (j a)) (fun a ↦ TopCat.toSSet.map (q a)) h
  · intro a
    exact (isPullback_topChart f (s a)).map TopCat.toSSet
  · intro n σ
    let σ' := SSet.yonedaEquiv σ
    let D := SimplexCategory.toTop.{u}.obj ⦋n⦌
    let : PathConnectedSpace D :=
      Homeomorph.ulift.symm.pathConnectedSpace (X := Convexity.StdSimplex ℝ (Fin (n + 1)))
    let y : D := ULift.up (Convexity.StdSimplex.single 0)
    obtain ⟨a, ha⟩ := hcover (σ'.down.hom y)
    have hp : ∀ x : D, σ'.down.hom x ∈ s a := by
      let g := σ'.down.hom
      have hopen : IsOpen (g ⁻¹' s a) := (hs a).preimage g.continuous
      have hclosed : IsClosed (g ⁻¹' s a) := by
        rw [← isOpen_compl_iff, ← Set.preimage_compl]
        have he : (s a)ᶜ = ⋃ b : {b : I // b ≠ a}, s b.val := by
          ext z
          constructor
          · intro hz
            obtain ⟨b, hb⟩ := hcover z
            exact Set.mem_iUnion.2 ⟨⟨b, fun e ↦ hz (e ▸ hb)⟩, hb⟩
          · intro hz hz'
            obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
            exact b.property (hdisjoint b.val a z hb hz')
        rw [he]
        exact (isOpen_iUnion fun (b : {b : I // b ≠ a}) ↦ hs b.val).preimage g.continuous
      have he : g ⁻¹' s a = Set.univ :=
        @IsClopen.eq_univ D _ inferInstance _ ⟨hclosed, hopen⟩ ⟨y, ha⟩
      intro x
      change x ∈ g ⁻¹' s a
      rw [he]
      exact Set.mem_univ x
    let σ₀ : (TopCat.toSSet.obj (Y₀ a)).obj (op ⦋n⦌) :=
      ⟨TopCat.ofHom ⟨fun z ↦ ⟨σ'.down.hom z, hp z⟩, σ'.down.hom.continuous.subtype_mk _⟩⟩
    exact ⟨a, SSet.yonedaEquiv.symm σ₀, by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl⟩

/-- A map of spaces admitting a global topological product chart induces a Kan fibration on
`TopCat.toSSet`. -/
theorem fibration_topSingular_of_productChart {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : TopCat.{u}) (e : X ≃ₜ (Y × F)) (he : ∀ x, (e x).1 = f x) :
    Fibration (TopCat.toSSet.map f) := by
  let e₀ : X ≅ Y ⨯ F :=
    TopCat.isoOfHomeo e ≪≫ (TopCat.prodIsoProd Y F).symm
  have e₀_fst : e₀.hom ≫ Limits.prod.fst = f := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((TopCat.prodIsoProd Y F).inv ≫ Limits.prod.fst) (e x) = f x
    rw [← TopCat.prodIsoProd_hom_fst, Iso.inv_hom_id_assoc]
    exact he x
  let E := PreservesLimitPair.iso TopCat.toSSet Y F
  let s := TopCat.toSSet.mapIso e₀ ≪≫ E
  have h₀ : E.hom ≫ Limits.prod.fst = TopCat.toSSet.map (Limits.prod.fst : Y ⨯ F ⟶ Y) := by
    rw [← PreservesLimitPair.iso_inv_fst TopCat.toSSet Y F, Iso.hom_inv_id_assoc]
  have hmap : TopCat.toSSet.map f = s.hom ≫ Limits.prod.fst := by
    change TopCat.toSSet.map f = (TopCat.toSSet.map e₀.hom ≫ E.hom) ≫ Limits.prod.fst
    rw [Category.assoc, h₀, ← TopCat.toSSet.map_comp, e₀_fst]
  have : (TopCat.toSSet.obj F).KanComplex := singularSet_kanComplex F
  have : Fibration (Limits.prod.fst : TopCat.toSSet.obj Y ⨯ TopCat.toSSet.obj F ⟶
      TopCat.toSSet.obj Y) := fibration_prod_fst_of_kan _ _
  rw [hmap]
  infer_instance

end SingularFibrationAndCartesianSquares

end

end HigherAlgebra.Topology

end

universe u

namespace HigherAlgebra.Topology

noncomputable section

section NonPublicCartesianHelpers

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra
  LeanFormalizations.Quasicategories Limits MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

/-- Subspace inclusion in `TopCat`. -/
def subIncl {X : Type u} [TopologicalSpace X] (P : X → Prop) :
    TopCat.of (Subtype P) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private theorem fibration_empty_top {X Y : TopCat.{u}} (f : X ⟶ Y) (h : ∀ _ : X, False) :
    Fibration (TopCat.toSSet.map f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {top _} _ ↦ False.elim ?_⟩
  exact h ((top.app (op ⦋0⦌) (horn.distinguishedVertex i)).down.hom
    (ULift.up (Convexity.StdSimplex.single 0)))

/-- Inclusion of an open-partition clopen stratum induces a Kan fibration on `TopCat.toSSet`. -/
theorem fibration_stratum {X I : Type u} [TopologicalSpace X] (r : X → I)
    (ho : ∀ i, IsOpen (r ⁻¹' {i})) (a : I) :
    Fibration (TopCat.toSSet.map (subIncl (fun x ↦ r x = a))) := by
  let f := subIncl (fun x ↦ r x = a)
  let s (b : I) : Set (TopCat.of X) := r ⁻¹' {b}
  apply fibration_topSingular_of_openPartition f s ho (fun x ↦ ⟨r x, rfl⟩)
    (fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂)
  intro b
  let q : TopCat.of ↥(f ⁻¹' s b) ⟶ TopCat.of ↥(s b) := TopCat.ofHom
    ⟨fun x ↦ ⟨f x.val, x.property⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  change Fibration (TopCat.toSSet.map q)
  by_cases e : a = b
  · subst b
    let j : TopCat.of ↥(s a) ⟶ TopCat.of ↥(f ⁻¹' s a) :=
      TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, x.property⟩, x.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    have : IsIso q := ⟨j, rfl, rfl⟩
    infer_instance
  · exact fibration_empty_top q fun x ↦ e (x.val.property.symm.trans x.property)

/-- Pullback square in `TopCat` along the second projection of a product chart. -/
private theorem productGap {Y Z V F : TopCat.{u}} (l : Y ≃ₜ (F × V)) (g : Z ⟶ V) :
    IsPullback
      (TopCat.ofHom ⟨fun x : F × Z ↦ l.symm (x.1, g x.2),
        l.symm.continuous.comp (continuous_fst.prodMk (g.hom.continuous.comp continuous_snd))⟩ :
        TopCat.of (F × Z) ⟶ Y)
      (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (F × Z) ⟶ Z)
      (TopCat.ofHom ⟨fun y ↦ (l y).2, continuous_snd.comp l.continuous⟩ : Y ⟶ V) g := by
  let a : TopCat.of (F × Z) ⟶ Y := TopCat.ofHom ⟨fun x ↦ l.symm (x.1, g x.2),
    l.symm.continuous.comp (continuous_fst.prodMk (g.hom.continuous.comp continuous_snd))⟩
  let b : TopCat.of (F × Z) ⟶ Z := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let q : Y ⟶ V := TopCat.ofHom ⟨fun y ↦ (l y).2, continuous_snd.comp l.continuous⟩
  have w : a ≫ q = b ≫ g := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg Prod.snd (l.apply_symm_apply (x.1, g x.2))
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun c ↦ TopCat.ofHom
    ⟨fun x ↦ ((l (c.fst x)).1, c.snd x),
    (continuous_fst.comp (l.continuous.comp c.fst.hom.continuous)).prodMk
      c.snd.hom.continuous⟩) ?_ (fun _ ↦ rfl) ?_⟩⟩
  · intro c
    apply ConcreteCategory.hom_ext
    intro x
    apply l.injective
    exact (l.apply_symm_apply _).trans (Prod.ext rfl (ConcreteCategory.congr_hom c.condition x).symm)
  · intro c t h₁ h₂
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ (ConcreteCategory.congr_hom h₂ x)
    exact congrArg (fun z : F × V ↦ z.1) ((l.apply_symm_apply ((t x).1, g (t x).2)).symm.trans
      (congrArg l (ConcreteCategory.congr_hom h₁ x)))

/-- Homotopy-Cartesian singular square from a product-chart factorization up to homotopy
equivalence. -/
theorem singularEval {X Y Z V F : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X (F × Z))
    (l : Y ≃ₜ (F × V)) (a : X ⟶ Y) (b : X ⟶ Z) (q : Y ⟶ V) (g : Z ⟶ V)
    (ha : ∀ x, l (a x) = ((e x).1, g (e x).2))
    (hb : ∀ x, b x = (e x).2) (hq : ∀ y, q y = (l y).2) :
    IsHomotopyCartesian (TopCat.toSSet.map a) (TopCat.toSSet.map b)
      (TopCat.toSSet.map q) (TopCat.toSSet.map g) := by
  have h : q = TopCat.ofHom ⟨fun y ↦ (l y).2, continuous_snd.comp l.continuous⟩ :=
    ConcreteCategory.hom_ext _ _ hq
  subst q
  let t : X ⟶ TopCat.of (F × Z) := TopCat.ofHom e.toFun
  have aux (r : TopCat.of (F × Z) ⟶ Y) (s : TopCat.of (F × Z) ⟶ Z)
      (q : Y ⟶ V) (hp : IsPullback r s q g) (hr : t ≫ r = a) (hs : t ≫ s = b)
      (hql : ∀ y, q y = (l y).2) :
      IsHomotopyCartesian (TopCat.toSSet.map a) (TopCat.toSSet.map b)
        (TopCat.toSSet.map q) (TopCat.toSSet.map g) := by
    have hP := hp.map TopCat.toSSet
    have := singularSet_kanComplex X
    have := singularSet_kanComplex Y
    have := singularSet_kanComplex Z
    have := singularSet_kanComplex V
    have := fibration_topSingular_of_productChart q F (l.trans (Homeomorph.prodComm _ _))
      (fun y ↦ (hql y).symm)
    subst a b
    rw [Functor.map_comp, Functor.map_comp]
    have w := hP.w
    have sq : CommSq (TopCat.toSSet.map t ≫ TopCat.toSSet.map r)
        (TopCat.toSSet.map t ≫ TopCat.toSSet.map s) (TopCat.toSSet.map q) (TopCat.toSSet.map g) :=
      ⟨by rw [Category.assoc, w, Category.assoc]⟩
    apply (isHomotopyCartesian_iff_of_fibration sq).2
    have gap : pullback.lift _ _ sq.w = TopCat.toSSet.map t ≫ hP.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
    have : IsIso (toKanHomotopyCategory.map (TopCat.toSSet.map t)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv e)
    have := kanComplex_of_isPullback
      (IsPullback.of_hasPullback (TopCat.toSSet.map q) (TopCat.toSSet.map g))
    rw [gap, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
    infer_instance
  refine aux _ _ _ (productGap l g) ?_ ?_ (fun _ ↦ rfl)
  · apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg l.symm (ha x).symm).trans (l.symm_apply_apply _)
  · exact ConcreteCategory.hom_ext _ _ fun x ↦ (hb x).symm

/-- Horizontal pasting equivalence for homotopy-Cartesian squares of Kan complexes. -/
theorem pasteEval_iff {X Y Z U V W : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    [U.KanComplex] [V.KanComplex] [W.KanComplex]
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : U ⟶ V} {d : V ⟶ W}
    {x : X ⟶ U} {y : Y ⟶ V} {z : Z ⟶ W}
    (s : CommSq a x y c) (h : IsHomotopyCartesian b y z d) :
    IsHomotopyCartesian a x y c ↔ IsHomotopyCartesian (a ≫ b) x z (c ≫ d) := by
  have t : CommSq (a ≫ b) x z (c ≫ d) :=
    ⟨by rw [Category.assoc, h.toCommSq.w, ← Category.assoc, s.w, Category.assoc]⟩
  obtain ⟨R, hR⟩ := h.exists_replacement
  let P := IsPullback.of_hasPullback R.p d
  let Q := IsPullback.of_hasPullback R.p (c ≫ d)
  have S := Q.of_right' P
  let T : KanFibrationReplacement y :=
    ⟨pullback R.p d, R.gap h.toCommSq, pullback.snd _ _, R.gap_snd _,
      (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback P
        ((SSet.modelCategoryQuillen.fibration_iff _).1 R.fibration)), hR⟩
  have eq : T.gap s = R.gap t ≫ S.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [KanFibrationReplacement.gap_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      change a ≫ R.gap h.toCommSq = _
      apply pullback.hom_ext
      · rw [Category.assoc, KanFibrationReplacement.gap_fst, Category.assoc,
          IsPullback.lift_fst, KanFibrationReplacement.gap_fst, Category.assoc]
      · rw [Category.assoc, KanFibrationReplacement.gap_snd, Category.assoc,
          IsPullback.lift_snd, ← Category.assoc, KanFibrationReplacement.gap_snd, s.w]
    · rw [KanFibrationReplacement.gap_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        KanFibrationReplacement.gap_snd]
  have := kanComplex_of_isPullback Q
  have : Fibration T.p := T.fibration
  have := kanComplex_of_isPullback (IsPullback.of_hasPullback T.p c)
  have iso : HasSimplicialHomotopyInverse (T.gap s) ↔
      HasSimplicialHomotopyInverse (R.gap t) := by
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, eq, Functor.map_comp,
      ← isIso_toKanHomotopyCategory_map_iff_of_kan]
    exact isIso_comp_right_iff _ _
  exact ⟨fun l ↦ (isHomotopyCartesian_iff_exists t).2
    ⟨R, iso.mp (l.hasSimplicialHomotopyInverse_gap T)⟩,
    fun r ↦ (isHomotopyCartesian_iff_exists s).2
    ⟨T, iso.mpr (r.hasSimplicialHomotopyInverse_gap R)⟩⟩

/-- Right cancellation for homotopy-Cartesian squares of Kan complexes. -/
theorem cancelEval {X Y Z U V W : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    [U.KanComplex] [V.KanComplex] [W.KanComplex]
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : U ⟶ V} {d : V ⟶ W}
    {x : X ⟶ U} {y : Y ⟶ V} {z : Z ⟶ W}
    (s : CommSq a x y c) (h : IsHomotopyCartesian b y z d)
    (t : IsHomotopyCartesian (a ≫ b) x z (c ≫ d)) :
    IsHomotopyCartesian a x y c :=
  (pasteEval_iff s h).2 t

/-- Canonical comparison map between pullbacks along `b : Q ⟶ Y` induced by `CommSq l x y r`. -/
def spanGap {Q X Y U V : SSet.{u}} {x : X ⟶ Y} {y : U ⟶ V} {l : X ⟶ U} {r : Y ⟶ V}
    (s : CommSq l x y r) (b : Q ⟶ Y) :
    pullback x b ⟶ pullback y (b ≫ r) :=
  pullback.lift (pullback.fst x b ≫ l) (pullback.snd x b)
    (by rw [Category.assoc, s.w, ← Category.assoc, pullback.condition, Category.assoc])

private theorem spanGap_equiv {P Q X Y U V : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] [U.KanComplex] [V.KanComplex]
    {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y} {y : U ⟶ V}
    {l : X ⟶ U} {r : Y ⟶ V} [Fibration x] [Fibration y] (s : CommSq l x y r)
    (h : IsHomotopyCartesian a p x b)
    (h' : IsHomotopyCartesian (a ≫ l) p y (b ≫ r)) :
    HasSimplicialHomotopyInverse (spanGap s b) := by
  have := kanComplex_of_isPullback (IsPullback.of_hasPullback x b)
  have := kanComplex_of_isPullback (IsPullback.of_hasPullback y (b ≫ r))
  have e : pullback.lift a p h.toCommSq.w ≫ spanGap s b =
      pullback.lift (a ≫ l) p h'.toCommSq.w := by
    unfold spanGap
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have i := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((isHomotopyCartesian_iff_of_fibration h.toCommSq).1 h)
  have j := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((isHomotopyCartesian_iff_of_fibration h'.toCommSq).1 h')
  rw [← e, Functor.map_comp] at j
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ((isIso_comp_left_iff _ _).mp j)

private theorem spanFiber_equiv {P Q X Y U V : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] [U.KanComplex] [V.KanComplex]
    {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y} {y : U ⟶ V}
    {l : X ⟶ U} {r : Y ⟶ V} [Fibration x] [Fibration y] (s : CommSq l x y r)
    (h : IsHomotopyCartesian a p x b)
    (h' : IsHomotopyCartesian (a ≫ l) p y (b ≫ r))
    {K : SSet.{u}} [K.KanComplex] (j : K ⟶ Q) :
    HasSimplicialHomotopyInverse (spanGap s (j ≫ b)) := by
  have P₀ := IsPullback.of_hasPullback x b
  have P₁ := IsPullback.of_hasPullback x (j ≫ b)
  have T := P₁.of_right' P₀
  have := kanComplex_of_isPullback P₀
  have := kanComplex_of_isPullback P₁
  have : Fibration (pullback.snd x b) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback P₀
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  have R : IsHomotopyCartesian (pullback.fst x b ≫ l) (pullback.snd x b) y (b ≫ r) := by
    have sq : CommSq (pullback.fst x b ≫ l) (pullback.snd x b) y (b ≫ r) :=
      ⟨by rw [Category.assoc, s.w, ← Category.assoc, pullback.condition, Category.assoc]⟩
    exact (isHomotopyCartesian_iff_of_fibration sq).2 (spanGap_equiv s h h')
  have t := (pasteEval_iff T.toCommSq R).mp (isHomotopyCartesian_of_isPullback T)
  rw [← Category.assoc, IsPullback.lift_fst, ← Category.assoc j b r] at t
  exact (isHomotopyCartesian_iff_of_fibration t.toCommSq).1 t

private theorem replacedSquare {P Q X Y : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y}
    (h : IsHomotopyCartesian a p x b) (R : KanFibrationReplacement x) :
    IsHomotopyCartesian (a ≫ R.i) p R.p b := by
  have : R.obj.KanComplex := isFibrant_of_fibration R.p
  have sq : CommSq (a ≫ R.i) p R.p b := ⟨by rw [Category.assoc, R.fac, h.toCommSq.w]⟩
  exact (isHomotopyCartesian_iff_of_fibration sq).2 (h.hasSimplicialHomotopyInverse_gap R)

theorem replacedFiber_equiv {P Q X Y U V : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] [U.KanComplex] [V.KanComplex]
    {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y} {y : U ⟶ V}
    {l : X ⟶ U} {r : Y ⟶ V}
    (h : IsHomotopyCartesian a p x b)
    (h' : IsHomotopyCartesian (a ≫ l) p y (b ≫ r))
    (R : KanFibrationReplacement x) (T : KanFibrationReplacement y)
    {m : R.obj ⟶ T.obj} (s : CommSq m R.p T.p r) (hm : R.i ≫ m = l ≫ T.i)
    {K : SSet.{u}} [K.KanComplex] (j : K ⟶ Q) :
    HasSimplicialHomotopyInverse (spanGap s (j ≫ b)) := by
  have : R.obj.KanComplex := isFibrant_of_fibration R.p
  have : T.obj.KanComplex := isFibrant_of_fibration T.p
  apply spanFiber_equiv s (replacedSquare h R) _ j
  rw [Category.assoc, hm, ← Category.assoc]
  exact replacedSquare h' T

/-- Fiberwise homotopy equivalence of Kan-fibration replacements along pullbacks over `b : Q ⟶ Y`. -/
def ComparesFibers {Q X Y U V : SSet.{u}}
    (x : X ⟶ Y) (y : U ⟶ V) (l : X ⟶ U) (r : Y ⟶ V) (b : Q ⟶ Y) : Prop :=
  ∃ (R : KanFibrationReplacement x) (T : KanFibrationReplacement y)
    (m : R.obj ⟶ T.obj) (s : CommSq m R.p T.p r), R.i ≫ m = l ≫ T.i ∧
      ∀ {K : SSet.{u}} [K.KanComplex] (j : K ⟶ Q),
        HasSimplicialHomotopyInverse (spanGap s (j ≫ b))

theorem comparesFibers {P Q X Y U V : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] [U.KanComplex] [V.KanComplex]
    {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y} {y : U ⟶ V}
    {l : X ⟶ U} {r : Y ⟶ V} (w : CommSq l x y r)
    (h : IsHomotopyCartesian a p x b)
    (h' : IsHomotopyCartesian (a ≫ l) p y (b ≫ r)) :
    ComparesFibers x y l r b := by
  obtain ⟨R, hR⟩ := KanFibrationReplacement.exists_anodyne x
  obtain ⟨T⟩ := KanFibrationReplacement.nonempty y
  have sq : CommSq (l ≫ T.i) R.i T.p (R.p ≫ r) :=
    ⟨by rw [Category.assoc, T.fac, w.w, ← Category.assoc, R.fac]⟩
  have : HasLiftingProperty R.i T.p :=
    hR T.p ((SSet.modelCategoryQuillen.fibration_iff _).1 T.fibration)
  have s : CommSq sq.lift R.p T.p r := ⟨sq.fac_right⟩
  exact ⟨R, T, sq.lift, s, sq.fac_left, fun j ↦ replacedFiber_equiv h h' R T s sq.fac_left j⟩

end NonPublicCartesianHelpers

end

end HigherAlgebra.Topology
