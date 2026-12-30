module

public import HigherToposTheory.Chapter5.CompactlyGeneratedDuality
-- The proof computes `uliftCatInfinityToLarge` on edges. Its definition is not exposed, and the
-- needed computations of its simplicial functor are private lemmas of that module.
import all HigherToposTheory.Chapter5.CompactlyGeneratedDuality

/-!
# Small quasicategories in the next universe

The functor `uliftCatInfinityToLarge` embeds the quasicategory of small quasicategories of one
universe in that of the next universe. We compute it on vertices and edges. It lifts a quasicategory
to the next universe, and it lifts the functor that is represented by an edge.

A subcategory of the quasicategory of quasicategories can be described by a condition on objects and
a condition on functors. If two such subcategories in the two universes have matching conditions,
then a simplex belongs to the first exactly when its image belongs to the second.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial MonoidalCategory

universe u

namespace HigherAlgebra.Quasicategory

attribute [local instance] coherentYonedaLiftObjectEnrichment

private theorem map_comp_homMap {A : Type*} [EnrichedCategory SSet.{u} A]
    {B C : SmallSimplicialCategory.{u}} {F : EnrichedFunctor SSet.{u} A B}
    {G : EnrichedFunctor SSet.{u} B C} {H : EnrichedFunctor SSet.{u} A C}
    (e : F.comp SSet.{u} G = H) {a b : A} {s t : C} (hs : G.obj (F.obj a) = s)
    (ht : G.obj (F.obj b) = t) (hs' : H.obj a = s) (ht' : H.obj b = t) :
    F.map a b ≫ homMap G hs ht =
      H.map a b ≫ eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) hs' ht') := by
  subst e hs ht
  exact (Category.assoc _ _ _).symm

/-- An edge of a coherent nerve and its lift to the next universe have the same enriched
morphism. -/
private theorem edge_lift (B : SmallSimplicialCategory.{u}) {x y : B}
    (e : CoherentNerveEdge x y) :
    ∃ e' : CoherentNerveEdge (C := coherentYonedaLift B) (ULift.up x) (ULift.up y),
      SSet.yonedaEquiv e'.val =
          (localUliftNerveIso B).hom.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv e.val)) ∧
        coherentNerveEdgeEquiv _ _ e' = ULift.up (coherentNerveEdgeEquiv x y e) := by
  obtain ⟨f, hx, hy⟩ := e
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  have hx' := (coherentNerveEdge_source _).symm.trans hx
  have hy' := (coherentNerveEdge_target _).symm.trans hy
  rw [Equiv.apply_symm_apply] at hx' hy'
  subst hx' hy'
  let t := (localUliftNerveIso B).hom.app (op ⦋1⦌) (ULift.up s)
  let F := uliftOrdinalEnrichedFunctor.{u, u + 1} 1
  have ht : F.comp _ t = enrichedFunctorTransport SSet.uliftFunctor.{u + 1, u}
      (localRelabel s) :=
    (EnrichedFunctor.precompEquiv_apply _ _ _ _ _).symm.trans
      (localNerveSimplexEquiv_precomp B (op ⦋1⦌) (ULift.up s))
  have h₀ : t.obj coherentIntervalSource = ULift.up (s.obj coherentIntervalSource) :=
    congrArg (fun G => G.obj coherentIntervalSource) ht
  have h₁ : t.obj coherentIntervalTarget = ULift.up (s.obj coherentIntervalTarget) :=
    congrArg (fun G => G.obj coherentIntervalTarget) ht
  refine ⟨⟨SSet.yonedaEquiv.symm t, ?_, ?_⟩, ?_, ?_⟩
  · rw [coherentNerveEdge_source, Equiv.apply_symm_apply, h₀]
  · rw [coherentNerveEdge_target, Equiv.apply_symm_apply, h₁]
  · refine (Equiv.apply_symm_apply _ _).trans ?_
    exact congrArg (fun z => (localUliftNerveIso B).hom.app (op ⦋1⦌) (ULift.up z))
      (Equiv.apply_symm_apply _ _).symm
  · refine (coherentNerveEdgeEquiv_apply (C := coherentYonedaLift B) _).trans ?_
    refine Eq.trans ?_ (congrArg ULift.up (coherentNerveEdgeEquiv_apply _).symm)
    have hp : coherentIntervalPathIso.hom = Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map coherentIntervalPathIso.hom ≫
          F.map coherentIntervalSource coherentIntervalTarget := by
      apply (cancel_mono coherentIntervalPathIso.inv).1
      ext d : 2
      ext s
      exact Subsingleton.elim (α := PUnit) _ _
    have hs := Equiv.apply_symm_apply SSet.yonedaEquiv s
    have ht' := Equiv.apply_symm_apply SSet.yonedaEquiv t
    have e := (congrArg (EnrichedFunctor.comp SSet.{u + 1} F) ht').trans ht
    have key := map_comp_homMap (B := cosimplicialThickening.{u + 1}.obj ⦋1⦌)
      (C := coherentYonedaLift B) e (a := coherentIntervalSource)
      (b := coherentIntervalTarget)
      ((congrArg (fun G => G.obj coherentIntervalSource) ht').trans h₀)
      ((congrArg (fun G => G.obj coherentIntervalTarget) ht').trans h₁) rfl rfl
    rw [eqToHom_refl, Category.comp_id] at key
    have h : homMap (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s)) (a := coherentIntervalSource)
        (b := coherentIntervalTarget) (congrArg (fun G => G.obj coherentIntervalSource) hs)
        (congrArg (fun G => G.obj coherentIntervalTarget) hs) = s.map _ _ := by
      generalize_proofs h₁ h₂
      generalize SSet.yonedaEquiv (SSet.yonedaEquiv.symm s) = r at hs h₁ h₂
      subst hs
      exact Category.comp_id _
    refine (congrArg (SSet.unitHomEquiv _) ((congrArg (· ≫ homMap _ _ _) hp).trans
      ((Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε _ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) key)))))).trans ?_
    exact (congrArg (fun g => ULift.up (SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫ g)))
      h).symm

/-- The lift of a small quasicategory to the next universe. -/
abbrev liftedQuasicategory (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u + 1} :=
  ⟨SSet.uliftFunctor.{u + 1, u}.obj C.1, (quasicategory_ulift_iff _).2 C.2⟩

private theorem exists_lifted_edge {C D : SmallQuasicategory.{u}}
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D) :
    ∃ f' : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from liftedQuasicategory C)
        (liftedQuasicategory D),
      SSet.yonedaEquiv f'.val =
          uliftCatInfinityToLarge.{u}.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv f.val)) ∧
        catInfinity.edgeEquiv _ _ f' =
          SSet.uliftFunctor.{u + 1, u}.map (catInfinity.edgeEquiv C D f) := by
  obtain ⟨e, h₁, h₂⟩ := edge_lift catInfinitySimplicial.{u} f
  refine ⟨e.map uliftCatToLargeSimplicial.{u}, ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact congrArg ((simplicialNerveFunctor.map uliftCatToLargeSimplicial.{u}).app (op ⦋1⦌)) h₁
  · refine Eq.trans (congrArg (catInfinity.homVertexEquiv _ _)
      ((coherentNerveEdgeEquiv_naturality uliftCatToLargeSimplicial.{u} e).trans
        (congrArg _ h₂))) ?_
    exact uliftCatHomIso_vertex C D _

private theorem map_lift {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (x : catInfinity.{u}.obj n) :
    catInfinity.{u + 1}.map a (uliftCatInfinityToLarge.{u}.app n (ULift.up x)) =
      uliftCatInfinityToLarge.{u}.app m (ULift.up (catInfinity.{u}.map a x)) :=
  (congrArg (fun g => g (ULift.up x)) (uliftCatInfinityToLarge.{u}.naturality a)).symm

private theorem vertexEquiv_lift (x : catInfinity.{u} _⦋0⦌) :
    catInfinity.vertexEquiv (uliftCatInfinityToLarge.{u}.app (op ⦋0⦌) (ULift.up x)) =
      liftedQuasicategory (catInfinity.vertexEquiv x) := by
  let f := constantNerveEdge (C := catInfinitySimplicial.{u}) (catInfinity.vertexEquiv x)
  have hf : catInfinity.{u}.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv f.val) =
      x := by
    rw [SSet.yonedaEquiv_naturality]
    exact catInfinity.vertexEquiv.injective f.property.1
  obtain ⟨f', h, -⟩ := exists_lifted_edge f
  refine (congrArg catInfinity.vertexEquiv ?_).trans f'.property.1
  refine (congrArg (fun z => uliftCatInfinityToLarge.{u}.app (op ⦋0⦌) (ULift.up z))
    hf).symm.trans ?_
  refine (map_lift _ _).symm.trans ((congrArg _ h).symm.trans ?_)
  exact SSet.yonedaEquiv_naturality _ _

/-- The inclusion of the quasicategory of small quasicategories in the next universe preserves and
detects membership in two subcategories with corresponding objects and functors. -/
theorem uliftCatInfinityToLarge_mem_iff {P : SmallQuasicategory.{u} → Prop}
    {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop}
    {P' : SmallQuasicategory.{u + 1} → Prop}
    {R' : ∀ C D : SmallQuasicategory.{u + 1}, (C.1 ⟶ D.1) → Prop}
    (hP : ∀ C, P' (liftedQuasicategory C) ↔ P C)
    (hR : ∀ (C D : SmallQuasicategory.{u}) (F : C.1 ⟶ D.1),
      R' (liftedQuasicategory C) (liftedQuasicategory D) (SSet.uliftFunctor.{u + 1, u}.map F) ↔
        R C D F) {n : SimplexCategoryᵒᵖ} (x : catInfinity.{u}.obj n) :
    uliftCatInfinityToLarge.{u}.app n (ULift.up x) ∈ (catInfinitySubcategory P' R').obj n ↔
      x ∈ (catInfinitySubcategory P R).obj n := by
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun θ => ?_)
  · refine (iff_of_eq (congrArg (fun z => P' (catInfinity.vertexEquiv z))
      (map_lift i.op x))).trans ?_
    rw [vertexEquiv_lift]
    exact hP _
  · refine (iff_of_eq (congrArg (fun z => catInfinity.EdgeSatisfies R' (SSet.yonedaEquiv.symm z))
      (map_lift θ.op x))).trans ?_
    let e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      SSet.yonedaEquiv.symm (catInfinity.{u}.map θ.op x)
    let f : CoherentNerveEdge (show catInfinitySimplicial.{u} from _) _ := ⟨e, rfl, rfl⟩
    obtain ⟨f', h₁, h₂⟩ := exists_lifted_edge f
    have h : SSet.yonedaEquiv.symm (uliftCatInfinityToLarge.{u}.app (op ⦋1⦌)
        (ULift.up (catInfinity.{u}.map θ.op x))) =
          f'.val := by
      rw [Equiv.symm_apply_eq, h₁]
      exact congrArg (fun z => uliftCatInfinityToLarge.{u}.app (op ⦋1⦌) (ULift.up z))
        (Equiv.apply_symm_apply _ _).symm
    refine Iff.trans (iff_of_eq (congrArg _ h)) ((catInfinity.edgeSatisfies_iff f').trans ?_)
    rw [h₂]
    exact (hR _ _ _).trans (catInfinity.edgeSatisfies_iff f).symm

end HigherAlgebra.Quasicategory
