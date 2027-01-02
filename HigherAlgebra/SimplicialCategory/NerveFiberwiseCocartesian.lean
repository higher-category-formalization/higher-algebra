module

public import HigherAlgebra.SimplicialCategory.NerveCocartesian

import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import HigherAlgebra.SimplicialSet.VertexFiberComparison
import HigherToposTheory.Chapter1.FibrantSimplicialCategories
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.KanSuspensionDelooping
-- Needed for the private lemmas on maps into the mapping spaces of an ordinary category.
import all HigherAlgebra.SimplicialCategory.NerveCocartesian

/-!
# CoCartesian edges in nerves of simplicial categories over ordinary categories

Let `C` be a simplicial category with Kan mapping spaces and `P` a simplicial functor from `C`
into an ordinary category `E`. An edge `e` of the nerve of `C` from `A` to `B` is coCartesian for
`toNerve P` if for every `D : C` and every morphism `g : P(B) ⟶ P(D)` in `E`, precomposition with
`e` induces a weak equivalence between the strict fibers of the mapping spaces
(`isCocartesianEdge_toNerve_of_fiberWeakEquivalence`). This generalizes the criterion in
`HigherAlgebra.SimplicialCategory.NerveCocartesian`, which requires a pullback in each degree. If
there are enough such edges, then `toNerve P` is a coCartesian fibration
(`isCocartesianFibration_toNerve`).
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.CoherentNerve (baseObj baseMap baseMap_map comp constSimplex
  edgeOver_toNerve_iff toNerve toNerve_app_yonedaEquiv)
open HigherToposTheory.NativeCoherentOpposite (opHom)
open LeanFormalizations.Quasicategories (isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- A square of Kan complexes whose vertical maps are Kan fibrations is homotopy Cartesian if it
induces weak equivalences between the fibers of the vertical maps. -/
private theorem isHomotopyCartesian_of_fibers {X Y A B : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [A.KanComplex] [B.KanComplex] {f : X ⟶ Y} {p : X ⟶ A} {q : Y ⟶ B} {h : A ⟶ B}
    [HomotopicalAlgebra.Fibration p] [HomotopicalAlgebra.Fibration q] (sq : CommSq f p q h)
    (hf : ∀ a : A _⦋0⦌, ∃ (F F' : SSet.{u}) (i : F ⟶ X) (i' : F' ⟶ Y) (k : F ⟶ F'),
      IsPullback i (stdSimplex.isTerminalObj₀.from F) p (SSet.const a) ∧
        IsPullback i' (stdSimplex.isTerminalObj₀.from F') q (SSet.const (h.app _ a)) ∧
          k ≫ i' = i ≫ f ∧ simplicialGeometricWeakEquivalences k) :
    IsHomotopyCartesian f p q h := by
  rw [isHomotopyCartesian_iff_of_fibration sq]
  have : (pullback q h).KanComplex := HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd q h)
  refine (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((SimplicialSet.geometricWeakEquivalence_iff_vertexFiberMap _ (pullback.lift_snd f p sq.w)
        (fun x ↦ isHomotopyPullback_of_isPullback (IsPullback.of_hasPullback _ _)
          (.inr KanModelStructure.rightProper))
        fun x ↦ isHomotopyPullback_of_isPullback (IsPullback.of_hasPullback _ _)
          (.inr KanModelStructure.rightProper)).2 fun a ↦ ?_))
  obtain ⟨F, F', i, i', k, h₁, h₂, hk, hk'⟩ := hf a
  have h₃ : IsPullback
      (pullback.lift i' (SSet.const a) (by rw [h₂.w, SSet.comp_const, SSet.const_comp]))
      (stdSimplex.isTerminalObj₀.from F') (pullback.snd q h) (SSet.const a) := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback q h)
    · rw [pullback.lift_fst, SSet.const_comp]
      exact h₂
    · rw [pullback.lift_snd, SSet.comp_const]
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk h₁.isoPullback h₃.isoPullback ?_)).1 hk'
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.vertexFiberMap, hk, h₁.w, SSet.comp_const]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Strict fibers and the criterion for `toNerve P` -/

section SimplicialOverOrdinary

variable {E : Type u} [SmallCategory E] {C : SmallSimplicialCategory.{u}}
  (P : C ⟶ discreteSimplicialCategory (Cat.of E))

/-- The strict fiber of `P.map A B : (A ⟶[SSet] B) ⟶ (P.obj A ⟶[SSet] P.obj B)` over a morphism
`g : baseObj P A ⟶ baseObj P B` in `E`. The module `NerveMappingSpaceProduct` has a private copy
`homOver`. -/
@[expose] def homFiber {A B : C} (g : baseObj P A ⟶ baseObj P B) :
    (A ⟶[SSet.{u}] B).Subcomplex where
  obj _ := Set.ofPred fun σ ↦ baseMap P σ = g
  map {_ _} s σ hσ := (baseMap_map P s σ).trans hσ

/-- The fiber of the map of mapping spaces over `g` is a pullback. -/
private theorem isPullback_homFiber {A B : C} {g : baseObj P A ⟶ baseObj P B}
    {v : (P.obj A ⟶[SSet.{u}] P.obj B) _⦋0⦌} (h : v = g) :
    IsPullback (homFiber P g).ι (stdSimplex.isTerminalObj₀.from _) (P.map A B) (SSet.const v) := by
  subst h
  have hv (n) (x : (Δ[0] : SSet.{u}).obj n) : (SSet.const v).app n x = v :=
    discreteSimplicialHom_restrict (C := Cat.of E) _ v
  have w : (homFiber P v).ι ≫ P.map A B =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const v := by
    ext n x
    exact x.2.trans (hv n ((stdSimplex.isTerminalObj₀.from _).app n x)).symm
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst ?_)
    (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s m hm _ ↦ (cancel_mono (homFiber P v).ι).1 (hm.trans (Subcomplex.lift_ι _ _).symm)⟩⟩
  rintro n _ ⟨x, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).trans
    (hv n (s.snd.app n x))

/-- The strict fibers of a mapping space that is a Kan complex are Kan complexes. -/
theorem kanComplex_homFiber {A B : C} [(A ⟶[SSet.{u}] B).KanComplex]
    (g : baseObj P A ⟶ baseObj P B) : (homFiber P g : SSet.{u}).KanComplex := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : HomotopicalAlgebra.Fibration (stdSimplex.isTerminalObj₀.from (homFiber P g : SSet.{u})) :=
    (HomotopicalAlgebra.fibration_iff _).2
      (MorphismProperty.of_isPullback (isPullback_homFiber P (g := g) rfl)
        ((HomotopicalAlgebra.fibration_iff _).1 (CoherentNerve.fibration_to_hom _)))
  exact HomotopicalAlgebra.isFibrant_of_fibration
    (stdSimplex.isTerminalObj₀.from (homFiber P g : SSet.{u}))

/-- The map `baseMap P` respects composition. This is a copy of the private lemma
`HigherAlgebra.CoherentNerve.baseMap_comp` in `NerveMappingSpaceProduct`. -/
private theorem baseMap_comp {A B D : C} {n : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{u}] B).obj n)
    (g : (B ⟶[SSet.{u}] D).obj n) : baseMap P (comp f g) = baseMap P f ≫ baseMap P g :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp A B D) n)
    ((f, g) : ((A ⟶[SSet.{u}] B) ⊗ (B ⟶[SSet.{u}] D)).obj n)

private theorem baseMap_constSimplex {A B : C} (m : (A ⟶[SSet.{u}] B) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) : baseMap P (constSimplex m n) = baseMap P m :=
  baseMap_map P _ m

/-- Precomposition with a vertex `m : (A ⟶[SSet] B) _⦋0⦌` on strict mapping-space fibers. -/
@[expose] def precompFiberMap {A B D : C} (m : (A ⟶[SSet.{u}] B) _⦋0⦌)
    (g : baseObj P B ⟶ baseObj P D) :
    (homFiber P g : SSet.{u}) ⟶ (homFiber P (baseMap P m ≫ g) : SSet.{u}) where
  app n := ↾fun χ ↦ ⟨comp (constSimplex m n) χ.val, by
    change baseMap P _ = _
    rw [baseMap_comp, baseMap_constSimplex, χ.property]⟩
  naturality k l α := by
    refine ConcreteCategory.hom_ext _ _ fun χ ↦ Subtype.ext ?_
    exact (congrArg (fun f ↦ comp f _) (map_constSimplex m α.unop).symm).trans
      (NatTrans.naturality_apply (eComp SSet.{u} A B D) α
        ((constSimplex m k, χ.val) : ((A ⟶[SSet.{u}] B) ⊗ (B ⟶[SSet.{u}] D)).obj k))

/-- If `C` has Kan mapping spaces and precomposition with `e : A ⟶ B` induces a simplicial
geometric weak equivalence on every strict mapping-space fiber over `E`, then `e` is coCartesian
for `toNerve P`. -/
theorem isCocartesianEdge_toNerve_of_fiberWeakEquivalence
    (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex) {A B : C} (e : CoherentNerveEdge A B)
    (h : ∀ (D : C) (g : baseObj P B ⟶ baseObj P D),
      simplicialGeometricWeakEquivalences (precompFiberMap P (coherentNerveEdgeEquiv A B e) g)) :
    IsCocartesianEdge (toNerve P) e.val := by
  let m := coherentNerveEdgeEquiv A B e
  let l := (A ⟶[SSet.{u}] B).unitHomEquiv.symm m
  have h1 : e.op = coherentNerveEdgeOfPoint (C := NativeCoherentOpposite.O C) (b := op B)
      (c := op A) l := by
    refine Eq.trans ?_ (coherentNerveEdgeOfPoint_eq (C := NativeCoherentOpposite.O C) (b := op B)
      (c := op A) l).symm
    refine (Equiv.eq_symm_apply _).2 ((coherentNerveEdgeEquiv_op e).trans ?_)
    exact (Equiv.apply_symm_apply (A ⟶[SSet.{u}] B).unitHomEquiv _).symm
  have hF (x y : NativeCoherentOpposite.O C) :
      HomotopicalAlgebra.Fibration ((opHom P).map x y) :=
    have : (y.unop ⟶[SSet.{u}] x.unop).KanComplex := hC y.unop x.unop
    CoherentNerve.fibration_to_hom (P.map y.unop x.unop)
  have h2 : IsCartesianEdge (simplicialNerveFunctor.map (opHom P)) e.op.val := by
    rw [h1]
    refine (isPCartesianEdge_coherentNerveEdgeOfPoint_iff (opHom P)
      (fun x y ↦ hC y.unop x.unop) (fun x y ↦ CoherentNerve.kanComplex_hom y.unop x.unop) hF
      (b := op B) (c := op A) l).2 fun D ↦ ?_
    have : (D ⟶[SSet.{u}] op B).KanComplex := hC B D.unop
    have : (D ⟶[SSet.{u}] op A).KanComplex := hC A D.unop
    have : ((opHom P).obj D ⟶[SSet.{u}] (opHom P).obj (op B)).KanComplex :=
      CoherentNerve.kanComplex_hom (P.obj B) (P.obj D.unop)
    have : ((opHom P).obj D ⟶[SSet.{u}] (opHom P).obj (op A)).KanComplex :=
      CoherentNerve.kanComplex_hom (P.obj A) (P.obj D.unop)
    have := hF D (op B)
    have := hF D (op A)
    refine isHomotopyCartesian_of_fibers (enrichedHomPostcompose_commSq (C :=
      NativeCoherentOpposite.O C) (opHom P) D (b := op B) (c := op A) l) fun g ↦
        ⟨_, _, _, _, precompFiberMap P m g, isPullback_homFiber P (A := B) (B := D.unop) rfl,
          isPullback_homFiber P (A := A) (B := D.unop) ?_, ?_, h D.unop g⟩
    · rw [enrichedHomPostcompose_formula]
      exact congrArg (· ≫ g) (baseMap_constSimplex P m _)
    · exact (congrArg ((homFiber P g).ι ≫ ·) (enrichedHomPostcompose_formula
        (C := NativeCoherentOpposite.O C) D (b := op B) (c := op A) l)).symm
  have natural : SSet.opFunctor.map (simplicialNerveFunctor.map P) ≫ (coherentNerveOpIso _).hom =
      (coherentNerveOpIso C).hom ≫ simplicialNerveFunctor.map (opHom P) := rfl
  have hp : SSet.opFunctor.map (toNerve P) = (coherentNerveOpIso C).hom ≫
      simplicialNerveFunctor.map (opHom P) ≫ (coherentNerveOpIso _).inv ≫
        SSet.opFunctor.map (discreteSimplicialNerveIso E).inv := by
    rw [← reassoc_of% natural, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  unfold IsCocartesianEdge
  rw [hp]
  exact isCartesianEdge_comp _ _ _ (isCartesianEdge_of_isIso _ _)
    (isCartesianEdge_comp _ _ _ h2 (isCartesianEdge_of_isIso _ _))

/-- If `C` has Kan mapping spaces and each morphism `α` of `E` with source under `A` lies under a
vertex of a mapping space such that precomposition with it gives weak equivalences on the strict
fibers, then the nerve of `C` is a coCartesian fibration over the nerve of `E`. -/
theorem isCocartesianFibration_toNerve (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex)
    (h : ∀ (A : C) (N : E) (α : baseObj P A ⟶ N), ∃ (B : C) (m : (A ⟶[SSet.{u}] B) _⦋0⦌),
      ComposableArrows.mk₁ (baseMap P m) = ComposableArrows.mk₁ α ∧
        ∀ (D : C) (g : baseObj P B ⟶ baseObj P D),
          simplicialGeometricWeakEquivalences (precompFiberMap P m g)) :
    IsCocartesianFibration (toNerve P) := by
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    simplicialNerve_quasicategory_of_isFibrant _ hC
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨(innerFibration_nerve_iff_quasicategory _).2 this, fun f x hx ↦ ?_⟩
  obtain ⟨M, N, α, hα⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv f)
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective x
  have hM : baseObj P (coherentNerveVertexEquiv C x) = M := by
    have h₀ : (toNerve P).app _ x = ComposableArrows.mk₀ _ :=
      ((edgeOver_toNerve_iff P (Edge.id x) _).2 rfl).source
    have h₁ : (toNerve P).app _ x = (nerve E).δ 1 (yonedaEquiv f) := by
      rw [yonedaEquiv_symm_comp] at hx
      exact (yonedaEquiv.symm_apply_eq.1 hx).trans
        (SSet.yonedaEquiv_naturality _ f).symm
    rw [hα] at h₁
    exact congrArg (fun c : ComposableArrows E 0 ↦ c.obj 0) (h₀.symm.trans h₁)
  subst hM
  obtain ⟨B, m, hm, h⟩ := h _ N α
  obtain ⟨y, rfl⟩ := (coherentNerveVertexEquiv C).surjective B
  obtain ⟨e, rfl⟩ := CoherentNerve.exists_coherentNerveEdgeEquiv_eq m
  refine ⟨e.toCoherentNerveEdge.val, ?_, ?_,
    isCocartesianEdge_toNerve_of_fiberWeakEquivalence P hC _ h⟩
  · exact (SSet.yonedaEquiv_symm_naturality_left _ _).trans
      (congrArg SSet.yonedaEquiv.symm e.src_eq)
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    exact (toNerve_app_yonedaEquiv P _).trans (hm.trans hα.symm)

end SimplicialOverOrdinary

end

end HigherAlgebra.SimplicialCategory
