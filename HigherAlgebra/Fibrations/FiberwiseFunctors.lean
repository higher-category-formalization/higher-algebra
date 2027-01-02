module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherAlgebra.Fibrations.InvertedCocartesianEdges
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter5.ConeLifting
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.SheafStalks
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# The right fibration of functors on the fibers of a coCartesian fibration

Let `q : Z ⟶ S` be a coCartesian fibration and let `E` be a quasicategory. Let `P s` be a property
of functors from the fiber `Z_s` to `E`. For a map `K ⟶ S` we consider the functors
`Z ×[S] K ⟶ E` that invert the coCartesian edges and have the property `P` on the fibers. The
vertices over `s` of the simplicial set `fiberwiseFunctors q P` are the functors on the fiber over
`s` with this property. If `P` is invariant under homotopy and stable under the transport functors,
this simplicial set is a right fibration over `S`, and its maps from `K` over `S` form the core of
the category of the functors on `Z ×[S] K` above.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Quasicategories HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocartesianSliceExponentials
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (rightFibrations sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
  LeanFormalizations.Quasicategories.simplicialSliceMonoidalClosed

variable {S Z E K L : SSet.{u}}

/-- The fiber of `q` over the image of a vertex `v` of `K`, as a part of the pullback to `K`. -/
def fiberToPullback (q : Z ⟶ S) (k : K ⟶ S) (v : K _⦋0⦌) :
    strictFiber q (k.app (op ⦋0⦌) v) ⟶ pullback q k :=
  pullback.lift (pullback.fst _ _) (SSet.const v) (by
    rw [pullback.condition, SSet.comp_const, SSet.const_comp])

/-- The map `fiberToPullback` lies over `Z`. -/
@[reassoc (attr := simp)]
theorem fiberToPullback_fst (q : Z ⟶ S) (k : K ⟶ S) (v : K _⦋0⦌) :
    fiberToPullback q k v ≫ pullback.fst q k = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The map `fiberToPullback` lies over the vertex `v` of `K`. -/
@[reassoc (attr := simp)]
theorem fiberToPullback_snd (q : Z ⟶ S) (k : K ⟶ S) (v : K _⦋0⦌) :
    fiberToPullback q k v ≫ pullback.snd q k = SSet.const v :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem fiberToPullback_restriction (q : Z ⟶ S) (i : K ⟶ L) (k : L ⟶ S) (v : K _⦋0⦌) :
    fiberToPullback q (i ≫ k) v ≫ pullbackRestriction q i k =
      fiberToPullback q k (i.app (op ⦋0⦌) v) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackRestriction_fst, fiberToPullback_fst]; rfl
  · simp only [Category.assoc, pullbackRestriction_snd, fiberToPullback_snd,
      fiberToPullback_snd_assoc, SSet.const_comp]

/-- The functors on `Z ×[S] K` that invert the edges with coCartesian image in `Z` and have the
property `P` on the fiber over each vertex of `K`. -/
structure IsFiberwiseFunctor (q : Z ⟶ S) (P : ∀ s : S _⦋0⦌, (strictFiber q s ⟶ E) → Prop)
    (k : K ⟶ S) (F : pullback q k ⟶ E) : Prop where
  inverts (e : (Δ[1] : SSet.{u}) ⟶ pullback q k) :
    IsCocartesianEdge q (e ≫ pullback.fst q k) → IsEquivalenceEdge (e ≫ F)
  property (v : K _⦋0⦌) : P _ (fiberToPullback q k v ≫ F)

variable {q : Z ⟶ S} {P : ∀ s : S _⦋0⦌, (strictFiber q s ⟶ E) → Prop}

private theorem IsFiberwiseFunctor.restrict {k : L ⟶ S} {F : pullback q k ⟶ E}
    (hF : IsFiberwiseFunctor q P k F) (i : K ⟶ L) :
    IsFiberwiseFunctor q P (i ≫ k) (pullbackRestriction q i k ≫ F) where
  inverts e he := by
    rw [← Category.assoc]
    exact hF.inverts _ (by rwa [Category.assoc, pullbackRestriction_fst])
  property v := by
    rw [fiberToPullback_restriction_assoc]
    exact hF.property _

/-- The property `IsFiberwiseFunctor` for the functor that corresponds to a map over `S`. -/
theorem IsFiberwiseFunctor.comp {k : K ⟶ S} {l : L ⟶ S} {g : Over.mk l ⟶ exponential q E}
    (hg : IsFiberwiseFunctor q P l (transposeEquiv q l E g)) (f : Over.mk k ⟶ Over.mk l) :
    IsFiberwiseFunctor q P k (transposeEquiv q k E (f ≫ g)) := by
  obtain ⟨i, hi⟩ : ∃ i : K ⟶ L, i = f.left := ⟨_, rfl⟩
  have hk : i ≫ l = k := hi ▸ Over.w f
  subst hk
  obtain rfl : Over.homMk i rfl = f := Over.OverMorphism.ext hi
  rw [transposeEquiv_precompose]
  exact hg.restrict i

private theorem isFiberwiseFunctor_congr {k k' : K ⟶ S} {g : Over.mk k ⟶ exponential q E}
    {g' : Over.mk k' ⟶ exponential q E} (h : g.left = g'.left)
    (hg : IsFiberwiseFunctor q P k (transposeEquiv q k E g)) :
    IsFiberwiseFunctor q P k' (transposeEquiv q k' E g') := by
  obtain rfl : k = k' := (Over.w g).symm.trans ((congrArg (· ≫ _) h).trans (Over.w g'))
  obtain rfl : g = g' := Over.OverMorphism.ext h
  exact hg

variable (q P) in
/-- The simplicial set over `S` whose maps from `K` over `S` are the functors on `Z ×[S] K` with
the property `IsFiberwiseFunctor`. -/
def fiberwiseFunctors : ((exponential q E).left).Subcomplex where
  obj n := {x | IsFiberwiseFunctor q P (SSet.yonedaEquiv.symm x ≫ (exponential q E).hom)
    (transposeEquiv q _ E (Over.homMk (SSet.yonedaEquiv.symm x)))}
  map {n m} f x hx := by
    have h : stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x =
        SSet.yonedaEquiv.symm ((exponential q E).left.map f x) := by
      exact (SSet.yonedaEquiv.symm_apply_eq.2 (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
          SSet.yonedaEquiv_symm_app_objEquiv_symm]; rfl)).symm
    let y := SSet.yonedaEquiv.symm x
    let t : Over.mk (stdSimplex.map f.unop ≫ y ≫ (exponential q E).hom) ⟶
      Over.mk (y ≫ (exponential q E).hom) := Over.homMk (stdSimplex.map f.unop) rfl
    exact isFiberwiseFunctor_congr (q := q) (P := P) h (IsFiberwiseFunctor.comp hx t)

variable (q P) in
/-- The projection of `fiberwiseFunctors q P` to the base. -/
abbrev fiberwiseFunctorsProj : (fiberwiseFunctors q P : SSet.{u}) ⟶ S :=
  (fiberwiseFunctors q P).ι ≫ (exponential q E).hom

/-- A map over `S` takes values in `fiberwiseFunctors q P` if and only if the corresponding functor
has the property `IsFiberwiseFunctor`. -/
theorem range_le_fiberwiseFunctors_iff {k : K ⟶ S} (g : Over.mk k ⟶ exponential q E) :
    Subcomplex.range g.left ≤ fiberwiseFunctors q P ↔
      IsFiberwiseFunctor q P k (transposeEquiv q k E g) := by
  have key {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ K)
      (h : Subcomplex.range g.left ≤ fiberwiseFunctors q P) :
      IsFiberwiseFunctor q P (x ≫ k) (pullbackRestriction q x k ≫ transposeEquiv q k E g) := by
    have h₁ := h _ ⟨SSet.yonedaEquiv x, rfl⟩
    have hx : SSet.yonedaEquiv.symm (g.left.app _ (SSet.yonedaEquiv x)) = x ≫ g.left := by
      rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp]
    have h₂ := isFiberwiseFunctor_congr (q := q) (P := P) (k' := x ≫ k)
      (g' := (Over.homMk x rfl : Over.mk (x ≫ k) ⟶ Over.mk k) ≫ g) hx h₁
    rwa [transposeEquiv_precompose] at h₂
  refine ⟨fun h ↦ ⟨fun e he ↦ ?_, fun v ↦ ?_⟩, fun h ↦ ?_⟩
  · have h₁ := (key (e ≫ pullback.snd q k) h).inverts
      (pullback.lift (e ≫ pullback.fst q k) (𝟙 _) (by
        rw [Category.assoc, pullback.condition, Category.id_comp, Category.assoc])) (by
        rwa [pullback.lift_fst])
    rwa [← Category.assoc, show pullback.lift _ _ _ ≫ pullbackRestriction q _ k = e by
      apply pullback.hom_ext <;> simp] at h₁
  · have h₀ : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = v := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have h₁ := (key (SSet.yonedaEquiv.symm v) h).property (SSet.yonedaEquiv (𝟙 _))
    rw [← Category.assoc, fiberToPullback_restriction] at h₁
    have h₂ : ∀ w : K _⦋0⦌, w = v → P _ (fiberToPullback q k w ≫ transposeEquiv q k E g) →
        P _ (fiberToPullback q k v ≫ transposeEquiv q k E g) := by rintro _ rfl h; exact h
    exact h₂ _ h₀ h₁
  · rintro n _ ⟨x, rfl⟩
    have hx : SSet.yonedaEquiv.symm x ≫ g.left = SSet.yonedaEquiv.symm (g.left.app n x) := by
      rw [SSet.yonedaEquiv_symm_comp]
    exact isFiberwiseFunctor_congr (q := q) (P := P) hx (IsFiberwiseFunctor.comp h
      (Over.homMk (SSet.yonedaEquiv.symm x) rfl : Over.mk (SSet.yonedaEquiv.symm x ≫ k) ⟶ _))

/-! ### The projection is a right fibration -/

variable [E.Quasicategory]

/-- The property `P` is stable under restriction along the transport functors of `q`. -/
def IsStableUnderTransport (q : Z ⟶ S) (P : ∀ s : S _⦋0⦌, (strictFiber q s ⟶ E) → Prop) : Prop :=
  ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t) ⦃T : strictFiber q s ⟶ strictFiber q t⦄
    ⦃H : strictFiber q s ⊗ Δ[1] ⟶ Z⦄, IsEdgeTransport q e T H → ∀ G, P t G → P s (T ≫ G)

/-- The properties at the fibers over the source and the target of an edge. -/
private theorem property_of_edge [S.Quasicategory] (hq : IsCocartesianFibration q)
    (hP : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P s F → P s G)
    (hT : IsStableUnderTransport q P) {k : K ⟶ S} {F : pullback q k ⟶ E}
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback q k,
      IsCocartesianEdge q (e ≫ pullback.fst q k) → IsEquivalenceEdge (e ≫ F))
    {v w : K _⦋0⦌} (e : Edge v w) (hw : P _ (fiberToPullback q k w ≫ F)) :
    P _ (fiberToPullback q k v ≫ F) := by
  obtain ⟨T, H, hH⟩ := exists_isEdgeTransport hq (e.map k)
  let C : strictFiber q (k.app (op ⦋0⦌) v) ⊗ Δ[1] ⟶ pullback q k :=
    pullback.lift H (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [hH.comp_eq, Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl)
  have h₀ : ι₀ ≫ C = fiberToPullback q k v := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hH.ι₀_comp, fiberToPullback_fst]
    · rw [Category.assoc, pullback.lift_snd, fiberToPullback_snd]
      change SSet.const _ ≫ SSet.yonedaEquiv.symm e.edge = _
      rw [SSet.const_comp, edge_app_zero e]
  have h₁ : ι₁ ≫ C = T ≫ fiberToPullback q k w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hH.ι₁_comp, Category.assoc, fiberToPullback_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, fiberToPullback_snd, SSet.comp_const]
      change SSet.const _ ≫ SSet.yonedaEquiv.symm e.edge = _
      rw [SSet.const_comp, edge_app_one e]
  have h := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt (H := C ≫ F) fun a ↦ by
    change IsEquivalenceEdge (_ ≫ C ≫ F)
    rw [← Category.assoc]
    refine hF _ ?_
    rw [Category.assoc, pullback.lift_fst]
    exact hH.isCocartesianEdge a
  rw [← Category.assoc, ← Category.assoc, h₀, h₁, Category.assoc] at h
  exact hP _ h.symm (hT _ hH _ hw)

private theorem nonempty_edge_last {n : ℕ} (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    Nonempty (Edge v (stdSimplex.obj₀Equiv.symm (Fin.last n))) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  exact ⟨Edge.mk (stdSimplex.edge n i (Fin.last n) (Fin.le_last i)) (by
    ext j; fin_cases j; rfl) (by ext j; fin_cases j; rfl)⟩

/-- The projection of `fiberwiseFunctors q P` is a right fibration. -/
theorem rightFibrations_fiberwiseFunctorsProj [S.Quasicategory] (hq : IsCocartesianFibration q)
    (hP : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P s F → P s G)
    (hT : IsStableUnderTransport q P) : rightFibrations (fiberwiseFunctorsProj q P) := by
  refine (isRightFibration_iff_rightFibrations _).1 fun n i hi ↦ ⟨fun {a b} sq ↦ ?_⟩
  let k : Δ[n + 1] ⟶ S := b
  let j : (Λ[n + 1, i] : SSet.{u}) ⟶ Δ[n + 1] := Λ[n + 1, i].ι
  let g : Over.mk (j ≫ k) ⟶ exponential q E := Over.homMk (a ≫ (fiberwiseFunctors q P).ι) (by
    rw [Category.assoc]; exact sq.w)
  have hg : IsFiberwiseFunctor q P (j ≫ k) (transposeEquiv q _ E g) :=
    (range_le_fiberwiseFunctors_iff g).1 (by
      rintro _ _ ⟨x, rfl⟩
      exact (a.app _ x).2)
  have hpb := (isPullback_pullbackRestriction q j k).flip
  have hj : IsCofinal j := isCofinal_of_isRightAnodyne
    fun _ _ q hq ↦ hq _ i hi
  have hc (e : (Δ[1] : SSet.{u}) ⟶ pullback q k) : IsCocartesianEdge (pullback.snd q k) e ↔
      IsCocartesianEdge q (e ≫ pullback.fst q k) :=
    isCocartesianEdge_iff_of_isPullback hq (IsPullback.of_hasPullback q k) e
  have hc' (e : (Δ[1] : SSet.{u}) ⟶ pullback q (j ≫ k)) :
      IsCocartesianEdge (pullback.snd q (j ≫ k)) e ↔
        IsCocartesianEdge q (e ≫ pullback.fst q (j ≫ k)) :=
    isCocartesianEdge_iff_of_isPullback hq (IsPullback.of_hasPullback q (j ≫ k)) e
  obtain ⟨G, hG, hGg⟩ := (restrictsEquivalently_of_isCofinal (E := E) hpb
    (isCocartesianFibration_of_isPullback (.of_hasPullback q k) hq) hj).exists_areHomotopic
      (F := transposeEquiv q _ E g) fun e he ↦ hg.inverts e ((hc' e).1 he)
  have : Mono j := inferInstanceAs (Mono (Subcomplex.ι _))
  have : Mono (pullbackRestriction q j k) := (MorphismProperty.monomorphisms _).of_isPullback
    hpb.flip (MorphismProperty.monomorphisms.infer_property j)
  obtain ⟨G', hG', hGG'⟩ := exists_areHomotopic_extension _ G hGg
  have hinv (e : (Δ[1] : SSet.{u}) ⟶ pullback q k)
      (he : IsCocartesianEdge q (e ≫ pullback.fst q k)) :
      IsEquivalenceEdge (e ≫ G') :=
    (isEquivalenceEdge_iff_of_areHomotopic (hGG'.comp_left e)).1 (hG e ((hc e).2 he))
  have hgood : IsFiberwiseFunctor q P k G' := by
    refine ⟨hinv, fun v ↦ ?_⟩
    obtain ⟨e⟩ := nonempty_edge_last v
    refine property_of_edge hq hP hT hinv e ?_
    have hl : stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) ∈
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨0, hi.ne, ?_⟩
      rintro ⟨x, hx⟩
      exact Fin.last_pos.ne' hx
    have h₁ := hg.property ⟨_, hl⟩
    rw [← hG', fiberToPullback_restriction_assoc] at h₁
    exact h₁
  let l : Over.mk k ⟶ exponential q E := (transposeEquiv q k E).symm G'
  have hl : Subcomplex.range l.left ≤ fiberwiseFunctors q P :=
    (range_le_fiberwiseFunctors_iff l).2 (by rwa [Equiv.apply_symm_apply])
  have hjl : (Over.homMk j rfl : Over.mk (j ≫ k) ⟶ Over.mk k) ≫ l = g :=
    (transposeEquiv q _ E).injective (by
      rw [transposeEquiv_precompose, Equiv.apply_symm_apply]; exact hG')
  refine ⟨⟨⟨Subcomplex.lift l.left hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fiberwiseFunctors q P).ι, Category.assoc, Subcomplex.lift_ι]
    exact congrArg Over.Hom.left hjl
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact Over.w l

/-! ### Maps over the base and cores of functor categories -/

/-- An edge of a product that is sent to an equivalence in each variable is sent to an
equivalence. -/
private theorem isEquivalenceEdge_lift_comp {A B : SSet.{u}} (G : A ⊗ B ⟶ E)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (g : (Δ[1] : SSet.{u}) ⟶ B)
    (hf : ∀ b, IsEquivalenceEdge (lift f (SSet.const b) ≫ G))
    (hg : ∀ a, IsEquivalenceEdge (lift (SSet.const a) g ≫ G)) :
    IsEquivalenceEdge (lift f g ≫ G) := by
  have h (i : Fin 3) {a b : (Δ[1] : SSet.{u}) ⟶ Δ[1]} (ha : stdSimplex.δ i ≫ stdSimplex.σ 1 = a)
      (hb : stdSimplex.δ i ≫ stdSimplex.σ 0 = b) :
      stdSimplex.δ i ≫ lift (stdSimplex.σ 1 ≫ f) (stdSimplex.σ 0 ≫ g) ≫ G =
        lift (a ≫ f) (b ≫ g) ≫ G := by
    rw [← Category.assoc, comp_lift, ← ha, ← hb, Category.assoc, Category.assoc]
  refine IsTriangle.isEquivalenceEdge_comp ⟨lift (stdSimplex.σ 1 ≫ f) (stdSimplex.σ 0 ≫ g) ≫ G,
    h 2 (a := 𝟙 _) (b := SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by decide) (by decide),
    h 0 (a := SSet.const (stdSimplex.obj₀Equiv.symm 1)) (b := 𝟙 _) (by decide) (by decide),
    (h 1 (a := 𝟙 _) (b := 𝟙 _) (by decide) (by decide)).trans
      (by rw [Category.id_comp, Category.id_comp])⟩ ?_ ?_
  · rw [Category.id_comp, SSet.const_comp]
    exact hf _
  · rw [Category.id_comp, SSet.const_comp]
    exact hg _

/-- A map to a functor category factors through the core of a full subcategory if and only if its
values have the property and it sends edges to equivalences. -/
private theorem exists_comp_equivalenceCore_functorSubcategory_iff {A T : SSet.{u}}
    {R : (A ⟶ E) → Prop} (G : A ⊗ T ⟶ E) :
    (∃ c : T ⟶ (equivalenceCore (functorSubcategory A E R : SSet.{u}) : SSet.{u}),
      c ≫ (equivalenceCore _).ι ≫ (functorSubcategory A E R).ι = curry G) ↔
      (∀ x : T _⦋0⦌, R (lift (𝟙 A) (SSet.const x) ≫ G)) ∧
        ∀ (t : (Δ[1] : SSet.{u}) ⟶ T) (a : A _⦋0⦌),
          IsEquivalenceEdge (lift (SSet.const a) t ≫ G) := by
  have := quasicategory_ihom A E
  have : (functorSubcategory A E R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hv (x : T _⦋0⦌) : (functionSpaceVertexEquiv A E).symm ((curry G).app (op ⦋0⦌) x) =
      lift (𝟙 A) (SSet.const x) ≫ G := by
    rw [← ColimitPreservingBifunctors.sliceLeft_uncurry, uncurry_curry]
    rfl
  have he (t : (Δ[1] : SSet.{u}) ⟶ T) : IsEquivalenceEdge (t ≫ curry G) ↔
      ∀ a : A _⦋0⦌, IsEquivalenceEdge (lift (SSet.const a) t ≫ G) := by
    rw [isEquivalenceEdge_iff_pointwise]
    refine forall_congr' fun a ↦ ?_
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x ↦ ?_, fun t ↦ (he t).1 ?_⟩
    · rw [← hv, ← hc]
      exact (mem_fullSubcategory_obj_zero _ _).1 (c.app _ x).1.2
    · rw [← hc, ← Category.assoc, ← Category.assoc]
      refine UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor ?_ _
      refine (isEquivalenceEdge_iff_nonempty_invStruct _).2 (edge_mem_equivalenceCore_iff.1 ?_)
      exact (c.app _ (SSet.yonedaEquiv t)).2
  · rintro ⟨h₁, h₂⟩
    have hr : Subcomplex.range (curry G) ≤ functorSubcategory A E R :=
      range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        change R ((functionSpaceVertexEquiv A E).symm ((curry G).app (op ⦋0⦌) x))
        rw [hv]
        exact h₁ x
    obtain ⟨c, hc⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge (Subcomplex.lift _ hr)
      fun e ↦ SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ (by
        refine (EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
        have h := (he (SSet.yonedaEquiv.symm e)).2 (h₂ _)
        rwa [SSet.yonedaEquiv_symm_comp] at h)
    exact ⟨c, by rw [← Category.assoc, hc, Subcomplex.lift_ι]⟩

/-- The comparison of `(Z ×[S] K) × T` with the pullback of `Z` to `K × T`. -/
def pullbackTensor (q : Z ⟶ S) (k : K ⟶ S) (T : SSet.{u}) :
    pullback q k ⊗ T ≅ pullback q (fst K T ≫ k) where
  hom := pullback.lift (fst _ _ ≫ pullback.fst q k) (pullback.snd q k ▷ T) (by
    rw [Category.assoc, pullback.condition, whiskerRight_fst_assoc])
  inv := lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ fst _ _) (by
    rw [pullback.condition, Category.assoc])) (pullback.snd _ _ ≫ snd _ _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem whiskerLeft_pullbackTensor (q : Z ⟶ S) (k : K ⟶ S) {T T' : SSet.{u}} (c : T ⟶ T') :
    (pullback q k ◁ c) ≫ (pullbackTensor q k T').hom =
      (pullbackTensor q k T).hom ≫ (Over.mk q ◁ (Over.homMk (K ◁ c) (whiskerLeft_fst_assoc _ _ _) :
        Over.mk (fst K T ≫ k) ⟶ Over.mk (fst K T' ≫ k))).left := by
  let f : Over.mk (fst K T ≫ k) ⟶ Over.mk (fst K T' ≫ k) :=
    Over.homMk (K ◁ c) (whiskerLeft_fst_assoc _ _ _)
  let a := (pullbackTensor q k T).hom
  have h₁ : (a ≫ (Over.mk q ◁ f).left) ≫ pullback.fst _ _ = a ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Over.whiskerLeft_left_fst (R := Over.mk q) f))
  have h₂ : (a ≫ (Over.mk q ◁ f).left) ≫ pullback.snd _ _ = a ≫ pullback.snd _ _ ≫ K ◁ c :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Over.whiskerLeft_left_snd (R := Over.mk q) f))
  apply pullback.hom_ext
  · refine Eq.trans ?_ h₁.symm
    simp [a, pullbackTensor]
  · refine Eq.trans ?_ h₂.symm
    simp [a, pullbackTensor, whisker_exchange]

/-- The functors on `Z ×[S] (K × T)` with the property `IsFiberwiseFunctor` correspond to the maps
from `T` to the core of the category of such functors on `Z ×[S] K`. -/
private theorem isFiberwiseFunctor_tensor_iff [S.Quasicategory] (hq : IsCocartesianFibration q)
    {T : SSet.{u}} (k : K ⟶ S) (F : pullback q (fst K T ≫ k) ⟶ E) :
    IsFiberwiseFunctor q P (fst K T ≫ k) F ↔
      ∃ c : T ⟶ (equivalenceCore
          (functorSubcategory (pullback q k) E (IsFiberwiseFunctor q P k) : SSet.{u}) : SSet.{u}),
        c ≫ (equivalenceCore _).ι ≫ (functorSubcategory _ E _).ι =
          curry ((pullbackTensor q k T).hom ≫ F) := by
  rw [exists_comp_equivalenceCore_functorSubcategory_iff]
  have hfib (v : K _⦋0⦌) (x : T _⦋0⦌) : fiberToPullback q k v ≫ lift (𝟙 _) (SSet.const x) ≫
      (pullbackTensor q k T).hom = fiberToPullback q (fst K T ≫ k) (v, x) := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ (fiberToPullback_fst q (fst K T ≫ k) (v, x)).symm
      simp [pullbackTensor]; rfl
    · refine Eq.trans ?_ (fiberToPullback_snd q (fst K T ≫ k) (v, x)).symm
      apply CartesianMonoidalCategory.hom_ext
      · simp [pullbackTensor]; rfl
      · simp [pullbackTensor]; rfl
  constructor
  · refine fun h ↦ ⟨fun x ↦ ⟨fun e he ↦ ?_, fun v ↦ ?_⟩, fun t a ↦ ?_⟩
    · have := h.inverts (e ≫ lift (𝟙 _) (SSet.const x) ≫ (pullbackTensor q k T).hom) (by
        simpa [pullbackTensor] using he)
      simpa only [Category.assoc] using this
    · have := h.property (v, x)
      rw [← hfib] at this
      exact this
    · rw [← Category.assoc]
      refine h.inverts _ ?_
      rw [show (lift (SSet.const a) t ≫ (pullbackTensor q k T).hom) ≫ pullback.fst _ _ =
        SSet.const ((pullback.fst q k).app _ a) by simp [pullbackTensor]]
      have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
      exact (isCocartesianEdge_iff_shared q _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨e', rfl⟩ : ∃ e', e' ≫ (pullbackTensor q k T).hom = e :=
        ⟨e ≫ (pullbackTensor q k T).inv, by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
      have he' : IsCocartesianEdge q ((e' ≫ fst _ _) ≫ pullback.fst q k) := by
        simpa [pullbackTensor] using he
      have h := isEquivalenceEdge_lift_comp ((pullbackTensor q k T).hom ≫ F) (e' ≫ fst _ _)
        (e' ≫ snd _ _) (fun b ↦ by
          have h := (h₁ b).inverts _ he'
          rwa [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h)
        (h₂ _)
      rwa [← comp_lift, lift_fst_snd, Category.comp_id, ← Category.assoc] at h
    · have := (h₁ v.2).property v.1
      rw [← Category.assoc, ← Category.assoc, Category.assoc (fiberToPullback q k v.1),
        hfib] at this
      exact this

/-- A family of maps over `S` with values in `fiberwiseFunctors q P`, as a map to the slice
exponential. -/
def familyToExponential {T : SSet.{u}} {k : K ⟶ S}
    (c : T ⟶ overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P))) :
    Over.mk (fst K T ≫ k) ⟶ exponential q E :=
  Over.homMk
    ((sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T c).1 ≫ (fiberwiseFunctors q P).ι)
    (by rw [Category.assoc]; exact (sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T c).2)

/-- The space of maps from `K` to `fiberwiseFunctors q P` over `S` is the core of the category of
functors on `Z ×[S] K` with the property `IsFiberwiseFunctor`. -/
theorem exists_iso_equivalenceCore [S.Quasicategory] (hq : IsCocartesianFibration q) (k : K ⟶ S) :
    ∃ e : overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P)) ≅
        (equivalenceCore
          (functorSubcategory (pullback q k) E (IsFiberwiseFunctor q P k) : SSet.{u}) : SSet.{u}),
      ∀ (T : SSet.{u}) (c : T ⟶ overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P))),
        c ≫ e.hom ≫ (equivalenceCore _).ι ≫ (functorSubcategory _ E _).ι =
          curry ((pullbackTensor q k T).hom ≫ transposeEquiv q _ E (familyToExponential c)) := by
  have hgood {T : SSet.{u}}
      (c : T ⟶ overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P))) :
      IsFiberwiseFunctor q P _ (transposeEquiv q _ E (familyToExponential c)) :=
    (range_le_fiberwiseFunctors_iff _).1 (by
      rintro _ _ ⟨x, rfl⟩
      exact ((sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T c).1.app _ x).2)
  obtain ⟨φ, hφ⟩ := (isFiberwiseFunctor_tensor_iff hq k _).1 (hgood (𝟙 _))
  have key (T : SSet.{u})
      (c : T ⟶ overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P))) :
      c ≫ φ ≫ (equivalenceCore _).ι ≫ (functorSubcategory _ E _).ι =
        curry ((pullbackTensor q k T).hom ≫ transposeEquiv q _ E (familyToExponential c)) := by
    have h₁ : familyToExponential c =
        (Over.homMk (K ◁ c) (whiskerLeft_fst_assoc _ _ _) :
          Over.mk (fst K T ≫ k) ⟶ Over.mk (fst K _ ≫ k)) ≫ familyToExponential (𝟙 _) := by
      have h := sectionSpaceHomEquiv_precomp (fiberwiseFunctorsProj q P) k c (𝟙 _)
      rw [Category.comp_id] at h
      apply Over.OverMorphism.ext
      change _ ≫ _ = _ ≫ _ ≫ _
      rw [← Category.assoc]
      exact congrArg (· ≫ _) h
    rw [hφ, ← curry_natural_left, h₁, transposeEquiv_precompose, ← Category.assoc,
      whiskerLeft_pullbackTensor, Category.assoc]
  have : IsIso φ := by
    refine isIso_of_yoneda_map_bijective φ fun T ↦ ⟨fun c c' h ↦ ?_, fun d ↦ ?_⟩
    · have h₁ := (key T c).symm.trans ((congrArg (fun a ↦ a ≫ (equivalenceCore _).ι ≫
        (functorSubcategory _ E _).ι) (show c ≫ φ = c' ≫ φ from h)).trans (key T c'))
      have h₂ := (transposeEquiv q _ E).injective
        ((cancel_epi (pullbackTensor q k T).hom).1 (curry_injective h₁))
      refine (sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T).injective (Subtype.ext ?_)
      exact (cancel_mono (fiberwiseFunctors q P).ι).1 (congrArg Over.Hom.left h₂)
    · let F := (pullbackTensor q k T).inv ≫
        uncurry (d ≫ (equivalenceCore _).ι ≫ (functorSubcategory _ E _).ι)
      have hF : IsFiberwiseFunctor q P _ F := (isFiberwiseFunctor_tensor_iff hq k F).2
        ⟨d, by rw [Iso.hom_inv_id_assoc, curry_uncurry]⟩
      let g := (transposeEquiv q _ E).symm F
      have hg : Subcomplex.range g.left ≤ fiberwiseFunctors q P :=
        (range_le_fiberwiseFunctors_iff g).2 (by rwa [Equiv.apply_symm_apply])
      let c := (sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T).symm
        ⟨Subcomplex.lift g.left hg, by
          change _ ≫ _ ≫ _ = _
          rw [← Category.assoc, Subcomplex.lift_ι]; exact Over.w g⟩
      have hc : familyToExponential c = g := by
        apply Over.OverMorphism.ext
        change ((sectionSpaceHomEquiv (fiberwiseFunctorsProj q P) k T) c).1 ≫ _ = _
        rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]
      refine ⟨c, ?_⟩
      rw [← cancel_mono (equivalenceCore _).ι, ← cancel_mono (functorSubcategory _ E _).ι]
      have h := key T c
      rw [hc, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc, curry_uncurry] at h
      simpa only [Category.assoc] using h
  exact ⟨asIso φ, key⟩

end

end HigherAlgebra.Fibrations
