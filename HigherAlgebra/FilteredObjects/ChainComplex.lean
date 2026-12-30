module

public import HigherAlgebra.GappedObjects.BoundaryMaps
public import HigherAlgebra.Homology.ShiftedDifferentials
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import Mathlib.Algebra.Homology.HomologicalComplex
import HigherAlgebra.GappedObjects.Restriction
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# The chain complex of a filtered object

A filtered object of a stable quasicategory `C` is a functor from the natural numbers to `C`. It has
an extension to a gapped object `F` over the natural numbers with a new least element. The set
`{-∞, 0, 1, …}` is written as `ℕ`, so the filtered object is `n ↦ F (0, n + 1)`. The layer
`F (n + 1, n + 2)` is the cofiber of the map from `F (0, n + 1)` to `F (0, n + 2)`.

The layers and the boundary maps of `F` define a chain complex in the homotopy category, with the
`n`-th layer shifted by `-n` in degree `n` (`IsLayerComplex`). We show that this complex exists and
that it is determined by the filtered object up to isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.GappedObjects HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (mapHomotopyCategory functionSpaceVertexEquiv)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra

/-! ### Homotopic gapped objects -/

namespace GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}} [C.Quasicategory]
  {F F' : nerve (OrderedPairs I) ⟶ C} {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- Homotopic functors on pairs have isomorphic values, and the isomorphisms are the values of maps
between the squares of the triples `i ≤ j ≤ k`. -/
theorem exists_iso_of_areHomotopic (h : AreHomotopic F F') :
    ∃ φ : ∀ p : OrderedPairs I, mk (F.app _ (nerveEquiv.symm p)) ≅
        mk (F'.app _ (nerveEquiv.symm p)),
      ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
        HasSquareMap (functionSpaceVertexEquiv _ C (cornerSquare F hij hjk))
          (functionSpaceVertexEquiv _ C (cornerSquare F' hij hjk)) (φ ⟨(i, j), hij⟩).hom
          (φ ⟨(j, k), hjk⟩).hom := by
  have := functorSimplicialSet_quasicategory (nerve (OrderedPairs I)) C
  obtain ⟨i⟩ : Nonempty (mk (functionSpaceVertexEquiv _ C F) ≅
      mk (functionSpaceVertexEquiv _ C F')) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hv (G : nerve (OrderedPairs I) ⟶ C) (v) :
      (evalAtVertex v C).app _ (functionSpaceVertexEquiv _ C G) = G.app _ v :=
    evalAtVertex_app_functionSpaceVertexEquiv _ _
  let a (v) : SSet.Edge (F.app _ v) (F'.app _ v) :=
    .mk (e.map (evalAtVertex v C)).edge ((SSet.Edge.src_eq _).trans (hv F v))
      ((SSet.Edge.tgt_eq _).trans (hv F' v))
  have ha (v) : IsIso (homMk (a v)) := by
    have key {x y x' y' : C _⦋0⦌} (hx : x = x') (hy : y = y') (e : SSet.Edge x y)
        (e' : SSet.Edge x' y') (h : e'.edge = e.edge) (he : IsIso (homMk e)) :
        IsIso (homMk e') := by
      subst hx hy
      rwa [SSet.Edge.ext h]
    refine key (hv F v) (hv F' v) (e.map (evalAtVertex v C)) _ rfl ?_
    have : IsIso (homMk e) := he ▸ i.isIso_hom
    exact inferInstanceAs (IsIso ((mapHomotopyCategory (evalAtVertex v C)).map (homMk e)))
  refine ⟨fun p ↦ @asIso _ _ _ _ (homMk (a (nerveEquiv.symm p))) (ha _), fun {i j k} hij hjk ↦ ?_⟩
  let r := (pre (OrderedPairs.square hij hjk)).app C
  have hr (G : nerve (OrderedPairs I) ⟶ C) : r.app _ (functionSpaceVertexEquiv _ C G) =
      functionSpaceVertexEquiv _ C (cornerSquare G hij hjk) := by
    apply (functionSpaceVertexEquiv _ C).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  have hc (b : Fin 2) (p) (hb : OrderedPairs.corners hij hjk ⟨(b, b)⟩ = p) (x) :
      (evalAtVertex (squareShapeVertex b b) C).app (op ⦋1⦌) (r.app _ x) =
        (evalAtVertex (nerveEquiv.symm p) C).app _ x := by
    have := SliceClassification.pre_evaluation (OrderedPairs.square hij hjk)
      (squareShapeVertex b b) (Z := C)
    rw [OrderedPairs.square_app, hb] at this
    rw [← this]
    rfl
  let E : SSet.Edge (functionSpaceVertexEquiv _ C (cornerSquare F hij hjk))
      (functionSpaceVertexEquiv _ C (cornerSquare F' hij hjk)) :=
    .mk (e.map r).edge ((SSet.Edge.src_eq _).trans (hr F)) ((SSet.Edge.tgt_eq _).trans (hr F'))
  have hE (b : Fin 2) (p) (hb : OrderedPairs.corners hij hjk ⟨(b, b)⟩ = p) :
      (E.map (evalAtVertex (squareShapeVertex b b) C)).edge = (a (nerveEquiv.symm p)).edge :=
    hc b p hb e.edge
  exact ⟨E, a (nerveEquiv.symm ⟨(i, j), hij⟩), a (nerveEquiv.symm ⟨(j, k), hjk⟩), hE 0 _ rfl,
    hE 1 _ rfl, rfl, rfl⟩

/-- The isomorphisms between the values of homotopic gapped objects are compatible with the boundary
maps. -/
theorem IsGapped.exists_iso_of_areHomotopic (hF : IsGapped F) (hσ : IsSuspensionSection σ)
    (h : AreHomotopic F F') : ∃ φ : ∀ p : OrderedPairs I,
      mk (F.app _ (nerveEquiv.symm p)) ≅ mk (F'.app _ (nerveEquiv.symm p)),
      ∀ {i j k : I} {hij : i ≤ j} {hjk : j ≤ k} {d d'}, IsBoundary σ F hij hjk d →
        IsBoundary σ F' hij hjk d' → (φ ⟨(j, k), hjk⟩).hom ≫ d' =
          d ≫ (mapHomotopyCategory (suspension σ)).map (φ ⟨(i, j), hij⟩).hom := by
  obtain ⟨φ, hφ⟩ := GappedObjects.exists_iso_of_areHomotopic h
  exact ⟨φ, fun {i j k hij hjk d d'} hd hd' ↦
    IsBoundaryMap.comp_eq_comp ((isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk)
      (hσ.isSuspensionSquare _).toIsZeroSquare hd hd' (hφ hij hjk) (hσ.hasSquareMap _)⟩

end GappedObjects

/-! ### Complexes from shifted differentials -/

section Shifted

variable {D : Type*} [Category* D] [HasZeroMorphisms D] {T L : D ⥤ D} [L.IsEquivalence]
  (η : 𝟭 D ≅ T ⋙ L)

omit [HasZeroMorphisms D] in
private theorem isEquivalence_endofunctorPow (n : ℕ) : (endofunctorPow L n).IsEquivalence := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 D).IsEquivalence
  | succ n ih => exact inferInstanceAs (L ⋙ endofunctorPow L n).IsEquivalence

private abbrev shifted {A B : D} (δ : B ⟶ T.obj A) (n : ℕ) :
    (endofunctorPow L (n + 1)).obj B ⟶ (endofunctorPow L n).obj A :=
  (endofunctorPow L (n + 1)).map δ ≫ (endofunctorPow L n).map (η.inv.app A)

omit [HasZeroMorphisms D] [L.IsEquivalence] in
private theorem shifted_naturality {A B A' B' : D} {δ : B ⟶ T.obj A} {δ' : B' ⟶ T.obj A'}
    {f : A ⟶ A'} {g : B ⟶ B'} (h : g ≫ δ' = δ ≫ T.map f) (n : ℕ) :
    (endofunctorPow L (n + 1)).map g ≫ shifted η δ' n =
      shifted η δ n ≫ (endofunctorPow L n).map f := by
  have e : (endofunctorPow L n).map (η.inv.app A) ≫ (endofunctorPow L n).map f =
      (endofunctorPow L (n + 1)).map (T.map f) ≫ (endofunctorPow L n).map (η.inv.app A') := by
    rw [← Functor.map_comp, ← Functor.id_map f, ← η.inv.naturality, Functor.map_comp]
    rfl
  rw [Category.assoc, e, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp]

private theorem shifted_comp_shifted {A B E : D} {δ : E ⟶ T.obj B} {δ' : B ⟶ T.obj A}
    (h : δ ≫ T.map δ' = 0) (n : ℕ) : shifted η δ (n + 1) ≫ shifted η δ' n = 0 := by
  have := isEquivalence_endofunctorPow (L := L) n
  have := isEquivalence_endofunctorPow (L := L) (n + 1)
  have e : (endofunctorPow L (n + 1)).map (η.inv.app B) ≫ (endofunctorPow L (n + 1)).map δ' =
      (endofunctorPow L (n + 2)).map (T.map δ') ≫ (endofunctorPow L (n + 1)).map (η.inv.app _) := by
    rw [← Functor.map_comp, ← Functor.id_map δ', ← η.inv.naturality, Functor.map_comp]
    rfl
  have := isEquivalence_endofunctorPow (L := L) (n + 2)
  rw [Category.assoc, ← Category.assoc ((endofunctorPow L (n + 1)).map _), e, Category.assoc,
    ← Category.assoc, ← Functor.map_comp, h, Functor.map_zero, zero_comp]

end Shifted

/-! ### The complex of layers -/

namespace FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory]
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} {F F' : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C}

/-- The value `F (n, n + 1)`, as an object of the homotopy category. -/
abbrev layer (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) (n : ℕ) : C.HomotopyCategory :=
  mk (F.app _ (OrderedPairs.vertex (i := (⟨n⟩ : ULift.{u} ℕ)) (j := ⟨n + 1⟩) n.le_succ))

/-- The chain complex `K` is the complex of layers of `F`. In degree `n` it has the layer
`F (n, n + 1)`, shifted by the `n`-th power of `L`. The differentials are the shifted boundary maps
of `F`. The isomorphism `η` removes the suspension. -/
@[expose] def IsLayerComplex [HasZeroMorphisms C.HomotopyCategory]
    (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) {L : C.HomotopyCategory ⥤ C.HomotopyCategory}
    (η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension σ) ⋙ L)
    (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) (K : ChainComplex C.HomotopyCategory ℕ) : Prop :=
  ∃ (δ : ∀ n, layer F (n + 1) ⟶ (mapHomotopyCategory (suspension σ)).obj (layer F n))
    (e : ∀ n, K.X n ≅ (endofunctorPow L n).obj (layer F n)),
    (∀ n, IsBoundary σ F (i := ⟨n⟩) (j := ⟨n + 1⟩) (k := ⟨n + 2⟩) n.le_succ (n + 1).le_succ (δ n)) ∧
      ∀ n, K.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫ (endofunctorPow L (n + 1)).map (δ n) ≫
        (endofunctorPow L n).map (η.inv.app (layer F n))

section Complex

variable [HasZeroMorphisms C.HomotopyCategory] {L : C.HomotopyCategory ⥤ C.HomotopyCategory}
  {η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension σ) ⋙ L}

/-- Every gapped object over the natural numbers has a complex of layers. -/
theorem exists_isLayerComplex [(mapHomotopyCategory (suspension σ)).IsEquivalence]
    [L.IsEquivalence] (hF : IsGapped F) (hσ : IsSuspensionSection σ)
    (η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension σ) ⋙ L) :
    ∃ K, IsLayerComplex σ η F K := by
  choose δ hδ using fun n : ℕ ↦ (hF.existsUnique_isBoundary hσ (i := ⟨n⟩) (j := ⟨n + 1⟩)
    (k := ⟨n + 2⟩) n.le_succ (n + 1).le_succ).exists
  refine ⟨.of (fun n ↦ (endofunctorPow L n).obj (layer F n)) (fun n ↦ shifted η (δ n) n)
    fun n ↦ shifted_comp_shifted η (hF.comp_map_eq_zero hσ (hδ (n + 1)) (hδ n)) n, δ,
    fun n ↦ Iso.refl _, hδ, fun n ↦ ?_⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact ChainComplex.of_d (fun n ↦ (endofunctorPow L n).obj (layer F n))
    (fun n ↦ shifted η (δ n) n) n

/-- The complexes of layers of homotopic gapped objects are isomorphic. -/
theorem IsLayerComplex.nonempty_iso {K K' : ChainComplex C.HomotopyCategory ℕ} (hF : IsGapped F)
    (hσ : IsSuspensionSection σ) (hK : IsLayerComplex σ η F K) (hK' : IsLayerComplex σ η F' K')
    (h : AreHomotopic F F') : Nonempty (K ≅ K') := by
  obtain ⟨δ, e, hδ, he⟩ := hK
  obtain ⟨δ', e', hδ', he'⟩ := hK'
  obtain ⟨φ, hφ⟩ := hF.exists_iso_of_areHomotopic hσ h
  let ψ (n : ℕ) : layer F n ≅ layer F' n := φ _
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ e n ≪≫ (endofunctorPow L n).mapIso (ψ n) ≪≫ (e' n).symm) ?_⟩
  rintro _ n rfl
  have key := shifted_naturality η (hφ (hδ n) (hδ' n)) n
  rw [← cancel_mono (e' n).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, he', Iso.inv_hom_id_assoc]
  rw [reassoc_of% he]
  refine congrArg ((e (n + 1)).hom ≫ ·) (key.trans (Category.assoc _ _ _))

end Complex

/-! ### Extension of filtered objects -/

/-- The map `n ↦ (0, n + 1)` from the natural numbers to the pairs of natural numbers. -/
@[expose] def firstColumn : nerve (AsSmall.{u} ℕ) ⟶ nerve (OrderedPairs (ULift.{u} ℕ)) :=
  nerveMap (AsSmall.down ⋙ Monotone.functor
    (f := fun n : ℕ ↦ (⟨(⟨0⟩, ⟨n + 1⟩), Nat.zero_le _⟩ : OrderedPairs (ULift.{u} ℕ)))
    fun _ _ h ↦ ⟨le_rfl, Nat.succ_le_succ h⟩)

private instance : OrderBot (ULift.{u} ℕ) where
  bot := ⟨0⟩
  bot_le a := Nat.zero_le a.down

private abbrev Positive : Type u := {i : ULift.{u} ℕ // i ≠ ⊥}

private def bottomRow : nerve Positive.{u} ⟶ nerve (OrderedPairs (ULift.{u} ℕ)) :=
  nerveMap (Monotone.functor (f := fun i : Positive.{u} ↦
    (⟨(⊥, i.1), bot_le⟩ : OrderedPairs (ULift.{u} ℕ))) fun _ _ h ↦ ⟨le_rfl, h⟩)

private def pred : nerve Positive.{u} ⟶ nerve (AsSmall.{u} ℕ) :=
  nerveMap (Monotone.functor (f := fun i : Positive.{u} ↦ i.1.down - 1)
    (fun a b h ↦ Nat.sub_le_sub_right (show a.1.down ≤ b.1.down from h) 1) ⋙ AsSmall.up)

private def succ : nerve (AsSmall.{u} ℕ) ⟶ nerve Positive.{u} :=
  nerveMap (AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦
    (⟨⟨n + 1⟩, fun h ↦ n.succ_ne_zero (congrArg ULift.down h)⟩ : Positive.{u}))
    fun _ _ h ↦ Nat.succ_le_succ h)

private theorem succ_pred : succ.{u} ≫ pred = 𝟙 _ := rfl

private theorem succ_bottomRow : succ.{u} ≫ bottomRow = firstColumn := rfl

private theorem pred_firstColumn : pred.{u} ≫ firstColumn = bottomRow := by
  refine nerve_hom_ext_of_vertices fun x ↦ Subtype.ext (Prod.ext rfl (ULift.ext ?_))
  exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun h ↦ (x.obj 0).2 (ULift.ext h))

private theorem trivialKanFibrations_bottomRow (hC : IsStable C) : trivialKanFibrations
    ((gapped (ULift.{u} ℕ) C).ι ≫ (pre bottomRow).app C) :=
  trivialKanFibrations_restriction hC.1
    (isStable_iff_isStableQuasicategory.1 hC).hasPushouts fun _ ↦ rfl

omit [C.Quasicategory] in
private theorem pre_bottomRow (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) :
    ((pre bottomRow).app C).app _ (functionSpaceVertexEquiv _ C F) =
      functionSpaceVertexEquiv _ C (bottomRow ≫ F) := by
  apply (functionSpaceVertexEquiv _ C).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every filtered object of a stable quasicategory is the first column of a gapped object. -/
theorem exists_firstColumn_comp_eq (hC : IsStable C) (Y : nerve (AsSmall.{u} ℕ) ⟶ C) :
    ∃ F, IsGapped F ∧ firstColumn ≫ F = Y := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_bottomRow hC)
  let x := s.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C (pred ≫ Y))
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ C).surjective x.1
  refine ⟨F, (mem_gapped_iff F).1 (hF ▸ x.2), ?_⟩
  have h : bottomRow ≫ F = pred ≫ Y := by
    apply (functionSpaceVertexEquiv _ C).injective
    rw [← pre_bottomRow, hF]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) _
  rw [← succ_bottomRow, Category.assoc, h, ← Category.assoc, succ_pred, Category.id_comp]

/-- Gapped objects with the same first column are homotopic. -/
theorem areHomotopic_of_firstColumn_comp_eq (hC : IsStable C) (hF : IsGapped F) (hF' : IsGapped F')
    (h : firstColumn ≫ F = firstColumn ≫ F') : AreHomotopic F F' := by
  have := functorSimplicialSet_quasicategory (nerve Positive.{u}) C
  have := functorSimplicialSet_quasicategory (nerve (OrderedPairs (ULift.{u} ℕ))) C
  let r := (gapped (ULift.{u} ℕ) C).ι ≫ (pre bottomRow).app C
  have : (mapHomotopyCategory r).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms (by
        rw [← trivialKanFibrations_eq_rlp_monomorphisms]
        exact trivialKanFibrations_bottomRow hC))
  let x : (gapped (ULift.{u} ℕ) C : SSet.{u}) _⦋0⦌ := ⟨_, (mem_gapped_iff F).2 hF⟩
  let x' : (gapped (ULift.{u} ℕ) C : SSet.{u}) _⦋0⦌ := ⟨_, (mem_gapped_iff F').2 hF'⟩
  have hx : r.app _ x = r.app _ x' := by
    refine (pre_bottomRow F).trans (Eq.trans ?_ (pre_bottomRow F').symm)
    rw [← pred_firstColumn, Category.assoc, h, Category.assoc]
  have i : mk x ≅ mk x' := (mapHomotopyCategory r).preimageIso (eqToIso (congrArg mk hx))
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (Quotient.sound ⟨(mapHomotopyCategory (gapped (ULift.{u} ℕ) C).ι).mapIso i⟩)

end FilteredObjects

end HigherAlgebra
