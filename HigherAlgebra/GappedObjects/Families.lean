module

public import HigherAlgebra.GappedObjects.Basic
public import HigherAlgebra.Nerve.SmallNerveProducts
import HigherAlgebra.FilteredObjects.ChainComplex
import HigherAlgebra.GappedObjects.Restriction
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Families of gapped objects on the natural numbers

A gapped object on the natural numbers is a functor `G` on the pairs `i ≤ j`. The general definition
uses pairs in an ordered set in the universe of `C`, so it is a condition on functors on the pairs
in `ULift ℕ`. Here we use the pairs of natural numbers and the nerve of this small category
(`IsGappedSequence`). The two notions agree (`isGappedSequence_nerveMap_liftPairs_iff`).

The main result is about families of gapped objects in a stable quasicategory `C`. Let `J` be a
category, and let `E` be a diagram on `J × ℕ`. We consider `E(a, n)` as the value at the pair
`(0, n + 1)`. Then there is a diagram `M` on the product of `J` and the pairs such that every
`M(a, -)` is a gapped object with these values (`exists_family_isGappedSequence`). The gapped object
at one object of `J` can be prescribed.

The proof uses that the restriction of gapped objects to the pairs `(0, n + 1)` is a trivial Kan
fibration. So it has the lifting property for the inclusion of a vertex into the nerve of `J`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.FilteredObjects HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Quasicategory HigherAlgebra.Stable
open CartesianMonoidalCategory (lift fst)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open LeanFormalizations.Quasicategories (IsZero)
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.GappedObjects

/-! ### Gapped objects on the pairs of natural numbers -/

/-- The square of the pairs `(i, j)`, `(i, k)`, `(j, j)` and `(j, k)`, at the vertices 00, 10, 01
and 11. -/
@[expose] def gapCorners {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    Fin 2 × Fin 2 ⥤ OrderedPairs ℕ where
  obj p := ⟨(if p.2 = 0 then i else j, if p.1 = 0 then j else k), by
    dsimp only; split_ifs <;> order⟩
  map {p q} f := homOfLE (by
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    have ha : a ≤ a' := leOfHom f.1
    have hb : b ≤ b' := leOfHom f.2
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega))

/-- The functor `n ↦ (0, n)`. -/
abbrev firstRow : ℕ ⥤ OrderedPairs ℕ :=
  Monotone.functor (f := fun n ↦ ⟨(0, n), n.zero_le⟩) fun _ _ h ↦ ⟨le_rfl, h⟩

/-- The functor `n ↦ (0, n + 1)`. -/
abbrev positiveRow : ℕ ⥤ OrderedPairs ℕ :=
  Monotone.functor (f := fun n ↦ ⟨(0, n + 1), Nat.zero_le _⟩) fun _ _ h ↦
    ⟨le_rfl, Nat.succ_le_succ h⟩

variable {C : SSet.{u}}

/-- The square of `G (i, j)`, `G (i, k)`, `G (j, j)` and `G (j, k)`, at the vertices 00, 10, 01 and
11. -/
@[expose] noncomputable def gapSquare (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙ gapCorners hij hjk ⋙ AsSmall.up) ≫ G

/-- A functor on the pairs `i ≤ j` of natural numbers is a gapped object if it is zero on the pairs
`(i, i)` and if all squares `gapSquare G hij hjk` are pushouts. -/
@[expose] def IsGappedSequence (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C) : Prop :=
  (∀ i : ℕ, IsZero C (G.app _ (nerveEquiv.symm (AsSmall.up.obj ⟨(i, i), le_rfl⟩)))) ∧
    ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare G hij hjk)

/-- The pairs of natural numbers as pairs in the ordered set `ULift ℕ`. -/
@[expose] def liftPairs : AsSmall.{u} (OrderedPairs ℕ) ⥤ OrderedPairs (ULift.{u} ℕ) :=
  AsSmall.down ⋙ Monotone.functor
    (f := fun p : OrderedPairs ℕ ↦ (⟨(⟨p.1.1⟩, ⟨p.1.2⟩), p.2⟩ : OrderedPairs (ULift.{u} ℕ)))
    fun _ _ h ↦ ⟨h.1, h.2⟩

/-- The inverse of `liftPairs`. -/
private def downPairs : OrderedPairs (ULift.{u} ℕ) ⥤ AsSmall.{u} (OrderedPairs ℕ) :=
  Monotone.functor (f := fun p : OrderedPairs (ULift.{u} ℕ) ↦
    (⟨(p.1.1.down, p.1.2.down), p.2⟩ : OrderedPairs ℕ))
    (fun _ _ h ↦ Subtype.mk_le_mk.2 ⟨h.1, h.2⟩) ⋙ AsSmall.up

/-- The squares of a functor on the pairs in `ULift ℕ`. -/
theorem gapSquare_nerveMap_liftPairs (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) : gapSquare (nerveMap liftPairs ≫ F) hij hjk =
      cornerSquare F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk := by
  refine congrArg (· ≫ F) (OrderedPairs.squareHom_ext (f := squareIsoNerve.hom ≫
    nerveMap (squareCorners ⋙ gapCorners hij hjk ⋙ AsSmall.up) ≫ nerveMap liftPairs)
      (g := OrderedPairs.square _ _) fun a b ↦ ?_)
  fin_cases a <;> fin_cases b <;> rfl

/-- The two notions of a gapped object agree. -/
theorem isGappedSequence_nerveMap_liftPairs_iff (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) :
    IsGappedSequence (nerveMap liftPairs ≫ F) ↔ IsGapped F := by
  refine and_congr ⟨fun h i ↦ h i.down, fun h i ↦ h ⟨i⟩⟩
    ⟨fun h i j k hij hjk ↦ ?_, fun h i j k hij hjk ↦ ?_⟩
  · exact gapSquare_nerveMap_liftPairs F hij hjk ▸ h i.down j.down k.down hij hjk
  · exact (gapSquare_nerveMap_liftPairs F hij hjk).symm ▸ h ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hjk

/-- The vertices of the square of values. -/
theorem gapSquare_app (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (p : Fin 2 × Fin 2) :
    (gapSquare G hij hjk).app (op ⦋0⦌) (squareShapeVertex p.1 p.2) =
      G.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ((gapCorners hij hjk).obj p))) :=
  congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The squares of a gapped object are cofiber sequences. -/
theorem IsGappedSequence.isCofiberSequence {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C}
    (hG : IsGappedSequence G) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    IsCofiberSequence (gapSquare G hij hjk) :=
  ⟨gapSquare_app G hij hjk (0, 1) ▸ hG.1 j, hG.2 i j k hij hjk⟩

/-- The first edge of the square is the arrow from `(0, 0)` to `(1, 0)`. -/
private theorem ι₀_squareIso_hom : SSet.ι₀ ≫ squareIso.{u}.hom = SSet.yonedaEquiv.symm
    (nerve.edgeMk (AsSmall.up.map (show ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 0) from
      (homOfLE (Fin.zero_le _), 𝟙 _)))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (congrArg ULift.up
    (_root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- If the value at `(j, k)` is a zero object, then the arrow from the value at `(i, j)` to the
value at `(i, k)` is an isomorphism in the homotopy category. -/
theorem IsGappedSequence.isIso_smallHom [C.Quasicategory] (hC : IsStable C)
    {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C} (hG : IsGappedSequence G) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hz : IsZero C (G.app _ (nerveEquiv.symm (AsSmall.up.obj ⟨(j, k), hjk⟩)))) :
    IsIso (smallHom G (show (⟨(i, j), hij⟩ : OrderedPairs ℕ) ⟶ ⟨(i, k), hij.trans hjk⟩ from
      homOfLE ⟨le_rfl, hjk⟩)) := by
  obtain ⟨f, hf⟩ := exists_represents (SSet.ι₁ ≫ gapSquare G hij hjk)
    (gapSquare_app G hij hjk (0, 1)) (gapSquare_app G hij hjk (1, 1))
  have h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ gapSquare G hij hjk) :=
    hf.isEquivalenceEdge_iff.2 (Limits.isIso_of_isInitial
      (isZero_homotopyCategory (hG.1 j)).isInitial (isZero_homotopyCategory hz).isInitial f)
  have h₀ := (isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ h₁).1
    ((hC.isPushoutSquare_iff_isPullbackSquare _).1 (hG.2 i j k hij hjk))
  have e : SSet.ι₀ ≫ gapSquare G hij hjk = SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map
      (show (⟨(i, j), hij⟩ : OrderedPairs ℕ) ⟶ ⟨(i, k), hij.trans hjk⟩ from
        homOfLE ⟨le_rfl, hjk⟩))).edge ≫ G :=
    (congrArg (· ≫ smallNerveMap (gapCorners hij hjk) ≫ G) ι₀_squareIso_hom).trans
      (congrArg (· ≫ G) (yonedaEquiv_symm_edgeMk_comp_smallNerveMap (gapCorners hij hjk) _))
  exact (represents_symm_mk₁_comp G _).isEquivalenceEdge_iff.1 (e ▸ h₀)

/-! ### Families -/

variable {J : Type} [SmallCategory J]

/-- The inclusion of the pairs into `J × OrderedPairs ℕ` at the object `a`. -/
abbrev pairsAt (a : J) : OrderedPairs ℕ ⥤ J × OrderedPairs ℕ :=
  Functor.prod' ((Functor.const _).obj a) (𝟭 _)

private instance : OrderBot (ULift.{u} ℕ) where
  bot := ⟨0⟩
  bot_le a := Nat.zero_le a.down

/-- The numbers `i ≠ 0`. -/
private abbrev Positive : Type u := {i : ULift.{u} ℕ // i ≠ ⊥}

/-- The numbers `i ≠ 0` are the numbers `n + 1`. -/
private def positiveIso : smallNerve.{u} ℕ ≅ nerve Positive.{u} where
  hom := nerveMap (AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦
    (⟨⟨n + 1⟩, fun h ↦ n.succ_ne_zero (congrArg ULift.down h)⟩ : Positive.{u}))
    fun _ _ h ↦ Nat.succ_le_succ h)
  inv := nerveMap (Monotone.functor (f := fun i : Positive.{u} ↦ i.1.down - 1)
    (fun a b h ↦ Nat.sub_le_sub_right (show a.1.down ≤ b.1.down from h) 1) ⋙ AsSmall.up)
  hom_inv_id := rfl
  inv_hom_id := by
    refine nerve_hom_ext_of_vertices fun x ↦ Subtype.ext (ULift.ext ?_)
    exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun h ↦ (x.obj 0).2 (ULift.ext h))

/-- The restriction of a gapped object to the pairs `(0, n + 1)`. -/
private noncomputable abbrev restriction (C : SSet.{u}) :
    (gapped (ULift.{u} ℕ) C : SSet.{u}) ⟶ (ihom (smallNerve.{u} ℕ)).obj C :=
  (gapped (ULift.{u} ℕ) C).ι ≫ (pre firstColumn).app C

/-- The restriction to the pairs `(0, n + 1)` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_restriction_firstColumn [C.Quasicategory] (hC : IsStable C) :
    trivialKanFibrations (restriction C) := by
  let e : nerve Positive.{u} ⟶ nerve (OrderedPairs (ULift.{u} ℕ)) :=
    nerveMap (Monotone.functor (f := fun i : Positive.{u} ↦
      (⟨(⊥, i.1), bot_le⟩ : OrderedPairs (ULift.{u} ℕ))) fun _ _ h ↦ ⟨le_rfl, h⟩)
  have h : restriction C = ((gapped (ULift.{u} ℕ) C).ι ≫ (pre e).app C) ≫
      (pre positiveIso.hom).app C := by
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map]
    rfl
  have : IsIso ((pre positiveIso.{u}.hom).app C) := by
    refine ⟨(pre positiveIso.{u}.inv).app C, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
      rfl
  rw [h]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_restriction hC.1
    (isStable_iff_isStableQuasicategory.1 hC).hasPushouts fun _ ↦ rfl)
      (trivialKanFibrations.of_isIso _)

/-- Let `C` be stable, and let `E` be a family of diagrams on the numbers `n + 1`, indexed by a
category `J`. Then there is a family of gapped objects whose restriction to the pairs `(0, n + 1)`
is `E`. The gapped object at one object `a` of `J` can be prescribed. -/
theorem exists_family_isGappedSequence [C.Quasicategory] (hC : IsStable C)
    (E : smallNerve.{u} (J × ℕ) ⟶ C) (a : J)
    {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C} (hG : IsGappedSequence G)
    (h : smallNerveMap positiveRow ≫ G =
      smallNerveMap (Functor.prod' ((Functor.const _).obj a) (𝟭 _)) ≫ E) :
    ∃ M : smallNerve.{u} (J × OrderedPairs ℕ) ⟶ C,
      (∀ b, IsGappedSequence (smallNerveMap (pairsAt b) ≫ M)) ∧
      smallNerveMap (pairsAt a) ≫ M = G ∧ smallNerveMap ((𝟭 J).prod positiveRow) ≫ M = E := by
  have ht := trivialKanFibrations_restriction_firstColumn hC
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let i : (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} J := SSet.const (nerveVertex (AsSmall.up.obj a))
  have hi : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from i
  have := ht i hi
  let G' : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C := nerveMap downPairs ≫ G
  have hG' : IsGapped G' := (isGappedSequence_nerveMap_liftPairs_iff G').1 hG
  let s : (Δ[0] : SSet.{u}) ⟶ (gapped (ULift.{u} ℕ) C : SSet.{u}) :=
    liftFunctors (R := IsGapped) (curry (fst _ _ ≫ G')) fun b ↦ by
      rw [curry_app_vertex, Equiv.symm_apply_apply]
      exact hG'
  have hs : s ≫ (gapped (ULift.{u} ℕ) C).ι = curry (fst _ _ ≫ G') :=
    liftFunctors_ι (R := IsGapped) _ _
  let E' : smallNerve.{u} ℕ ⊗ smallNerve.{u} J ⟶ C :=
    (β_ _ _).hom ≫ (smallNerveProdIso J ℕ).hom ≫ E
  have sq : CommSq s i (restriction C) (curry E') := ⟨by
    rw [restriction, reassoc_of% hs, curry_pre_app, ← curry_natural_left]
    refine congrArg curry ?_
    exact congrArg (fst _ _ ≫ ·) h⟩
  let M₀ := uncurry (sq.lift ≫ (gapped (ULift.{u} ℕ) C).ι)
  let M : smallNerve.{u} (J × OrderedPairs ℕ) ⟶ C :=
    lift (smallNerveMap (CategoryTheory.Prod.snd _ _) ≫ nerveMap liftPairs)
      (smallNerveMap (CategoryTheory.Prod.fst _ _)) ≫ M₀
  have hM (b : J) : smallNerveMap (pairsAt b) ≫ M = nerveMap liftPairs ≫
      (functionSpaceVertexEquiv _ C).symm (sq.lift.app _ (nerveVertex (AsSmall.up.obj b))).1 := by
    refine Eq.trans ?_ (congrArg (nerveMap liftPairs ≫ ·) (functionSpaceVertexEquiv_symm_app
      (sq.lift ≫ (gapped (ULift.{u} ℕ) C).ι) (nerveVertex (AsSmall.up.obj b))).symm)
    rfl
  refine ⟨M, fun b ↦ ?_, ?_, ?_⟩
  · rw [hM, isGappedSequence_nerveMap_liftPairs_iff]
    exact (mem_fullSubcategory_obj_zero _ _).1 (sq.lift.app _ _).2
  · have hl := congrArg uncurry (sq.fac_left =≫ (gapped (ULift.{u} ℕ) C).ι)
    rw [hs, uncurry_curry, Category.assoc, uncurry_natural_left] at hl
    exact congrArg
      (lift (nerveMap liftPairs) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ·) hl
  · have hr := congrArg uncurry ((Category.assoc _ _ _).trans sq.fac_right)
    rw [uncurry_curry, uncurry_pre_app] at hr
    exact congrArg ((smallNerveProdIso J ℕ).inv ≫ (β_ _ _).hom ≫ ·) hr

end HigherAlgebra.GappedObjects
