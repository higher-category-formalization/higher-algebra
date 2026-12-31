module

public import HigherAlgebra.DoldKan.SplitNormalization
public import HigherAlgebra.FilteredObjects.ConnectiveColimit
public import HigherAlgebra.FilteredObjects.ExtensionByZeroExistence
public import HigherAlgebra.FilteredObjects.LayerComparison
public import HigherAlgebra.GappedObjects.Families
public import HigherAlgebra.GappedObjects.FilteredObjects
public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.DoldKan.SplitMonomorphisms
import HigherAlgebra.FilteredObjects.LayerBoundary
-- The right edge of a square of a cell, `squareRightEdge_squareInclusion`, is not public.
import all HigherAlgebra.FilteredObjects.SkeletalCells
import HigherAlgebra.FilteredObjects.StrictPairGluing
import HigherAlgebra.GappedObjects.Transformations
import HigherAlgebra.Nerve.ArrowValues
import HigherAlgebra.Nerve.FacePositions
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherToposTheory.Chapter5.WellOrderedDiagrams

/-!
# The maps from the layers of a simplicial object to suspensions

Let `X` be a simplicial object of a stable quasicategory, let `F` be associated to `X`, and let `Y`
be the gapped object which extends the sequence `n ↦ F(n, [-1])`, continued by zero to the negative
integers (`IsFilteredBy`). The layer of degree `p` is the value of `Y` at the pair `(p - 1, p)`.

A layer map (`IsLayerMap`) is a morphism from the layer of degree `p` to the `p`-fold suspension of
`X p` in the homotopy category. It is the comparison of the layer with the `p`-fold suspension of
the normalized term of degree `p`, followed by the inclusion of this term. The normalized term
depends on the choice of a splitting of `X`, but the layer map does not. We prove the following.

* Layer maps exist in all degrees. They are isomorphisms to the suspensions of the normalized terms,
  and they send the boundary maps of `Y` to the face map `d₀` of `X` up to the sign `(-1)^(p + 1)`
  (`IsFilteredBy.exists_isLayerMap`).
* Layer maps are natural in `X` (`IsLayerMap.comp_eq_comp`).
* In degree `0` the layer map is inverse to the map from `X 0` to the layer
  (`IsLayerMap.comp_comp_eq_id`).

The comparison of the layers is stated for stages that are counted from zero, with a zero object as
the first stage. The map `stageIndex` translates between the two ways of counting.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.DoldKan HigherAlgebra.GappedObjects HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open AlgebraicTopology.DoldKan (PInfty PInfty_f_naturality)
open CategoryTheory.SimplicialObject (Splitting)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homotopyPrecomp)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory]

/-- The gapped object `Y` belongs to the simplicial object `X`, with the functor `F` on the pairs
`(n, [m])`. This means that `F` is associated to `X`, and that `Y` is an extension of the sequence
`n ↦ F(n, [-1])`, continued by zero to the negative integers. -/
@[expose] def IsFilteredBy (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C)
    (Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C) : Prop :=
  IsAssociated X F ∧ ∃ D, (sequenceToInt ≫ D = smallNerveMap row ≫ F ∧ IsZeroOnNegatives D) ∧
    IsExtension D Y

/-- The pair `(p - 1, p)`. -/
abbrev layerPair (p : ℕ) : OrderedPairs (WithBot (ULift.{u} ℤ)) :=
  ⟨((⟨(p : ℤ) - 1⟩ : ULift.{u} ℤ), (⟨(p : ℤ)⟩ : ULift.{u} ℤ)),
    WithBot.coe_le_coe.2 (show (p : ℤ) - 1 ≤ p by lia)⟩

/-- The second entry of the pair of degree `p` is the first entry of the pair of degree `p + 1`. -/
theorem layerPair_succ (p : ℕ) :
    (layerPair.{u} p).1.2 = (layerPair.{u} (p + 1)).1.1 :=
  congrArg (fun n : ℤ ↦ ((⟨n⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ))) (by lia)

/-! ### The stages counted from zero -/

/-- The order-preserving map with `0 ↦ ⊥` and `n + 1 ↦ n`. -/
@[expose] def stageIndex : ULift.{u} ℕ →o WithBot (ULift.{u} ℤ) where
  toFun n := Nat.casesOn n.down ⊥ fun m ↦ ((⟨m⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ))
  monotone' := by
    rintro ⟨_ | m⟩ ⟨_ | n⟩ h
    · exact le_rfl
    · exact bot_le
    · exact absurd (show m + 1 ≤ 0 from h) (Nat.not_succ_le_zero _)
    · exact WithBot.coe_le_coe.2 (Int.ofNat_le.2 (Nat.le_of_succ_le_succ h))

/-- The map of the pairs of natural numbers to the pairs in `WithBot ℤ` given by `stageIndex`. -/
@[expose] def stagePairs :
    smallNerve.{u} (OrderedPairs ℕ) ⟶ nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) :=
  nerveMap liftPairs ≫ OrderedPairs.map stageIndex

/-- The pair of the stages `n` and `n + 1`. -/
abbrev stagePair (n : ℕ) : OrderedPairs (WithBot (ULift.{u} ℤ)) :=
  ⟨(stageIndex ⟨n⟩, stageIndex ⟨n + 1⟩), stageIndex.monotone (Nat.le_succ n)⟩

/-- The pair of the stages `n` and `n + 1` is below `(n - 1, n)`. The two pairs are equal for
`1 ≤ n`, and for `n = 0` they are `(⊥, 0)` and `(-1, 0)`. -/
theorem stagePair_le (n : ℕ) : stagePair.{u} n ≤ layerPair n := by
  refine ⟨?_, le_rfl⟩
  cases n with
  | zero => exact bot_le
  | succ n => exact WithBot.coe_le_coe.2 (show (n : ℤ) ≤ (n + 1 : ℕ) - 1 by lia)

variable {X X' : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F F' : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}
  {Y Y' : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C}

omit [C.Quasicategory] in
private theorem isGappedSequence_stagePairs (hY : IsGapped Y) : IsGappedSequence (stagePairs ≫ Y) :=
  (isGappedSequence_nerveMap_liftPairs_iff _).2 (hY.map stageIndex)

private theorem succFunctor_firstRow_stagePairs :
    smallNerveMap.{u} succFunctor ≫ smallNerveMap firstRow ≫ stagePairs =
      sequenceToInt ≫ pairsFromBot _ :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- If `Y` belongs to `X` and `F`, then the values of `F` and the stages of `Y` together form a
functor which is strictly associated to `X`. -/
private theorem IsFilteredBy.exists_isStrictlyAssociated (h : IsFilteredBy X F Y) :
    ∃ F', IsStrictlyAssociated X F' ∧ smallNerveMap shiftPairs ≫ F' = F ∧
      smallNerveMap strictRow ≫ F' = smallNerveMap firstRow ≫ stagePairs ≫ Y := by
  obtain ⟨hF, D, ⟨hD, -⟩, hY⟩ := h
  refine hF.exists_isStrictlyAssociated ?_ ?_
  · rw [← hD, ← hY.2]
    exact congrArg (· ≫ Y) succFunctor_firstRow_stagePairs
  · refine (congrArg (IsZero C) ?_).mpr (hY.1.1 ⊥)
    exact congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory]

private theorem ofSplitting_r_f {E : Type*} [Category* E] [Preadditive E] {X : SimplicialObject E}
    (S : Splitting X) (n : ℕ) : (Normalization.ofSplitting S).r.f n =
      S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) := by
  exact (S.toNondegComplex_f n).trans (S.PInfty_comp_πSummand_id n)

omit [C.Quasicategory] [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
private theorem represents_natTransComponent {K L : SSet.{u}} (k : L ⟶ K) {f g : K ⟶ C}
    (β : SSet.Homotopy f g) {v : L _⦋0⦌} {x : K _⦋0⦌} (h : k.app _ v = x) :
    Represents (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ k ▷ Δ[1] ≫ β.h)
      (natTransComponent (natTransHom β) x) := by
  refine ⟨homEdge β x, (homEdge_yoneda β x).trans ?_, (natTransComponent_natTransHom β x).symm⟩
  rw [← h, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]

private theorem additive_functorPower {E : Type*} [Category* E] [Preadditive E] (T : E ⥤ E)
    [T.Additive] (n : ℕ) : (functorPower T n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 E).Additive
  | succ n ih => exact inferInstanceAs (functorPower T n ⋙ T).Additive

private theorem comp_map_eq_smul {E : Type*} [Category* E] [Preadditive E] {T : E ⥤ E}
    {P : E ⥤ E} (hP : (P ⋙ T).Additive) {V V' W W' A A' B B' : E} {w : V ⟶ W} {w' : V' ⟶ W'}
    [IsIso w] [IsIso w'] {k : V ⟶ P.obj A} {k' : V' ⟶ T.obj (P.obj A')} {i : A ⟶ B} {i' : A' ⟶ B'}
    {a : A' ⟶ A} {b : B' ⟶ B} {d : V' ⟶ T.obj V} {d' : W' ⟶ T.obj W} {ε : ℤ}
    (h₁ : d ≫ T.map k = k' ≫ T.map (P.map (ε • a))) (h₂ : w' ≫ d' = d ≫ T.map w)
    (h₃ : i' ≫ b = a ≫ i) : d' ≫ T.map (inv w ≫ k ≫ P.map i) =
      ε • (inv w' ≫ k' ≫ T.map (P.map i')) ≫ T.map (P.map b) := by
  have e : (P ⋙ T).map (ε • a) = ε • (P ⋙ T).map a := (P ⋙ T).map_zsmul
  have h₄ : T.map (P.map i') ≫ T.map (P.map b) = T.map (P.map a) ≫ T.map (P.map i) := by
    simp only [← Functor.map_comp, h₃]
  have h₅ : d ≫ T.map k = ε • k' ≫ T.map (P.map a) :=
    h₁.trans ((congrArg (k' ≫ ·) e).trans (Preadditive.comp_zsmul _ _ _))
  rw [← cancel_epi w', reassoc_of% h₂, ← Functor.map_comp, IsIso.hom_inv_id_assoc,
    Functor.map_comp, ← Category.assoc, h₅]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    IsIso.hom_inv_id_assoc, h₄]

omit [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
private theorem valueHom_comp_boundary {I : Type u} [PartialOrder I]
    {Z : nerve (OrderedPairs I) ⟶ C} (hZ : IsGapped Z)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 →
      (mk (Z.app _ (nerveEquiv.symm b)) ⟶ (mapHomotopyCategory (suspension s)).obj
        (mk (Z.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Z hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) {a a' b b' : OrderedPairs I}
    (ha : a ≤ a') (hb : b ≤ b') (h : a.1.2 = b.1.1) (h' : a'.1.2 = b'.1.1) :
    valueHom Z hb ≫ d a' b' h' = d a b h ≫ (mapHomotopyCategory (suspension s)).map
      (valueHom Z ha) := by
  obtain ⟨⟨i, j⟩, hij⟩ := a
  obtain ⟨⟨_, k⟩, hjk⟩ := b
  obtain ⟨⟨i', j'⟩, hij'⟩ := a'
  obtain ⟨⟨_, k'⟩, hjk'⟩ := b'
  cases h
  cases h'
  exact hZ.valueHom_comp_eq hs ha.1 ha.2 hb.2 (hd _ _) (hd _ _)

private theorem ι₀_stageSquare (p : ℕ) : SSet.ι₀ ≫ (squareIsoNerve.hom ≫ nerveMap
    (squareCorners ⋙ gapCorners p.zero_le p.le_succ ⋙ AsSmall.up)) ≫ stagePairs.{u} =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE p.le_succ))).edge ≫
        smallNerveMap firstRow ≫ stagePairs := by
  refine nerve_hom_ext_of_vertices fun x ↦ ?_
  obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases b <;> rfl

omit [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
private theorem isValue_comp_of_subsingleton {I J : Type} [SmallCategory I] [SmallCategory J]
    [Quiver.IsThin J] (h : ∀ a b : J, a = b) (r : I ⥤ J) (F : smallNerve.{u} J ⟶ C) {a b : I}
    (φ : a ⟶ b) (c d : J)
    (e : mk (F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj c))) =
      mk (F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj d)))) :
    IsValue (smallNerveMap r ≫ F) φ (eqToHom e) := by
  rw [isValue_comp_iff]
  generalize r.map φ = ψ
  generalize r.obj a = a' at ψ
  generalize r.obj b = b' at ψ
  obtain rfl := h a' b'
  obtain rfl := h a' c
  obtain rfl := h a' d
  exact Subsingleton.elim (𝟙 a') ψ ▸ isValue_id F rfl

omit [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
private theorem comp_eq_of_isCubeComparison {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    {E : smallNerve.{u} (SimplexCategory.Faces 0) ⟶ C} {x y : C _⦋0⦌} {A : C.HomotopyCategory}
    {c : mk x ⟶ A} {κ : mk y ⟶ A} (h : IsCubeComparison s E c κ)
    {ρ : SimplexCategory.Faces.whole 0 ⟶ SimplexCategory.Faces.empty 0} {t : mk x ⟶ mk y}
    (ht : IsValue E ρ t) : t ≫ κ = c := by
  obtain ⟨H, α, g, c', f, e, -, hg, rfl, hf, rfl⟩ := h
  have : Quiver.IsThin (Fin (0 + 1) × Fin (0 + 1)) := fun _ _ ↦
    ⟨fun _ _ ↦ _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h₁ := isValue_comp_of_subsingleton (C := C) (by decide) (SimplexCategory.Faces.position 0) H
    ρ (0, 0) (Fin.last 0, Fin.last 0) e.symm
  have h₂ := hg.comp_eq_comp (AsSmall.up.map ρ) hf ht h₁
  refine (Category.assoc t f _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc g _ _).trans (congrArg (g ≫ ·) ?_)
  exact (eqToHom_trans_assoc e.symm e _).trans (Category.id_comp _)

/-- A morphism `l` from the layer of degree `p` to the `p`-fold suspension of `X p` is a layer map
if it is the comparison of the layer with the suspension of the normalized term of degree `p` for a
splitting of `X`, followed by the inclusion of the normalized term. -/
@[expose] def IsLayerMap (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C)
    (Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C) (p : ℕ)
    (l : mk (Y.app _ (nerveEquiv.symm (layerPair p))) ⟶
      (functorPower (mapHomotopyCategory (suspension s)) p).obj
        ((homotopySimplicialObject X).obj (op ⦋p⦌))) : Prop :=
  ∃ (S : Splitting (homotopySimplicialObject X)) (F' : _) (κ : _), IsStrictlyAssociated X F' ∧
    smallNerveMap shiftPairs ≫ F' = F ∧
    smallNerveMap strictRow ≫ F' = smallNerveMap firstRow ≫ stagePairs ≫ Y ∧
    IsLayerComparison s F' p (gapSquare (stagePairs ≫ Y) p.zero_le p.le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋p⦌))) κ ∧
    valueHom Y (stagePair_le p) ≫ l =
      κ ≫ (functorPower (mapHomotopyCategory (suspension s)) p).map
        ((Normalization.ofSplitting S).i.f p)

/-- A simplicial object of a stable quasicategory has a splitting in the homotopy category. -/
private theorem exists_splitting (hC : IsStable C) (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    Nonempty (Splitting (homotopySimplicialObject X)) := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := C.HomotopyCategory)
  have := isEquivalence_gamma_of_hasCokernel (A := C.HomotopyCategory) fun s _ ↦
    hC.hasCokernel_of_isSplitMono s
  exact ⟨(AlgebraicTopology.DoldKan.Γ₀.splitting _).ofIso
    (AlgebraicTopology.DoldKan.Γ₀.objObjPreimageIso (homotopySimplicialObject X))⟩

/-- **Naturality of the layer maps.** Compatible transformations from `F` to `F'` and from `Y` to
`Y'` commute with the layer maps. In particular two layer maps of the same layer are equal. -/
theorem IsLayerMap.comp_eq_comp (hC : IsStable C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s) {p : ℕ} {l l'}
    (h : IsLayerMap s X F Y p l) (h' : IsLayerMap s X' F' Y' p l')
    (hY : IsIso (valueHom Y (stagePair_le p)))
    (α : SSet.Homotopy F F') (β : SSet.Homotopy Y Y')
    (hαβ : smallNerveMap row ▷ Δ[1] ≫ α.h = (sequenceToInt ≫ pairsFromBot _) ▷ Δ[1] ≫ β.h)
    {τ : homotopySimplicialObject X ⟶ homotopySimplicialObject X'}
    (hτ : Represents (sliceRight α.h (nerveEquiv.symm (AsSmall.up.obj
        (nonemptyInclusion.obj ⟨(p, op ⦋p⦌), le_refl p⟩)))) (τ.app (op ⦋p⦌))) :
    natTransComponent (natTransHom β) (nerveEquiv.symm (layerPair p)) ≫ l' =
      l ≫ (functorPower (mapHomotopyCategory (suspension s)) p).map (τ.app (op ⦋p⦌)) := by
  obtain ⟨S, F₁, κ, hF₁, rfl, hr, hκ, hl⟩ := h
  obtain ⟨S', F₂, κ', hF₂, rfl, hr', hκ', hl'⟩ := h'
  obtain ⟨γ, hγ⟩ : ∃ γ : SSet.Homotopy (smallNerveMap strictRow ≫ F₁)
      (smallNerveMap strictRow ≫ F₂), γ.h = (smallNerveMap firstRow ≫ stagePairs) ▷ Δ[1] ≫ β.h := by
    rw [hr, hr']
    exact ⟨homotopyPrecomp (smallNerveMap firstRow ≫ stagePairs) β, rfl⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_homotopy_strictPairs α γ (by
    rw [hγ, hαβ, ← succFunctor_firstRow_stagePairs]
    simp only [comp_whiskerRight, Category.assoc])
  let N := Normalization.ofSplitting S
  let N' := Normalization.ofSplitting S'
  let i := N.i.f p
  let i' := N'.i.f p
  let r := N.r.f p
  let r' := N'.r.f p
  have e₁ : r' ≫ i' = PInfty.f p := N'.r_f_i_f p
  have e₂ : r ≫ i = PInfty.f p := N.r_f_i_f p
  have key := comp_eq_comp_of_isLayerComparison hC hs hF₁ S δ
    (homotopyPrecomp (squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙
      gapCorners p.zero_le p.le_succ ⋙ AsSmall.up)) (homotopyPrecomp stagePairs β))
    ?_ hκ hκ' (f := τ.app (op ⦋p⦌)) (l := natTransComponent (natTransHom β)
      (nerveEquiv.symm (stagePair p))) ?_ ?_ (a := i ≫ τ.app (op ⦋p⦌) ≫ r') ?_
  · have h₁ : valueHom Y (stagePair_le p) ≫ natTransComponent (natTransHom β) _ =
        natTransComponent (natTransHom β) _ ≫ valueHom Y' (stagePair_le p) :=
      valueHom_comp_natTransComponent (natTransHom β) (stagePair_le p)
    have h₂ : (i ≫ τ.app (op ⦋p⦌) ≫ r') ≫ i' = i ≫ τ.app (op ⦋p⦌) := by
      have := HomologicalComplex.congr_hom N.i_PInfty p
      rw [Category.assoc, Category.assoc, e₁, PInfty_f_naturality, ← Category.assoc]
      exact congrArg (· ≫ _) this
    refine (cancel_epi (valueHom Y (stagePair_le p))).1 ?_
    let T := functorPower (mapHomotopyCategory (suspension s)) p
    have h₃ : T.map (i ≫ τ.app (op ⦋p⦌) ≫ r') ≫ T.map i' = T.map i ≫ T.map (τ.app (op ⦋p⦌)) :=
      (T.map_comp _ _).symm.trans ((congrArg T.map h₂).trans (T.map_comp _ _))
    rw [← Category.assoc, h₁, Category.assoc, hl', ← Category.assoc, key, Category.assoc]
    refine (congrArg (κ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ T.map _) hl).symm.trans (Category.assoc _ _ _)
  · rw [hδ', hγ]
    exact congrArg (fun k ↦ k ▷ Δ[1] ≫ β.h) (ι₀_stageSquare p)
  · refine (isComponent_homotopyPrecomp_iff (smallFunctor shiftPairs) δ
      (AsSmall.up.obj (nonemptyInclusion.obj ⟨(p, op ⦋p⦌), le_refl p⟩)) _).1 ?_
    change Represents (_ ≫ smallNerveMap shiftPairs ▷ Δ[1] ≫ δ.h) _
    exact hδ ▸ hτ
  · exact represents_natTransComponent ((squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙
      gapCorners p.zero_le p.le_succ ⋙ AsSmall.up)) ≫ stagePairs) β (ComposableArrows.ext₀ rfl)
  · have h₁ : PInfty.f p ≫ r' = r' := HomologicalComplex.congr_hom N'.PInfty_r p
    refine (congrArg (_ ≫ ·) (ofSplitting_r_f S' p)).symm.trans (Eq.trans ?_
      (congrArg (· ≫ _) (ofSplitting_r_f S p)))
    change τ.app (op ⦋p⦌) ≫ r' = r ≫ i ≫ τ.app (op ⦋p⦌) ≫ r'
    rw [← Category.assoc r, e₂, ← Category.assoc, ← PInfty_f_naturality, Category.assoc, h₁]

/-- **Existence of the layer maps.** For one splitting of `X` there are layer maps `l p` in all
degrees. They are isomorphisms to the suspensions of the normalized terms, followed by the
inclusions. They send the boundary maps of `Y` to the face map `d₀` up to the sign `(-1)^(p + 1)`.
-/
theorem IsFilteredBy.exists_isLayerMap (hC : IsStable C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    [(mapHomotopyCategory (suspension s)).Additive]
    (h : IsFilteredBy X F Y) (hY : ∀ p, IsIso (valueHom Y (stagePair_le p))) :
    ∃ (S : Splitting (homotopySimplicialObject X)) (l : ∀ _, _),
      (∀ p, IsLayerMap s X F Y p (l p)) ∧
      (∀ p, ∃ k : _ ≅ (functorPower (mapHomotopyCategory (suspension s)) p).obj
        (S.nondegComplex.X p), l p = k.hom ≫
          (functorPower (mapHomotopyCategory (suspension s)) p).map
            ((Normalization.ofSplitting S).i.f p)) ∧
      ∀ {d : ∀ a b : OrderedPairs (WithBot (ULift.{u} ℤ)), a.1.2 = b.1.1 →
        (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (mapHomotopyCategory (suspension s)).obj
          (mk (Y.app _ (nerveEquiv.symm a))))},
        (∀ {i j k : WithBot (ULift.{u} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
          IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) → ∀ p,
        d (layerPair p) (layerPair (p + 1)) (layerPair_succ p) ≫
            (mapHomotopyCategory (suspension s)).map (l p) =
          (-1 : ℤ) ^ (p + 1) • l (p + 1) ≫
            (functorPower (mapHomotopyCategory (suspension s)) (p + 1)).map
              ((homotopySimplicialObject X).δ 0) := by
  obtain ⟨F', hF', hF, hr⟩ := h.exists_isStrictlyAssociated
  obtain ⟨S⟩ := exists_splitting hC X
  obtain ⟨-, D, -, hY'⟩ := h
  have hG := isGappedSequence_stagePairs hY'.1
  have hσ (p : ℕ) : ι₀ ≫ gapSquare (stagePairs ≫ Y) p.zero_le p.le_succ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE p.le_succ))).edge ≫
        smallNerveMap strictRow ≫ F' := by
    rw [hr]
    exact congrArg (· ≫ Y) (ι₀_stageSquare p)
  have key (p : ℕ) := (existsUnique_isLayerComparison hC hs hF' S (hσ p)
    (hG.isCofiberSequence _ _) (y := Y.app _ (nerveEquiv.symm (stagePair p)))
      (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))).exists
  choose κ hκ using key
  have hi (p : ℕ) : IsIso (κ p) := isIso_of_isLayerComparison hC hs hF' S (hκ p)
  refine ⟨S, fun p ↦ inv (valueHom Y (stagePair_le p)) ≫ κ p ≫
    (functorPower (mapHomotopyCategory (suspension s)) p).map
      ((Normalization.ofSplitting S).i.f p), fun p ↦ ?_, fun p ↦ ?_, fun {d} hd p ↦ ?_⟩
  · exact ⟨S, F', κ p, hF', hF, hr, hκ p, IsIso.hom_inv_id_assoc _ _⟩
  · exact ⟨(asIso (valueHom Y (stagePair_le p))).symm ≪≫ @asIso _ _ _ _ (κ p) (hi p),
      (Category.assoc _ _ _).symm⟩
  · let T := mapHomotopyCategory (suspension s)
    let N := Normalization.ofSplitting S
    have h₁ : d (stagePair p) (stagePair (p + 1)) rfl ≫ T.map (κ p) =
        κ (p + 1) ≫ (functorPower T (p + 1)).map
          ((-1 : ℤ) ^ (p + 1) • S.nondegComplex.d (p + 1) p) := by
      refine comp_map_eq_nondegComplex_d_of_isLayerComparison hC hs hF' hG hr.symm S (hκ p)
        (hκ (p + 1)) ?_
      have e : gapSquare (stagePairs ≫ Y) p.le_succ (p + 1).le_succ =
          cornerSquare Y (stagePair p).2 (stagePair (p + 1)).2 := by
        refine (gapSquare_nerveMap_liftPairs (OrderedPairs.map stageIndex ≫ Y) _ _).trans ?_
        exact congrArg (· ≫ Y) (OrderedPairs.square_map stageIndex _ _)
      exact e ▸ hd (stagePair p).2 (stagePair (p + 1)).2
    have h₂ := valueHom_comp_boundary hY'.1 hs hd (stagePair_le p) (stagePair_le (p + 1)) rfl
      (layerPair_succ p)
    have h₃ : N.i.f (p + 1) ≫ (homotopySimplicialObject X).δ 0 =
        S.nondegComplex.d (p + 1) p ≫ N.i.f p := (N.d_i_f p).symm
    exact comp_map_eq_smul (additive_functorPower T (p + 1)) h₁ h₂ h₃

omit [HasFiniteProducts C.HomotopyCategory] in
/-- **The layer map in degree zero.** The composition of the map from `X 0` to `Y(⊥, 0)`, the map to
the layer `Y(-1, 0)` and the layer map is the identity. -/
theorem IsLayerMap.comp_comp_eq_id {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    {l : mk (Y.app _ (nerveEquiv.symm (layerPair 0))) ⟶
      (functorPower (mapHomotopyCategory (suspension s)) 0).obj
        (homotopySimplicialObject X _⦋0⦌)} (h : IsLayerMap s X F Y 0 l)
    {a : mk (X.app _ (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌)))) ⟶
      mk (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩)))}
    (ha : Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map
      (show nonemptyInclusion.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ row.obj 0 from
        ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)))).edge ≫ F) a) :
    a ≫ valueHom Y (show pairFromBot _ ≤ layerPair 0 from ⟨bot_le, le_rfl⟩) ≫ l = 𝟙 _ := by
  obtain ⟨S, F', κ, hF', rfl, hr, ⟨B, q, c, hB, hq, hc, hκ⟩, hl⟩ := h
  have ha₁ := (isValue_comp_iff shiftPairs F' _ a).1 ha
  let m : (topOrdinal 0) ⟶ emptyOrdinal 0 :=
    ObjectProperty.homMk (WithInitial.starInitial.to _).op
  -- The arrow `a` as a value of the cell.
  have ha₂ : IsValue B ((m, 𝟙 _) : (topOrdinal 0, ((1 : Fin 2), (0 : Fin 2))) ⟶
      (emptyOrdinal 0, (1, 0))) a := by
    let φ : (⟨(topOrdinal 0, 1), Int.ofNat_lt.2 (Nat.lt_succ_self 0)⟩ :
        (lowerPairs 0).FullSubcategory) ⟶ ⟨(emptyOrdinal 0, 1), by decide⟩ :=
      ObjectProperty.homMk (m, 𝟙 _)
    refine (isValue_comp_iff ((lowerPairs 0).ι ⋙ topInclusion _) B φ a).1 ?_
    rw [hB.1]
    exact (isValue_comp_iff (lowerPairsToStrict 0) F' φ a).2 ha₁
  -- The cofiber at the empty ordinal is an identity.
  have hB₁ : IsValue B (rightArrow (emptyOrdinal 0))
      (𝟙 (mk (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩))))) := by
    have h₂ : squareRightEdge (squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙
        gapCorners (Nat.zero_le 0) (Nat.le_succ 0) ⋙ AsSmall.up)) ≫ stagePairs.{u} =
          SSet.const (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩)) := by
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases b <;> rfl
    have h₃ : squareRightEdge (squareInclusion (emptyOrdinal 0)) ≫ B =
        SSet.const (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩))) := by
      exact (congrArg squareRightEdge hB.2.2.2).trans ((congrArg (· ≫ Y) h₂).trans
        (SSet.const_comp _ _))
    refine (congrArg (Represents · (𝟙 _)) ?_).mpr (represents_const _)
    exact (congrArg (· ≫ B) (IsSkeletalCell.squareRightEdge_squareInclusion _)).symm.trans h₃
  -- The arrow of the cofibers.
  obtain ⟨t, ht⟩ := exists_isValue B
    ((m, 𝟙 _) : (topOrdinal 0, ((1 : Fin 2), (1 : Fin 2))) ⟶ (emptyOrdinal 0, (1, 1))) rfl
      hB₁.ends_eq.2
  have h₁ : a = q ≫ t := (Category.comp_id a).symm.trans (ha₂.comp_eq_comp hB₁ hq ht rfl)
  obtain ⟨ρ⟩ : Nonempty (SimplexCategory.Faces.whole 0 ⟶ SimplexCategory.Faces.empty 0) :=
    SimplexCategory.Faces.nonempty_hom_iff.2 (by simp)
  have h₂ : t ≫ κ = c := comp_eq_of_isCubeComparison hκ ((isValue_comp_iff _ B ρ t).2 ht)
  have h₃ : a ≫ κ = S.πSummand (Splitting.IndexSet.id (op ⦋0⦌)) := by
    exact (congrArg (· ≫ κ) h₁).trans ((Category.assoc q t κ).trans
      ((congrArg (q ≫ ·) h₂).trans hc))
  have h₄ : a ≫ valueHom Y (stagePair_le 0) ≫ l = a ≫ κ ≫ (Normalization.ofSplitting S).i.f 0 :=
    congrArg (a ≫ ·) hl
  refine h₄.trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [h₃, ← ofSplitting_r_f]
  exact ((Normalization.ofSplitting S).r_f_i_f 0).trans (AlgebraicTopology.DoldKan.PInfty_f_0)

end HigherAlgebra.FilteredObjects
