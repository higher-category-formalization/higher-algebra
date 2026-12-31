module

public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherAlgebra.Homology.IntChainComplex
public import HigherAlgebra.Homology.SplitReplacement
public import HigherAlgebra.SimplexCategory.Join
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import HigherAlgebra.DoldKan.SplitNormalization
import HigherAlgebra.SimplexCategory.Block
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.AlgebraicTopology.DoldKan.GammaCompN

/-!
# Simplicial objects of joins

Let `X` be a simplicial object. For an ordinal `[n]` we consider the simplicial object
`m ↦ X ([m]ᵒᵖ ⋆ [n])`, where `ᵒᵖ` is the opposite order. It has an augmentation to `X [n]` with an
extra degeneracy. In a preadditive category this gives a homotopy equivalence from its alternating
face map complex to `X [n]`, natural in `n` (`exists_natTrans_boundedFaceMapComplex`).

For the empty ordinal the construction gives `X` with the opposite order. So we have a functor on
the opposite of the augmented simplex category (`restrictAlong augmentedRevJoin`). We compare the
functors of `X` and of its shift `m ↦ X ([m] ⋆ [0])`:

* For the shift the functor extends to the ordinals with a last element
  (`restrictAlongShiftRightIso`).
* The projection from the shift to `X` is a split epimorphism in each degree. So it has a kernel if
  idempotents split, and this gives degreewise split sequences of complexes
  (`exists_splitting_of_section`, `isDegreewiseSplit_boundedFaceMapComplex`).

Every complex in degrees `≥ 0` is homotopy equivalent to the complex of some `X` with the opposite
order (`exists_homotopyEquiv_boundedFaceMapComplex`).
-/

public section

open CategoryTheory Opposite AugmentedSimplexCategory
open HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

open HigherAlgebra.SimplexCategory

variable {C : Type u} [Category.{v} C] {I : Type*} [Category* I]

/-! ### Joins with an opposite ordinal -/

/-- A functor `G` from `I` to the endofunctors of the simplex category gives for each simplicial
object `X` the simplicial objects `X ∘ G i` for `i` in `I`. -/
@[expose] def restrictAlong (G : I ⥤ SimplexCategory ⥤ SimplexCategory) :
    SimplicialObject C ⥤ Iᵒᵖ ⥤ SimplicialObject C where
  obj X :=
    { obj i := (G.obj i.unop).op ⋙ X
      map f := Functor.whiskerRight (NatTrans.op (G.map f.unop)) X
      map_id i := by ext; simp
      map_comp f g := by ext; simp }
  map φ := { app i := Functor.whiskerLeft (G.obj i.unop).op φ }

/-- The functor that sends `n` to the functor `m ↦ [m]ᵒᵖ ⋆ [n]`. -/
@[expose] def revJoin : SimplexCategory ⥤ SimplexCategory ⥤ SimplexCategory :=
  joinRight ⋙ (Functor.whiskeringLeft _ _ _).obj SimplexCategory.rev

/-- The functor `revJoin`, extended to the empty ordinal. -/
@[expose] def augmentedRevJoin :
    AugmentedSimplexCategory ⥤ SimplexCategory ⥤ SimplexCategory :=
  augmentedJoinRight ⋙ (Functor.whiskeringLeft _ _ _).obj SimplexCategory.rev

/-- The map `[m + 1] ⋆ [n] ⟶ [m] ⋆ [n]` that sends the last element of `[m + 1]` to the first
element of `[n]`. -/
private def collapse (m : ℕ) (n : SimplexCategory) :
    tensorObjOf ⦋m + 1⦌ n ⟶ tensorObjOf ⦋m⦌ n :=
  SimplexCategory.Hom.mk
    { toFun i := ⟨if i.val < m + 2 then i.val else i.val - 1, by
        have : i.val < m + 1 + n.len + 1 + 1 := i.isLt
        change _ < m + n.len + 1 + 1
        split_ifs <;> lia⟩
      monotone' i j h := by
        have : i.val ≤ j.val := h
        change (if i.val < m + 2 then i.val else i.val - 1) ≤
          (if j.val < m + 2 then j.val else j.val - 1)
        split_ifs <;> lia }

private theorem collapse_val (m : ℕ) (n : SimplexCategory) (i) :
    ((collapse m n).toOrderHom i).val = if i.val < m + 2 then i.val else i.val - 1 := rfl

/-- The map `[0] ⋆ [n] ⟶ [n]` that sends the element of `[0]` to the first element of `[n]`. -/
private def collapseZero (n : SimplexCategory) : tensorObjOf ⦋0⦌ n ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun i := ⟨i.val - 1, by
        have : i.val < 0 + n.len + 1 + 1 := i.isLt
        lia⟩
      monotone' i j h := by
        have : i.val ≤ j.val := h
        change _ - 1 ≤ _ - 1
        lia }

private theorem collapseZero_val (n : SimplexCategory) (i) :
    ((collapseZero n).toOrderHom i).val = i.val - 1 := rfl

private theorem join_δ_val {m : ℕ} (i : Fin (m + 2)) (n : SimplexCategory)
    (j : Fin (m + n.len + 1 + 1)) :
    ((tensorHomOf (SimplexCategory.δ i) (𝟙 n)).toOrderHom j).val =
      if j.val < i.val then j.val else j.val + 1 := by
  refine (tensorHomOf_apply_val (m := ⦋m⦌) (m' := ⦋m + 1⦌) _ _ j).trans ?_
  by_cases h : j.val < m + 1
  · exact (dite_eq_left h).trans (δ_val i _)
  · refine (dite_eq_right h).trans (Eq.trans ?_ (ite_eq_right (by lia)).symm)
    change m + 1 + 1 + (j.val - (m + 1)) = j.val + 1
    lia

private theorem join_σ_val {m : ℕ} (i : Fin (m + 1)) (n : SimplexCategory)
    (j : Fin (m + 1 + n.len + 1 + 1)) :
    ((tensorHomOf (SimplexCategory.σ i) (𝟙 n)).toOrderHom j).val =
      if j.val ≤ i.val then j.val else j.val - 1 := by
  refine (tensorHomOf_apply_val (m := ⦋m + 1⦌) (m' := ⦋m⦌) _ _ j).trans ?_
  by_cases h : j.val < m + 1 + 1
  · exact (dite_eq_left h).trans (σ_val i _)
  · refine (dite_eq_right h).trans (Eq.trans ?_ (ite_eq_right (by lia)).symm)
    change m + 1 + (j.val - (m + 1 + 1)) = j.val - 1
    lia

/-- The simplicial object `m ↦ X ([m]ᵒᵖ ⋆ [n])` with the augmentation to `X [n]`. -/
@[expose] def revJoinAugmented (X : SimplicialObject C) (n : SimplexCategory) :
    SimplicialObject.Augmented C where
  left := ((restrictAlong revJoin).obj X).obj (op n)
  right := X.obj (op n)
  hom := { app m := X.map (inr' m.unop n).op
           naturality _ _ f := by
             refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
             exact congrArg X.map (congrArg Quiver.Hom.op
              ((inr'_comp (SimplexCategory.rev.map f.unop) (𝟙 n)).trans (Category.id_comp _))) }

/-- The map from the last element of `[m]` to the first element of `[n]` gives an extra
degeneracy. -/
private def extraDegeneracy (X : SimplicialObject C) (n : SimplexCategory) :
    (revJoinAugmented X n).ExtraDegeneracy where
  s' := X.map (collapseZero n).op
  s m := X.map (collapse m n).op
  s'_comp_ε := by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (?_ : inr' ⦋0⦌ n ≫ collapseZero n = 𝟙 n))).trans (X.map_id _))
    refine hom_ext_val fun i ↦ ?_
    refine (collapseZero_val _ _).trans ?_
    rw [inr'_apply_val]
    exact Nat.add_sub_cancel_left _ _
  s₀_comp_δ₁ := by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (?_ : tensorHomOf (SimplexCategory.rev.map (SimplexCategory.δ 1)) (𝟙 n) ≫ collapse 0 n =
        collapseZero n ≫ inr' ⦋0⦌ n))).trans (X.map_comp _ _))
    rw [SimplexCategory.rev_map_δ]
    refine hom_ext_val fun i ↦ ((collapse_val _ _ _).trans ?_).trans (inr'_apply_val _ _ _).symm
    have h := join_δ_val (Fin.rev (1 : Fin 2)) n i
    change (if ((tensorHomOf (SimplexCategory.δ (Fin.rev (1 : Fin 2))) (𝟙 n)).toOrderHom i).val <
      0 + 2 then _ else _) = 0 + 1 + (i.val - 1)
    simp only [h, Fin.val_rev]
    simp only [Fin.val_one]
    split_ifs <;> omega
  s_comp_δ₀ m := by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (?_ : tensorHomOf (SimplexCategory.rev.map (SimplexCategory.δ 0)) (𝟙 n) ≫ collapse m n =
        𝟙 _))).trans (X.map_id _))
    rw [SimplexCategory.rev_map_δ]
    refine hom_ext_val fun i ↦ (collapse_val _ _ _).trans ?_
    have h := join_δ_val (Fin.rev (0 : Fin (m + 2))) n i
    refine (congrArg (fun a ↦ if a < m + 2 then a else a - 1) h).trans ?_
    have h₀ : (Fin.rev (0 : Fin (m + 2))).val = m + 1 := rfl
    change _ = i.val
    rw [h₀]
    split_ifs <;> omega
  s_comp_δ m i := by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (?_ : tensorHomOf (SimplexCategory.rev.map (SimplexCategory.δ i.succ)) (𝟙 n) ≫
        collapse (m + 1) n = collapse m n ≫
          tensorHomOf (SimplexCategory.rev.map (SimplexCategory.δ i)) (𝟙 n)))).trans
            (X.map_comp _ _))
    rw [SimplexCategory.rev_map_δ, SimplexCategory.rev_map_δ]
    refine hom_ext_val fun j ↦ (collapse_val _ _ _).trans (Eq.trans ?_
      (join_δ_val _ _ _).symm)
    have h := join_δ_val i.succ.rev n j
    have hi := i.isLt
    change (if ((tensorHomOf (SimplexCategory.δ i.succ.rev) (𝟙 n)).toOrderHom
      j).val < m + 1 + 2 then _ else _) = if (if j.val < m + 2 then j.val else j.val - 1) < _
        then (if j.val < m + 2 then j.val else j.val - 1)
        else (if j.val < m + 2 then j.val else j.val - 1) + 1
    simp only [h, Fin.val_rev, Fin.val_succ]
    split_ifs <;> omega
  s_comp_σ m i := by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (?_ : tensorHomOf (SimplexCategory.rev.map (SimplexCategory.σ i.succ)) (𝟙 n) ≫
        collapse m n = collapse (m + 1) n ≫
          tensorHomOf (SimplexCategory.rev.map (SimplexCategory.σ i)) (𝟙 n)))).trans
            (X.map_comp _ _))
    rw [SimplexCategory.rev_map_σ, SimplexCategory.rev_map_σ]
    refine hom_ext_val fun j ↦ (collapse_val _ _ _).trans (Eq.trans ?_
      (join_σ_val _ _ _).symm)
    have h := join_σ_val i.succ.rev n j
    have hi := i.isLt
    change (if ((tensorHomOf (SimplexCategory.σ i.succ.rev) (𝟙 n)).toOrderHom
      j).val < m + 2 then _ else _) = if (if j.val < m + 1 + 2 then j.val else j.val - 1) ≤ _
        then (if j.val < m + 1 + 2 then j.val else j.val - 1)
        else (if j.val < m + 1 + 2 then j.val else j.val - 1) - 1
    simp only [h, Fin.val_rev, Fin.val_succ]
    split_ifs <;> omega

/-! ### The shift of a simplicial object -/

/-- The simplicial object `m ↦ X ([m] ⋆ [0])`. -/
@[expose] def shiftRight (X : SimplicialObject C) : SimplicialObject C :=
  (joinRight.obj ⦋0⦌).op ⋙ X

/-- The map `X ([m] ⋆ [0]) ⟶ X [m]`. -/
@[expose] def shiftRightProjection (X : SimplicialObject C) : shiftRight X ⟶ X where
  app m := X.map (inl' m.unop ⦋0⦌).op
  naturality _ _ f := (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
    (inl'_comp f.unop (𝟙 ⦋0⦌)))).trans (X.map_comp _ _))

/-- The projection of the shift is a split epimorphism in each degree. -/
theorem exists_section_shiftRightProjection (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ∃ s, s ≫ (shiftRightProjection X).app m = 𝟙 _ := by
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ m
  refine ⟨X.map (SimplexCategory.σ (Fin.last m)).op, (X.map_comp _ _).symm.trans
    ((congrArg X.map (congrArg Quiver.Hom.op (?_ : inl' ⦋m⦌ ⦋0⦌ ≫ SimplexCategory.σ _ = 𝟙 _))).trans
      (X.map_id _))⟩
  refine hom_ext_val fun i ↦ (σ_val _ _).trans ?_
  have hi : i.val < m + 1 := i.isLt
  have h := inl'_apply_val ⦋m⦌ ⦋0⦌ i
  exact (ite_eq_left (h.trans_le (by rw [Fin.val_last]; lia))).trans h

/-- Isomorphic functors `G` and `G'` give isomorphic diagrams `X ∘ G` and `X ∘ G'`. -/
@[expose] def restrictAlongIso {G G' : I ⥤ SimplexCategory ⥤ SimplexCategory} (e : G ≅ G')
    (X : SimplicialObject C) : (restrictAlong G).obj X ≅ (restrictAlong G').obj X :=
  NatIso.ofComponents (fun i ↦ Functor.isoWhiskerRight (NatIso.op (e.app i.unop)).symm X)
    fun f ↦ by
      ext m
      refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op ?_)).trans
        (X.map_comp _ _))
      exact congrArg (fun φ : G'.obj _ ⟶ G.obj _ ↦ φ.app m.unop) (e.inv.naturality f.unop).symm

open HigherToposTheory (EndpointSimplexCategory)

/-- For the shift of `X` the functor `n ↦ X ([m]ᵒᵖ ⋆ n ⋆ [0])` extends to the category of ordinals
with a last element. -/
noncomputable def restrictAlongShiftRightIso (X : SimplicialObject C) :
    (restrictAlong augmentedRevJoin).obj (shiftRight X) ≅
      EndpointSimplexCategory.inclusion.op ⋙
        (restrictAlong (EndpointSimplexCategory.toSimplexCategory ⋙ revJoin)).obj X :=
  restrictAlongIso (Functor.isoWhiskerRight augmentedJoinRightCompIso
    ((Functor.whiskeringLeft _ _ _).obj SimplexCategory.rev)) X

/-! ### Kernels of degreewise split epimorphisms -/

/-- Let `p` be a map of simplicial objects that is a split epimorphism in each degree. If the
category is idempotent complete, then `p` is part of a sequence that is a split short exact sequence
in each degree. -/
theorem exists_splitting_of_section [Preadditive C] [IsIdempotentComplete C]
    {X Y : SimplicialObject C} (p : Y ⟶ X) (hp : ∀ m, ∃ s, s ≫ p.app m = 𝟙 _) :
    ∃ (K : SimplicialObject C) (i : K ⟶ Y) (w : i ≫ p = 0),
      ∀ m, Nonempty ((ShortComplex.mk i p w).map ((evaluation _ _).obj m)).Splitting := by
  choose s hs using hp
  have (m : SimplexCategoryᵒᵖ) : Limits.HasKernel (p.app m) := by
    have := (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels C).1 inferInstance _
      (p.app m ≫ s m) (by rw [Category.assoc, reassoc_of% hs])
    have h : Limits.kernel.ι (p.app m ≫ s m) ≫ p.app m = 0 := by
      have := Limits.kernel.condition (p.app m ≫ s m) =≫ p.app m
      rwa [Category.assoc, Category.assoc, hs, Category.comp_id, Limits.zero_comp] at this
    exact ⟨⟨_, Limits.isKernelOfComp (s m) _ (Limits.kernelIsKernel _) h rfl⟩⟩
  let K : SimplicialObject C :=
    { obj m := Limits.kernel (p.app m)
      map f := Limits.kernel.map _ _ (Y.map f) (X.map f) (p.naturality f).symm
      map_id m := by ext; simp
      map_comp f g := by ext; simp }
  let i : K ⟶ Y := { app m := Limits.kernel.ι (p.app m) }
  have w : i ≫ p = 0 := by ext m; exact Limits.kernel.condition _
  refine ⟨K, i, w, fun m ↦ ⟨
    { r := Limits.kernel.lift (p.app m) (𝟙 _ - p.app m ≫ s m) (by simp [hs])
      s := s m
      f_r := ?_
      s_g := hs m
      id := ?_ }⟩⟩
  · refine (cancel_mono (Limits.kernel.ι (p.app m))).1 ?_
    change (Limits.kernel.ι (p.app m) ≫ Limits.kernel.lift _ _ _) ≫ _ = 𝟙 _ ≫ _
    simp
  · refine (?_ : (Limits.kernel.lift _ _ _ ≫ Limits.kernel.ι (p.app m) : Y.obj m ⟶ Y.obj m) +
      p.app m ≫ s m = 𝟙 (Y.obj m))
    rw [Limits.kernel.lift_ι, sub_add_cancel]

/-! ### The complexes -/

section Complexes

variable [Preadditive C] [Limits.HasZeroObject C]

variable (C) in
/-- The alternating face map complex of a simplicial object as a bounded below complex that is
indexed by the integers. -/
@[expose] noncomputable def boundedFaceMapComplex :
    SimplicialObject C ⥤ (boundedBelow C).FullSubcategory :=
  (boundedBelow C).lift (AlgebraicTopology.alternatingFaceMapComplex C ⋙
    (embeddingDownIntGE 0).extendFunctor C) fun X ↦
      Filter.eventually_atBot.2 ⟨-1, fun n hn ↦
        HomologicalComplex.isZero_extend_X _ _ _ fun i hi ↦ by
          rw [embeddingDownIntGE_f] at hi
          lia⟩

/-- The complex of a simplicial object vanishes in negative degrees. -/
theorem isZero_X_boundedFaceMapComplex (X : SimplicialObject C) {n : ℤ} (hn : n < 0) :
    Limits.IsZero (((boundedFaceMapComplex C).obj X).obj.X n) :=
  HomologicalComplex.isZero_extend_X _ _ _ fun i hi ↦ by
    rw [embeddingDownIntGE_f] at hi
    lia

/-- A sequence of simplicial objects that is split in each degree gives a sequence of complexes that
is split in each degree. -/
theorem isDegreewiseSplit_boundedFaceMapComplex {S : ShortComplex (SimplicialObject C)}
    (hS : ∀ m, Nonempty (S.map ((evaluation _ _).obj m)).Splitting) :
    IsDegreewiseSplit (.mk ((boundedFaceMapComplex C).map S.f).hom
      ((boundedFaceMapComplex C).map S.g).hom (by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, S.zero]
        exact (AlgebraicTopology.alternatingFaceMapComplex C ⋙
          (embeddingDownIntGE 0).extendFunctor C).map_zero _ _)) := by
  intro n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    let α : AlgebraicTopology.alternatingFaceMapComplex C ⋙
        (embeddingDownIntGE 0).extendFunctor C ⋙ HomologicalComplex.eval C _ (n : ℤ) ≅
          (evaluation _ _).obj (op ⦋n⦌) :=
      Functor.isoWhiskerLeft _ ((embeddingDownIntGE 0).extendFunctorCompEvalIso C (i := n)
        (by rw [embeddingDownIntGE_f, zero_add])) ≪≫ NatIso.ofComponents fun _ ↦ Iso.refl _
    obtain ⟨t⟩ := hS (op ⦋n⦌)
    exact ⟨t.ofIso (ShortComplex.isoMk (α.symm.app _) (α.symm.app _) (α.symm.app _)
      (α.symm.hom.naturality _).symm (α.symm.hom.naturality _).symm)⟩
  · have h (X : SimplicialObject C) := isZero_X_boundedFaceMapComplex X (not_le.1 hn)
    exact ⟨{ r := 0, s := 0, f_r := (h _).eq_of_src _ _, s_g := (h _).eq_of_src _ _,
             id := (h _).eq_of_src _ _ }⟩

private noncomputable def extendHomotopyEquiv {K L : ChainComplex C ℕ} (E : HomotopyEquiv K L) :
    HomotopyEquiv (((embeddingDownIntGE 0).extendFunctor C).obj K)
      (((embeddingDownIntGE 0).extendFunctor C).obj L) where
  hom := ((embeddingDownIntGE 0).extendFunctor C).map E.hom
  inv := ((embeddingDownIntGE 0).extendFunctor C).map E.inv
  homotopyHomInvId := (Homotopy.ofEq
    (((embeddingDownIntGE 0).extendFunctor C).map_comp _ _).symm).trans
    ((E.homotopyHomInvId.extend _).trans (Homotopy.ofEq
      (((embeddingDownIntGE 0).extendFunctor C).map_id _)))
  homotopyInvHomId := (Homotopy.ofEq
    (((embeddingDownIntGE 0).extendFunctor C).map_comp _ _).symm).trans
    ((E.homotopyInvHomId.extend _).trans (Homotopy.ofEq
      (((embeddingDownIntGE 0).extendFunctor C).map_id _)))

/-- A complex in degrees `≥ 0` is homotopy equivalent to the complex of a simplicial object with the
opposite order. -/
theorem exists_homotopyEquiv_boundedFaceMapComplex [Limits.HasFiniteCoproducts C]
    {L : ChainComplex C ℤ} (hL : ∀ n < 0, Limits.IsZero (L.X n)) :
    ∃ X : SimplicialObject C, Nonempty (HomotopyEquiv
      ((boundedFaceMapComplex C).obj (SimplexCategory.rev.op ⋙ X)).obj L) := by
  let e := embeddingDownIntGE 0
  have : L.IsStrictlySupported e := ⟨fun n hn ↦ hL n (not_le.1 fun h ↦ by
    lift n to ℕ using h
    exact hn n (by rw [embeddingDownIntGE_f, zero_add]))⟩
  let L' := L.restriction e
  let s := Normalization.ofSplitting (AlgebraicTopology.DoldKan.Γ₀.splitting L')
  let t := (HomotopyEquiv.ofIso (AlgebraicTopology.DoldKan.Γ₀NondegComplexIso L').symm).trans
    s.homotopyEquiv
  let X : SimplicialObject C := SimplexCategory.rev.op ⋙ AlgebraicTopology.DoldKan.Γ₀.obj L'
  let r : SimplexCategory.rev.op ⋙ X ≅ AlgebraicTopology.DoldKan.Γ₀.obj L' :=
    Functor.isoWhiskerRight (NatIso.op SimplexCategory.revCompRevIso).symm
      (AlgebraicTopology.DoldKan.Γ₀.obj L')
  exact ⟨X, ⟨(HomotopyEquiv.ofIso ((AlgebraicTopology.alternatingFaceMapComplex C ⋙
    e.extendFunctor C).mapIso r)).trans ((extendHomotopyEquiv t).symm.trans
      (HomotopyEquiv.ofIso (asIso (L.πStupidTrunc e)).symm))⟩⟩

private noncomputable def singleIso (Y : C) :
    ((embeddingDownIntGE 0).extendFunctor C).obj ((ChainComplex.single₀ C).obj Y) ≅
      (HomologicalComplex.single C (.down ℤ) 0).obj Y :=
  HomologicalComplex.extendSingleIso (embeddingDownIntGE 0) Y 0 0
    (by rw [embeddingDownIntGE_f]; rfl)

private theorem singleIso_naturality {Y Z : C} (f : Y ⟶ Z) :
    ((embeddingDownIntGE 0).extendFunctor C).map ((ChainComplex.single₀ C).map f) ≫
        (singleIso Z).hom =
      (singleIso Y).hom ≫ (HomologicalComplex.single C (.down ℤ) 0).map f := by
  apply HomologicalComplex.to_single_hom_ext
  have h : (embeddingDownIntGE 0).f 0 = 0 := by rw [embeddingDownIntGE_f]; rfl
  have h₁ (Y : C) := HomologicalComplex.extendSingleIso_hom_f (embeddingDownIntGE 0) Y 0 0 h
  change (HomologicalComplex.extendMap _ _).f 0 ≫ (singleIso Z).hom.f 0 =
    (singleIso Y).hom.f 0 ≫ _
  rw [singleIso, singleIso, h₁, h₁, HomologicalComplex.extendMap_f _ _ h,
    HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h₂ := HomologicalComplex.single_map_f_self (.down ℤ) 0 f
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp (Z := ((HomologicalComplex.single C
    (.down ℤ) 0).obj Z).X 0) _) h₂.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (CategoryStruct.comp (Z := ((HomologicalComplex.single C
    (.down ℤ) 0).obj Z).X 0) _) ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The augmentations of the complexes of `X ([m]ᵒᵖ ⋆ [n])` are homotopy equivalences to `X [n]` and
they are natural in `n`. -/
theorem exists_natTrans_boundedFaceMapComplex (X : SimplicialObject C) :
    ∃ φ : (restrictAlong revJoin).obj X ⋙ boundedFaceMapComplex C ⋙ (boundedBelow C).ι ⟶
        X ⋙ HomologicalComplex.single C (.down ℤ) 0,
      ∀ n, ∃ g, Nonempty (Homotopy (φ.app n ≫ g) (𝟙 _)) ∧
        Nonempty (Homotopy (g ≫ φ.app n) (𝟙 _)) := by
  let e := (embeddingDownIntGE 0).extendFunctor C
  let t {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') :
      revJoinAugmented X n.unop ⟶ revJoinAugmented X n'.unop :=
    { left := ((restrictAlong revJoin).obj X).map f
      right := X.map f
      w := by
        ext m
        refine (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op ?_)).trans
          (X.map_comp _ _))
        exact (inr'_comp (𝟙 (SimplexCategory.rev.obj m.unop)) f.unop) }
  refine ⟨{ app n := e.map (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
              (revJoinAugmented X n.unop)) ≫ (singleIso _).hom
            naturality n n' f := ?_ }, fun n ↦ ?_⟩
  · have h := congrArg e.map (AlgebraicTopology.AlternatingFaceMapComplex.ε.naturality (t f))
    rw [e.map_comp, e.map_comp] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (singleIso _).hom) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (e.map _ ≫ ·) (singleIso_naturality _)
  · let E' := (extendHomotopyEquiv (extraDegeneracy X n.unop).homotopyEquiv).trans
      (HomotopyEquiv.ofIso (singleIso _))
    exact ⟨E'.inv, ⟨by exact E'.homotopyHomInvId⟩, ⟨by exact E'.homotopyInvHomId⟩⟩

end Complexes

end HigherAlgebra.DoldKan
