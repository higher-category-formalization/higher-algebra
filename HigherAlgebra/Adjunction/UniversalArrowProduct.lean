module

public import HigherAlgebra.Adjunction.UniversalArrowComposition
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition

/-!
# Universal arrows to a product

Let `g : D ⟶ C` and `g' : D ⟶ C'` be functors of quasicategories, and let `u : x' ⟶ g' y` be an
arrow. The pair of the identity of `g y` and `u` is a universal arrow for the functor `(g, g')` with
respect to `z` if and only if the space of maps `y ⟶ z` is the product of the space of maps
`g y ⟶ g z` and the space of maps `x' ⟶ g' z` (`isUniversalArrowAt_lift_iff`).

Universality for `(g, g')` is preserved under precomposition of both functors with a functor that is
fully faithful on the mapping space in question (`isUniversalArrowAt_lift_comp`), and it can be
tested after composing `g` with such a functor (`isUniversalArrowAt_lift_of_comp`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
  rightMappingSpaceMap_homEquiv rightMappingSpace_kanComplex
open HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceHomEquiv
  rightMappingSpaceMap_comp rightMappingSpaceMap_homEquiv rightMappingSpace_kanComplex
  simplicialHomotopyOfCylinder toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {B C C' D : SSet.{u}}

private theorem kanComplex_prod {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨a, ha⟩ := (kanComplex_iff_hornFilling X).1 inferInstance n i (f ≫ fst _ _)
  obtain ⟨b, hb⟩ := (kanComplex_iff_hornFilling Y).1 inferInstance n i (f ≫ snd _ _)
  refine ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ha]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hb]

/-- If a simplicial set `W` is the product of `C` and `C'`, then its mapping spaces are the products
of the mapping spaces of `C` and `C'`. -/
private theorem isIso_lift_rightMappingSpaceMap {W : SSet.{u}} {p : W ⟶ C} {p' : W ⟶ C'}
    (h : ∀ {T : SSet.{u}} (f : T ⟶ C) (f' : T ⟶ C'), ∃! k : T ⟶ W, k ≫ p = f ∧ k ≫ p' = f')
    (a b : W _⦋0⦌) :
    IsIso (lift (rightMappingSpaceMap p a b) (rightMappingSpaceMap p' a b)) := by
  have hext {T : SSet.{u}} {s t : T ⟶ W} (h₁ : s ≫ p = t ≫ p) (h₂ : s ≫ p' = t ≫ p') : s = t :=
    (h (t ≫ p) (t ≫ p')).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
  apply isIso_of_yoneda_map_bijective
  refine fun T ↦ ⟨fun s t hst ↦ ?_, fun w ↦ ?_⟩
  · have h₁ : s ≫ rightMappingSpaceMap p a b = t ≫ rightMappingSpaceMap p a b := by
      simpa using congrArg (· ≫ fst _ _) hst
    have h₂ : s ≫ rightMappingSpaceMap p' a b = t ≫ rightMappingSpaceMap p' a b := by
      simpa using congrArg (· ≫ snd _ _) hst
    apply (rightMappingSpaceHomEquiv T a b).injective
    refine Subtype.ext (hext ?_ ?_)
    · rw [← rightMappingSpaceMap_homEquiv, ← rightMappingSpaceMap_homEquiv, h₁]
    · rw [← rightMappingSpaceMap_homEquiv, ← rightMappingSpaceMap_homEquiv, h₂]
  · let f := rightMappingSpaceHomEquiv T _ _ (w ≫ fst _ _)
    let f' := rightMappingSpaceHomEquiv T _ _ (w ≫ snd _ _)
    obtain ⟨k, ⟨hk, hk'⟩, -⟩ := h f.val f'.val
    let s := (rightMappingSpaceHomEquiv T a b).symm ⟨k, by
      constructor
      · refine hext ?_ ?_
        · rw [Category.assoc, hk, f.property.1, SSet.const_comp]
        · rw [Category.assoc, hk', f'.property.1, SSet.const_comp]
      · refine hext ?_ ?_
        · rw [Category.assoc, hk, f.property.2, SSet.const_comp]
        · rw [Category.assoc, hk', f'.property.2, SSet.const_comp]⟩
    have hs : (rightMappingSpaceHomEquiv T a b s).val = k :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨s, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply (rightMappingSpaceHomEquiv T _ _).injective
      exact Subtype.ext ((rightMappingSpaceMap_homEquiv p a b s).trans (by rw [hs, hk]))
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      apply (rightMappingSpaceHomEquiv T _ _).injective
      exact Subtype.ext ((rightMappingSpaceMap_homEquiv p' a b s).trans (by rw [hs, hk']))

variable [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory] [(C ⊗ C').Quasicategory]

/-- The pair of two equivalences is an equivalence. -/
theorem isIso_homMk_tensor {x y : C _⦋0⦌} {x' y' : C' _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : IsIso (homMk e)) (h' : IsIso (homMk e')) :
      IsIso (homMk (X := C ⊗ C') (e.tensor e')) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 h
  obtain ⟨I'⟩ := (isIso_homMk_iff_nonempty_invStruct e').1 h'
  exact (isIso_homMk_iff_nonempty_invStruct (X := C ⊗ C') _).2 ⟨{
    inv := I.inv.tensor I'.inv
    homInvId := I.homInvId.tensor I'.homInvId
    invHomId := I.invHomId.tensor I'.invHomId }⟩

omit [C'.Quasicategory] [D.Quasicategory] [(C ⊗ C').Quasicategory] in
/-- The comparison map of an arrow for a composite functor. -/
private theorem toKan_universalMappingMap_comp [B.Quasicategory] (g : D ⟶ C) (h : C ⟶ B)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (u : Edge x (g.app (op ⦋0⦌) y)) (z : D _⦋0⦌) :
    letI : C.op.Quasicategory := quasicategory_op
    letI : B.op.Quasicategory := quasicategory_op
    toKanHomotopyCategory.map (UniversalMappingMap g x y z u) ≫
        toKanHomotopyCategory.map (rightMappingSpaceMap (opFunctor.map h)
          (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opObjEquiv.symm x)) =
      toKanHomotopyCategory.map (UniversalMappingMap (g ≫ h) (h.app (op ⦋0⦌) x) y z (u.map h)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  have h₁ := rightMappingSpacePostcompose_naturality_in_homotopyCategory (opFunctor.map h)
    (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opEdge u)
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
    (congrArg _ (rightMappingSpaceMap_comp _ _ _ _).symm))).trans ?_
  exact (Functor.map_comp _ _ _).symm

omit [C'.Quasicategory] [D.Quasicategory] [(C ⊗ C').Quasicategory] in
/-- The comparison map of an identity is the map induced by the functor. -/
private theorem toKan_universalMappingMap_id (g : D ⟶ C) (y z : D _⦋0⦌) :
    toKanHomotopyCategory.map (UniversalMappingMap g (g.app (op ⦋0⦌) y) y z (Edge.id _)) =
      toKanHomotopyCategory.map (rightMappingSpaceMap (opFunctor.map g) (opObjEquiv.symm z)
        (opObjEquiv.symm y)) := by
  have : C.op.Quasicategory := quasicategory_op
  have he : opEdge (Edge.id (g.app (op ⦋0⦌) y)) = Edge.id (opObjEquiv.symm _) := Edge.ext (by
    simp [opEdge, Edge.id_edge])
  have hp : toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opEdge (Edge.id (g.app (op ⦋0⦌) y)))) = 𝟙 _ := by
    rw [he]
    exact rightMappingSpacePostcompose_id_in_homotopyCategory _ _
  exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) hp).trans (Category.comp_id _))

/-- Maps to a product of Kan complexes are homotopic if their components are. -/
private theorem toKan_map_lift_eq {X Y Y' : SSet.{u}} [Y.KanComplex] [Y'.KanComplex]
    [(Y ⊗ Y').KanComplex] {a b : X ⟶ Y} {a' b' : X ⟶ Y'}
    (h : toKanHomotopyCategory.map a = toKanHomotopyCategory.map b)
    (h' : toKanHomotopyCategory.map a' = toKanHomotopyCategory.map b') :
    toKanHomotopyCategory.map (lift a a') = toKanHomotopyCategory.map (lift b b') := by
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 h
  obtain ⟨H'⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 h'
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨simplicialHomotopyOfCylinder
    (lift H.h H'.h)
    ((CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift H.h₀ H'.h₀))
    ((CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift H.h₁ H'.h₁))⟩

/-- The product of an equivalence of Kan complexes with a Kan complex is an equivalence. -/
private theorem isIso_toKan_whiskerRight {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Z.KanComplex] {f : X ⟶ Y} (h : IsIso (toKanHomotopyCategory.map f)) :
    IsIso (toKanHomotopyCategory.map (f ▷ Z)) := by
  have key {T : SSet.{u}} [T.KanComplex] {s : T ⟶ T}
      (hs : toKanHomotopyCategory.map s = toKanHomotopyCategory.map (𝟙 T)) :
      toKanHomotopyCategory.map (s ▷ Z) = 𝟙 _ := by
    have : (T ⊗ Z).KanComplex := kanComplex_prod
    have h₁ : toKanHomotopyCategory.map (fst T Z ≫ s) = toKanHomotopyCategory.map (fst T Z) := by
      rw [Functor.map_comp, hs, ← Functor.map_comp, Category.comp_id]
    have h₂ := toKan_map_lift_eq h₁ (rfl : toKanHomotopyCategory.map (snd T Z) = _)
    rw [← CategoryTheory.Functor.map_id]
    refine (congrArg _ ?_).trans (h₂.trans (congrArg _ ?_))
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨t, ⟨H⟩, ⟨H'⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1 h
  refine ⟨toKanHomotopyCategory.map (t ▷ Z), ?_, ?_⟩
  · rw [← Functor.map_comp, ← comp_whiskerRight]
    exact key ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩)
  · rw [← Functor.map_comp, ← comp_whiskerRight]
    exact key ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H'⟩)

/-- A map to a product is an equivalence if it is one after an equivalence of the first factor. -/
private theorem hasSimplicialHomotopyInverse_lift_of_comp {W M M' N : SSet.{u}} [W.KanComplex]
    [M.KanComplex] [M'.KanComplex] [N.KanComplex] {a : W ⟶ M} {f : M ⟶ M'} {c : W ⟶ M'}
    {b : W ⟶ N} (hc : c = a ≫ f) (hf : IsIso (toKanHomotopyCategory.map f))
    (h : HasSimplicialHomotopyInverse (lift c b)) : HasSimplicialHomotopyInverse (lift a b) := by
  have : (M ⊗ N).KanComplex := kanComplex_prod
  have : (M' ⊗ N).KanComplex := kanComplex_prod
  have := isIso_toKan_whiskerRight (Z := N) hf
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, hc,
    ← CartesianMonoidalCategory.lift_whiskerRight, Functor.map_comp] at h
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (f ▷ N)))

/-- Let `g : D ⟶ C` and `g' : D ⟶ C'` be functors and `u : x' ⟶ g'(y)` an edge. The pair of the
identity of `g(y)` and `u` is a universal arrow for the functor `(g, g')` relative to `z` if and
only if the maps from `y` to `z` are the pairs of a map from `g(y)` to `g(z)` and a map from `x'` to
`g'(z)`. -/
theorem isUniversalArrowAt_lift_iff {g : D ⟶ C} {g' : D ⟶ C'} {x' : C' _⦋0⦌} {y z : D _⦋0⦌}
    {u : Edge x' (g'.app (op ⦋0⦌) y)} :
    IsUniversalArrowAt (lift g g') (x := (g.app (op ⦋0⦌) y, x')) ((Edge.id _).tensor u) z ↔
      letI : C.op.Quasicategory := quasicategory_op
      letI : C'.op.Quasicategory := quasicategory_op
      HasSimplicialHomotopyInverse
        (lift (rightMappingSpaceMap (opFunctor.map g) (opObjEquiv.symm z) (opObjEquiv.symm y))
          (UniversalMappingMap g' x' y z u)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : C'.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have : (C ⊗ C').op.Quasicategory := quasicategory_op
  have := rightMappingSpace_kanComplex (opObjEquiv.symm z) (opObjEquiv.symm y)
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (g.app (op ⦋0⦌) z))
    (opObjEquiv.symm (g.app (op ⦋0⦌) y))
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (g'.app (op ⦋0⦌) z)) (opObjEquiv.symm x')
  have hk : (rightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm (g.app (op ⦋0⦌) y)) ⊗
      rightMappingSpace (opObjEquiv.symm (g'.app (op ⦋0⦌) z)) (opObjEquiv.symm x')).KanComplex :=
    kanComplex_prod
  have hW : IsLimit (BinaryFan.mk (opFunctor.map (fst C C')) (opFunctor.map (snd C C'))) :=
    mapIsLimitOfPreservesOfIsLimit opFunctor _ _
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct C C')
  have hi := isIso_lift_rightMappingSpaceMap (p := opFunctor.map (fst C C'))
    (p' := opFunctor.map (snd C C')) (fun f f' ↦ by
      obtain ⟨k, hk, hk'⟩ := BinaryFan.IsLimit.lift' hW f f'
      exact ⟨k, ⟨hk, hk'⟩, fun l hl ↦ BinaryFan.IsLimit.hom_ext hW (hl.1.trans hk.symm)
        (hl.2.trans hk'.symm)⟩)
    (opObjEquiv.symm ((lift g g').app (op ⦋0⦌) z))
    (opObjEquiv.symm (show (C ⊗ C') _⦋0⦌ from (g.app (op ⦋0⦌) y, x')))
  let t : Edge (X := C ⊗ C') (g.app (op ⦋0⦌) y, x') ((lift g g').app (op ⦋0⦌) y) :=
    (Edge.id _).tensor u
  have h₁ := (toKan_universalMappingMap_comp (lift g g') (fst C C') t z).trans
    (toKan_universalMappingMap_id g y z)
  have h₂ : _ = toKanHomotopyCategory.map (UniversalMappingMap g' x' y z u) :=
    toKan_universalMappingMap_comp (lift g g') (snd C C') t z
  have key := toKan_map_lift_eq
    (Y := rightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm (g.app (op ⦋0⦌) y)))
    (Y' := rightMappingSpace (opObjEquiv.symm (g'.app (op ⦋0⦌) z)) (opObjEquiv.symm x'))
    ((Functor.map_comp _ _ _).trans h₁) ((Functor.map_comp _ _ _).trans h₂)
  have hi' := @Functor.map_isIso _ _ _ _ _ _ toKanHomotopyCategory _ hi
  refine Iff.trans ?_ (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _ _ hk _)
  refine Iff.trans ?_ (iff_of_eq (congrArg IsIso (((Functor.map_comp _ _ _).symm.trans
    (congrArg _ (CartesianMonoidalCategory.comp_lift _ _ _))).trans key)))
  exact (@isIso_comp_right_iff _ _ _ _ _ _ _ hi').symm

omit [C.Quasicategory] [C'.Quasicategory] in
/-- The pair of an identity and an arrow `u` stays universal if one composes the functors `g` and
`g'` with a functor `j` that is fully faithful on the mapping space in question. -/
theorem isUniversalArrowAt_lift_comp {E : SSet.{u}} [E.Quasicategory] {g : D ⟶ C} {g' : D ⟶ C'}
    {j : E ⟶ D} {f : E ⟶ C} {f' : E ⟶ C'} (hf : j ≫ g = f) (hf' : j ≫ g' = f') {w z : E _⦋0⦌}
    {x' : C' _⦋0⦌} {u : Edge x' (g'.app (op ⦋0⦌) (j.app (op ⦋0⦌) w))}
    {v : Edge x' (f'.app (op ⦋0⦌) w)} (huv : u.edge = v.edge)
    (hj : HasSimplicialHomotopyInverse (rightMappingSpaceMap j w z))
    (h : IsUniversalArrowAt (lift g g') (x := (g.app (op ⦋0⦌) (j.app (op ⦋0⦌) w), x'))
      ((Edge.id _).tensor u) (j.app (op ⦋0⦌) z)) :
    IsUniversalArrowAt (lift f f') (x := (f.app (op ⦋0⦌) w, x')) ((Edge.id _).tensor v) z := by
  subst hf hf'
  obtain rfl : u = v := Edge.ext huv
  exact h.comp_fullyFaithful (t := (Edge.id (g.app (op ⦋0⦌) (j.app (op ⦋0⦌) w))).tensor u)
    (CartesianMonoidalCategory.comp_lift _ _ _) rfl hj

/-- The pair of an identity and an arrow `u` is universal for the functor `(g, g')` if it is
universal for the functor `(g ≫ j, g')`, where `j` is a functor that is fully faithful on the
mapping space in question. -/
theorem isUniversalArrowAt_lift_of_comp [B.Quasicategory] [(B ⊗ C').Quasicategory]
    {g : D ⟶ C} {g' : D ⟶ C'} {j : C ⟶ B} {k : D ⟶ B} (hk : g ≫ j = k) {x' : C' _⦋0⦌}
    {y z : D _⦋0⦌} {u : Edge x' (g'.app (op ⦋0⦌) y)}
    (hj : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap j (g.app (op ⦋0⦌) y) (g.app (op ⦋0⦌) z)))
    (h : IsUniversalArrowAt (lift k g') (x := (k.app (op ⦋0⦌) y, x')) ((Edge.id _).tensor u) z) :
    IsUniversalArrowAt (lift g g') (x := (g.app (op ⦋0⦌) y, x')) ((Edge.id _).tensor u) z := by
  subst hk
  have : B.op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : C'.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have := rightMappingSpace_kanComplex (opObjEquiv.symm z) (opObjEquiv.symm y)
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (g.app (op ⦋0⦌) z))
    (opObjEquiv.symm (g.app (op ⦋0⦌) y))
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (j.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)))
    (opObjEquiv.symm (j.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)))
  have := rightMappingSpace_kanComplex (opObjEquiv.symm (g'.app (op ⦋0⦌) z)) (opObjEquiv.symm x')
  have hj' : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap (opFunctor.map j)
      (opObjEquiv.symm (g.app (op ⦋0⦌) z)) (opObjEquiv.symm (g.app (op ⦋0⦌) y)))) := by
    rw [← toKan_universalMappingMap_id]
    refine (isUniversalArrowAt_iff_of_isIso ?_).2 hj
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hc : rightMappingSpaceMap (opFunctor.map (g ≫ j)) (opObjEquiv.symm z) (opObjEquiv.symm y) =
      rightMappingSpaceMap (opFunctor.map g) _ _ ≫ rightMappingSpaceMap (opFunctor.map j) _ _ :=
    rightMappingSpaceMap_comp (opFunctor.map g) (opFunctor.map j) _ _
  have h₁ : HasSimplicialHomotopyInverse (lift
      (rightMappingSpaceMap (opFunctor.map (g ≫ j)) (opObjEquiv.symm z) (opObjEquiv.symm y))
      (UniversalMappingMap g' x' y z u)) := isUniversalArrowAt_lift_iff.1 h
  exact isUniversalArrowAt_lift_iff.2 (hasSimplicialHomotopyInverse_lift_of_comp
    (M := rightMappingSpace (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm (g.app (op ⦋0⦌) y)))
    (M' := rightMappingSpace (opObjEquiv.symm (j.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)))
      (opObjEquiv.symm (j.app (op ⦋0⦌) (g.app (op ⦋0⦌) y))))
    (N := rightMappingSpace (opObjEquiv.symm (g'.app (op ⦋0⦌) z)) (opObjEquiv.symm x'))
    hc hj' h₁)

end HigherAlgebra.Adjunction
