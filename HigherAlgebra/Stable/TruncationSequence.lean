module

public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# The fiber sequence of the two truncations of an object

Let `A` and `B` form a truncation pair on a stable quasicategory `C`. Let `L` be a left adjoint of
the inclusion of the full subcategory on `B`, and `R` a right adjoint of the inclusion of the full
subcategory on `A`. We show that every object `x` is the middle term of a fiber sequence
`R x ⟶ x ⟶ L x` (`IsTruncationPair.exists_isFiberSequence_of_adjoints`). Its first arrow is
universal among the maps from objects of `A`, and its second arrow among the maps to objects of `B`.

The fiber sequence `a ⟶ x ⟶ b` of the pair has these universal properties. Hence `a` is isomorphic
to `R x` and `b` to `L x`, and we can replace the first and the last vertex of the square.

We also compare two truncation pairs. If one of the classes `B` and `B'` contains the other, then
the truncations for the pair of `B` preserve `B'` (`IsTruncationPair.range_comp_adjoints_le`).
-/

public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The reversed edges of a fiber sequence form a fiber sequence in the opposite quasicategory. -/
theorem HasFiberSequence.op (hC : IsStable C) {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (h : HasFiberSequence f g) : HasFiberSequence (C := C.op) (opEdge g) (opEdge f) := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs.corners
  have key {c d : C _⦋0⦌} {e : Edge c d} {k : (Δ[1] : SSet.{u}) ⟶ C}
      (he : SSet.yonedaEquiv.symm e.edge = k) :
      oppositeEdge k = SSet.yonedaEquiv.symm (opEdge e).edge := by
    subst he
    exact SSet.yonedaEquiv.injective rfl
  obtain ⟨g', q', f', p', hs'⟩ := exists_isSquareWithSides (oppositeSquare σ)
  have hg : g' = opEdge g :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hs'.left.trans
      ((squareTopEdge_oppositeSquare σ).trans (key hs.bottom))))
  have hf : f' = opEdge f :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hs'.bottom.trans
      ((squareRightEdge_oppositeSquare σ).trans (key hs.left))))
  subst hg hf
  exact ⟨oppositeSquare σ, _, q', p', (isFiberSequence_oppositeSquare_iff σ).2
    ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ), hs'⟩

/-- The end points of a fiber sequence can be replaced by isomorphic objects. -/
theorem HasFiberSequence.exists_replace_ends {a b x a' b' : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (h : HasFiberSequence f g) (ha : Nonempty (mk a ≅ mk a')) (hb : Nonempty (mk b ≅ mk b')) :
    ∃ (f' : Edge a' x) (g' : Edge x b'), HasFiberSequence f' g' := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
  obtain ⟨τ, rfl, h₁, rfl, e⟩ := exists_areHomotopic_replace_ends σ ha hb
  rw [← h₁]
  exact ((isFiberSequence_iff_of_areHomotopic e).1 hσ).exists_hasFiberSequence

/-- The unit of a reflective subcategory on an object `x` is a localization of `x`. -/
private theorem exists_isLocalizationMorphism {B : ObjectProperty C.HomotopyCategory}
    {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) (x : C _⦋0⦌) :
    ∃ e : Edge x ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x),
      IsLocalizationMorphism B (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨H, h₀, h₁, h⟩ := hL.exists_unitCylinder
  let m := CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))
  have hm (i : Fin 2) : m.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (x, SSet.stdSimplex.obj₀Equiv.symm i) := Prod.ext
        (const_app_zero_vertex (A := (Δ[1] : SSet.{u})) x (SSet.stdSimplex.obj₀Equiv.symm i)) rfl
  have hx : (m ≫ H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x :=
    (congrArg (H.app (op ⦋0⦌)) (hm 0)).trans (congrArg (fun k ↦ k.app (op ⦋0⦌) x) h₀)
  have hy : (m ≫ H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x :=
    (congrArg (H.app (op ⦋0⦌)) (hm 1)).trans (congrArg (fun k ↦ k.app (op ⦋0⦌) x) h₁)
  obtain ⟨e, he⟩ : ∃ e : Edge x ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x),
      SSet.yonedaEquiv.symm e.edge = m ≫ H := by
    generalize m ≫ H = k at hx hy ⊢
    generalize (L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x = y at hy ⊢
    subst hx hy
    exact ⟨CombinatorialModelPresentability.edgeOfSimplicialMap k, Equiv.symm_apply_apply _ _⟩
  refine ⟨e, ?_⟩
  rw [he, isLocalizationMorphism_iff_mem_arrowsInvertedBy]
  refine ⟨?_, (h x).1⟩
  change B (mk ((m ≫ H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)))
  rw [hy]
  exact (mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) x).2

/-- Two localizations of the same object have isomorphic targets. -/
private theorem nonempty_iso_of_isLocalizationMorphism {B : ObjectProperty C.HomotopyCategory}
    {x b b' : C _⦋0⦌} {e : Edge x b} {e' : Edge x b'}
    (h : IsLocalizationMorphism B (SSet.yonedaEquiv.symm e.edge))
    (h' : IsLocalizationMorphism B (SSet.yonedaEquiv.symm e'.edge)) :
    Nonempty (mk b ≅ mk b') := by
  have hb := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition B e).1 h).1
  have hb' := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition B e').1 h').1
  obtain ⟨i, hi⟩ := (h.bijective_homMk_comp hb').2 (homMk e')
  obtain ⟨j, hj⟩ := (h'.bijective_homMk_comp hb).2 (homMk e)
  dsimp only at hi hj
  refine ⟨i, j, (h.bijective_homMk_comp hb).1 ?_, (h'.bijective_homMk_comp hb').1 ?_⟩ <;>
    dsimp only
  · rw [← Category.assoc, hi, hj, Category.comp_id]
  · rw [← Category.assoc, hj, hi, Category.comp_id]

namespace IsTruncationPair

variable {A B : ObjectProperty C.HomotopyCategory} {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- In a fiber sequence `a ⟶ x ⟶ b` with `a` in the first class and `b` in the second class of a
truncation pair, the arrow `x ⟶ b` is universal among the maps to objects of the second class. -/
theorem bijective_homMk_comp (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b)) {w : C _⦋0⦌} (hw : B (mk w)) :
    Function.Bijective fun φ : mk b ⟶ mk w ↦ homMk g ≫ φ :=
  (h.isLocalizationMorphism hC hfg ha hb).bijective_homMk_comp hw

/-- In a fiber sequence `a ⟶ x ⟶ b` with `a` in the first class and `b` in the second class of a
truncation pair, the arrow `a ⟶ x` is universal among the maps from objects of the first class. -/
theorem bijective_comp_homMk (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b)) {w : C _⦋0⦌} (hw : A (mk w)) :
    Function.Bijective fun φ : mk w ⟶ mk a ↦ φ ≫ homMk f := by
  have : C.op.Quasicategory := quasicategory_op
  exact (bijective_opEdge_comp_iff f).1 ((h.opposite hC).bijective_homMk_comp (isStable_op_iff.2 hC)
    (hfg.op hC) ((oppositeObjectProperty_mk _ _).2 hb) ((oppositeObjectProperty_mk _ _).2 ha)
    ((oppositeObjectProperty_mk _ _).2 hw))

/-- The last term of the fiber sequence of `x` is the value of each left adjoint of the inclusion of
the second class. -/
theorem nonempty_iso_leftAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b))
    {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    Nonempty (mk b ≅ mk ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x)) := by
  obtain ⟨e, he⟩ := exists_isLocalizationMorphism hL x
  exact nonempty_iso_of_isLocalizationMorphism (h.isLocalizationMorphism hC hfg ha hb) he

/-- The first term of the fiber sequence of `x` is the value of each right adjoint of the inclusion
of the first class. -/
theorem nonempty_iso_rightAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b))
    {R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) :
    Nonempty (mk a ≅ mk ((R ≫ (fullSubcategory C A).ι).app (op ⦋0⦌) x)) := by
  have : C.op.Quasicategory := quasicategory_op
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (SSet.opFunctor.obj (fullSubcategory C A : SSet.{u})).Quasicategory := quasicategory_op
  have : (SSet.opFunctor.obj C).Quasicategory := quasicategory_op
  have : (fullSubcategory C.op (oppositeObjectProperty A) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let e := fullSubcategoryOppositeIso A
  have hL : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map R ≫ e.hom)
      (fullSubcategory C.op (oppositeObjectProperty A)).ι := by
    refine hR.op.of_endpointIso (Iso.refl _) e.symm ?_ ?_
    · rw [Iso.refl_hom, Iso.symm_hom, Category.assoc, e.hom_inv_id, Category.comp_id]
      exact Category.id_comp _
    · rw [Iso.symm_hom, Iso.refl_hom, Iso.inv_comp_eq, ← Category.assoc,
        fullSubcategoryOppositeIso_hom_ι]
      exact (Category.comp_id _).symm
  have key := (h.opposite hC).nonempty_iso_leftAdjoint (isStable_op_iff.2 hC) (hfg.op hC)
    ((oppositeObjectProperty_mk _ _).2 hb) ((oppositeObjectProperty_mk _ _).2 ha) hL
  rw [Category.assoc, fullSubcategoryOppositeIso_hom_ι, ← Functor.map_comp] at key
  exact nonempty_iso_op_iff.1 key

/-- **The fiber sequence of the truncations.** Let `L` be a left adjoint of the inclusion of the
second class and `R` a right adjoint of the inclusion of the first class of a truncation pair. Every
object `x` is the middle term of a fiber sequence from `R x` to `L x`. Its two arrows are universal
among the maps from the first class to `x` and among the maps from `x` to the second class. -/
theorem exists_isFiberSequence_of_adjoints (hC : IsStable C) (h : IsTruncationPair A B)
    {L : C ⟶ (fullSubcategory C B : SSet.{u})} {R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) (x : C _⦋0⦌) :
    ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (f : Edge ((R ≫ (fullSubcategory C A).ι).app (op ⦋0⦌) x) x)
      (g : Edge x ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x)),
      IsFiberSequence σ ∧ SSet.yonedaEquiv (squareTopEdge σ) = f.edge ∧
        SSet.yonedaEquiv (squareRightEdge σ) = g.edge ∧
          (∀ Y, A Y → Function.Bijective fun φ : Y ⟶ mk _ ↦ φ ≫ homMk f) ∧
            ∀ Y, B Y → Function.Bijective fun φ : mk _ ⟶ Y ↦ homMk g ≫ φ := by
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x
  obtain ⟨f', g', h'⟩ := hfg.exists_replace_ends (h.nonempty_iso_rightAdjoint hC hfg ha hb hR)
    (h.nonempty_iso_leftAdjoint hC hfg ha hb hL)
  have ha' := (mem_fullSubcategory_obj_zero A _).1 (R.app (op ⦋0⦌) x).2
  have hb' := (mem_fullSubcategory_obj_zero B _).1 (L.app (op ⦋0⦌) x).2
  obtain ⟨σ, z, p, q, hσ, hs⟩ := id h'
  exact ⟨σ, f', g', hσ, (congrArg _ hs.left.symm).trans (Equiv.apply_symm_apply _ _),
    (congrArg _ hs.bottom.symm).trans (Equiv.apply_symm_apply _ _),
    fun Y hY ↦ h.bijective_comp_homMk hC h' ha' hb' (w := SSet.HomotopyCategory.objEquiv Y) hY,
    fun Y hY ↦ h.bijective_homMk_comp hC h' ha' hb' (w := SSet.HomotopyCategory.objEquiv Y) hY⟩

/-- Let `B` and `B'` be the second classes of two truncation pairs, and suppose that one of them
contains the other. If `x` is in `B'`, then so are both ends of the fiber sequence of `x` for the
pair of `B`. -/
theorem right_of_hasFiberSequence_of_le (hC : IsStable C) (h : IsTruncationPair A B)
    {A' B' : ObjectProperty C.HomotopyCategory} (h' : IsTruncationPair A' B')
    (hB : B ≤ B' ∨ B' ≤ B) (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b))
    (hx : B' (mk x)) : B' (mk a) ∧ B' (mk b) := by
  obtain hB | hB := hB
  · exact ⟨h'.right_of_hasFiberSequence_left hC hfg hx (hB _ hb), hB _ hb⟩
  · have ha' := h.right_of_hasFiberSequence_left hC hfg (hB _ hx) hb
    have hz := hC.isZero_of_subsingleton (h.subsingleton_hom ha ha')
    obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left hC hz
    exact ⟨h'.right_of_isFinal hC hz.2, h'.isClosedUnderIsomorphisms_right.of_iso i hx⟩

/-- The truncations of the objects of `B'` for the pair of `B` are in `B'`, if one of the classes
`B` and `B'` contains the other. -/
theorem range_comp_adjoints_le (hC : IsStable C) (h : IsTruncationPair A B)
    {A' B' : ObjectProperty C.HomotopyCategory} (h' : IsTruncationPair A' B')
    (hB : B ≤ B' ∨ B' ≤ B)
    {L : C ⟶ (fullSubcategory C B : SSet.{u})} {R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) :
    SSet.Subcomplex.range ((fullSubcategory C B').ι ≫ L ≫ (fullSubcategory C B).ι) ≤
        fullSubcategory C B' ∧
      SSet.Subcomplex.range ((fullSubcategory C B').ι ≫ R ≫ (fullSubcategory C A).ι) ≤
        fullSubcategory C B' := by
  have key (x : (fullSubcategory C B' : SSet.{u}) _⦋0⦌) :
      B' (mk ((R ≫ (fullSubcategory C A).ι).app (op ⦋0⦌) x.1)) ∧
        B' (mk ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x.1)) := by
    obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x.1
    obtain ⟨ha', hb'⟩ := h.right_of_hasFiberSequence_of_le hC h' hB hfg ha hb
      ((mem_fullSubcategory_obj_zero B' _).1 x.2)
    obtain ⟨i⟩ := h.nonempty_iso_rightAdjoint hC hfg ha hb hR
    obtain ⟨j⟩ := h.nonempty_iso_leftAdjoint hC hfg ha hb hL
    exact ⟨h'.isClosedUnderIsomorphisms_right.of_iso i ha',
      h'.isClosedUnderIsomorphisms_right.of_iso j hb'⟩
  exact ⟨range_le_fullSubcategory_of_vertices B' _ fun x ↦ (key x).2,
    range_le_fullSubcategory_of_vertices B' _ fun x ↦ (key x).1⟩

end IsTruncationPair

/-- A left adjoint `L` of the inclusion of the full subcategory on `Q` is homotopic to the identity
on each smaller full subcategory. -/
theorem areHomotopic_ι_comp_leftAdjoint {P Q : ObjectProperty C.HomotopyCategory} (hPQ : P ≤ Q)
    {L : C ⟶ (fullSubcategory C Q : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C Q).ι) :
    AreHomotopic ((fullSubcategory C P).ι ≫ L ≫ (fullSubcategory C Q).ι)
      (fullSubcategory C P).ι := by
  have h := ((areHomotopic_ι_comp_reflector hL).comp_right (fullSubcategory C Q).ι).comp_left
    (SSet.Subcomplex.homOfLE
      (show fullSubcategory C P ≤ fullSubcategory C Q from fun _ _ hs v ↦ hPQ _ (hs v)))
  rwa [Category.assoc, Category.id_comp, ← Category.assoc, SSet.Subcomplex.homOfLE_ι] at h

/-- For a t-structure the objects in degrees `≤ n` are in degrees `≤ m` if `n ≤ m`. -/
theorem IsTStructure.shift_right_mono (hC : IsStable C) {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q) : Monotone (shift Q) := by
  refine monotone_int_of_le_succ fun n ↦ ?_
  have := shift_mono h.2.2.2.1.2 (n + 1)
  rwa [shift_shift hC h.2.1, neg_add_cancel_comm_assoc] at this

end HigherAlgebra.Stable
