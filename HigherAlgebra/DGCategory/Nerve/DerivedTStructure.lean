module

public import HigherAlgebra.DGCategory.Nerve.DerivedHomology
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Projective.RightExactExtension

/-!
# The t-structure on the nerve of complexes of projective objects

Let `A` be an abelian category with enough projective objects. We consider the differential graded
nerve of the bounded below chain complexes of projective objects of `A`. We prove that the objects
without homology in negative degrees and the objects without homology in positive degrees form a
t-structure.

A suspension raises the degree of homology by one, by the long exact sequence. Maps from an object
of the first class to an object without homology in nonnegative degrees vanish, because such maps
are determined by homology in degree zero. Finally, let `p` be a projective resolution of the part
of `x` in nonnegative degrees. Then the cofiber of `p ⟶ x` has no homology in nonnegative degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HomologicalComplex (homologyMap)
open HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- The objects of the nerve whose homology vanishes in negative degrees. -/
abbrev connective : ObjectProperty M.toSSet.HomotopyCategory := fun X =>
  ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
    ∀ n < 0, IsZero ((M.complex x).homology n)

/-- The objects of the nerve whose homology vanishes in positive degrees. -/
abbrev coconnective : ObjectProperty M.toSSet.HomotopyCategory := fun X =>
  ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
    ∀ n > 0, IsZero ((M.complex x).homology n)

variable {M}

private theorem exists_mk_eq_iff {p : M.toSSet _⦋0⦌ → Prop} {x : M.toSSet _⦋0⦌} :
    (∃ y, SSet.HomotopyCategory.mk y = SSet.HomotopyCategory.mk x ∧ p y) ↔ p x :=
  ⟨fun ⟨_, h, hy⟩ => SSet.HomotopyCategory.objEquiv.symm.injective h ▸ hy, fun h => ⟨x, rfl, h⟩⟩

/-- An object is connective exactly when its homology vanishes in negative degrees. -/
theorem connective_mk_iff {x : M.toSSet _⦋0⦌} :
    M.connective (SSet.HomotopyCategory.mk x) ↔ ∀ n < 0, IsZero ((M.complex x).homology n) :=
  exists_mk_eq_iff (p := fun x => ∀ n < 0, IsZero ((M.complex x).homology n))

/-- An object is coconnective exactly when its homology vanishes in positive degrees. -/
theorem coconnective_mk_iff {x : M.toSSet _⦋0⦌} :
    M.coconnective (SSet.HomotopyCategory.mk x) ↔ ∀ n > 0, IsZero ((M.complex x).homology n) :=
  exists_mk_eq_iff (p := fun x => ∀ n > 0, IsZero ((M.complex x).homology n))

variable (M) in
/-- The nerve of the bounded below complexes of projective objects is stable. -/
theorem isStable_of_projective : IsStable M.toSSet :=
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  (quasicategory_and_isStable_of_boundedBelow M).2

/-- A zero object has no homology. -/
theorem isZero_homology_of_isZero_vertex {z : M.toSSet _⦋0⦌}
    (hz : LeanFormalizations.Quasicategories.IsZero M.toSSet z) (n : ℤ) :
    IsZero ((M.complex z).homology n) := by
  have := M.quasicategory
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have := hasZeroObject_of_hasFiniteBiproducts (isProjective A).FullSubcategory
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ChainComplex (isProjective A).FullSubcategory ℤ)
  have hZ' (n : ℤ) : IsZero (Z.X n) := (HomologicalComplex.eval _ _ n).map_isZero hZ
  obtain ⟨o, ho⟩ := M.vertex_bijective.2 ⟨Z, .of_forall hZ'⟩
  have ho' : (M.vertex o).obj = Z := congrArg (fun L => L.obj) ho
  obtain ⟨i⟩ := nonempty_homology_iso (nonempty_iso_of_isZero hz
    (M.isZero_of_homotopy_id_zero_of_property ⟨Z, hZ, .of_forall hZ'⟩ (x := o)
      ⟨.ofEq ((ho' ▸ hZ).eq_of_src _ _)⟩)) n
  exact (isZero_homology_of_isZero (ho' ▸ hZ' n)).of_iso i

/-- Suspension raises the degree of homology by one. -/
theorem nonempty_homology_iso_of_isSuspension {x y : M.toSSet _⦋0⦌} (h : IsSuspension x y)
    (n : ℤ) : Nonempty ((M.complex y).homology n ≅ (M.complex x).homology (n - 1)) := by
  obtain ⟨σ, hσ, h₀, rfl, rfl⟩ := h
  obtain ⟨E, _, _, _, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨p, δ, w, w', w'', h₁, h₂, h₃⟩ := exists_homology_exact hσ (E := E)
    ((Equiv.symm_apply_eq _).1 hs.left).symm rfl
  have h₀' := isZero_homology_of_isZero_vertex h₀
  have : Mono (δ n) := (h₂ n).mono_g ((h₀' n).eq_of_src _ _)
  have : Epi (δ n) := (h₃ n).epi_f ((h₀' (n - 1)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (δ n)
  exact ⟨asIso (δ n)⟩

/-- The connective objects are closed under isomorphism. -/
theorem isClosedUnderIsomorphisms_connective : M.connective.IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} i hX => ?_⟩
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  rw [connective_mk_iff] at hX ⊢
  exact fun n hn => (hX n hn).of_iso (nonempty_homology_iso ⟨i.symm⟩ n).some

/-- The coconnective objects are closed under isomorphism. -/
theorem isClosedUnderIsomorphisms_coconnective : M.coconnective.IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} i hX => ?_⟩
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  rw [coconnective_mk_iff] at hX ⊢
  exact fun n hn => (hX n hn).of_iso (nonempty_homology_iso ⟨i.symm⟩ n).some

/-- The desuspensions of the coconnective objects are the objects whose homology vanishes in
nonnegative degrees. -/
theorem shift_coconnective_mk_iff {x : M.toSSet _⦋0⦌} :
    shift M.coconnective (-1) (SSet.HomotopyCategory.mk x) ↔
      ∀ n ≥ 0, IsZero ((M.complex x).homology n) := by
  have := M.quasicategory
  obtain ⟨s, hs, rfl⟩ := M.isStable_of_projective.exists_isSuspensionFamily x (0 + -1)
  rw [hs.shift_iff M.isStable_of_projective isClosedUnderIsomorphisms_coconnective,
    coconnective_mk_iff]
  have h (n : ℤ) := nonempty_homology_iso_of_isSuspension (hs (0 + -1)) n
  refine ⟨fun H n hn => ?_, fun H n hn => ?_⟩
  · obtain ⟨i⟩ := h (n + 1)
    rw [add_sub_cancel_right] at i
    exact (H (n + 1) (by lia)).of_iso i.symm
  · obtain ⟨i⟩ := h n
    exact (H (n - 1) (by lia)).of_iso i

variable [EnoughProjectives A]

/-- There is only one map from a connective object to an object without homology in nonnegative
degrees. -/
theorem subsingleton_hom_of_isZero_homology {x y : M.toSSet _⦋0⦌}
    (hx : ∀ n < 0, IsZero ((M.complex x).homology n))
    (hy : ∀ n ≥ 0, IsZero ((M.complex y).homology n)) :
    Subsingleton (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
  obtain ⟨p, hp, ⟨i⟩⟩ := exists_iso_of_isZero_homology hx
  obtain ⟨G, hG, hG'⟩ := M.exists_homologyFunctor 0
  refine ⟨fun f g => (cancel_epi i.hom).1
    ((homologyFunctor_map_bijective hG' hp fun n hn => hy n hn.le).1 ?_)⟩
  exact ((hG y).symm ▸ hy 0 le_rfl : IsZero (G.obj _)).eq_of_tgt _ _

/-- Every object is the middle term of a fiber sequence whose first term is connective and whose
last term has no homology in nonnegative degrees. -/
theorem exists_isFiberSequence_of_projective (x : M.toSSet _⦋0⦌) :
    ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet, IsFiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x ∧
        (∀ n < 0, IsZero ((M.complex (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))).homology n)) ∧
          ∀ n ≥ 0, IsZero ((M.complex (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))).homology n) := by
  have hC := M.isStable_of_projective
  obtain ⟨p, E, hp, hE⟩ := exists_edge_isIso_homologyMap x
  obtain ⟨σ, hσ, he⟩ := (hC.2.1 (SSet.yonedaEquiv.symm E.edge)).2
  have he' : SSet.yonedaEquiv (squareTopEdge σ) = E.edge :=
    ((Equiv.symm_apply_eq _).1 he.symm).symm
  obtain ⟨E', _, _, _, hs⟩ := exists_isSquareWithSides σ
  have e : E'.edge = E.edge := ((Equiv.symm_apply_eq _).1 hs.left).trans he'
  have h₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = p := by rw [← E'.src_eq, e, E.src_eq]
  have h₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x := by rw [← E'.tgt_eq, e, E.tgt_eq]
  refine ⟨σ, (hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ, h₁, fun n hn => ?_, ?_⟩
  · rw [h₀]
    exact isZero_homology_of_isZero (hp n hn)
  obtain ⟨q, δ, w, w', w'', h₂, h₃, h₄⟩ := exists_homology_exact hσ he' rfl
  intro n hn
  have := hE n hn
  refine (h₃ n).isZero_of_both_zeros ?_ ?_
  · exact (cancel_epi (homologyMap (complexMap E) n)).1
      ((w n).trans comp_zero.symm)
  · obtain hn | hn := lt_or_ge (n - 1) 0
    · exact (isZero_homology_of_isZero (hp _ hn)).eq_of_tgt _ _
    · have := hE _ hn
      exact (cancel_mono (homologyMap (complexMap E) (n - 1))).1
        ((w'' n).trans zero_comp.symm)

variable (M) in
/-- The connective and the coconnective objects are the two halves of a t-structure. -/
theorem isTStructure_of_projective : IsTStructure M.connective M.coconnective := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  refine ⟨isClosedUnderIsomorphisms_connective, isClosedUnderIsomorphisms_coconnective,
    fun X Y hX hY => ?_, ⟨fun X hX => ?_, fun X hX => ?_⟩, fun x => ?_⟩
  · induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact subsingleton_hom_of_isZero_homology (connective_mk_iff.1 hX)
      (shift_coconnective_mk_iff.1 hY)
  · induction X using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, hx⟩ := hC.exists_isSuspension_left y
    rw [hx.shift_one_iff hC isClosedUnderIsomorphisms_connective, connective_mk_iff] at hX
    exact connective_mk_iff.2 fun n hn => (hX (n - 1) (by lia)).of_iso
      (nonempty_homology_iso_of_isSuspension hx n).some
  · induction X using SSet.HomotopyCategory.rec with | mk y => ?_
    exact coconnective_mk_iff.2 fun n hn => shift_coconnective_mk_iff.1 hX n hn.le
  · obtain ⟨σ, hσ, h₁, h₀, h₂⟩ := exists_isFiberSequence_of_projective x
    exact ⟨σ, hσ, h₁, connective_mk_iff.2 h₀, shift_coconnective_mk_iff.2 h₂⟩

end HigherAlgebra.DGCategory.NerveModel
