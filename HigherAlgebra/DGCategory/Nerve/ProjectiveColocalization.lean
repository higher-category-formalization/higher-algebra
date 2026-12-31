module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherAlgebra.Homology.MappingCone
public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.DerivedHomology
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingConeHomology
import HigherAlgebra.Homology.ProjectiveReplacement
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Stable.ColocalizingFiberSequences

/-!
# Quasi-isomorphisms from complexes of projective objects

Let `A` be an abelian category with enough projective objects, and let `M` be the differential
graded nerve of the chain complexes in `A` that are bounded below. We show that a quasi-isomorphism
`P ⟶ X`, where `P` has projective terms, is a colocalizing edge of `M` for the complexes with
projective terms. So the mapping spaces out of these complexes do not distinguish `P` and `X`.

The quasicategory `M` is stable. The cofiber of `P ⟶ X` is an acyclic complex, and every chain map
from a bounded below complex of projective objects to an acyclic complex is homotopic to zero. The
suspension of a complex of projective objects is again such a complex.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Pointed
open HigherAlgebra.Limits HigherAlgebra.Quasicategory HigherAlgebra.Stable
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A]

section Edges

variable [Preadditive A] {Q : ObjectProperty (ChainComplex A ℤ)}
  (M : (fullChainComplexDGCategory Q).NerveModel)

/-- The vertices of the nerve whose complexes have projective terms. -/
@[expose] def projectiveTerms : ObjectProperty M.toSSet.HomotopyCategory :=
  fun x => ∀ k, Projective ((M.vertex (SSet.HomotopyCategory.objEquiv x)).obj.X k)

/-- There is at most one morphism between two complexes in the homotopy category of the nerve if
every chain map is homotopic to zero. -/
theorem subsingleton_hom_of_homotopy_zero {x y : M.toSSet _⦋0⦌}
    (h : ∀ f : (M.vertex x).obj ⟶ (M.vertex y).obj, Nonempty (Homotopy f 0)) :
    Subsingleton (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
  have := M.quasicategory
  obtain ⟨F, -, _, -, -, -, hF⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  refine ⟨fun φ ψ => F.map_injective ?_⟩
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  obtain ⟨e', rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ
  refine Arrow.mk_injective _ _ ((hF _ _ e).trans
    (Eq.trans (congrArg Arrow.mk ?_) (hF _ _ e').symm))
  exact HomotopyCategory.eq_of_homotopy _ _ ((h _).some.trans (h _).some.symm)

end Edges

/-- The mapping cone of a map between complexes with projective terms has projective terms. -/
theorem _root_.HigherAlgebra.IsMappingCone.projective [Preadditive A] {X Y K : ChainComplex A ℤ}
    {f : X ⟶ Y} {i : Y ⟶ K} {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n} (h : IsMappingCone f i j)
    (hX : ∀ n, Projective (X.X n)) (hY : ∀ n, Projective (Y.X n)) (n : ℤ) :
    Projective (K.X n) where
  factors g e _ := by
    have := hX (n - 1)
    have := hY n
    let a : Y.X n ⟶ _ := Projective.factorThru (i.f n ≫ g) e
    let b : X.X (n - 1) ⟶ _ := Projective.factorThru (j n ≫ g) e
    have ha : a ≫ e = i.f n ≫ g := Projective.factorThru_comp _ _
    have hb : b ≫ e = j n ≫ g := Projective.factorThru_comp _ _
    exact ⟨(h n).1.some.desc (BinaryCofan.mk a b), BinaryCofan.IsColimit.hom_ext (h n).1.some
      (((h n).1.some.fac_assoc _ ⟨.left⟩ _).trans ha)
      (((h n).1.some.fac_assoc _ ⟨.right⟩ _).trans hb)⟩

variable [Abelian A]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The mapping cone of a quasi-isomorphism is acyclic. -/
theorem _root_.HigherAlgebra.IsMappingCone.acyclic {X Y K : ChainComplex A ℤ} {f : X ⟶ Y}
    {i : Y ⟶ K} {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n} (h : IsMappingCone f i j) [QuasiIso f] :
    K.Acyclic := by
  obtain ⟨w, δ, w', w'', h₁, h₂, h₃⟩ := h.exists_homology_exact
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hi : HomologicalComplex.homologyMap i n = 0 := (h₁ n).epi_f_iff.1 inferInstance
  have hδ : δ n = 0 := (h₃ n).mono_g_iff.1 inferInstance
  exact (h₂ n).isZero_of_both_zeros hi hδ

/-- Every chain map from a bounded below complex of projective objects to an acyclic complex is
homotopic to zero. -/
theorem _root_.HigherAlgebra.Homology.nonempty_homotopy_zero_of_acyclic {P K : ChainComplex A ℤ}
    (hP : ∀ n, Projective (P.X n)) (hP' : boundedBelow A P) (hK : K.Acyclic) (f : P ⟶ K) :
    Nonempty (Homotopy f 0) := by
  obtain ⟨a, ha⟩ := (boundedBelow_iff P).1 hP'
  have := isKProjective_cochainComplex_of_projective hP a ha
  obtain ⟨O, hO⟩ := HasZeroObject.zero (C := ChainComplex A ℤ)
  have : QuasiIso (0 : K ⟶ O) := ⟨fun n => by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h₁ := (K.exactAt_iff_isZero_homology n).1 (hK n)
    have h₂ : IsZero (O.homology n) :=
      (HomologicalComplex.homologyFunctor A _ n).map_isZero hO
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  exact nonempty_homotopy_zero_of_comp (0 : K ⟶ O) f (.ofEq (hO.eq_of_tgt _ _))

variable [EnoughProjectives A] (M : (fullChainComplexDGCategory (boundedBelow A)).NerveModel)

/-- For a bounded below chain complex `X`, a quasi-isomorphism `P ⟶ X` from a bounded below complex
of projective objects is a colocalizing edge for the complexes of projective objects. -/
theorem isColocalizing_of_quasiIso {p x : M.toSSet _⦋0⦌} (e : M.toSSet.Edge p x)
    (hp : ∀ k, Projective ((M.vertex p).obj.X k))
    (he : QuasiIso (M.edgeEquivFullChainMap p x e).hom) :
    have := M.quasicategory
    IsColocalizing M.projectiveTerms e := by
  intro
  obtain ⟨-, hM⟩ := quasicategory_and_isStable_of_boundedBelow M
  obtain ⟨O, hO⟩ := HasZeroObject.zero (C := ChainComplex A ℤ)
  have hOb : boundedBelow A O := .of_forall fun n => isZero_X_of_isZero hO n
  -- The cofiber of an edge is a mapping cone.
  have cone {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
      ∃ (k : M.toSSet _⦋0⦌) (i : (M.vertex y).obj ⟶ (M.vertex k).obj)
        (j : ∀ n : ℤ, (M.vertex x).obj.X (n - 1) ⟶ (M.vertex k).obj.X n),
        IsMappingCone (M.edgeEquivFullChainMap x y E).hom i j ∧
          ∀ {σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet}, IsCofiberSequence σ →
            SSet.yonedaEquiv (squareTopEdge σ) = E.edge →
              Nonempty (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅
                SSet.HomotopyCategory.mk k) := by
    obtain ⟨K, i, j, h⟩ := exists_isMappingCone (M.edgeEquivFullChainMap x y E).hom
    obtain ⟨k, hk⟩ := M.vertex_bijective.2 ⟨K, boundedBelow_of_isMappingCone h
      (M.vertex x).property (M.vertex y).property⟩
    obtain rfl : (M.vertex k).obj = K := congrArg (·.obj) hk
    refine ⟨k, i, j, h, fun {σ} hσ hE => ?_⟩
    obtain ⟨k', hk', e⟩ := M.exists_iso_of_isCofiberSequence ⟨O, hO, hOb⟩
      (fun h hX hY => boundedBelow_of_isMappingCone h hX hY) hσ hE h
    rwa [M.vertex_bijective.1 (ObjectProperty.FullSubcategory.ext hk')] at e
  let P := M.projectiveTerms.isoClosure
  have hP {k : M.toSSet _⦋0⦌} (hk : ∀ n, Projective ((M.vertex k).obj.X n)) :
      P (SSet.HomotopyCategory.mk k) := M.projectiveTerms.le_isoClosure _ hk
  -- There are no nonzero maps to the cofiber of a quasi-isomorphism.
  have orth {x y b : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y} {g : M.toSSet.Edge y b}
      (hE : QuasiIso (M.edgeEquivFullChainMap x y E).hom) (hEg : HasFiberSequence E g)
      (z : M.toSSet _⦋0⦌) (hz : P (SSet.HomotopyCategory.mk z)) :
      Subsingleton (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk b) := by
    obtain ⟨k, i, j, h, hk⟩ := cone E
    obtain ⟨σ, _, _, _, hσ, hs⟩ := hEg
    obtain ⟨e⟩ := hk ((hM.isFiberSequence_iff_isCofiberSequence σ).1 hσ)
      ((congrArg SSet.yonedaEquiv hs.left.symm).trans (Equiv.apply_symm_apply _ _))
    rw [hs.corners.2.2.2] at e
    obtain ⟨z', hz', ⟨e'⟩⟩ := hz
    induction z' using SSet.HomotopyCategory.rec with | mk z' => ?_
    have := M.subsingleton_hom_of_homotopy_zero (x := z') (y := k)
      (nonempty_homotopy_zero_of_acyclic hz' (M.vertex z').property h.acyclic)
    exact (Iso.homCongr e' e).subsingleton
  refine fun z hz => isColocalizing_of_hasFiberSequence (P := P) hM ?_ (fun x => ?_)
    (hM.exists_hasFiberSequence_right e).choose_spec.choose_spec (hP hp)
    (orth he (hM.exists_hasFiberSequence_right e).choose_spec.choose_spec) z (hP hz)
  · rintro x ⟨p, hp, ⟨i⟩⟩
    induction p using SSet.HomotopyCategory.rec with | mk p => ?_
    obtain ⟨o, ho⟩ := M.vertex_bijective.2 ⟨O, hOb⟩
    have hoz : LeanFormalizations.Quasicategories.IsZero M.toSSet o :=
      M.isZero_of_homotopy_id_zero_of_property ⟨O, hO, hOb⟩
        (by rw [ho]; exact ⟨.ofEq (hO.eq_of_src _ _)⟩)
    obtain ⟨E⟩ := nonempty_edge_of_isZero_right hoz p
    obtain ⟨σ, hσ, h⟩ := hM.hasCofiber (SSet.yonedaEquiv.symm E.edge)
    obtain ⟨E', _, _, _, hs⟩ := exists_isSquareWithSides σ
    have hE : E'.edge = E.edge := SSet.yonedaEquiv.symm.injective (hs.left.trans h)
    have hsus : IsSuspension p (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
      ⟨σ, hσ, by rwa [← E'.tgt_eq, hE, E.tgt_eq], by rw [← E'.src_eq, hE, E.src_eq], rfl⟩
    obtain ⟨k, _, j, hj, hk⟩ := cone E
    obtain ⟨e⟩ := hk hσ ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
    obtain ⟨y, hy⟩ := hM.exists_isSuspension x
    obtain ⟨e'⟩ := hy.nonempty_iso_right hM hsus i
    refine ⟨y, ⟨.mk k, fun n => ?_, ⟨e' ≪≫ e⟩⟩, hy⟩
    exact hj.projective hp (fun m => by
      rw [ho]
      exact (isZero_X_of_isZero hO m).projective) n
  · obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (M.vertex x).property
    obtain ⟨R, f, hR, hR', hf⟩ := exists_quasiIso_projective _ a ha
    obtain ⟨r, hr⟩ := M.vertex_bijective.2 ⟨R, (boundedBelow_iff _).2 ⟨a, hR'⟩⟩
    obtain rfl : (M.vertex r).obj = R := congrArg (·.obj) hr
    let E := (M.edgeEquivFullChainMap r x).symm (ObjectProperty.homMk f)
    have hE : QuasiIso (M.edgeEquivFullChainMap r x E).hom := by
      rw [Equiv.apply_symm_apply]
      exact hf
    obtain ⟨b, g, hg⟩ := hM.exists_hasFiberSequence_right E
    exact ⟨r, b, E, g, hg, hP hR, orth hE hg⟩

end HigherAlgebra.DGCategory.NerveModel
