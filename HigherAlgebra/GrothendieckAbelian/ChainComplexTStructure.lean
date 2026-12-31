module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.Stable.TStructure
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.DGCategory.Nerve.StrictSquares
import HigherAlgebra.GrothendieckAbelian.DerivedCategoryStable
import HigherAlgebra.GrothendieckAbelian.FibrantComplex
import HigherAlgebra.GrothendieckAbelian.TruncatedFibrantComplex
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.HomComplexQuasiIso
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.IntChainComplex
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingConeHomology
import HigherAlgebra.Homology.SplitReplacement
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter6.EssentialImageClosure
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologySequence

/-!
# The t-structure on the differential graded nerve of chain complexes

Let `A` be an abelian category with enough injective objects (for example, a Grothendieck abelian
category). We consider the differential graded nerve `N` of the category of all integer-graded chain
complexes in `A`. We prove Higher Algebra, Proposition 1.3.5.18: the connective objects (those with
vanishing homology in negative degrees) and the essential image of the fibrant coconnective objects
(those isomorphic in the homotopy category to a fibrant complex with vanishing homology in positive
degrees) determine a t-structure on the stable quasicategory `N`.

* Stability of `N` follows immediately from `quasicategory_and_isStable_of_isMappingCone`.
* Suspensions shift homology up by one and preserve fibrancy up to homotopy equivalence (using
  `rlp_of_isMappingCone` and `rlp_of_isMappingCone_zero`). Hence `D(A)≤0[-1]` is the essential image
  of the fibrant complexes whose homology vanishes in nonnegative degrees.
* Orthogonality between `N≥0` and `D(A)≤0[-1]` follows from Remark 1.3.5.17
  (`exists_upperTruncation_rlp`) and K-injectivity (Lemma 1.3.5.12): replacing a fibrant target
  `Q ∈ D(A)≤-1` by its upper truncation at `-1` makes it vanish in nonnegative degrees, while the
  lower truncation `Y ⟶ M` of `M ∈ N≥0` is a quasi-isomorphism from a complex vanishing in negative
  degrees, so every map `M ⟶ τ` vanishes on `Y` and is therefore nullhomotopic.
* The truncation fiber sequence for `M` is obtained by taking an injective replacement `M''` of the
  upper truncation of `M` at `-1` vanishing in nonnegative degrees, replacing `M ⟶ M''` by the
  second map of a degreewise split short exact sequence `X' ⟶ T ⟶ M''` with `T` homotopy equivalent
  to `M`, forming the resulting strict fiber sequence in `N`, and replacing the middle vertex by `M`
  up to homotopy.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HomologicalComplex (homologyMap)
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.MappingComplex
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial ZeroObject

universe v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The property of being fibrant for the injective model structure on chain complexes. -/
abbrev isFibrant (K : ChainComplex A ℤ) : Prop :=
  (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp (0 : K ⟶ 0)

private theorem isFibrant_zero : isFibrant (0 : ChainComplex A ℤ) := by
  rintro X Y i ⟨_, _⟩
  exact ⟨fun _ => ⟨⟨⟨0, (isZero_zero _).eq_of_tgt _ _, (isZero_zero _).eq_of_tgt _ _⟩⟩⟩⟩

/-- The connective objects of the differential graded nerve of all chain complexes: those whose
homology vanishes in negative degrees. -/
abbrev connectiveChain
    (M : (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ => True)).NerveModel) :
    ObjectProperty M.toSSet.HomotopyCategory := fun X =>
  ∃ x : M.toSSet _⦋0⦌, mk x = X ∧ ∀ k < 0, IsZero ((M.vertex x).obj.homology k)

/-- The replete coconnective fibrant subcategory `D(A)≤0` inside the differential graded nerve of
all chain complexes: objects isomorphic in the homotopy category to a fibrant complex whose homology
vanishes in positive degrees. -/
abbrev coconnectiveFibrant
    (M : (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ => True)).NerveModel) :
    ObjectProperty M.toSSet.HomotopyCategory := fun X =>
  ∃ x : M.toSSet _⦋0⦌, Nonempty (mk x ≅ X) ∧
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : (M.vertex x).obj ⟶ 0) ∧
    ∀ k > 0, IsZero ((M.vertex x).obj.homology k)

section NerveProperties

variable (M : (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ => True)).NerveModel)

/-- The differential graded nerve of all chain complexes in an abelian category is a stable
quasicategory. -/
theorem quasicategory_and_isStable_of_allChainComplexes :
    M.toSSet.Quasicategory ∧ IsStable M.toSSet := by
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  exact quasicategory_and_isStable_of_isMappingCone _
    ⟨0, isZero_zero _, trivial⟩ (fun _ _ _ => trivial) (fun _ _ _ => trivial) M

variable {M}

private theorem connectiveChain_mk_iff {x : M.toSSet _⦋0⦌} :
    connectiveChain M (mk x) ↔ ∀ k < 0, IsZero ((M.vertex x).obj.homology k) :=
  ⟨fun ⟨_, h, hy⟩ => SSet.HomotopyCategory.objEquiv.symm.injective h ▸ hy, fun h => ⟨x, rfl, h⟩⟩

private theorem nonempty_homology_iso_all {x y : M.toSSet _⦋0⦌}
    (h : Nonempty (mk x ≅ mk y)) (n : ℤ) :
    Nonempty ((M.vertex x).obj.homology n ≅ (M.vertex y).obj.homology n) := by
  obtain ⟨F, -, -, -, hobj, -, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let H : HomotopyCategory A (.down ℤ) ⥤ A :=
    CategoryTheory.Quotient.lift _ (HomologicalComplex.homologyFunctor A (.down ℤ) n)
      fun _ _ _ _ ⟨ht⟩ => ht.homologyMap_eq n
  exact h.map fun i => eqToIso (congrArg H.obj (hobj x)).symm ≪≫ (F ⋙ H).mapIso i ≪≫
    eqToIso (congrArg H.obj (hobj y))

private theorem nonempty_iso_of_homotopyEquiv {x y : M.toSSet _⦋0⦌}
    (e : HomotopyEquiv (M.vertex x).obj (M.vertex y).obj) :
    Nonempty (mk x ≅ mk y) := by
  obtain ⟨F, hFull, hFaith, -, hobj, -, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let q := HomotopyCategory.quotient A (.down ℤ)
  let eq : q.obj (M.vertex x).obj ≅ q.obj (M.vertex y).obj :=
    { hom := q.map e.hom
      inv := q.map e.inv
      hom_inv_id := by
        rw [← q.map_comp, ← q.map_id]
        exact HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId
      inv_hom_id := by
        rw [← q.map_comp, ← q.map_id]
        exact HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId }
  exact ⟨F.preimageIso (eqToIso (hobj x) ≪≫ eq ≪≫ eqToIso (hobj y).symm)⟩

private theorem subsingleton_hom_of_homotopy_zero {x y : M.toSSet _⦋0⦌}
    (h : ∀ f : (M.vertex x).obj ⟶ (M.vertex y).obj, Nonempty (Homotopy f 0)) :
    Subsingleton (mk x ⟶ mk y) := by
  obtain ⟨F, -, hFaith, -, hobj, -, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let q := HomotopyCategory.quotient A (.down ℤ)
  have hsub : Subsingleton (q.obj (M.vertex x).obj ⟶ q.obj (M.vertex y).obj) := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨f, rfl⟩ := q.map_surjective u
    obtain ⟨g, rfl⟩ := q.map_surjective v
    obtain ⟨Hf⟩ := h f
    obtain ⟨Hg⟩ := h g
    exact (HomotopyCategory.eq_of_homotopy f 0 Hf).trans
      (HomotopyCategory.eq_of_homotopy g 0 Hg).symm
  refine ⟨fun u v => F.map_injective ?_⟩
  have h' : (eqToIso (hobj x)).inv ≫ F.map u ≫ (eqToIso (hobj y)).hom =
      (eqToIso (hobj x)).inv ≫ F.map v ≫ (eqToIso (hobj y)).hom :=
    Subsingleton.elim _ _
  exact (cancel_mono (eqToIso (hobj y)).hom).1 ((cancel_epi (eqToIso (hobj x)).inv).1 h')

private theorem isZero_homology_of_isZero_vertex_all {z : M.toSSet _⦋0⦌}
    (hz : LeanFormalizations.Quasicategories.IsZero M.toSSet z) (n : ℤ) :
    IsZero ((M.vertex z).obj.homology n) := by
  have := M.quasicategory
  obtain ⟨o, ho⟩ := M.vertex_bijective.2 ⟨0, trivial⟩
  have ho' : (M.vertex o).obj = 0 := congrArg (fun L => L.obj) ho
  have hoz : LeanFormalizations.Quasicategories.IsZero M.toSSet o :=
    M.isZero_of_homotopy_id_zero_of_property ⟨0, isZero_zero _, trivial⟩
      ⟨.ofEq ((ho' ▸ isZero_zero _).eq_of_src _ _)⟩
  obtain ⟨i⟩ := nonempty_homology_iso_all (nonempty_iso_of_isZero hz hoz) n
  exact (HomologicalComplex.ExactAt.of_isZero (K := (M.vertex o).obj) (i := n)
    (isZero_X_of_isZero (ho' ▸ isZero_zero _) n)).isZero_homology.of_iso i

private theorem exists_homology_exact_all {σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet}
    (hσ : IsCofiberSequence σ) {x y z : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y}
    (hE : SSet.yonedaEquiv (squareTopEdge σ) = E.edge)
    (hz : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = z) :
    ∃ (p : ∀ n, (M.vertex y).obj.homology n ⟶ (M.vertex z).obj.homology n)
      (δ : ∀ n, (M.vertex z).obj.homology n ⟶ (M.vertex x).obj.homology (n - 1))
      (w : ∀ n, homologyMap (M.edgeEquivFullChainMap x y E).hom n ≫ p n = 0)
      (w' : ∀ n, p n ≫ δ n = 0)
      (w'' : ∀ n, δ n ≫ homologyMap (M.edgeEquivFullChainMap x y E).hom (n - 1) = 0),
      (∀ n, (ShortComplex.mk _ _ (w n)).Exact) ∧ (∀ n, (ShortComplex.mk _ _ (w' n)).Exact) ∧
        ∀ n, (ShortComplex.mk _ _ (w'' n)).Exact := by
  subst hz
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  obtain ⟨K, i, j, h⟩ := exists_isMappingCone (M.edgeEquivFullChainMap x y E).hom
  obtain ⟨k, hk_obj, hk⟩ := M.exists_iso_of_isCofiberSequence
    ⟨0, isZero_zero _, trivial⟩ (fun _ _ _ => trivial) hσ hE h
  obtain ⟨w, δ, w', w'', h₁, h₂, h₃⟩ := h.exists_homology_exact
  let e (n : ℤ) : K.homology n ≅ (M.vertex (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))).obj.homology n :=
    eqToIso (congrArg (fun C : ChainComplex A ℤ => C.homology n) hk_obj.symm) ≪≫
      (nonempty_homology_iso_all (hk.map Iso.symm) n).some
  refine ⟨fun n => homologyMap i n ≫ (e n).hom, fun n => (e n).inv ≫ δ n,
    fun n => by rw [reassoc_of% w n, zero_comp],
    fun n => by rw [Category.assoc, Iso.hom_inv_id_assoc, w'],
    fun n => by rw [Category.assoc, w'', comp_zero],
    fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w n))
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (e n) ?_ ?_) (h₁ n)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Category.id_comp _
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w' n))
      (ShortComplex.isoMk (Iso.refl _) (e n) (Iso.refl _) ?_ ?_) (h₂ n)
    · exact Category.id_comp _
    · exact ((e n).hom_inv_id_assoc _).trans (Category.comp_id _).symm
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w'' n))
      (ShortComplex.isoMk (e n) (Iso.refl _) (Iso.refl _) ?_ ?_) (h₃ n)
    · exact ((e n).hom_inv_id_assoc _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem nonempty_homology_iso_of_isSuspension_all {x y : M.toSSet _⦋0⦌}
    (h : IsSuspension x y) (n : ℤ) :
    Nonempty ((M.vertex y).obj.homology n ≅ (M.vertex x).obj.homology (n - 1)) := by
  obtain ⟨σ, hσ, h₀, rfl, rfl⟩ := h
  obtain ⟨E, _, _, _, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨p, δ, w, w', w'', h₁, h₂, h₃⟩ := exists_homology_exact_all hσ (E := E)
    ((Equiv.symm_apply_eq _).1 hs.left).symm rfl
  have h₀' := isZero_homology_of_isZero_vertex_all h₀
  have : Mono (δ n) := (h₂ n).mono_g ((h₀' n).eq_of_src _ _)
  have : Epi (δ n) := (h₃ n).epi_f ((h₀' (n - 1)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (δ n)
  exact ⟨asIso (δ n)⟩

/-- Connective objects are closed under isomorphism in the homotopy category. -/
theorem isClosedUnderIsomorphisms_connectiveChain :
    (connectiveChain M).IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} i hX => ?_⟩
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  rw [connectiveChain_mk_iff] at hX ⊢
  exact fun n hn => (hX n hn).of_iso (nonempty_homology_iso_all ⟨i.symm⟩ n).some

/-- Coconnective fibrant objects (their essential image) are closed under isomorphism. -/
theorem isClosedUnderIsomorphisms_coconnectiveFibrant :
    (coconnectiveFibrant M).IsClosedUnderIsomorphisms :=
  ⟨fun {_ _} i ⟨x, ⟨e⟩, hf, hh⟩ => ⟨x, ⟨e ≪≫ i⟩, hf, hh⟩⟩

private theorem isSuspension_of_isMappingCone_zero {x y : M.toSSet _⦋0⦌}
    {O : ChainComplex A ℤ} (hO : Limits.IsZero O)
    {i : O ⟶ (M.vertex y).obj} {j : ∀ n : ℤ, (M.vertex x).obj.X (n - 1) ⟶ (M.vertex y).obj.X n}
    (h : IsMappingCone (0 : (M.vertex x).obj ⟶ O) i j) :
    IsSuspension x y := by
  have := M.quasicategory
  have hM := (quasicategory_and_isStable_of_allChainComplexes M).2
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  obtain ⟨o, ho⟩ := M.vertex_bijective.2 ⟨O, trivial⟩
  have ho' : (M.vertex o).obj = O := congrArg (fun L => L.obj) ho
  have hoz : LeanFormalizations.Quasicategories.IsZero M.toSSet o :=
    M.isZero_of_homotopy_id_zero_of_property ⟨0, isZero_zero _, trivial⟩
      ⟨.ofEq ((ho' ▸ hO).eq_of_src _ _)⟩
  let E : M.toSSet.Edge x o := (M.edgeEquivFullChainMap x o).symm (ObjectProperty.homMk 0)
  obtain ⟨σ, hσ, htop⟩ := hM.hasCofiber (SSet.yonedaEquiv.symm E.edge)
  have htop' : SSet.yonedaEquiv (squareTopEdge σ) = E.edge :=
    ((Equiv.symm_apply_eq _).1 htop.symm).symm
  obtain ⟨E', _, _, _, hs⟩ := exists_isSquareWithSides σ
  have hE' : E'.edge = E.edge := ((Equiv.symm_apply_eq _).1 hs.left).trans htop'
  have h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x := by rw [← E'.src_eq, hE', E.src_eq]
  have h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = o := by rw [← E'.tgt_eq, hE', E.tgt_eq]
  have hsusp : IsSuspension x (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    ⟨σ, hσ, h10 ▸ hoz, h00, rfl⟩
  have hmap : (M.edgeEquivFullChainMap x o E).hom = 0 := by
    simp [E]
  have hcone : IsMappingCone (M.edgeEquivFullChainMap x o E).hom
      ((eqToIso ho').hom ≫ i) j := by
    rw [hmap]
    intro n
    refine ⟨⟨BinaryCofan.IsColimit.mk _
      (fun a b => (h n).1.some.desc (BinaryCofan.mk ((eqToIso ho').inv.f n ≫ a) b))
      (fun a b => by
        have := (h n).1.some.fac (BinaryCofan.mk ((eqToIso ho').inv.f n ≫ a) b) ⟨.left⟩
        simp only [BinaryCofan.mk_pt, BinaryCofan.mk_inl, HomologicalComplex.comp_f, Category.assoc] at this ⊢
        rw [this, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id, HomologicalComplex.id_f,
          Category.id_comp])
      (fun a b => (h n).1.some.fac (BinaryCofan.mk ((eqToIso ho').inv.f n ≫ a) b) ⟨.right⟩)
      (fun a b m hm₁ hm₂ => (h n).1.some.uniq
        (BinaryCofan.mk ((eqToIso ho').inv.f n ≫ a) b) m (by
          rintro ⟨_ | _⟩
          · rw [← hm₁]
            dsimp only [BinaryCofan.mk_inl]
            rw [HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc,
              ← HomologicalComplex.comp_f (eqToIso ho').inv (eqToIso ho').hom n, Iso.inv_hom_id,
              HomologicalComplex.id_f, Category.id_comp]
          · exact hm₂))⟩, ?_⟩
    simpa [HomologicalComplex.comp_f, Category.assoc] using (h n).2
  obtain ⟨k, hk_obj, hk⟩ := M.exists_iso_of_isCofiberSequence
    ⟨0, isZero_zero _, trivial⟩ (fun _ _ _ => trivial) hσ htop' hcone
  have hky : k = y := M.vertex_bijective.1 (ObjectProperty.FullSubcategory.ext hk_obj)
  exact hsusp.congr ⟨Iso.refl _⟩ (hky ▸ hk)

private theorem exists_isSuspension_fibrant {x : M.toSSet _⦋0⦌}
    (hx : isFibrant (M.vertex x).obj) :
    ∃ y : M.toSSet _⦋0⦌, IsSuspension x y ∧ isFibrant (M.vertex y).obj := by
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  obtain ⟨K, i, j, h⟩ := exists_isMappingCone (0 : (M.vertex x).obj ⟶ (0 : ChainComplex A ℤ))
  have hK : isFibrant K := rlp_of_isMappingCone h hx isFibrant_zero
  obtain ⟨y, hy⟩ := M.vertex_bijective.2 ⟨K, trivial⟩
  have hy' : (M.vertex y).obj = K := congrArg (fun L => L.obj) hy
  refine ⟨y, ?_, hy' ▸ hK⟩
  have h' : IsMappingCone (0 : (M.vertex x).obj ⟶ (0 : ChainComplex A ℤ))
      (i ≫ (eqToIso hy'.symm).hom) (fun n => j n ≫ (eqToIso hy'.symm).hom.f n) := by
    intro n
    refine ⟨⟨IsColimit.ofIsoColimit (h n).1.some
      (Cocone.ext ((HomologicalComplex.eval A (.down ℤ) n).mapIso (eqToIso hy'.symm))
        (by rintro ⟨_ | _⟩ <;> rfl))⟩, ?_⟩
    have := (h n).2 =≫ (eqToIso hy'.symm).hom.f (n - 1)
    simp only [Category.assoc, HomologicalComplex.comp_f,
      HomologicalComplex.zero_f, zero_comp, zero_sub] at this ⊢
    rw [(eqToIso hy'.symm).hom.comm n (n - 1), this, Preadditive.neg_comp, Category.assoc]
  exact isSuspension_of_isMappingCone_zero (isZero_zero _) h'

private theorem exists_isSuspension_left_fibrant {y : M.toSSet _⦋0⦌}
    (hy : isFibrant (M.vertex y).obj) :
    ∃ x : M.toSSet _⦋0⦌, IsSuspension x y ∧ isFibrant (M.vertex x).obj := by
  obtain ⟨Z, j, h⟩ := exists_isMappingCone_of_isZero (M.vertex y).obj (isZero_zero _)
  have hZ : isFibrant Z := rlp_of_isMappingCone_zero h (isZero_zero _) hy
  obtain ⟨x, hx⟩ := M.vertex_bijective.2 ⟨Z, trivial⟩
  have hx' : (M.vertex x).obj = Z := congrArg (fun L => L.obj) hx
  refine ⟨x, ?_, hx' ▸ hZ⟩
  have h' : IsMappingCone (0 : (M.vertex x).obj ⟶ (0 : ChainComplex A ℤ))
      (0 : (0 : ChainComplex A ℤ) ⟶ (M.vertex y).obj)
      (fun n => (eqToIso hx').hom.f (n - 1) ≫ j n) := by
    intro n
    refine ⟨⟨BinaryCofan.IsColimit.mk _
      (fun a b => (h n).1.some.desc (BinaryCofan.mk a ((eqToIso hx').inv.f (n - 1) ≫ b)))
      (fun a b => (h n).1.some.fac _ ⟨.left⟩)
      (fun a b => by
        have := (h n).1.some.fac (BinaryCofan.mk a ((eqToIso hx').inv.f (n - 1) ≫ b)) ⟨.right⟩
        simp only [BinaryCofan.mk_pt, BinaryCofan.mk_inr, Category.assoc] at this ⊢
        rw [this, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id, HomologicalComplex.id_f,
          Category.id_comp])
      (fun a b m hm₁ hm₂ => (h n).1.some.uniq
        (BinaryCofan.mk a ((eqToIso hx').inv.f (n - 1) ≫ b)) m (by
          rintro ⟨_ | _⟩
          · exact hm₁
          · rw [← hm₂]
            dsimp only [BinaryCofan.mk_inr]
            rw [← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
              HomologicalComplex.id_f, Category.id_comp]))⟩, ?_⟩
    have := (eqToIso hx').hom.f (n - 1) ≫= (h n).2
    simp only [Category.assoc, HomologicalComplex.zero_f, zero_comp, zero_sub,
      Preadditive.comp_neg] at this ⊢
    rw [this, ← Preadditive.neg_comp, ← (eqToIso hx').hom.comm_assoc, Preadditive.neg_comp]
  exact isSuspension_of_isMappingCone_zero (isZero_zero _) h'

/-- The desuspensions of the coconnective fibrant objects are the objects isomorphic in the
homotopy category to a fibrant complex whose homology vanishes in nonnegative degrees. -/
theorem shift_coconnectiveFibrant_iff (Y : M.toSSet.HomotopyCategory) :
    shift (coconnectiveFibrant M) (-1) Y ↔
      ∃ q : M.toSSet _⦋0⦌, Nonempty (mk q ≅ Y) ∧ isFibrant (M.vertex q).obj ∧
        ∀ k ≥ 0, IsZero ((M.vertex q).obj.homology k) := by
  have := M.quasicategory
  have hM := (quasicategory_and_isStable_of_allChainComplexes M).2
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  obtain ⟨s, hs, rfl⟩ := hM.exists_isSuspensionFamily y (0 + -1)
  rw [hs.shift_iff hM isClosedUnderIsomorphisms_coconnectiveFibrant]
  have hs0 : IsSuspension (s (0 + -1)) (s 0) := by
    have := hs (0 + -1)
    rwa [show (0 : ℤ) + -1 + 1 = 0 by lia] at this
  constructor
  · rintro ⟨z, ⟨iz⟩, hz, hh⟩
    obtain ⟨q, hqz, hq⟩ := exists_isSuspension_left_fibrant hz
    refine ⟨q, hqz.nonempty_iso_left hM hs0 iz, hq, fun k hk => ?_⟩
    obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension_all hqz (k + 1)
    rw [add_sub_cancel_right] at e
    exact (hh (k + 1) (by lia)).of_iso e.symm
  · rintro ⟨q, ⟨iq⟩, hq, hh⟩
    obtain ⟨z, hqz, hz⟩ := exists_isSuspension_fibrant hq
    refine ⟨z, hqz.nonempty_iso_right hM hs0 iq, hz, fun k hk => ?_⟩
    obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension_all hqz k
    exact (hh (k - 1) (by lia)).of_iso e

/-- There is only one map in the homotopy category from a connective complex to a fibrant complex
whose homology vanishes in nonnegative degrees. -/
theorem subsingleton_hom_of_connective_coconnective {x q : M.toSSet _⦋0⦌}
    (hx : ∀ k < 0, IsZero ((M.vertex x).obj.homology k))
    (hq : isFibrant (M.vertex q).obj)
    (hq' : ∀ k ≥ 0, IsZero ((M.vertex q).obj.homology k)) :
    Subsingleton (mk x ⟶ mk q) := by
  obtain ⟨τ, t, ⟨hτ_zero, -, -⟩, -, -, hτ_fib, hte, -⟩ :=
    exists_upperTruncation_rlp (M.vertex q).obj (-1) hq (fun k hk => hq' k (by lia))
  obtain ⟨q', hq'eq⟩ := M.vertex_bijective.2 ⟨τ, trivial⟩
  have hq'obj : (M.vertex q').obj = τ := congrArg (fun L => L.obj) hq'eq
  obtain ⟨iq⟩ := nonempty_iso_of_homotopyEquiv (x := q) (y := q')
    (hte.trans (HomotopyEquiv.ofIso (eqToIso hq'obj.symm)))
  have hsub : Subsingleton (mk x ⟶ mk q') := by
    refine subsingleton_hom_of_homotopy_zero fun f => ?_
    let K := (M.vertex x).obj
    let emb := embeddingDownIntGE 0
    let Y := K.truncLE emb
    let ι : Y ⟶ K := K.ιTruncLE emb
    have hY_zero : ∀ k < 0, IsZero (Y.X k) := by
      have h : strictlySupported emb A Y := inferInstance
      rwa [strictlySupported_embeddingDownIntGE] at h
    have hι : QuasiIso ι := (quasiIso_iff ι).2 fun k => by
      obtain hk | hk := lt_or_ge k 0
      · exact (quasiIsoAt_iff_exactAt ι k
          (HomologicalComplex.ExactAt.of_isZero (hY_zero k hk))).2
          ((HomologicalComplex.exactAt_iff_isZero_homology K k).2 (hx k hk))
      · exact K.quasiIsoAt_ιTruncLE emb (j := k.toNat) (by simp [emb]; lia)
    have hcomp : ι ≫ f = 0 := by
      ext k
      obtain hk | hk := lt_or_ge k 0
      · exact (hY_zero k hk).eq_of_src _ _
      · exact (hq'obj ▸ hτ_zero k (by lia)).eq_of_tgt _ _
    let E := ChainComplex.cochainComplexEquivalence A
    have : (E.functor.obj (M.vertex q').obj).IsKInjective :=
      isKInjective_cochainComplex_of_rlp (hq'obj.symm ▸ hτ_fib)
    have : QuasiIso (E.functor.map ι) := quasiIso_cochainComplex_map ι
    obtain ⟨z, hz⟩ := exists_δ_eq_of_precomp (E.functor.map ι) (m := -1) (n := 0) (n' := 1)
      (by simp) (by simp) (CochainComplex.HomComplex.Cochain.ofHom (E.functor.map f)) (by simp)
      (0 : CochainComplex.HomComplex.Cochain (E.functor.obj Y) (E.functor.obj (M.vertex q').obj) (-1))
      (by
        rw [CochainComplex.HomComplex.δ_zero, ← CochainComplex.HomComplex.Cochain.ofHom_comp,
          ← Functor.map_comp, hcomp, Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero])
    exact (nonempty_homotopy_iff_exists_cochain f 0).2 ⟨z, by simp [hz, E]⟩
  exact ⟨fun u v => (cancel_mono iq.hom).1 (Subsingleton.elim (u ≫ iq.hom) (v ≫ iq.hom))⟩

private theorem shortExact_of_isDegreewiseSplit {X' T K : ChainComplex A ℤ}
    {a : X' ⟶ T} {p : T ⟶ K} {w : a ≫ p = 0}
    (hsplit : IsDegreewiseSplit (.mk a p w)) :
    (ShortComplex.mk a p w).ShortExact where
  exact := by
    have hma (n : ℤ) : Mono (a.f n) :=
      let ⟨r, _, hr, _, _⟩ := hsplit.exists_splitting n
      mono_of_mono_fac hr
    have ha : Mono a := HomologicalComplex.mono_of_mono_f a hma
    choose r s hr hs hrs using hsplit.exists_splitting
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι a w
      (fun {W} u hu =>
        { f := fun n => u.f n ≫ r n
          comm' := fun m n _ => by
            refine (cancel_mono (a.f n)).1 ?_
            have h1 (k : ℤ) : (u.f k ≫ r k) ≫ a.f k = u.f k := by
              have hup : u.f k ≫ p.f k = 0 := by
                rw [← HomologicalComplex.comp_f, hu, HomologicalComplex.zero_f]
              have := u.f k ≫= hrs k
              rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hup, zero_comp,
                add_zero, Category.comp_id] at this
            rw [Category.assoc, Category.assoc, ← a.comm, ← Category.assoc (r m),
              ← Category.assoc (u.f m), ← Category.assoc (u.f m), h1 m, u.comm,
              Category.assoc (W.d m n), h1 n] })
      (fun {W} u hu => by
        ext n
        have hup : u.f n ≫ p.f n = 0 := by
          rw [← HomologicalComplex.comp_f, hu, HomologicalComplex.zero_f]
        have := u.f n ≫= hrs n
        rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hup, zero_comp,
          add_zero, Category.comp_id] at this)
      (fun {W} u hu m hm => by
        refine (cancel_mono a).1 (hm.trans ?_)
        symm
        ext n
        have hup : u.f n ≫ p.f n = 0 := by
          rw [← HomologicalComplex.comp_f, hu, HomologicalComplex.zero_f]
        have := u.f n ≫= hrs n
        rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hup, zero_comp,
          add_zero, Category.comp_id] at this))
  mono_f := HomologicalComplex.mono_of_mono_f a fun n =>
    let ⟨r, _, hr, _, _⟩ := hsplit.exists_splitting n
    mono_of_mono_fac hr
  epi_g := HomologicalComplex.epi_of_epi_f p fun n =>
    let ⟨_, s, _, hs, _⟩ := hsplit.exists_splitting n
    epi_of_epi_fac hs

private theorem isFiberSequence_square_of_isDegreewiseSplit
    {X' T K : ChainComplex A ℤ} {a : X' ⟶ T} {p : T ⟶ K} {w : a ≫ p = 0}
    (hsplit : IsDegreewiseSplit (.mk a p w)) :
    let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
    let U := fullChainComplexUnderlyingCategory ChAll
    let sq : CommSq (ObjectProperty.homMk a : (⟨X', trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨T, trivial⟩)
        (0 : (⟨X', trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨0, trivial⟩)
        (ObjectProperty.homMk p : (⟨T, trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨K, trivial⟩)
        (0 : (⟨0, trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨K, trivial⟩) :=
      ⟨ObjectProperty.hom_ext _ (by simp [w])⟩
    IsFiberSequence (M.square U sq) := by
  intro ChAll U sq
  have hZ : Limits.IsZero (0 : ChainComplex A ℤ) := isZero_zero _
  have h₀ : LeanFormalizations.Quasicategories.IsZero M.toSSet
      ((M.square U sq).app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
    refine M.isZero_of_homotopy_id_zero_of_property ⟨0, hZ, trivial⟩ ?_
    have hv : (M.vertex ((M.square U sq).app (op ⦋0⦌) (squareShapeVertex 0 1))).obj = 0 :=
      congrArg (fun L : ChAll.FullSubcategory => L.obj) (M.vertex_square_zero_one U sq)
    exact ⟨.ofEq ((hv.symm ▸ hZ).eq_of_src _ _)⟩
  refine ⟨h₀, M.isPullbackSquare_square U sq ?_ fun Q q y => ?_⟩
  · refine ⟨fun {Q q x y} h₁ _ => ?_, fun {Q q} x y hxy => ?_⟩
    · funext n
      obtain ⟨r, -, hr, -, -⟩ := hsplit.exists_splitting (n + q)
      have h₃ : (x : Family Q.obj X' q) n ≫ a.f (n + q) = (y : Family Q.obj X' q) n ≫ a.f (n + q) :=
        (comp_chainMapEquivZeroCycles_left a x n).symm.trans ((congrFun h₁ n).trans
          (comp_chainMapEquivZeroCycles_left a y n))
      have h₄ := h₃ =≫ r
      rwa [Category.assoc, Category.assoc, hr, Category.comp_id, Category.comp_id] at h₄
    · have hx (n : ℤ) : (x : Family Q.obj T q) n ≫ p.f (n + q) = 0 :=
        (comp_chainMapEquivZeroCycles_left p x n).symm.trans ((congrFun hxy n).trans
          ((comp_chainMapEquivZeroCycles_left (0 : (0 : ChainComplex A ℤ) ⟶ K) y n).trans comp_zero))
      choose r s _ _ hrs using hsplit.exists_splitting
      refine ⟨(fun n => (x : Family Q.obj T q) n ≫ r (n + q) : Family Q.obj X' q),
        funext fun n => ?_, funext fun n => (isZero_X_of_isZero hZ (n + q)).eq_of_tgt _ _⟩
      refine (comp_chainMapEquivZeroCycles_left a _ n).trans ?_
      have h₂ := (x : Family Q.obj T q) n ≫= hrs (n + q)
      rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hx, zero_comp, add_zero,
        Category.comp_id] at h₂
  · choose r s _ hs _ using hsplit.exists_splitting
    refine ⟨(fun n => (y : Family Q.obj K q) n ≫ s (n + q) : Family Q.obj T q),
      funext fun n => (comp_chainMapEquivZeroCycles_left p _ n).trans ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ (hs (n + q))).trans (Category.comp_id _))

variable [EnoughInjectives A]

/-- Every object in the differential graded nerve of chain complexes is the middle term of a fiber
sequence whose first term is connective and whose last term lies in `D(A)≤-1`. -/
theorem exists_isFiberSequence_of_enoughInjectives (x : M.toSSet _⦋0⦌) :
    ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet, IsFiberSequence σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x ∧
      connectiveChain M (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) ∧
      shift (coconnectiveFibrant M) (-1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  have := M.quasicategory
  have hM := (quasicategory_and_isStable_of_allChainComplexes M).2
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  have : HasBinaryBiproducts A := hasBinaryBiproducts_of_finite_biproducts A
  let K := (M.vertex x).obj
  let emb := embeddingDownIntLE (-1)
  let X := K.truncGE emb
  let t : K ⟶ X := K.πTruncGE emb
  have hX : ∀ k > -1, IsZero (X.X k) := by
    have h : strictlySupported emb A X := inferInstance
    rwa [strictlySupported_embeddingDownIntLE] at h
  have ht_iso (k : ℤ) (hk : k < 0) : IsIso (homologyMap t k) :=
    (quasiIsoAt_iff_isIso_homologyMap t k).1
      (K.quasiIsoAt_πTruncGE emb (j := (-1 - k).toNat) (by simp [emb]; lia))
  let E := ChainComplex.cochainComplexEquivalence A
  have : (E.functor.obj X).IsStrictlyGE 1 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => hX (-n) (by lia)
  obtain ⟨L, i, hi, hL, hL'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (E.functor.obj X) 1
  let M'' : ChainComplex A ℤ := E.inverse.obj L
  let u : X ⟶ M'' := E.unit.app X ≫ E.inverse.map i
  have hM''_inj (k : ℤ) : Injective (M''.X k) := hL (-k)
  have hM''_zero (k : ℤ) (hk : k > -1) : IsZero (M''.X k) :=
    L.isZero_of_isStrictlyGE 1 (-k) (by lia)
  have hM''_fib : isFibrant M'' := rlp_of_injective_X hM''_inj (-1) hM''_zero
  have hu : QuasiIso u := by
    have : QuasiIso (E.inverse.map i) := quasiIso_chainComplex_map i
    infer_instance
  let f : K ⟶ M'' := t ≫ u
  have hf_iso (k : ℤ) (hk : k < 0) : IsIso (homologyMap f k) := by
    have := ht_iso k hk
    have := (quasiIsoAt_iff_isIso_homologyMap u k).1 (hu.quasiIsoAt k)
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  obtain ⟨X', T, a, p, w, q, q', hsplit, hqp, hqq', ⟨Hq'q⟩⟩ :=
    exists_isDegreewiseSplit_comp_g_eq (fun j => ⟨j - 1, by simp⟩) f
  have heq_TK : HomotopyEquiv T K := ⟨q', q, Hq'q, Homotopy.ofEq hqq'⟩
  have hp_iso (k : ℤ) (hk : k < 0) : IsIso (homologyMap p k) := by
    have hq_iso : IsIso (homologyMap q k) := ⟨⟨homologyMap q' k,
      by rw [← HomologicalComplex.homologyMap_comp, hqq', HomologicalComplex.homologyMap_id],
      by rw [← HomologicalComplex.homologyMap_comp, Hq'q.homologyMap_eq k,
        HomologicalComplex.homologyMap_id]⟩⟩
    have hqp_iso : IsIso (homologyMap q k ≫ homologyMap p k) := by
      rw [← HomologicalComplex.homologyMap_comp, hqp]
      exact hf_iso k hk
    exact IsIso.of_isIso_comp_left (homologyMap q k) (homologyMap p k)
  have hS : (ShortComplex.mk a p w).ShortExact := shortExact_of_isDegreewiseSplit hsplit
  have hX'_hom (k : ℤ) (hk : k < 0) : IsZero (X'.homology k) := by
    have hδ0 : hS.δ (k + 1) k (by simp) = 0 := by
      obtain h1 | h1 := lt_or_ge (k + 1) 0
      · have := hp_iso (k + 1) h1
        exact (cancel_epi (homologyMap p (k + 1))).1
          ((hS.comp_δ (k + 1) k (by simp)).trans comp_zero.symm)
      · exact ((HomologicalComplex.ExactAt.of_isZero (K := M'') (i := k + 1)
          (hM''_zero (k + 1) (by lia))).isZero_homology).eq_of_src _ _
    have ha0 : homologyMap a k = 0 := by
      have := hp_iso k hk
      have haw : homologyMap a k ≫ homologyMap p k = 0 := by
        rw [← HomologicalComplex.homologyMap_comp, w, HomologicalComplex.homologyMap_zero]
      exact (cancel_mono (homologyMap p k)).1 (haw.trans zero_comp.symm)
    exact (hS.homology_exact₁ (k + 1) k (by simp)).isZero_of_both_zeros hδ0 ha0
  let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
  let U := fullChainComplexUnderlyingCategory ChAll
  let sq : CommSq (ObjectProperty.homMk a : (⟨X', trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨T, trivial⟩)
      (0 : (⟨X', trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨0, trivial⟩)
      (ObjectProperty.homMk p : (⟨T, trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨M'', trivial⟩)
      (0 : (⟨0, trivial⟩ : ChAll.FullSubcategory) ⟶ ⟨M'', trivial⟩) :=
    ⟨ObjectProperty.hom_ext _ (by simp [w])⟩
  let σ₀ := M.square U sq
  have hσ₀ : IsFiberSequence σ₀ := isFiberSequence_square_of_isDegreewiseSplit hsplit
  have hv00 : (M.vertex (σ₀.app (op ⦋0⦌) (squareShapeVertex 0 0))).obj = X' :=
    congrArg (fun L : ChAll.FullSubcategory => L.obj) (M.vertex_ofDiagram U _ _)
  have hv10 : (M.vertex (σ₀.app (op ⦋0⦌) (squareShapeVertex 1 0))).obj = T :=
    congrArg (fun L : ChAll.FullSubcategory => L.obj) (M.vertex_ofDiagram U _ _)
  have hv11 : (M.vertex (σ₀.app (op ⦋0⦌) (squareShapeVertex 1 1))).obj = M'' :=
    congrArg (fun L : ChAll.FullSubcategory => L.obj) (M.vertex_ofDiagram U _ _)
  have h10_iso : Nonempty (mk (σ₀.app (op ⦋0⦌) (squareShapeVertex 1 0)) ≅ mk x) :=
    nonempty_iso_of_homotopyEquiv ((HomotopyEquiv.ofIso (eqToIso hv10)).trans heq_TK)
  let B : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]).Subcomplex := ⊥
  obtain ⟨σ, hσ10, -, hH⟩ := exists_areHomotopic_replace_vertex (i := B.ι)
    (fun y => False.elim y.2) σ₀ h10_iso
  refine ⟨σ, (isFiberSequence_iff_of_areHomotopic hH).1 hσ₀, hσ10, ?_, ?_⟩
  · exact isClosedUnderIsomorphisms_connectiveChain.of_iso
      (hH.iso_app_zero (squareShapeVertex 0 0)).some
      (connectiveChain_mk_iff.2 fun k hk => hv00.symm ▸ hX'_hom k hk)
  · exact (isClosedUnderIsomorphisms_shift hM isClosedUnderIsomorphisms_coconnectiveFibrant (-1)).of_iso
      (hH.iso_app_zero (squareShapeVertex 1 1)).some
      ((shift_coconnectiveFibrant_iff _).2 ⟨σ₀.app (op ⦋0⦌) (squareShapeVertex 1 1), ⟨Iso.refl _⟩,
        hv11.symm ▸ hM''_fib, fun k hk => hv11.symm ▸
          (HomologicalComplex.ExactAt.of_isZero (K := M'') (i := k)
            (hM''_zero k (by lia))).isZero_homology⟩)

variable (M) in
/-- Higher Algebra, Proposition 1.3.5.18 (generalized to any abelian category with enough
injectives). The connective objects and the essential image of the fibrant coconnective objects
determine a t-structure on the differential graded nerve of all chain complexes in `A`. -/
theorem isTStructure_of_chainComplexes :
    IsTStructure (connectiveChain M) (coconnectiveFibrant M) := by
  have := M.quasicategory
  have hM := (quasicategory_and_isStable_of_allChainComplexes M).2
  refine ⟨isClosedUnderIsomorphisms_connectiveChain, isClosedUnderIsomorphisms_coconnectiveFibrant,
    fun X Y hX hY => ?_, ⟨fun X hX => ?_, fun X hX => ?_⟩,
    exists_isFiberSequence_of_enoughInjectives⟩
  · induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    obtain ⟨q, ⟨iq⟩, hq, hq'⟩ := (shift_coconnectiveFibrant_iff Y).1 hY
    have hsub := subsingleton_hom_of_connective_coconnective (connectiveChain_mk_iff.1 hX) hq hq'
    exact ⟨fun u v => (cancel_mono iq.inv).1 (Subsingleton.elim (u ≫ iq.inv) (v ≫ iq.inv))⟩
  · induction X using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, hx⟩ := hM.exists_isSuspension_left y
    rw [hx.shift_one_iff hM isClosedUnderIsomorphisms_connectiveChain, connectiveChain_mk_iff] at hX
    exact connectiveChain_mk_iff.2 fun k hk => (hX (k - 1) (by lia)).of_iso
      (nonempty_homology_iso_of_isSuspension_all hx k).some
  · obtain ⟨q, iq, hq, hq'⟩ := (shift_coconnectiveFibrant_iff X).1 hX
    exact ⟨q, iq, hq, fun k hk => hq' k hk.le⟩

variable (M) in
/-- Higher Algebra, Proposition 1.3.5.18 (combined statement for any abelian category with enough
injectives): the differential graded nerve of all chain complexes in `A` is a stable quasicategory
equipped with the t-structure `(Ndg(Ch(A))≥0, D(A)≤0)`. -/
theorem quasicategory_and_isStable_and_isTStructure_of_chainComplexes :
    M.toSSet.Quasicategory ∧ IsStable M.toSSet ∧
      IsTStructure (connectiveChain M) (coconnectiveFibrant M) :=
  ⟨(quasicategory_and_isStable_of_allChainComplexes M).1,
    (quasicategory_and_isStable_of_allChainComplexes M).2,
    isTStructure_of_chainComplexes M⟩

end NerveProperties

end HigherAlgebra.GrothendieckAbelian
