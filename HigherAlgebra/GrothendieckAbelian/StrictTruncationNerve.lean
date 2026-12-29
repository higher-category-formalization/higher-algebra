module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.GrothendieckAbelian.TruncatedFibrantComplex
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherAlgebra.Homology.KInjectiveLifting
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Strict representatives in the upper part of the derived category

Higher Algebra (September 18, 2017), Remark 1.3.5.17, with Definition 1.3.5.16.
The upper truncation of a fibrant complex with no homology above degree `n` is
itself fibrant. We realize the projection as an equivalence inside the full
subcategory cut out by those two conditions. This allows the target replacements
in Proposition 1.3.5.18 and Remark 1.3.5.19 at `n = -1` and `n = 0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial ZeroObject

universe v u

namespace HigherAlgebra.GrothendieckAbelian

open SSet.HomotopyCategory DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]

variable {D : (chainComplexDGCategory A).NerveModel}

/-- The lifting test for the injective model structure on complexes. -/
abbrev fibrantForMonicQuasiIsos (M : ChainComplex A ℤ) :=
  (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp (0 : M ⟶ 0)

private theorem inverseTriangle {x y : D.toSSet _⦋0⦌}
    (e : D.toSSet.Edge x y) (g : D.toSSet.Edge y x)
    (h : Homotopy (D.edgeEquivChainMap _ _ e ≫ D.edgeEquivChainMap _ _ g) (𝟙 _)) :
    Nonempty (e.CompStruct g (.id x)) := by
  rw [nonempty_compStruct_iff, cycle_id, ← chainMapEquivZeroCycles_edgeEquivChainMap,
    ← chainMapEquivZeroCycles_edgeEquivChainMap, ← chainMapEquivZeroCycles_comp]
  have hi : ((chainComplexDGCategory A).oneCycle (D.vertex x)).1 =
      (chainMapEquivZeroCycles (𝟙 (D.vertex x))).1 := (chainMapEquivZeroCycles_id _).symm
  rw [hi]
  exact (exists_d_eq_chainMapEquivZeroCycles_sub_iff _ (𝟙 _)).2 ⟨h⟩

/-- A quasi-isomorphism between fibrant complexes gives an equivalence edge in every
full subcategory of the DG nerve containing its endpoints (HA 1.3.5.14). -/
theorem isIso_homMk_of_fibrant_quasiIso (D : (chainComplexDGCategory A).NerveModel)
    (P : ObjectProperty D.toSSet.HomotopyCategory)
    {x y : (fullSubcategory D.toSSet P : SSet) _⦋0⦌}
    (e : SSet.Edge x y)
    (hx : fibrantForMonicQuasiIsos (D.vertex x.val))
    (hy : fibrantForMonicQuasiIsos (D.vertex y.val))
    (he : QuasiIso (D.edgeEquivChainMap _ _ (e.map (fullSubcategory D.toSSet P).ι))) :
    IsIso (homMk e) := by
  let i := (fullSubcategory D.toSSet P).ι
  have hD := D.quasicategory
  have hReflect := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  suffices h : IsIso (homMk (e.map i)) by
    have : IsIso ((SSet.mapHomotopyCategory i).map (homMk e)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact h
    exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory i)
  apply (isIso_homMk_iff_nonempty_invStruct (e.map i)).mpr
  obtain ⟨H, hH⟩ := Homology.exists_homotopyEquiv_of_rlp (D.edgeEquivChainMap _ _ (e.map i)) hx hy
  obtain ⟨g, hg⟩ := (D.edgeEquivChainMap (i.app _ y) (i.app _ x)).surjective H.inv
  refine ⟨⟨g, Classical.choice (inverseTriangle (D := D) (e.map i) g ?_),
    Classical.choice (inverseTriangle (D := D) g (e.map i) ?_)⟩⟩
  · rw [hg, ← hH]
    exact H.homotopyHomInvId
  · rw [hg, ← hH]
    exact H.homotopyInvHomId

/-- Fullness lifts the specified edge with the chosen endpoints. -/
private theorem liftEdge {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {x y : (fullSubcategory X P : SSet) _⦋0⦌} (e : X.Edge x.val y.val) :
    ∃ f : SSet.Edge x y, f.map (fullSubcategory X P).ι = e := by
  have h : e.edge ∈ (fullSubcategory X P).obj (op ⦋1⦌) := by
    intro v
    have hv : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      by_cases h : v.toOrderHom 0 = 0
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ h)
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_one_of_ne_zero _ h))
    rcases hv with rfl | rfl
    · change P (SSet.HomotopyCategory.mk (X.δ 1 e.edge))
      rw [e.src_eq]
      exact (mem_fullSubcategory_obj_zero _ _).mp x.property
    · change P (SSet.HomotopyCategory.mk (X.δ 0 e.edge))
      rw [e.tgt_eq]
      exact (mem_fullSubcategory_obj_zero _ _).mp y.property
  exact ⟨⟨⟨e.edge, h⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩, SSet.Edge.ext rfl⟩

variable (D : (chainComplexDGCategory A).NerveModel) (n : ℤ)

/-- The full subcategory of the DG nerve on fibrant complexes whose homology
vanishes above degree `n` (HA 1.3.5.16). -/
abbrev homologyBoundedFibrantNerve :=
  fullSubcategory D.toSSet fun x ↦
    fibrantForMonicQuasiIsos (D.vertex (objEquiv x)) ∧
      ∀ k > n, IsZero ((D.vertex (objEquiv x)).homology k)

/-- The full subcategory in which the terms themselves vanish above degree `n`. -/
abbrev termBoundedFibrantNerve :=
  fullSubcategory (homologyBoundedFibrantNerve D n : SSet) fun x ↦
    ∀ k > n, IsZero ((D.vertex (objEquiv x).val).X k)

/-- Include strictly bounded representatives in the homologically bounded subcategory. -/
abbrev strictTruncationInclusion := (termBoundedFibrantNerve D n).ι

/-- The upper truncation map itself is an equivalence edge inside the full subcategory
of fibrant complexes with homology vanishing above `n`. Its target is strictly bounded
and consists of injectives (HA 1.3.5.17). -/
theorem exists_strictTruncationEdge (x : (homologyBoundedFibrantNerve D n : SSet) _⦋0⦌) :
    ∃ (y : (homologyBoundedFibrantNerve D n : SSet) _⦋0⦌) (e : SSet.Edge x y),
      let M := D.vertex x.val
      let T := D.vertex y.val
      let t := D.edgeEquivChainMap _ _ (e.map (homologyBoundedFibrantNerve D n).ι)
      IsIso (homMk e) ∧ QuasiIso t ∧ (∀ k, Injective (T.X k)) ∧
        (∀ k > n, IsZero (T.X k)) ∧ (∀ k < n, IsIso (t.f k)) ∧
        ∃ w : M.d (n + 1) n ≫ t.f n = 0,
          Nonempty (IsColimit (CokernelCofork.ofπ (t.f n) w)) := by
  obtain ⟨hx, hn⟩ := (mem_fullSubcategory_obj_zero _ _).mp x.property
  obtain ⟨T, t, ⟨ht, hi, hc⟩, hq, hinj, hf, _⟩ :=
    exists_upperTruncation_rlp (D.vertex x.val) n hx hn
  obtain ⟨v, rfl⟩ := D.vertex_bijective.surjective T
  let y : (homologyBoundedFibrantNerve D n : SSet) _⦋0⦌ :=
    ⟨v, (mem_fullSubcategory_obj_zero _ _).mpr
      ⟨hf, fun k hk ↦ (HomologicalComplex.ExactAt.of_isZero (K := D.vertex v) (i := k)
        (ht k hk)).isZero_homology⟩⟩
  obtain ⟨f, rfl⟩ := (D.edgeEquivChainMap x.val y.val).surjective t
  obtain ⟨e, rfl⟩ := liftEdge (x := x) (y := y) _ f
  exact ⟨y, e, isIso_homMk_of_fibrant_quasiIso D _ e hx hf hq, hq, hinj, ht, hi, hc⟩

/-- In the full subcategory of fibrant complexes with homology supported in degrees
at most `n`, one may restrict to complexes of injectives strictly zero above `n`.
The inclusion is an equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_strictTruncation :
    SimplicialMap.IsCategoricalEquivalence (strictTruncationInclusion D n) := by
  have hD := D.quasicategory
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse,
    ← SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  refine ⟨⟨fun x ↦ ?_⟩, isFullyFaithful_fullSubcategory_ι _⟩
  obtain ⟨y, e, he, _, _, hb, _⟩ := exists_strictTruncationEdge D n (objEquiv x)
  let z : (termBoundedFibrantNerve D n : SSet) _⦋0⦌ :=
    ⟨y, (mem_fullSubcategory_obj_zero _ _).mpr hb⟩
  exact ⟨SSet.HomotopyCategory.mk z, ⟨(asIso (homMk e)).symm⟩⟩

end HigherAlgebra.GrothendieckAbelian
