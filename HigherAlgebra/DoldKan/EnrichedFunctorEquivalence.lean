module

public import HigherAlgebra.DoldKan.EnrichedFunctorInverse
public import HigherAlgebra.SimplicialCategory.AdditiveMappingSpaces
public import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherAlgebra.DoldKan.QuasiInverse
import HigherAlgebra.SimplicialAbelian.FibrantSimplicialCategory
import HigherAlgebra.SimplicialCategory.SimplicialObjectTensor

/-!
# The Dold–Kan functor as a functor of simplicial categories

Let `A` be an additive category and let `S` be a simplicial category of chain complexes of `A` in
degrees `≥ 0`. We prove the following properties of the simplicial functor `enrichedFunctor S` from
this category to simplicial objects of `A`.

* It is fully faithful: its maps of mapping spaces are weak homotopy equivalences
  (`isFullyFaithful_enrichedFunctor`). So the functor of homotopy coherent nerves is fully faithful
  (`isFullyFaithful_simplicialNerve_enrichedFunctor`).
* If idempotents split in `A`, it is an equivalence of simplicial categories
  (`isGeometricEquivalence_enrichedFunctor`), and the functor of nerves is a categorical equivalence
  (`isCategoricalEquivalence_simplicialNerve_enrichedFunctor`).
* If idempotents split in `A` and `A` has an object that is not zero, then some of its maps of
  mapping spaces are not isomorphisms (`exists_not_isIso_enrichedMap`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicTopology.DoldKan
open HigherAlgebra.Homology HigherAlgebra.MappingComplex HigherToposTheory
open HigherToposTheory.ChainComplexMappingComposition (front back)
open scoped Simplicial

universe v u

namespace HigherAlgebra

/-- A simplicial functor is essentially surjective if every object is isomorphic to a value of the
functor. -/
theorem isEssentiallySurjective_of_iso {C D : Type u} [Category.{v} C] [SimplicialCategory C]
    [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    (h : ∀ d : D, ∃ c, Nonempty (F.obj c ≅ d)) : SimplicialFunctor.IsEssentiallySurjective F := by
  refine ⟨fun d => ?_⟩
  obtain ⟨c, ⟨e⟩⟩ := h d
  exact ⟨(simplicialHomClassFunctor C).obj c, ⟨(simplicialHomClassFunctor D).mapIso e⟩⟩

namespace DoldKan

open DGCategory

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteCoproducts A]

section Equivalence

/-- The Dold–Kan functor on complexes in degrees `≥ 0` is an equivalence of categories if
idempotents split. -/
theorem isEquivalence_nonnegativeΓ₀ [IsIdempotentComplete A] :
    (nonnegativeΓ₀ A).IsEquivalence := by
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  have := isEquivalence_restrictNat (A := A)
  have := isEquivalence_Γ₀ (C := A)
  exact Functor.isEquivalence_trans _ _

variable [SimplicialCategory (nonnegative A).FullSubcategory]
  (S : (fullChainComplexDGCategory (nonnegative A)).SimplicialModel)

/-- The Dold–Kan functor is a weak homotopy equivalence on mapping spaces. -/
theorem enrichedFunctor_map_mem_weakEquivalences (M N : (nonnegative A).FullSubcategory) :
    simplicialGeometricWeakEquivalences ((enrichedFunctor S).map M N) :=
  (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).2
    enrichedMap_mem_weakEquivalences

/-- The Dold–Kan functor is a fully faithful functor of simplicial categories. -/
theorem isFullyFaithful_enrichedFunctor : SimplicialFunctor.IsFullyFaithful (enrichedFunctor S) :=
  (SimplicialFunctor.isFullyFaithful_iff_weakEquivalence _).2
    (enrichedFunctor_map_mem_weakEquivalences S)

omit [HasFiniteCoproducts A] in
include S in
/-- The mapping spaces of a simplicial category of chain complexes are Kan complexes. -/
theorem kanComplex_nonnegative_hom (M N : (nonnegative A).FullSubcategory) :
    (M ⟶[SSet.{v}] N).KanComplex := by
  obtain ⟨T, i, hi⟩ := exists_isTruncation (moduleComplex M.obj N.obj)
  exact SimplicialAbelian.kanComplex_of_iso_forget ((S.iso M N).trans (gammaIso hi).symm)

/-- The Dold–Kan functor induces a fully faithful functor of homotopy coherent nerves. -/
theorem isFullyFaithful_simplicialNerve_enrichedFunctor :
    SimplicialMap.IsFullyFaithful (SimplicialNerve.map (enrichedFunctor S)) := by
  have := kanComplex_nonnegative_hom S
  exact (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve _).1
    (isFullyFaithful_enrichedFunctor S)

variable [IsIdempotentComplete A]

/-- The Dold–Kan functor is essentially surjective if idempotents split. -/
theorem isEssentiallySurjective_enrichedFunctor :
    SimplicialFunctor.IsEssentiallySurjective (enrichedFunctor S) :=
  have := isEquivalence_nonnegativeΓ₀ (A := A)
  isEssentiallySurjective_of_iso _ fun d =>
    ⟨(nonnegativeΓ₀ A).objPreimage d, ⟨(nonnegativeΓ₀ A).objObjPreimageIso d⟩⟩

/-- The Dold–Kan functor is an equivalence of simplicial categories if idempotents split. -/
theorem isGeometricEquivalence_enrichedFunctor :
    SimplicialFunctor.IsGeometricEquivalence (enrichedFunctor S) :=
  (SimplicialFunctor.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_enrichedFunctor S, isEssentiallySurjective_enrichedFunctor S⟩

/-- The Dold–Kan functor induces a categorical equivalence of homotopy coherent nerves if
idempotents split. -/
theorem isCategoricalEquivalence_simplicialNerve_enrichedFunctor :
    SimplicialMap.IsCategoricalEquivalence (SimplicialNerve.map (enrichedFunctor S)) := by
  have := kanComplex_nonnegative_hom S
  exact (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve _).1
    (isGeometricEquivalence_enrichedFunctor S)

end Equivalence

section NotIso

variable {M N : (nonnegative A).FullSubcategory}

/-- If `M` is zero in degree `0`, then the values of `enrichedMap` at a map `⦋1⦌ ⟶ ⦋1⦌` depend only
on the image of `0`. -/
private theorem enrichedMap_app_eq (h₀ : IsZero (M.obj.X (0 : ℕ)))
    (s : (normalizedFamilies (moduleComplex M.obj N.obj)) _⦋1⦌) {x y : ⦋1⦌ ⟶ ⦋1⦌}
    (h : x.toOrderHom 0 = y.toOrderHom 0) :
    (((enrichedMap M N).app (op ⦋1⦌) s).app (op ⦋1⦌) x.op ≫ projection N 1 : _ ⟶ N.obj.X (1 : ℕ)) =
      ((enrichedMap M N).app (op ⦋1⦌) s).app (op ⦋1⦌) y.op ≫ projection N 1 := by
  rw [enrichedMap_app_app, enrichedMap_app_app]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨_ | _ | p, hp⟩ := p
  · refine congrArg (fun z => _ ≫ entry (s.1 0 z : Family M.obj N.obj (0 : ℕ)) _ _ _) ?_
    ext j : 3
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h
  · refine ((congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp).trans
      ((congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp).symm
  · lia

/-- If idempotents split in `A` and `A` has an object that is not zero, then the Dold–Kan functor is
not an isomorphism on all mapping spaces. -/
theorem exists_not_isIso_enrichedMap [IsIdempotentComplete A] {X : A} (hX : ¬ IsZero X) :
    ∃ M N : (nonnegative A).FullSubcategory, ¬ IsIso (enrichedMap M N) := by
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  have := isEquivalence_nonnegativeΓ₀ (A := A)
  let M : (nonnegative A).FullSubcategory :=
    ⟨(HomologicalComplex.single A (ComplexShape.down ℤ) 1).obj X,
      fun n hn => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩
  have h₀ : IsZero (M.obj.X (0 : ℕ)) := HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)
  let Y := (nonnegativeΓ₀ A).obj M
  have hY : ¬ IsZero (Y _⦋1⦌) := fun hY => hX <| by
    have h := HomologicalComplex.congr_hom
      (Normalization.gamma ((restrictNat A).obj M)).retract 1
    have hM : IsZero (M.obj.X (1 : ℕ)) := (IsZero.iff_id_eq_zero _).2
      (h.symm.trans ((congrArg (· ≫ _) (hY.eq_of_tgt _ 0)).trans zero_comp))
    exact hM.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 1 X).symm
  have hY₀ : IsZero (Y _⦋0⦌) := by
    have h := HomologicalComplex.congr_hom (Normalization.gamma ((restrictNat A).obj M)).r_i 0
    exact (IsZero.iff_id_eq_zero _).2 ((PInfty_f_0 (X := Y)).symm.trans
      (h.symm.trans ((congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp)))
  obtain ⟨T, ι, h⟩ := exists_isSimplicialTensor (K := (Δ[1] : SSet.{v})) Y
  let N := (nonnegativeΓ₀ A).objPreimage T
  let e : T ≅ (nonnegativeΓ₀ A).obj N := ((nonnegativeΓ₀ A).objObjPreimageIso T).symm
  refine ⟨M, N, fun hI => hY ?_⟩
  let s : (Y ⟶[SSet.{v}] (nonnegativeΓ₀ A).obj N) _⦋1⦌ := SSet.yonedaEquiv
    ((Functor.functorHomEquiv Y ((nonnegativeΓ₀ A).obj N) Δ[1]).symm ((h.homObjEquiv _).symm e.hom))
  have hs (x : ⦋1⦌ ⟶ ⦋1⦌) : s.app (op ⦋1⦌) x.op =
      ι 1 (SSet.stdSimplex.objEquiv.symm x) ≫ e.hom.app (op ⦋1⦌) := by
    have h₁ := h.ι_homObjEquiv _ ((h.homObjEquiv _).symm e.hom) 1 (SSet.stdSimplex.objEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h₁
    refine Eq.trans ?_ h₁.symm
    have h₂ : x ≫ 𝟙 _ = x := Category.comp_id x
    refine Eq.trans ?_ (congrArg (fun z => ((h.homObjEquiv _).symm e.hom).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm z)) h₂)
    rfl
  have hs' : (enrichedMap M N).app (op ⦋1⦌) ((inv (enrichedMap M N)).app (op ⦋1⦌) s) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (enrichedMap M N)) (op ⦋1⦌)) s
  have key := enrichedMap_app_eq h₀ ((inv (enrichedMap M N)).app (op ⦋1⦌) s) (x := 𝟙 _)
    (y := SimplexCategory.const _ _ 0) rfl
  rw [hs', hs, hs] at key
  have hT : IsZero (((nonnegativeΓ₀ A).obj N) _⦋0⦌) := by
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero (T _⦋0⦌)).2 (h.hom_ext fun x => ?_))
      (e.symm.app (op ⦋0⦌))
    exact hY₀.eq_of_src _ _
  have hP : (Normalization.gamma ((restrictNat A).obj N)).r.f 1 ≫
      (Normalization.gamma ((restrictNat A).obj N)).i.f 1 = 𝟙 _ := by
    refine (HomologicalComplex.congr_hom (Normalization.r_i _) 1).trans ?_
    exact (Category.comp_id _).symm.trans
      ((PInfty_f_comp_eq_self_iff _).2 fun i => hT.eq_of_src _ _)
  have : Mono (projection N 1) := SplitMono.mono ⟨_, hP⟩
  have key' := (cancel_mono (e.hom.app (op ⦋1⦌))).1 ((cancel_mono (projection N 1)).1 key)
  let x₀ : (Δ[1] : SSet.{v}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  classical
  have h₁ := congrArg (· ≫ h.desc fun x => if x = x₀ then 𝟙 (Y _⦋1⦌) else 0) key'
  simp only [h.ι_desc] at h₁
  rw [ite_eq_left rfl, ite_eq_right] at h₁
  · exact (IsZero.iff_id_eq_zero _).2 h₁
  · intro h'
    have := congrArg (fun f => f.toOrderHom 1) (SSet.stdSimplex.objEquiv.symm.injective h')
    exact Fin.zero_ne_one this

/-- If idempotents split in `A` and `A` has an object that is not zero, then the maps of mapping
spaces of the Dold–Kan functor are not all isomorphisms. -/
theorem exists_not_isIso_enrichedFunctor_map [IsIdempotentComplete A]
    [EnrichedCategory SSet.{v} (nonnegative A).FullSubcategory]
    (S : (fullChainComplexDGCategory (nonnegative A)).SimplicialModel) {X : A} (hX : ¬ IsZero X) :
    ∃ M N : (nonnegative A).FullSubcategory, ¬ IsIso ((enrichedFunctor S).map M N) := by
  obtain ⟨M, N, h⟩ := exists_not_isIso_enrichedMap hX
  exact ⟨M, N, fun h' => h ((isIso_comp_left_iff (S.iso M N).hom (enrichedMap M N)).1 h')⟩

end NotIso

end DoldKan

end HigherAlgebra
