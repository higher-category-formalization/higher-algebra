module

public import HASpec.Ch01.S02.S04.I001
import HigherAlgebra.DoldKan.FullyFaithful
import HigherAlgebra.DoldKan.SplitMonomorphisms
import HigherAlgebra.FilteredObjects.ChainComplex
import HigherAlgebra.FilteredObjects.SimplicialObjects
import HigherAlgebra.Pointed.SquareHomotopies
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.NonabelianHomotopyCategory
import HigherAlgebra.Stable.SuspensionUnit

public section

open HigherToposTheory.FiniteLimitColimit (restrictFunctors_ι)
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open AlgebraicTopology.DoldKan (Γ₀)
open HigherAlgebra HigherAlgebra.FilteredObjects HigherAlgebra.GappedObjects HigherAlgebra.Pointed
open HigherAlgebra.Quasicategory HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v u

namespace HABook

private abbrev Pairs : Type := {p : ℕ × ℕ // p.1 ≤ p.2}

private def toOrderedPairs : AsSmall.{u} Pairs ⥤ OrderedPairs (ULift.{u} ℕ) :=
  AsSmall.down ⋙ Monotone.functor
    (f := fun p : Pairs ↦ (⟨(⟨p.1.1⟩, ⟨p.1.2⟩), p.2⟩ : OrderedPairs (ULift.{u} ℕ)))
    fun _ _ h ↦ ⟨h.1, h.2⟩

private def ofOrderedPairs : OrderedPairs (ULift.{u} ℕ) ⥤ AsSmall.{u} Pairs :=
  Monotone.functor (f := fun p : OrderedPairs (ULift.{u} ℕ) ↦
    (⟨(p.1.1.down, p.1.2.down), p.2⟩ : Pairs)) (fun _ _ h ↦ Subtype.mk_le_mk.2 ⟨h.1, h.2⟩) ⋙
      AsSmall.up

private theorem toOrderedPairs_surjective {C : SSet.{u}} (G : nerve (AsSmall.{u} Pairs) ⟶ C) :
    ∃ F, nerveMap toOrderedPairs ≫ F = G :=
  ⟨nerveMap ofOrderedPairs ≫ G, Category.id_comp G⟩

private theorem corners_toOrderedPairs (c : SquarePoset.{u} →o Pairs) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hc : ∀ p, (c p).1 = (if p.down.2 = 0 then i else j,
      if p.down.1 = 0 then j else k)) :
    (c.monotone.functor ⋙ AsSmall.up) ⋙ toOrderedPairs.{u} =
      (OrderedPairs.corners (i := (⟨i⟩ : ULift.{u} ℕ)) (j := ⟨j⟩) (k := ⟨k⟩)
        hij hjk).monotone.functor := by
  refine CategoryTheory.Functor.ext (fun p ↦ Subtype.ext (Prod.ext ?_ ?_))
    fun _ _ _ ↦ Subsingleton.elim _ _
  · refine (congrArg (fun q ↦ ULift.up q.1) (hc p)).trans ?_
    change ULift.up (if p.down.2 = 0 then i else j) = if p.down.2 = 0 then _ else _
    split_ifs <;> rfl
  · refine (congrArg (fun q ↦ ULift.up q.2) (hc p)).trans ?_
    change ULift.up (if p.down.1 = 0 then j else k) = if p.down.1 = 0 then _ else _
    split_ifs <;> rfl

/-- Higher Algebra, Theorem 1.2.4.1. The simplicial objects and the filtered objects of a stable
quasicategory are both restrictions of the skeletal functors on the pairs `(n, [m])` with
`-1 ≤ m ≤ n`. The chain complex of a filtered object is the complex of layers of a gapped object.
The functor `Γ₀` is an equivalence because split monomorphisms have cokernels in the homotopy
category. -/
theorem infinityDoldKan : HASpec.infinityDoldKan.{v, u} := by
  unfold HASpec.infinityDoldKan
  intro vertex Stable N along ob ho
  have hst (C : SSet.{u}) [C.Quasicategory] : Stable C ↔ IsStable C := by
    refine and_congr_right fun _ ↦ and_congr (forall_congr' fun f ↦ ?_) (forall_congr' fun σ ↦ ?_)
    · exact and_congr (exists_congr fun σ ↦ and_assoc.symm) (exists_congr fun σ ↦ and_assoc.symm)
    · exact ⟨fun h hσ ↦ and_congr_right fun _ ↦ h hσ, fun h hσ ↦
        ⟨fun h' ↦ ((h hσ).1 ⟨hσ, h'⟩).2, fun h' ↦ ((h hσ).2 ⟨hσ, h'⟩).2⟩⟩
  refine ⟨fun A _ _ ↦ DoldKan.isEquivalence_gamma A, ?_, fun C _ hS ↦ ?_⟩
  · obtain ⟨C, hq, hC, h⟩ := exists_isStable_isEmpty_abelian.{u}
    exact ⟨C, hq, (hst C).2 hC, h⟩
  have hC := (hst C).1 hS
  intro hC'
  constructor
  · obtain ⟨_, _⟩ := hC.exists_preadditive
    have hΓ : (Γ₀ : ChainComplex C.HomotopyCategory ℕ ⥤ SimplicialObject _).IsEquivalence :=
      DoldKan.isEquivalence_gamma_of_hasCokernel fun s _ ↦ hC.hasCokernel_of_isSplitMono s
    refine ⟨inferInstance, inferInstance, fun {X Y} i r h ↦ ?_, hΓ, fun X ↦ ⟨Γ₀.objPreimage (ho X),
      ⟨Γ₀.objObjPreimageIso _⟩, fun K ⟨e⟩ ↦ ⟨Γ₀.preimageIso (Γ₀.objObjPreimageIso _ ≪≫ e.symm)⟩⟩,
      ?_⟩
    · have : IsSplitMono i := ⟨⟨r, h⟩⟩
      have := hC.hasCokernel_of_isSplitMono i
      exact ⟨_, _, Iso.refl _,
        ⟨isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)⟩, Category.comp_id i⟩
    intro Pairs' pair corners gapSquare Complex column Squares square ZeroCorners Induces
      s t hs ht susp loop T L powL
    have hs : IsSuspensionSection s :=
      isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩
    have ht : IsLoopSection t :=
      isLoopSection_iff.2 ⟨ht.1, fun x ↦ ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩
    have hT : (mapHomotopyCategory (suspension s)).IsEquivalence :=
      hC.isEquivalence_mapHomotopyCategory_suspension hs
    obtain ⟨η, hη⟩ := hC.exists_suspensionUnit hs ht
    have hL : (mapHomotopyCategory (loopFunctor t)).IsEquivalence := by
      have := Functor.isEquivalence_of_iso η
      exact Functor.isEquivalence_of_comp_left (mapHomotopyCategory (suspension s))
        (mapHomotopyCategory (loopFunctor t))
    have hat (r : C ⟶ Squares) (Y : C _⦋0⦌) :
        SSet.functionSpaceVertexEquiv _ C (square (r.app _ Y)) = r.app _ Y :=
      Equiv.apply_symm_apply _ _
    have hv (Y : C _⦋0⦌) (a : Fin 2) : vertex (square (s.app _ Y)) a a =
        (evalAtVertex (squareShapeVertex a a) C).app _ (s.app _ Y) :=
      (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans (congrArg _ (hat s Y))
    have hsq (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
        gapSquare (nerveMap toOrderedPairs ≫ F) hij hjk =
          cornerSquare F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk :=
      congrArg (fun z ↦ squareIsoNerve.hom ≫ nerveMap z ≫ F)
        (corners_toOrderedPairs (corners hij hjk) hij hjk fun _ ↦ rfl)
    have hF (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) :
        Complex (nerveMap toOrderedPairs ≫ F) ↔ IsGapped F := by
      refine and_congr ⟨fun h i ↦ h i.down, fun h i ↦ h ⟨i⟩⟩
        ⟨fun h i j k hij hjk ↦ ?_, fun h i j k hij hjk ↦ ?_⟩
      · exact hsq F hij hjk ▸ h i.down j.down k.down hij hjk
      · exact (hsq F hij hjk).symm ▸ h ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hjk
    refine ⟨η, fun x e ↦ ?_, ?_⟩
    · have key := hasSquareMap_id_iff_exists_homotopy (σ := square (s.app _ x))
        (τ := square (t.app _ (susp.app _ x))) (X' := loop.app _ (susp.app _ x))
        (S := susp.app _ x) (φ := e)
      rw [hat, hat] at key
      refine Iff.trans ?_ (key.symm.trans (hη x e))
      have h₁ : vertex (square (s.app _ x)) 1 1 = susp.app _ x := hv x 1
      constructor
      · rintro ⟨M, e, h, h', h'', h₃, rfl⟩
        exact ⟨M, h, h', h₁ ▸ h'', e, h₃.symm, rfl⟩
      · rintro ⟨M, h, h', h'', e, h₃, rfl⟩
        exact ⟨M, e, h, h', h₁.symm ▸ h'', h₃.symm, rfl⟩
    intro layer ComplexOf Y
    have hK (F : nerve (OrderedPairs (ULift.{u} ℕ)) ⟶ C) (K) :
        ComplexOf (nerveMap toOrderedPairs ≫ F) K ↔ IsLayerComplex s η F K := by
      refine exists_congr fun δ ↦ exists_congr fun e ↦ and_congr_left fun _ ↦
        forall_congr' fun n ↦ ?_
      let X := layer (nerveMap toOrderedPairs ≫ F) n
      have key := hasSquareMap_iff_exists_homotopy (σ := gapSquare (nerveMap toOrderedPairs ≫ F)
        n.le_succ (n + 1).le_succ) (τ := square (s.app _ X)) (X := X) (S := layer _ (n + 1))
        (Y := susp.app _ X) (θ := δ n)
      have h₀ : vertex (gapSquare (nerveMap toOrderedPairs ≫ F) n.le_succ (n + 1).le_succ) 0 0 =
          X :=
        (congrArg (fun σ ↦ vertex σ 0 0) (hsq F n.le_succ (n + 1).le_succ)).trans
          (cornerSquare_app F _ _ 0 0)
      rw [hat] at key
      refine Iff.trans ?_ (key.symm.trans (iff_of_eq (congrArg (fun σ ↦ Limits.HasSquareMap
        (SSet.functionSpaceVertexEquiv _ C σ) (s.app _ X) (𝟙 (mk X)) (δ n))
          (hsq F n.le_succ (n + 1).le_succ))))
      constructor
      · rintro ⟨M, e, h, h', h'', h₃, he⟩
        exact ⟨M, e, h, h', h₀ ▸ h'', h₃, he⟩
      · rintro ⟨M, e, h, h', h'', h₃, he⟩
        exact ⟨M, e, h, h', h₀.symm ▸ h'', h₃, he⟩
    constructor
    · obtain ⟨F, hG, h⟩ := exists_firstColumn_comp_eq hC Y
      obtain ⟨K, h'⟩ := exists_isLayerComplex hG hs η
      exact ⟨nerveMap toOrderedPairs ≫ F, (hF F).2 hG, h, K, (hK F K).2 h'⟩
    intro G hG h K hGK G' hG' h' K' hGK'
    obtain ⟨F, rfl⟩ := toOrderedPairs_surjective G
    obtain ⟨F', rfl⟩ := toOrderedPairs_surjective G'
    obtain ⟨i⟩ := ((hK F K).1 hGK).nonempty_iso ((hF F).1 hG) hs ((hK F' K').1 hGK')
      (areHomotopic_of_firstColumn_comp_eq hC ((hF F).1 hG) ((hF F').1 hG') (h.trans h'.symm))
    exact ⟨⟨i⟩, ⟨Γ₀.mapIso i⟩⟩
  · intro Pos Plus I Iplus p j i LeftKan Constant Fun restrict FunI FunIplus G''
    have h : FunIplus = skeletalFunctors skeletalPairs C :=
      congrArg (fullSubcategory (Fun Iplus)) (funext fun F ↦ propext
        (and_comm.trans (isSkeletal_iff _).symm))
    clear_value FunIplus
    subst h
    exact ⟨simplicialToConstant C, restrictNonempty C, simplicialToConstant_ι,
      restrictFunctors_ι _ _, categoricalEquivalences_simplicialToConstant,
      categoricalEquivalences_restrictNonempty hC, categoricalEquivalences_restrictRow hC,
      exists_isDoldKanFunctor hC, fun Φ hΦ ↦ IsDoldKanFunctor.categoricalEquivalences hΦ hC,
      fun Φ Φ' hΦ ↦ IsDoldKanFunctor.iff_areHomotopic hΦ hC,
      fun Φ hΦ X F hF hF' ↦ IsDoldKanFunctor.areHomotopic_row_comp hΦ hC X F hF hF'⟩

end HABook
