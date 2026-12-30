module

public import HigherAlgebra.FilteredObjects.ExtensionByZero
public import HigherAlgebra.FilteredObjects.LastStage
import HigherAlgebra.Limits.ConstantSequences
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.SequentialCofibers

/-!
# Colimits of filtered objects with connective layers

Let `d` be a colimit cone on a sequence in a stable quasicategory with a t-structure, and let `D` be
the extension of the sequence by zero to the integers. Suppose that `D` has connective layers. Then
the cofiber of the map from `d k` to the colimit is in degrees `≥ k + 1`
(`shift_cofiber_to_colimit`). So the map from `π n (D j)` to `π n` of the colimit is an isomorphism
for `n < j` (`isIso_heartFunctor_map_to_colimit`).

It follows that `π n` of the colimit is the colimit of the objects `π n (D j)`
(`existsUnique_heartFunctor_iso`). This does not say that `π n` preserves sequential colimits in
general. Here the maps of the sequence `π n (D j)` are isomorphisms for `j > n`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.FilteredObjects

section

variable {C : SSet.{u}}

private theorem nerveEdge_coe_comp (d : smallNerve.{u} (WithTop ℕ) ⟶ C) {k m : ℕ} (hm : k ≤ m) :
    nerveEdge (AsSmall.up.map (homOfLE (WithTop.coe_le_coe.2 hm : (k : WithTop ℕ) ≤ m))) ≫ d =
      nerveEdge (AsSmall.up.map (homOfLE hm)) ≫ smallNerveMap natToTop ≫ d := by
  rw [← Category.assoc]
  refine congrArg (· ≫ d) ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)).symm
  exact ComposableArrows.ext₁ rfl rfl (ULift.ext (Subsingleton.elim _ _))

/-- A functor on a category preserves commutative triangles. -/
private theorem comp_eq_of_represents {J : Type u} [SmallCategory J] {F : nerve J ⟶ C} {a b c : J}
    {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c} (hr : p ≫ q = r) {x y z : C _⦋0⦌} {f : mk x ⟶ mk y}
    {g : mk y ⟶ mk z} {h : mk x ⟶ mk z} (hf : Represents (nerveEdge p ≫ F) f)
    (hg : Represents (nerveEdge q ≫ F) g) (hh : Represents (nerveEdge r ≫ F) h) : f ≫ g = h := by
  subst hr
  let T : (Δ[2] : SSet.{u}) ⟶ nerve J := SSet.yonedaEquiv.symm (ComposableArrows.mk₂ p q)
  have key (i : Fin 3) {a b : J} (f : a ⟶ b)
      (h : (nerve J).δ i (ComposableArrows.mk₂ p q) = ComposableArrows.mk₁ f) :
      stdSimplex.δ i ≫ T ≫ F = nerveEdge f ≫ F := by
    rw [← Category.assoc]
    refine congrArg (· ≫ F) (SSet.yonedaEquiv.injective ?_)
    rw [stdSimplex.yonedaEquiv_δ_comp]
    exact ((congrArg _ (Equiv.apply_symm_apply _ _)).trans h).trans
      (Equiv.apply_symm_apply _ _).symm
  refine Represents.comp_eq (T := T ≫ F) (key 2 p (nerve.δ₂_mk₂_eq p q) ▸ hf)
    (key 0 q (nerve.δ₀_mk₂_eq p q) ▸ hg) (key 1 (p ≫ q) (nerve.δ₁_mk₂_eq p q) ▸ hh)

/-- The pair `(⊥, i)`, where `⊥` is a new least element. -/
@[expose] def pairFromBot {I : Type u} [LinearOrder I] (i : I) : OrderedPairs (WithBot I) :=
  ⟨(⊥, (i : WithBot I)), bot_le⟩

/-- The pair `(⊥, i)` is monotone in `i`. -/
theorem pairFromBot_mono {I : Type u} [LinearOrder I] {i j : I} (h : i ≤ j) :
    pairFromBot i ≤ pairFromBot j :=
  ⟨le_rfl, WithBot.coe_le_coe.2 h⟩

/-- The maps in the first row of a gapped object. -/
private theorem represents_pairsFromBot {I : Type u} [LinearOrder I]
    (Y : nerve (OrderedPairs (WithBot I)) ⟶ C) {i j : I} (h : i ≤ j) :
    Represents (SSet.yonedaEquiv.symm ((nerve.edgeMk (homOfLE h)).map (pairsFromBot I ≫ Y)).edge)
      (SSet.HomotopyCategory.homMk ((nerve.edgeMk (homOfLE (pairFromBot_mono h))).map Y)) := by
  refine ⟨_, congrArg SSet.yonedaEquiv.symm (congrArg (Y.app (op ⦋1⦌)) ?_), rfl⟩
  exact ComposableArrows.ext₁ rfl rfl rfl

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `d` be a colimit cone on a sequence whose extension `D` by zero has connective layers. The
cofiber of the map from `d k` to the colimit is in degrees `≥ k + 1`. -/
theorem shift_cofiber_to_colimit (hC : IsStable C) (h : IsTStructure P Q)
    {d : smallNerve.{u} (WithTop ℕ) ⟶ C}
    (hd : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) d)
    {D : nerve (ULift.{u} ℤ) ⟶ C}
    (hD : IsExtensionByZero (smallNerveMap natToTop ≫ d) D)
    (hP : HasConnectiveLayers P D) (k : ℕ) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsCofiberSequence σ) (hσ' : squareTopEdge σ =
      nerveEdge (AsSmall.up.map (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) :
    shift P (k + 1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  exact (h.isTruncationPair hC (k + 1)).left_cofiber_to_top hC hd k (fun m hm τ hτ hτ' ↦
    hP.shift_cofiber_sequence hC h hD k m hm τ hτ (hτ'.trans (nerveEdge_coe_comp d hm))) hσ hσ'

end

section

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  {d : smallNerve.{max w v} (WithTop ℕ) ⟶ C} {D : nerve (ULift.{max w v} ℤ) ⟶ C}
  (hD : IsExtensionByZero (smallNerveMap natToTop ≫ d) D) {y : C _⦋0⦌}
  {l : ∀ j : ℤ, mk (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨j⟩)) ⟶ mk y}
  (hl : ∀ k : ℕ, Represents (nerveEdge (AsSmall.up.map
    (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) (l k)) {n : ℤ}
include hD hl

/-- Let `d` be a colimit cone on a sequence whose extension `D` by zero has connective layers. The
map from `π n (D j)` to `π n` of the colimit is an isomorphism for `n < j`. -/
theorem isIso_heartFunctor_map_to_colimit (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ ι)
    (hd : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) d)
    (hP : HasConnectiveLayers P D) (hy : P (mk y)) {j : ℤ} (hj : n < j) :
    IsIso ((heartFunctor π₀ e).map ((l j)⟦-n⟧')) := by
  obtain hj' | hj' := lt_or_ge j 0
  · have h₁ := (CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙
      heartFunctor π₀ e).map_isZero (isZero_homotopyCategory (hD.isZero hj'))
    have h₂ := hπ.isZero_heartFunctor (e := e) hC h hσ ι (show n < 0 by lia)
      ((shift_zero hC h.1).symm ▸ hy)
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj'
    obtain ⟨τ, hτ, hτ'⟩ := hC.hasCofiber (nerveEdge (AsSmall.up.map
      (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d)
    exact hπ.isIso_heartFunctor_map hC h hσ H (show n + 1 < k + 1 by lia) hτ
      ((congrArg (Represents · (l k)) hτ').mpr (hl k))
      (shift_cofiber_to_colimit hC h hd hD hP k hτ hτ')

/-- Let `d` be a colimit cone on a sequence whose extension `D` by zero has connective layers. Let
`f` be the maps of the sequence `π n (D (n + 1)) ⟶ π n (D (n + 2)) ⟶ ...`, or any other maps that
are compatible with the maps to `π n` of the colimit of `d`. If `c` is a colimit of the sequence
`f`, then there is exactly one isomorphism from `π n` of the colimit of `d` to the point of `c` that
is compatible with the maps from the sequence. -/
theorem existsUnique_heartFunctor_iso (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ ι)
    (hd : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) d)
    (hP : HasConnectiveLayers P D) (hy : P (mk y))
    {f : ∀ k : ℕ, (heartFunctor π₀ e).obj
        ((mk (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨n + 1 + k⟩)))⟦-n⟧) ⟶
      (heartFunctor π₀ e).obj
        ((mk (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨n + 1 + (k + 1 : ℕ)⟩)))⟦-n⟧)}
    (hf : ∀ k : ℕ, f k ≫ (heartFunctor π₀ e).map ((l (n + 1 + (k + 1 : ℕ)))⟦-n⟧') =
      (heartFunctor π₀ e).map ((l (n + 1 + k))⟦-n⟧'))
    {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) :
    ∃! i : (heartFunctor π₀ e).obj ((mk y)⟦-n⟧) ≅ c.pt, ∀ k : ℕ,
      (heartFunctor π₀ e).map ((l (n + 1 + k))⟦-n⟧') ≫ i.hom = c.ι.app k := by
  have hl' {j : ℤ} (hj : n < j) :=
    isIso_heartFunctor_map_to_colimit.{v, w} (e := e) hD hl hC h hπ hσ H hd hP hy hj
  refine existsUnique_iso_of_isIso (fun k ↦ ?_) hc _ hf (hl' (by lia))
  have := hl' (show n < n + 1 + (k + 1 : ℕ) by lia)
  have := hl' (show n < n + 1 + (k : ℤ) by lia)
  exact IsIso.of_isIso_fac_right (hf k)

omit hD hl in
/-- Let `d` be a cone on a sequence, and let `Y` be a gapped object whose first row is the extension
of the sequence by zero. The maps from `π n (Y (⊥, j))` to `π n` of the cone point are compatible
with the maps of `Y`. -/
theorem heartFunctor_map_comp_to_cone_point
    {Y : nerve (OrderedPairs (WithBot (ULift.{max w v} ℤ))) ⟶ C}
    (hD : IsExtensionByZero (smallNerveMap natToTop ≫ d) (pairsFromBot _ ≫ Y))
    {l : ∀ j : ℤ, mk (Y.app (op ⦋0⦌) (nerveEquiv.symm (pairFromBot ⟨j⟩))) ⟶ mk y}
    (hl : ∀ k : ℕ, Represents (nerveEdge (AsSmall.up.map
      (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) (l k)) {j j' : ℤ} (hj : j ≤ j') :
    (heartFunctor π₀ e).map ((SSet.HomotopyCategory.homMk ((nerve.edgeMk
      (homOfLE (pairFromBot_mono (I := ULift.{max w v} ℤ) (i := ⟨j⟩) (j := ⟨j'⟩) hj))).map
        Y))⟦-n⟧') ≫
        (heartFunctor π₀ e).map ((l j')⟦-n⟧') = (heartFunctor π₀ e).map ((l j)⟦-n⟧') := by
  obtain hj' | hj' := lt_or_ge j 0
  · exact ((CategoryTheory.shiftFunctor C.HomotopyCategory (-n) ⋙ heartFunctor π₀ e).map_isZero
      (isZero_homotopyCategory (hD.isZero hj'))).eq_of_src _ _
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj'
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (hj'.trans hj)
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f ↦ (heartFunctor π₀ e).map (f⟦-n⟧')) ?_
    have hk : k ≤ k' := Int.ofNat_le.1 hj
    refine comp_eq_of_represents (p := AsSmall.up.map (homOfLE (WithTop.coe_le_coe.2 hk)))
      (ULift.ext (Subsingleton.elim _ _)) ?_ (hl k') (hl k)
    rw [nerveEdge_coe_comp d hk, hD.nerveEdge_comp hk]
    exact represents_pairsFromBot Y _

end

end HigherAlgebra.FilteredObjects
