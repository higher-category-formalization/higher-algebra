module

public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.CategoryTheory.Preadditive.Basic
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Stable.Triangulated
-- The lemma `exists_paste_vertical` on two pushout squares on top of each other is not public.
import all HigherAlgebra.Pointed.Octahedron

/-!
# Cofibers and pushouts of split monomorphisms

Let `C` be a stable quasicategory, and let `f : X ⟶ Y` be a split monomorphism of its homotopy
category. If `X ⟶ Y ⟶ Z` is a cofiber sequence that represents `f`, then `Y ⟶ Z` is a cokernel of
`f` in the homotopy category (`IsStable.exists_isColimit_cokernelCofork`).

Suppose that `Y` is the coproduct of `X` and an object `N`. For a pushout square of `C`
`X ⟶ Y`
`X' ⟶ Y'`
the object `Y'` is then the coproduct of `X'` and `N` in the homotopy category
(`IsStable.nonempty_isColimit_binaryCofan`). In general, a pushout square of `C` is not a pushout
square of the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CategoryTheory.Pretriangulated
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Triangulated
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] [Preadditive C.HomotopyCategory]
  [HasFiniteProducts C.HomotopyCategory] {X Y Z X' Y' : C _⦋0⦌}
  {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}

/-- The rules for the first two maps and the boundary map of a cofiber sequence. -/
private theorem IsStable.triangle_facts (hC : IsStable C) (hA : RepresentsCofiberSequence A f g)
    {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    {d : mk Z ⟶ mk ((suspension σ).app _ X)} (hd : IsBoundaryMap X A (σ.app _ X) d) :
    f ≫ g = 0 ∧ (∀ (V : C.HomotopyCategory) (x : mk Y ⟶ V), f ≫ x = 0 → ∃ y, g ≫ y = x) ∧
      (Mono f → d = 0) ∧ (d = 0 → IsSplitMono f ∧ Epi g) := by
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  obtain ⟨_, _, _, e, -, h⟩ := (triangulationAxioms_iff _ _).1 (hC.triangulationAxioms hσ)
  have hT := (h _ _ _ f g d).1 ⟨A, hA, hd⟩
  refine ⟨comp_distTriang_mor_zero₁₂ _ hT, fun V x hx ↦ ?_, fun hf ↦ ?_, fun h₀ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT x hx
    exact ⟨y, hy.symm⟩
  · exact (cancel_mono (e.inv.app (mk X))).1
      ((Triangle.mor₃_eq_zero_of_mono₁ _ hT hf).trans zero_comp.symm)
  · have h₀' : d ≫ e.inv.app (mk X) = 0 := by rw [h₀]; exact zero_comp
    have : Mono f := Triangle.mono₁ _ hT h₀'
    exact ⟨isSplitMono_of_mono f, Triangle.epi₂ _ hT h₀'⟩

/-- Let `X ⟶ Y ⟶ Z` be a cofiber sequence in a stable quasicategory. If `X ⟶ Y` is a split
monomorphism in the homotopy category, then `Y ⟶ Z` is its cokernel. -/
theorem IsStable.exists_isColimit_cokernelCofork (hC : IsStable C)
    (hA : RepresentsCofiberSequence A f g) [IsSplitMono f] :
    ∃ w : f ≫ g = 0, Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨d, hd, -⟩ :=
    hA.existsUnique_isBoundaryMap (hσ.isSuspensionSquare X).toIsZeroSquare
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hC.triangle_facts hA hσ hd
  have := (h₄ (h₃ inferInstance)).2
  exact ⟨h₁, ⟨CokernelCofork.IsColimit.ofπ' g h₁ fun x hx ↦
    ⟨(h₂ _ x hx).choose, (h₂ _ x hx).choose_spec⟩⟩⟩

variable {l : mk X ⟶ mk X'} {v : mk X' ⟶ mk Y'} {w : mk Y ⟶ mk Y'}

omit [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
/-- The cofiber sequence of the lower arrow of a pushout square gives a cofiber sequence of the
upper arrow with the same cofiber. -/
private theorem exists_cofiberSequence_top (hA : IsPushoutSquare A)
    (hf : Represents (squareTopEdge A) f) (hl : Represents (squareLeftEdge A) l)
    (hw : Represents (squareRightEdge A) w) {B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {q : mk Y' ⟶ mk Z} (hB : RepresentsCofiberSequence B v q)
    (hBA : squareTopEdge B = squareBottomEdge A) :
    ∃ O, RepresentsCofiberSequence O f (w ≫ q) ∧ HasSquareMap
      (SSet.functionSpaceVertexEquiv _ C O) (SSet.functionSpaceVertexEquiv _ C B) l
        (𝟙 (mk Z)) := by
  obtain ⟨g, hg⟩ := exists_represents (squareLeftEdge B)
    ((congrArg (fun e ↦ e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hBA).trans hl.app_one)
    rfl
  obtain ⟨O, hO, h₁, h₂, hr, -, h⟩ :=
    exists_paste_vertical hA hB.isCofiberSequence.2 hBA hl hg hw hB.right
  exact ⟨O, ⟨⟨isZero_zero_one_of_bottomEdge h₂ hB.isCofiberSequence.1, hO⟩, by rwa [h₁], hr⟩, h⟩

omit [Preadditive C.HomotopyCategory] [HasFiniteProducts C.HomotopyCategory] in
/-- Let `A` be a pushout square in a stable quasicategory with the maps `f : X ⟶ Y`, `l : X ⟶ X'`,
`v : X' ⟶ Y'` and `w : Y ⟶ Y'`. If `Y` is the coproduct of `X` and `N` in the homotopy category,
then `Y'` is the coproduct of `X'` and `N`. -/
theorem IsStable.nonempty_isColimit_binaryCofan (hC : IsStable C) (hA : IsPushoutSquare A)
    (hf : Represents (squareTopEdge A) f) (hl : Represents (squareLeftEdge A) l)
    (hv : Represents (squareBottomEdge A) v) (hw : Represents (squareRightEdge A) w)
    {N : C.HomotopyCategory} {s : N ⟶ mk Y} (h : IsColimit (BinaryCofan.mk f s)) :
    Nonempty (IsColimit (BinaryCofan.mk v (s ≫ w))) := by
  obtain ⟨_, _⟩ := hC.exists_preadditive
  have desc {V : C.HomotopyCategory} (a : mk X ⟶ V) (b : N ⟶ V) :
      ∃ c, f ≫ c = a ∧ s ≫ c = b :=
    ⟨h.desc (BinaryCofan.mk a b), h.fac _ ⟨.left⟩, h.fac _ ⟨.right⟩⟩
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨B, hB, hBA⟩ := hC.hasCofiber (squareBottomEdge A)
  have hBA' : squareTopEdge B = squareBottomEdge A := hBA
  obtain ⟨q, hq⟩ := exists_represents (squareRightEdge B)
    ((congrArg (fun e ↦ e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) hBA').trans hv.app_one)
    rfl
  have hB : RepresentsCofiberSequence B v q := ⟨hB, by rwa [hBA'], hq⟩
  obtain ⟨O, hO, hOB⟩ := exists_cofiberSequence_top hA hf hl hw hB hBA'
  have hs (x : C _⦋0⦌) := (hσ.isSuspensionSquare x).toIsZeroSquare
  obtain ⟨d, hd, -⟩ := hO.existsUnique_isBoundaryMap (hs X)
  obtain ⟨d', hd', -⟩ := hB.existsUnique_isBoundaryMap (hs X')
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hC.triangle_facts hO hσ hd
  obtain ⟨m₁, m₂, -, m₄⟩ := hC.triangle_facts hB hσ hd'
  obtain ⟨r, hr, -⟩ := desc (𝟙 _) 0
  have hd₀ : d = 0 := k₃ (IsSplitMono.mono (hf := ⟨⟨r, hr⟩⟩) f)
  have hd₀' : d' = 0 := by
    have := IsBoundaryMap.comp_eq_comp hO.isCofiberSequence (hs X') hd hd' hOB (hσ.hasSquareMap l)
    exact (Category.id_comp d').symm.trans (this.trans (by rw [hd₀]; exact zero_comp))
  have hwq := (k₄ hd₀).2
  obtain ⟨⟨⟨r', hr'⟩⟩, -⟩ := m₄ hd₀'
  have key {V : C.HomotopyCategory} (a : mk X' ⟶ V) (b : N ⟶ V) :
      ∃ c, v ≫ c = a ∧ (s ≫ w) ≫ c = b := by
    obtain ⟨c, hc, hc'⟩ := desc 0 (b - s ≫ w ≫ r' ≫ a)
    obtain ⟨y, rfl⟩ := k₂ V c hc
    refine ⟨r' ≫ a + q ≫ y, ?_, ?_⟩
    · rw [Preadditive.comp_add, reassoc_of% hr', reassoc_of% m₁, zero_comp, add_zero]
    · rw [Preadditive.comp_add, Category.assoc, Category.assoc, ← Category.assoc w q, hc',
        add_sub_cancel]
  have ext₀ {V : C.HomotopyCategory} (x : mk Y' ⟶ V) (hx : v ≫ x = 0) (hx' : (s ≫ w) ≫ x = 0) :
      x = 0 := by
    obtain ⟨y, rfl⟩ := m₂ V x hx
    have : (w ≫ q) ≫ y = 0 := BinaryCofan.IsColimit.hom_ext h
      (by rw [comp_zero]; exact (Category.assoc _ _ _).symm.trans (by
        rw [show (BinaryCofan.mk f s).inl ≫ w ≫ q = 0 from k₁, zero_comp]))
      (by rw [comp_zero, Category.assoc]; exact (Category.assoc _ _ _).symm.trans hx')
    rw [(cancel_epi (w ≫ q)).1 (this.trans comp_zero.symm), comp_zero]
  refine ⟨BinaryCofan.IsColimit.mk _ (fun a b ↦ (key a b).choose)
    (fun a b ↦ (key a b).choose_spec.1) (fun a b ↦ (key a b).choose_spec.2)
    fun a b c hc hc' ↦ sub_eq_zero.1 (ext₀ _ ?_ ?_)⟩
  · rw [Preadditive.comp_sub, sub_eq_zero, (key a b).choose_spec.1]
    exact hc
  · rw [Preadditive.comp_sub, sub_eq_zero, (key a b).choose_spec.2]
    exact hc'

end HigherAlgebra.Stable
