module

public import HigherAlgebra.Operad.CompatibleLocalization
public import HigherAlgebra.Quasicategory.FiberFullSubcategory

/-!
# Fibers of a full subcategory of a full subcategory

Let `r : O ⟶ N(Fin∗)` and `p : X ⟶ O` be maps of simplicial sets, let `P` be a class of objects
of `X`, and let `T` be the only object of `O` over `⟨1⟩`. A property `R` of the objects of the fiber
of `p` over `T` with values in `P` gives a class `D` of objects of the full subcategory on `P`.

We show that the full subcategory of the fiber on `R` is the fiber over `T` of the full subcategory
on the direct sums of objects of `D` (`exists_isPullback_directSums`). We also describe the local
objects of a family of localization functors on the fibers of the full subcategory on `P` as such a
class (`isLocalObject_fullSubcategory_iff`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (baseChangeMap baseChangeMap_fst essentialImageProperty fullSubcategory
  mem_fullSubcategory_obj_zero range_le_fullSubcategory_of_vertices)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
  {P : ObjectProperty X.HomotopyCategory} {T : O _⦋0⦌}

private theorem strictFiber_hom_ext {K : SSet.{u}} {f g : K ⟶ strictFiber p T}
    (h : f ≫ pullback.fst p (SSet.const T) = g ≫ pullback.fst p (SSet.const T)) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem strictFiber_vertex_ext {a b : (strictFiber p T) _⦋0⦌}
    (h : (pullback.fst p (SSet.const T)).app (op ⦋0⦌) a =
      (pullback.fst p (SSet.const T)).app (op ⦋0⦌) b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply strictFiber_hom_ext
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]

/-- Let `T` be the only object over `⟨1⟩`, and let `A` describe the objects of the fiber over `T`
with values in `P`. If the values of the functor `τ T` on the fiber of the full subcategory on `P`
are the objects with the property `B`, then the local objects are those with the properties `A`
and `B`. -/
theorem isLocalObject_fullSubcategory_iff
    (hT : ∀ T', r.app (op ⦋0⦌) T' = ComposableArrows.mk₀ (FinitePointed.obj 1) ↔ T' = T)
    {A B : ObjectProperty (strictFiber p T).HomotopyCategory}
    (hP : ∀ c : (strictFiber p T) _⦋0⦌,
      P (HomotopyCategory.mk ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔
        A (HomotopyCategory.mk c))
    {τ : ∀ T, strictFiber ((fullSubcategory X P).ι ≫ p) T ⟶
      strictFiber ((fullSubcategory X P).ι ≫ p) T}
    (hτ : ∀ c, essentialImageProperty (τ T) (HomotopyCategory.mk c) ↔ B (HomotopyCategory.mk
      ((baseChangeMap rfl (SSet.const T)).app (op ⦋0⦌) c)))
    (x : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    IsLocalObject r τ x ↔
      ∃ c ∈ (fullSubcategory (strictFiber p T) (A ⊓ B)).obj (op ⦋0⦌),
        (pullback.fst p (SSet.const T)).app (op ⦋0⦌) c =
          (fullSubcategory X P).ι.app (op ⦋0⦌) x := by
  have hι (c : (strictFiber ((fullSubcategory X P).ι ≫ p) T) _⦋0⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (baseChangeMap_fst
      (rfl : (fullSubcategory X P).ι ≫ p = _) (SSet.const T)) (op ⦋0⦌)) c
  constructor
  · rintro ⟨T', c, hT', rfl, hc⟩
    obtain rfl := (hT T').1 hT'
    exact ⟨_, (mem_fullSubcategory_obj_zero _ _).2
      ⟨(hP _).1 (prop_baseChangeMap_ι c), (hτ c).1 hc⟩, hι c⟩
  · rintro ⟨c, hc, hx⟩
    have hx' : ((fullSubcategory X P).ι ≫ p).app (op ⦋0⦌) x = T :=
      (congrArg (p.app (op ⦋0⦌)) hx.symm).trans (strictFiber_over c)
    refine ⟨T, HigherToposTheory.strictFiberVertex _ x hx', (hT T).2 rfl,
      HigherToposTheory.strictFiberVertex_fst _ x hx', (hτ _).2 ?_⟩
    have h : (baseChangeMap rfl (SSet.const T)).app (op ⦋0⦌)
        (HigherToposTheory.strictFiberVertex ((fullSubcategory X P).ι ≫ p) x hx') = c :=
      strictFiber_vertex_ext ((hι _).trans
        ((congrArg _ (HigherToposTheory.strictFiberVertex_fst _ x hx')).trans hx.symm))
    rw [h]
    exact ((mem_fullSubcategory_obj_zero _ _).1 hc).2

variable [X.Quasicategory]

/-- Let `D` be the class of the objects of the full subcategory on `P` that are images of objects of
the fiber over `T` with the property `R`. Then the full subcategory of the fiber on `R` is the fiber
over `T` of the full subcategory on the direct sums of objects of `D`. -/
theorem exists_isPullback_directSums
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {R : ObjectProperty (strictFiber p T).HomotopyCategory}
    (hR : ∀ c : (strictFiber p T) _⦋0⦌, R (HomotopyCategory.mk c) →
      P (HomotopyCategory.mk ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)))
    {D : (fullSubcategory X P : SSet.{u}) _⦋0⦌ → Prop}
    (hD : IsRepleteClass (((fullSubcategory X P).ι ≫ p) ≫ r) D)
    (hDR : ∀ x, D x ↔ ∃ c ∈ (fullSubcategory (strictFiber p T) R).obj (op ⦋0⦌),
      (pullback.fst p (SSet.const T)).app (op ⦋0⦌) c = (fullSubcategory X P).ι.app (op ⦋0⦌) x) :
    ∃ U : (fullSubcategory (strictFiber p T) R : SSet.{u}) ⟶
        (fullSubcategory (fullSubcategory X P : SSet.{u})
          (directSums (((fullSubcategory X P).ι ≫ p) ≫ r) D) : SSet.{u}),
      U ≫ (fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι ≫ (fullSubcategory X P).ι =
          (fullSubcategory (strictFiber p T) R).ι ≫ pullback.fst p (SSet.const T) ∧
        IsPullback U (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          ((fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι ≫ (fullSubcategory X P).ι ≫ p)
          (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O) := by
  have hQ (x : (fullSubcategory X P : SSet.{u}) _⦋0⦌)
      (hx : ((fullSubcategory X P).ι ≫ p).app (op ⦋0⦌) x = T) :
      directSums (((fullSubcategory X P).ι ≫ p) ≫ r) D (HomotopyCategory.mk x) ↔ D x :=
    hD.directSums_iff_of_one ((congrArg (r.app (op ⦋0⦌)) hx).trans hT)
  let a : (fullSubcategory (strictFiber p T) R : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory (strictFiber p T) R).ι ≫ pullback.fst p (SSet.const T))
      (range_le_fullSubcategory_of_vertices _ _ fun c ↦
        hR _ ((mem_fullSubcategory_obj_zero _ _).1 c.property))
  let U : (fullSubcategory (strictFiber p T) R : SSet.{u}) ⟶
      (fullSubcategory (fullSubcategory X P : SSet.{u})
        (directSums (((fullSubcategory X P).ι ≫ p) ≫ r) D) : SSet.{u}) :=
    Subcomplex.lift a (range_le_fullSubcategory_of_vertices _ _ fun c ↦
      (hQ _ (strictFiber_over (p := p) c.val)).2 ((hDR _).2 ⟨_, c.property, rfl⟩))
  have hU : U ≫ (fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι ≫ (fullSubcategory X P).ι =
      (fullSubcategory (strictFiber p T) R).ι ≫ pullback.fst p (SSet.const T) := rfl
  -- A map into the subcategory on the direct sums that lies over `T` has values in the class `D`.
  have key {K : SSet.{u}} (g : K ⟶ (fullSubcategory (fullSubcategory X P : SSet.{u})
      (directSums (((fullSubcategory X P).ι ≫ p) ≫ r) D) : SSet.{u})) (t : K ⟶ Δ[0])
      (hg : (g ≫ (fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι ≫
        (fullSubcategory X P).ι) ≫ p = t ≫ SSet.const T) :
      ∃ k : K ⟶ (fullSubcategory (strictFiber p T) R : SSet.{u}), k ≫ U = g := by
    refine ⟨Subcomplex.lift (pullback.lift _ t hg)
      (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_), ?_⟩
    · have hv : (pullback.fst p (SSet.const T)).app (op ⦋0⦌)
          ((pullback.lift _ t hg).app (op ⦋0⦌) v) = (g.app (op ⦋0⦌) v).val.val :=
        ConcreteCategory.congr_hom (congr_app (pullback.lift_fst _ t hg) (op ⦋0⦌)) v
      obtain ⟨c, hc, hx⟩ := (hDR _).1 ((hQ (g.app (op ⦋0⦌) v).val
        ((congrArg (p.app (op ⦋0⦌)) hv.symm).trans (strictFiber_over _))).1
          ((mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) v).property))
      rw [← strictFiber_vertex_ext (hx.trans hv.symm)]
      exact (mem_fullSubcategory_obj_zero _ _).1 hc
    · rw [← cancel_mono (fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι,
        ← cancel_mono (fullSubcategory X P).ι]
      exact pullback.lift_fst _ t hg
  choose k hk using @key
  refine ⟨U, hU, ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ k s.fst s.snd ((Category.assoc _ _ _).trans s.condition)) (fun s ↦ hk _ _ _)
    (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ ↦ ?_⟩⟩⟩
  · rw [← Category.assoc, ← Category.assoc, Category.assoc U, hU, Category.assoc,
      pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  · rw [← cancel_mono (fullSubcategory (strictFiber p T) R).ι]
    apply strictFiber_hom_ext
    exact congrArg (· ≫ (fullSubcategory (fullSubcategory X P : SSet.{u}) _).ι ≫
      (fullSubcategory X P).ι) (hm.trans (hk _ _ _).symm)

end HigherAlgebra.Operad
