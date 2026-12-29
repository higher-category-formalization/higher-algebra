module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProductTransfer
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Full subcategories of an ∞-operad

Let `p : X ⟶ N(Fin∗)` be an ∞-operad and `P` a property of the objects of `X`. Suppose that `P` is
preserved along coCartesian lifts of inert morphisms, and that a direct sum of objects with `P` has
`P` (`IsSuboperad p P`). Then the full subcategory of `X` on `P` is an ∞-operad, and its inclusion
is a map of ∞-operads. The coCartesian lifts of inert morphisms are the ones of `X`, and the mapping
spaces of the full subcategory are those of `X`.

Now let `D` be a class of objects over `⟨1⟩` that is closed under equivalences over the identity
(`IsRepleteClass p D`). The direct sums of objects of `D` have the two closure properties
(`IsRepleteClass.isSuboperad`), because the components of a direct sum are unique up to equivalence
and an inert morphism selects some of the components. The objects over `⟨1⟩` of the resulting
∞-operad are the objects of `D`. A property of the objects of the fiber over `⟨1⟩` that is closed
under isomorphisms gives such a class (`fiberClass`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ)
open HigherToposTheory (IsCocartesianEdge fullSubcategory mem_fullSubcategory_obj_zero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

/-! ### The criterion -/

/-- A property of the objects of `X` that is preserved along coCartesian lifts of inert morphisms
and that holds for a direct sum of objects with the property. -/
structure IsSuboperad (P : ObjectProperty X.HomotopyCategory) : Prop where
  /-- The property is preserved along coCartesian lifts of inert morphisms. -/
  of_isCocartesianLift {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f) {x y : X _⦋0⦌}
    {e : Edge x y} (he : IsCocartesianLift p e f) (hx : P (HomotopyCategory.mk x)) :
    P (HomotopyCategory.mk y)
  /-- A direct sum of objects with the property has the property. -/
  of_isDirectSum {N : FinitePointed.{u}} {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s : X _⦋0⦌}
    {e : ∀ i, Edge s (z i)} (he : IsDirectSum p z s e) (hz : ∀ i, P (HomotopyCategory.mk (z i))) :
    P (HomotopyCategory.mk s)

variable {p} {P : ObjectProperty X.HomotopyCategory}

private theorem IsSuboperad.exists_isCocartesianLift (hP : IsSuboperad p P) (h : HasInertLifts p)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (x : (fullSubcategory X P : SSet.{u}) _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x.val = ComposableArrows.mk₀ M) :
    ∃ (y : (fullSubcategory X P : SSet.{u}) _⦋0⦌) (e : Edge x y),
      IsCocartesianLift p (e.map (fullSubcategory X P).ι) f := by
  obtain ⟨y, d, hd⟩ := h M N f hf x.val hx
  have hy := (mem_fullSubcategory_obj_zero P _).2
    (hP.of_isCocartesianLift hf hd (prop_fullSubcategory x))
  obtain ⟨e, rfl⟩ := exists_fullSubcategory_edge (x := x) (y := ⟨y, hy⟩) d
  exact ⟨_, e, hd⟩

variable [X.Quasicategory]

/-- In a full subcategory with the closure properties, an edge is a coCartesian lift of an inert
morphism if and only if it is one in `X`. -/
theorem IsSuboperad.isCocartesianLift_iff (hP : IsSuboperad p P) (h : HasInertLifts p)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    {x y : (fullSubcategory X P : SSet.{u}) _⦋0⦌} {e : Edge x y} :
    IsCocartesianLift ((fullSubcategory X P).ι ≫ p) e f ↔
      IsCocartesianLift p (e.map (fullSubcategory X P).ι) f := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine and_congr_right fun he ↦ ?_
  obtain ⟨y', d, hd⟩ := hP.exists_isCocartesianLift h hf x he.source
  exact isCocartesianEdge_fullSubcategory_ι_comp_iff hd.2 (hd.1.trans he.symm)
    (prop_fullSubcategory y')

/-- If a property of the objects of an ∞-operad is preserved along coCartesian lifts of inert
morphisms and holds for direct sums of objects with the property, then the full subcategory on it is
an ∞-operad. -/
theorem IsInfinityOperad.fullSubcategory (h : IsInfinityOperad p) (hP : IsSuboperad p P) :
    IsInfinityOperad ((fullSubcategory X P).ι ≫ p) := by
  refine ⟨fun M N f hf x hx ↦ ?_, fun M N f x y hx hy z e he ↦ ?_, fun N z hz ↦ ?_⟩
  · obtain ⟨y, e, he⟩ := hP.exists_isCocartesianLift h.1 hf x hx
    exact ⟨y, e, (hP.isCocartesianLift_iff h.1 hf).2 he⟩
  · exact .of_map (HigherToposTheory.isIso_rightMappingSpaceMap_fullSubcategory_ι P)
      (fun i ↦ (he i).1)
      (h.2.1 M N f _ _ hx hy _ _ fun i ↦
        (hP.isCocartesianLift_iff h.1 (isInert_ρ N i)).1 (he i))
  · obtain ⟨y, d, hy, hd⟩ := h.2.2 N (fun i ↦ (z i).val) hz
    have hy' := (mem_fullSubcategory_obj_zero P _).2
      (hP.of_isDirectSum ⟨hy, hd⟩ fun i ↦ prop_fullSubcategory (z i))
    choose e he using fun i ↦ exists_fullSubcategory_edge (x := ⟨y, hy'⟩) (y := z i) (d i)
    exact ⟨_, e, hy, fun i ↦ (hP.isCocartesianLift_iff h.1 (isInert_ρ N i)).2 (he i ▸ hd i)⟩

/-- The inclusion of a full subcategory with the closure properties is a map of ∞-operads. -/
theorem IsSuboperad.isOperadMap_ι (hP : IsSuboperad p P) (h : HasInertLifts p) :
    IsOperadMap ((HigherToposTheory.fullSubcategory X P).ι ≫ p) p
      (HigherToposTheory.fullSubcategory X P).ι := by
  refine ⟨rfl, fun e he ↦ ?_⟩
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let e' := Edge.mk e rfl rfl
  obtain ⟨M, N, f, hf, hc⟩ := (isInertEdge_iff (e := e')).1 he
  rw [SSet.yonedaEquiv_symm_comp]
  exact (isInertEdge_iff (e := e'.map (HigherToposTheory.fullSubcategory X P).ι)).2
    ⟨M, N, f, hf, (hP.isCocartesianLift_iff h hf).1 hc⟩

/-! ### Direct sums of objects of a class -/

variable (p) (D : X _⦋0⦌ → Prop)

/-- A class of objects over `⟨1⟩` that is closed under equivalences over the identity. -/
structure IsRepleteClass : Prop where
  /-- The objects of the class lie over `⟨1⟩`. -/
  over {x : X _⦋0⦌} (hx : D x) : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)
  /-- The class is closed under equivalences over the identity. -/
  of_invStruct {x y : X _⦋0⦌} {k : Edge x y} (hk : EdgeOver p k (𝟙 (FinitePointed.obj 1)))
    (h : Nonempty k.InvStruct) (hx : D x) : D y

/-- The property of being a direct sum of objects of the class `D`. -/
def directSums : ObjectProperty X.HomotopyCategory := fun x ↦
  ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
    (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), IsDirectSum p z _ e ∧ ∀ i, D (z i)

variable {p D}

namespace IsRepleteClass

/-- The components of a direct sum of objects of the class are objects of the class, for every
choice of the components. -/
theorem directSums_iff (hD : IsRepleteClass p D) {N : FinitePointed.{u}}
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s : X _⦋0⦌} {e : ∀ i, Edge s (z i)}
    (he : IsDirectSum p z s e) : directSums p D (HomotopyCategory.mk s) ↔ ∀ i, D (z i) := by
  refine ⟨fun ⟨N', z', e', he', h⟩ i ↦ ?_, fun h ↦ ⟨N, z, e, he, h⟩⟩
  obtain rfl : N' = N := nerveEquiv.symm.injective (he'.1.symm.trans he.1)
  obtain ⟨k, hk, hk', -⟩ := he'.exists_invStruct_component he i
  exact hD.of_invStruct hk' hk (h i)

/-- An object over `⟨1⟩` is a direct sum of objects of the class if and only if it belongs to the
class. -/
theorem directSums_iff_of_one (hD : IsRepleteClass p D) {x : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    directSums p D (HomotopyCategory.mk x) ↔ D x := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : IsIso (HomotopyCategory.homMk (Edge.id x)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨Edge.InvStruct.invStructId x⟩
  have h (i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
      ρ (FinitePointed.obj.{u} 1) i = 𝟙 _ := by
    refine Pointed.Hom.ext (funext fun y ↦ Option.ext fun j ↦ ?_)
    have h := FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj.{u} 1)) i j y
    obtain rfl : j = i := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    rwa [Category.id_comp] at h
  refine (hD.directSums_iff (z := fun _ ↦ x) (e := fun _ ↦ Edge.id x) ⟨hx, fun i ↦ ?_⟩).trans
    ⟨fun h ↦ h ⟨0⟩, fun h _ ↦ h⟩
  exact ⟨h i ▸ EdgeOver.id hx, isCocartesianEdge_of_isIso_homMk p _⟩

/-- The direct sums of objects of a class that is closed under equivalences over the identity have
the closure properties. -/
theorem isSuboperad (hD : IsRepleteClass p D) (h : HasInertLifts p) :
    IsSuboperad p (directSums p D) where
  of_isCocartesianLift {M N f} hf {x y e} he hx := by
    have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
    obtain ⟨z, c, -, hc⟩ := h.exists_isDirectSum he.1.target
    refine (hD.directSums_iff hc).2 fun i ↦ ?_
    -- The component `z i` of `y` is also a component of `x`.
    obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct e (c i)
    obtain ⟨j, hj⟩ := exists_comp_ρ_eq hf i
    have hd : IsCocartesianLift p d (ρ M j) :=
      ⟨hj ▸ he.1.comp τ (hc.2 i).1, (isCocartesianEdge_iff_of_compStruct τ he.2).1 (hc.2 i).2⟩
    obtain ⟨w, b, -, hb⟩ := h.exists_isDirectSum he.1.source
    obtain ⟨k, hk, -, hk'⟩ := (hb.2 j).exists_invStruct hd
    exact hD.of_invStruct hk' hk ((hD.directSums_iff hb).1 hx j)
  of_isDirectSum {N z s e} he hz :=
    (hD.directSums_iff he).2 fun i ↦ (hD.directSums_iff_of_one (he.2 i).1.target).1 (hz i)

/-- The full subcategory of an ∞-operad on the direct sums of objects of a class that is closed
under equivalences over the identity is an ∞-operad. -/
theorem isInfinityOperad (hD : IsRepleteClass p D) (h : IsInfinityOperad p) :
    IsInfinityOperad ((fullSubcategory X (directSums p D)).ι ≫ p) :=
  h.fullSubcategory (hD.isSuboperad h.1)

end IsRepleteClass

/-! ### Classes given by a property of objects of the underlying category -/

/-- The objects of `X` over `⟨1⟩` that have the property `P` as objects of the fiber. -/
def fiberClass (P : ObjectProperty (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory)
    (x : X _⦋0⦌) : Prop :=
  ∃ c : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌,
    (nerveFiberι p (FinitePointed.obj 1)).app (op ⦋0⦌) c = x ∧ P (HomotopyCategory.mk c)

omit [X.Quasicategory] in
/-- An object of the fiber over `⟨1⟩` belongs to the class of `P` if and only if it has `P`. -/
theorem fiberClass_iff {P : ObjectProperty (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory}
    (c : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌) :
    fiberClass P ((nerveFiberι p (FinitePointed.obj 1)).app (op ⦋0⦌) c) ↔
      P (HomotopyCategory.mk c) :=
  ⟨fun ⟨_, h, hc⟩ ↦ nerveFiber_vertex_ext h ▸ hc, fun h ↦ ⟨c, rfl, h⟩⟩

/-- A property of the objects of the fiber over `⟨1⟩` that is closed under isomorphisms gives a
class that is closed under equivalences over the identity. -/
theorem isRepleteClass_fiberClass
    (P : ObjectProperty (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory)
    [P.IsClosedUnderIsomorphisms] : IsRepleteClass p (fiberClass P) where
  over := fun ⟨c, h, _⟩ ↦ h ▸ nerveFiber_over c
  of_invStruct := by
    rintro x y k hk h ⟨c, rfl, hc⟩
    have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
    obtain ⟨c', rfl⟩ := exists_nerveFiber_vertex hk.target
    obtain ⟨l, hl⟩ := exists_nerveFiber_edge k hk
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 h
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2
      (nonempty_invStruct_of_nerveFiber_edge l (hl ▸ isCocartesianEdge_of_isIso_homMk p k))
    exact ⟨c', rfl, P.prop_of_iso (asIso (HomotopyCategory.homMk l)) hc⟩

end HigherAlgebra.Operad
