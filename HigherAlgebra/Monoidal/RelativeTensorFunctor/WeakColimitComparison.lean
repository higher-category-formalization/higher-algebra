module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsConverse
public import HigherAlgebra.RelativeSlices.UndercategoryAlong
import HigherAlgebra.Operad.ActiveFiberComparison

/-!
# Weak operadic colimits and undercategories along a map

A weak operadic colimit cone is defined by a comparison map of undercategories over the objects of
degree one. We show that this condition does not depend on the model of the objects of degree one:
each map which has the same factorizations gives an equivalent condition. The proof describes both
conditions by the same extension problem for joins.
-/

public section

open CategoryTheory HigherAlgebra.Monoidal.RelativeTensorFunctor Limits Opposite SSet
open HigherToposTheory (simplicialJoin simplicialJoinInl trivialKanFibrations)
open HigherAlgebra.RelativeSlices
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

variable {A B J J' K L X Y : SSet.{u}}

/-- The extension problem for joins depends only on the maps which factor through `g`. -/
theorem ExtendsJoins.congr {g : J ⟶ X} {g' : J' ⟶ X}
    (h : ∀ c : B ⟶ J', ∃ c' : B ⟶ J, c' ≫ g = c ≫ g') {q : X ⟶ Y} {i : A ⟶ B} {k : K ⟶ L}
    {p : L ⟶ X} (hg : ExtendsJoins g q i k p) : ExtendsJoins g' q i k p := by
  intro c s t w hs ht
  obtain ⟨c', hc⟩ := h c
  exact hg c' s t w hs (ht.trans hc.symm)

/-- The comparison map of undercategories along `g`, in the form which uses the relative
undercategory over `X`. -/
theorem trivialKanFibrations_restrictedUnder_iff (g : J ⟶ X) (q : X ⟶ Y) (k : K ⟶ L) (p : L ⟶ X) :
    trivialKanFibrations (restrictedUnder k p q g) ↔
      ∀ n : ℕ, ExtendsJoins g q (SSet.boundary.{u} n).ι k p := by
  have hq : (g ≫ q) ≫ 𝟙 Y = g ≫ q := Category.comp_id _
  exact (Operad.ActiveFiberComparison.trivialKanFibrations_targets_iff _ hq k p).symm.trans
    (trivialKanFibrations_underAlongComparison_iff hq k p rfl rfl (Category.assoc _ _ _) rfl)

end HigherAlgebra.RelativeSlices

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

private theorem eq_of_isActive {M N : FinitePointed.{u}} (hM : M = FinitePointed.obj 1)
    (hN : N = FinitePointed.obj 1) {f g : M ⟶ N} (hf : isActive f) (hg : isActive g) : f = g := by
  subst hM hN
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · exact f.map_point.trans g.map_point.symm
  · obtain ⟨y, hy⟩ := hf x
    obtain ⟨z, hz⟩ := hg x
    exact hy.trans ((congrArg some (Subsingleton.elim y z)).trans hz.symm)

/-- A map into the active part whose vertices lie over the one-point set lies over the one-point
set. -/
theorem comp_eq_const_of_vertices {X T : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (t : T ⟶ (activeSubcomplex p : SSet.{u}))
    (ht : ∀ x : T _⦋0⦌, p.app (op ⦋0⦌) (t.app (op ⦋0⦌) x).1 =
      ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    t ≫ (activeSubcomplex p).ι ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
  ext m x
  let φ := t ≫ (activeSubcomplex p).ι ≫ p
  let s : ComposableArrows FinitePointed.{u} m.unop.len := φ.app m x
  have hobj (i : Fin (m.unop.len + 1)) : s.obj i = FinitePointed.obj 1 :=
    congrArg (fun z : ComposableArrows FinitePointed.{u} 0 ↦ z.obj 0)
      ((ConcreteCategory.congr_hom
        (φ.naturality (SimplexCategory.const ⦋0⦌ m.unop i).op) x).symm.trans (ht _))
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  have hact : isActive (s.map' i (i + 1)) := by
    obtain ⟨M, N, f, hf, ha⟩ := (t.app m x).2 (SimplexCategory.mkOfSucc ⟨i, hi⟩)
    have h : isActive ((FinitePointed.nerve.map (SimplexCategory.mkOfSucc ⟨i, hi⟩).op s :
        ComposableArrows FinitePointed.{u} 1).map' 0 1) := by
      have h' := (ConcreteCategory.congr_hom
        (p.naturality (SimplexCategory.mkOfSucc ⟨i, hi⟩).op) (t.app m x).1).symm.trans hf
      exact (congrArg (fun z : ComposableArrows FinitePointed.{u} 1 ↦ isActive (z.map' 0 1))
        h').mpr ha
    exact h
  refine eq_of_isActive (hobj _) (hobj _) hact ?_
  have hid {M N : FinitePointed.{u}} (h : M = FinitePointed.obj 1) (h' : N = FinitePointed.obj 1) :
      isActive (eqToHom h ≫ 𝟙 _ ≫ eqToHom h'.symm) := by
    subst h h'
    exact fun j ↦ ⟨j, rfl⟩
  exact hid (hobj _) (hobj _)

/-- A weak operadic colimit cone in terms of the undercategories along a map `g`. The map `g` is any
map to the active part which has the same factorizations as the inclusion of the objects of degree
one. The equations allow every form of the active parts and of the restricted diagrams. -/
theorem trivialKanFibrations_underAlongComparison_iff_isWeakOperadicColimit {C O J J' K : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} {A : C.Subcomplex} {B : O.Subcomplex}
    (hA : A = activeSubcomplex (q ≫ r)) (hB : B = activeSubcomplex r)
    {qA : (A : SSet.{u}) ⟶ (B : SSet.{u})} (hqA : qA ≫ B.ι = A.ι ≫ q)
    {g : J ⟶ (A : SSet.{u})} {g' : J' ⟶ (B : SSet.{u})} {qJ : J ⟶ J'} (hq : qJ ≫ g' = g ≫ qA)
    (hg : ∀ {T : SSet.{u}} (t : T ⟶ (A : SSet.{u})), (∃ c, c ≫ g = t) ↔
      t ≫ A.ι ≫ q ≫ r = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}))
    {c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (hc : c' ≫ (activeSubcomplex (q ≫ r)).ι = c ≫ A.ι)
    {p₀ : K ⟶ (A : SSet.{u})} (hp₀ : simplicialJoinInl K Δ[0] ≫ c = p₀)
    {y : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})} (hy : c ≫ qA = y)
    {s : K ⟶ (B : SSet.{u})} (hs : p₀ ≫ qA = s) (hs' : simplicialJoinInl K Δ[0] ≫ y = s) :
    trivialKanFibrations (underAlongComparison hq (simplicialJoinInl K Δ[0]) c hp₀ hy hs hs') ↔
      isWeakOperadicColimit r q c' := by
  subst hA hB
  obtain rfl := (cancel_mono _).1 hc
  obtain rfl : qA = activeMap q rfl := (cancel_mono (activeSubcomplex r).ι).1 hqA
  refine (trivialKanFibrations_underAlongComparison_iff hq _ _ hp₀ hy hs hs').trans
    (Iff.trans ?_ ((trivialKanFibrations_restrictedUnder_iff _ _ _ _).symm.trans
      (isWeakOperadicColimit_iff_restrictedUnder _).symm))
  have hf {T : SSet.{u}} (t : T ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) :
      (∃ c, c ≫ (fiberOneSubcomplex (q ≫ r)).ι = t) ↔
        t ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r =
          SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
    constructor
    · rintro ⟨c, rfl⟩
      refine comp_eq_const_of_vertices _ fun x ↦ ?_
      have h := (c.app _ x).2 (𝟙 _)
      rwa [op_id, CategoryTheory.Functor.map_id] at h
    · intro h
      refine ⟨Subcomplex.lift t ?_, Subcomplex.lift_ι _ _⟩
      rintro m _ ⟨x, rfl⟩ v
      have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (T.map v.op x)
      have h'' := ConcreteCategory.congr_hom (t.naturality v.op) x
      exact (congrArg (fun z ↦ (q ≫ r).app _ ((activeSubcomplex (q ≫ r)).ι.app _ z))
        h'').symm.trans h'
  refine forall_congr' fun n ↦ ⟨ExtendsJoins.congr fun c ↦ ?_, ExtendsJoins.congr fun c ↦ ?_⟩
  · exact (hg _).2 ((hf _).1 ⟨c, rfl⟩)
  · exact (hf _).2 ((hg _).1 ⟨c, rfl⟩)

end HigherAlgebra.Monoidal.RelativeTensorFunctor
