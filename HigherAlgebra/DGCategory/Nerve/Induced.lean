module

public import HigherAlgebra.DGCategory.Nerve.LowSimplices
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherAlgebra.DGCategory.Nerve.ModelMaps

/-!
# The nerve of a full differential graded subcategory

Let `f` be a map from a type `C'` to the objects of a differential graded category `D`. The induced
differential graded category `D.induced f` has the objects `C'` and the morphisms of `D`. If `f` is
injective, then this is a full differential graded subcategory of `D`.

A family of `D.induced f` is a family of `D` with chosen preimages of the objects. Coherence and the
action of monotone maps are the same in both categories. So the nerve of `D.induced f` is the full
subcategory of the nerve of `D` on the vertices in the image of `f`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C C' : Type w} (D : DGCategory.{w, v} k C) (f : C' → C)

/-- The differential graded category with objects `C'` and the morphisms of `D` between their
images. -/
def induced : DGCategory.{w, v} k C' where
  Map X Y := D.Map (f X) (f Y)
  comp h := D.comp h
  one X := D.one (f X)
  leibniz h := D.leibniz h
  comp_one g := D.comp_one g
  one_comp g := D.one_comp g
  assoc hrq hqp ha hb := D.assoc hrq hqp ha hb

variable {D f} {n : ℕ}

/-- The family of `D` that is given by a family of `D.induced f`. -/
def ofInduced (x : (D.induced f).Family n) : D.Family n :=
  ⟨fun i => f (x.1 i), fun I {_ _ _} h => x.2 I h⟩

/-- Coherence is the same in `D.induced f` and in `D`. -/
theorem isCoherent_ofInduced_iff (x : (D.induced f).Family n) :
    D.IsCoherent (ofInduced x) ↔ (D.induced f).IsCoherent x :=
  Iff.rfl

/-- The action of monotone maps is the same in `D.induced f` and in `D`. -/
theorem ofInduced_pullback {m : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (x : (D.induced f).Family n) :
    ofInduced ((D.induced f).pullback α x) = D.pullback α (ofInduced x) :=
  rfl

/-- If `f` is injective, then a family of `D.induced f` is determined by its family of `D`. -/
theorem ofInduced_injective (hf : Function.Injective f) :
    Function.Injective (ofInduced : (D.induced f).Family n → D.Family n) := by
  rintro ⟨X, a⟩ ⟨Y, b⟩ h
  obtain rfl : X = Y := funext fun i => hf (congrFun (congrArg Sigma.fst h) i)
  exact Sigma.ext rfl (heq_of_eq (eq_of_heq (Sigma.mk.inj h).2))

/-- A family of `D` comes from `D.induced f` exactly when its objects are in the image of `f`. -/
theorem exists_ofInduced_eq_iff (y : D.Family n) :
    (∃ x : (D.induced f).Family n, ofInduced x = y) ↔ ∀ i, y.1 i ∈ Set.range f := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ i
    exact ⟨x.1 i, rfl⟩
  · obtain ⟨Y, b⟩ := y
    choose X hX using h
    obtain rfl : (fun i => f (X i)) = Y := funext hX
    exact ⟨⟨X, fun I {_ _ _} h => b I h⟩, rfl⟩

namespace NerveModel

/-- The objects of the family of a simplex are the objects of its vertices. -/
theorem vertex_map_const (M : D.NerveModel) (t : M.toSSet _⦋n⦌) (i : Fin (n + 1)) :
    M.vertex (M.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t) = (M.equiv n t).1.1 i :=
  congrArg (fun x => x.1 0) (M.equiv_map 0 n (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) t)

/-- The property of a vertex that its object is in the image of `f`. -/
def inRange (M : D.NerveModel) (f : C' → C) : ObjectProperty M.toSSet.HomotopyCategory :=
  fun X => M.vertex (SSet.HomotopyCategory.objEquiv X) ∈ Set.range f

/-- Let `f` be injective. The nerve of `D.induced f` is a simplicial subset of the nerve of `D`. It
consists of the simplices whose objects are in the image of `f`. -/
theorem exists_mono_of_injective (M : D.NerveModel) (N : (D.induced f).NerveModel)
    (hf : Function.Injective f) :
    ∃ j : N.toSSet ⟶ M.toSSet, Mono j ∧
      (∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
        (M.equiv n (j.app (.op ⦋n⦌) s)).1 = ofInduced (N.equiv n s).1) ∧
      ∀ (n : ℕ) (t : M.toSSet _⦋n⦌),
        (∃ s, j.app (.op ⦋n⦌) s = t) ↔ ∀ i, (M.equiv n t).1.1 i ∈ Set.range f := by
  obtain ⟨j, hj, -⟩ := M.existsUnique_hom (K := N.toSSet)
    (fun n s => ⟨ofInduced (N.equiv n s).1, (N.equiv n s).2⟩)
    fun m n α s => congrArg ofInduced (N.equiv_map m n α s)
  have hj' (n : ℕ) (s : N.toSSet _⦋n⦌) := congrArg Subtype.val (hj n s)
  refine ⟨j, ?_, hj', fun n t => ?_⟩
  · rw [NatTrans.mono_iff_mono_app]
    rintro ⟨⟨n⟩⟩
    refine (mono_iff_injective _).2 fun s s' h => (N.equiv n).injective (Subtype.ext ?_)
    exact ofInduced_injective hf
      ((hj' n s).symm.trans ((congrArg (fun z => (M.equiv n z).1) h).trans (hj' n s')))
  · rw [← exists_ofInduced_eq_iff]
    refine ⟨fun ⟨s, h⟩ => ⟨(N.equiv n s).1, (hj' n s).symm.trans (h ▸ rfl)⟩, fun ⟨x, hx⟩ => ?_⟩
    refine ⟨(N.equiv n).symm ⟨x, (hx ▸ (M.equiv n t).2 : D.IsCoherent (ofInduced x))⟩,
      (M.equiv n).injective (Subtype.ext ((hj' n _).trans (Eq.trans ?_ hx)))⟩
    exact congrArg (fun y => ofInduced y.1) (Equiv.apply_symm_apply (N.equiv n) _)

/-- Let `f` be injective. The nerve of `D.induced f` is isomorphic to the full subcategory of the
nerve of `D` on the vertices whose objects are in the image of `f`. -/
theorem nonempty_iso_fullSubcategory (M : D.NerveModel) (N : (D.induced f).NerveModel)
    (hf : Function.Injective f) :
    Nonempty (N.toSSet ≅
      (HigherToposTheory.fullSubcategory M.toSSet (M.inRange f) : SSet.{max w v})) := by
  obtain ⟨j, hj, -, h⟩ := M.exists_mono_of_injective N hf
  have e : SSet.Subcomplex.range j = HigherToposTheory.fullSubcategory M.toSSet (M.inRange f) := by
    ext ⟨⟨n⟩⟩ t
    refine (h n t).trans ⟨fun H v => ?_, fun H i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
      exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mpr (H i)
    · exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mp
        (H (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  rw [← e]
  exact ⟨asIso (SSet.Subcomplex.toRange j)⟩

end NerveModel

end HigherAlgebra.DGCategory
