module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.FullSubcategory
import HigherAlgebra.DGCategory.Nerve.ModelMaps

/-!
# Additive functors and the nerve of chain complexes

An additive functor `F` from `A` to `B` acts on the families of the differential graded category of
chain complexes, by its action in each degree. This action commutes with the action of monotone
maps. If `F` is faithful, then it preserves and reflects coherent families.

We apply this to the inclusion of a full subcategory of `A` on a property `P`. The complexes in this
subcategory are the complexes in `A` whose terms have the property `P`. We prove that their
differential graded nerve is a full subcategory of the nerve of the complexes in `A`.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe v₁ v₂ v u₁ u₂ u

namespace HigherAlgebra

open MappingComplex DGCategory DGNerve

section Functor

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] (F : A ⥤ B) [F.Additive] {n : ℕ}

/-- The action of an additive functor on families of chain complexes. -/
def mapComplexFamily (x : (chainComplexDGCategory A).Family n) :
    (chainComplexDGCategory B).Family n :=
  ⟨fun i => (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (x.1 i),
    fun I {a b} {m} h => (fun k => F.map ((x.2 I h : Family (x.1 a) (x.1 b) m) k) : Family _ _ m)⟩

private theorem map_XIsoOfEq (K : ChainComplex A ℤ) {i j : ℤ} (h : i = j) :
    F.map (K.XIsoOfEq h).hom =
      (((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K).XIsoOfEq h).hom := by
  subst h; simp

private theorem map_differential {M N : ChainComplex A ℤ} {p q : ℤ} (h : q + 1 = p)
    (f : Family M N p) (k : ℤ) : F.map (differential h f k) =
      differential (M := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj M)
        (N := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj N) h
        (fun k => F.map (f k)) k := by
  change F.map (f k ≫ _ - p.negOnePow • _ ≫ f _ ≫ _) = F.map (f k) ≫ _ - p.negOnePow • _
  rw [F.map_sub, F.map_comp, Units.smul_def, F.map_zsmul, F.map_comp, F.map_comp, map_XIsoOfEq]
  rfl

private theorem map_compose {M N K : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r)
    (g : Family N K p) (f : Family M N q) (k : ℤ) : F.map (compose h g f k) =
      compose (M := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj M)
        (N := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj N)
        (P := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) h
        (fun k => F.map (g k)) (fun k => F.map (f k)) k := by
  change F.map (f k ≫ g _ ≫ _) = F.map (f k) ≫ F.map (g _) ≫ _
  rw [F.map_comp, F.map_comp, map_XIsoOfEq]

/-- A faithful additive functor preserves and reflects coherent families. -/
theorem isCoherent_mapComplexFamily_iff [F.Faithful] (x : (chainComplexDGCategory A).Family n) :
    (chainComplexDGCategory B).IsCoherent (mapComplexFamily F x) ↔
      (chainComplexDGCategory A).IsCoherent x := by
  rw [isCoherent_chainComplexDGCategory_iff, isCoherent_chainComplexDGCategory_iff]
  refine forall₅_congr fun I a b m h => forall_congr' fun k => ?_
  refine Iff.trans (Eq.congr (map_differential F _ _ k).symm ?_) F.map_injective.eq_iff
  rw [F.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [F.map_zsmul, F.map_sub]
  exact congrArg _ (congrArg _ (map_compose F _ _ _ k).symm)

/-- The action of additive functors on families commutes with the action of monotone maps. -/
theorem pullback_mapComplexFamily {m : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (x : (chainComplexDGCategory A).Family n) :
    (chainComplexDGCategory B).pullback α (mapComplexFamily F x) =
      mapComplexFamily F ((chainComplexDGCategory A).pullback α x) := by
  classical
  rw [pullback_chainComplexDGCategory, pullback_chainComplexDGCategory]
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h k
  by_cases h₁ : Set.InjOn α J
  · exact (congrFun (dite_eq_left h₁) k).trans
      (congrArg F.map (congrFun (dite_eq_left h₁) k)).symm
  · refine (congrFun (dite_eq_right h₁) k).trans (Eq.trans ?_
      (congrArg F.map (congrFun (dite_eq_right h₁) k)).symm)
    by_cases h₂ : #J = 2 ∧ α a = α b
    · exact (congrFun (dite_eq_left h₂) k).trans ((eqToHom_map F _).symm.trans
        (congrArg F.map (congrFun (dite_eq_left h₂) k)).symm)
    · exact (congrFun (dite_eq_right h₂) k).trans ((F.map_zero _ _).symm.trans
        (congrArg F.map (congrFun (dite_eq_right h₂) k)).symm)

end Functor

section FullSubcategory

variable {A : Type u} [Category.{v} A] [Preadditive A] {P : ObjectProperty A}

/-- The inclusion of the complexes over a full subcategory is injective on objects. -/
theorem mapHomologicalComplex_ι_obj_injective :
    Function.Injective (P.ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj := by
  rintro ⟨X, d, _, _⟩ ⟨X', d', _, _⟩ h
  obtain rfl : X = X' := funext fun i => ObjectProperty.FullSubcategory.ext
    (congrArg (fun K : ChainComplex A ℤ => K.X i) h)
  obtain rfl : d = d' := funext₂ fun i j => ObjectProperty.hom_ext _
    (congrFun₂ (eq_of_heq (HomologicalComplex.mk.inj h).2) i j)
  rfl

variable {Q : ObjectProperty (ChainComplex P.FullSubcategory ℤ)}
  {Q' : ObjectProperty (ChainComplex A ℤ)}

/-- Let `Q` be a property of the complexes over the full subcategory of `A` on `P`, and `Q'` a
property of the complexes in `A` that follows from `Q`. The nerve of the complexes with the property
`Q` is a simplicial subset of the nerve of the complexes with the property `Q'`. The inclusion keeps
the complexes and the families of maps. Its image consists of the simplices whose vertices are
complexes with terms in `P` and with the property `Q`. -/
theorem exists_mono_nerve_of_fullSubcategory
    (hQ : ∀ K, Q K → Q' ((P.ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj K))
    (N : (fullChainComplexDGCategory Q).NerveModel)
    (M : (fullChainComplexDGCategory Q').NerveModel) :
    ∃ j : N.toSSet ⟶ M.toSSet, Mono j ∧
      (∀ (n : ℕ) (s : N.toSSet _⦋n⦌), (M.equiv n (j.app (.op ⦋n⦌) s)).1 =
        ⟨fun i => ⟨_, hQ _ ((N.equiv n s).1.1 i).property⟩,
          (mapComplexFamily P.ι (ofInduced (N.equiv n s).1)).2⟩) ∧
      ∀ (n : ℕ) (t : M.toSSet _⦋n⦌), (∃ s, j.app (.op ⦋n⦌) s = t) ↔
        ∀ i, ∃ h : ∀ k, P (((M.equiv n t).1.1 i).obj.X k),
          Q (((M.equiv n t).1.1 i).obj.liftObjectProperty P h) := by
  let D := fullChainComplexDGCategory Q
  let E := fullChainComplexDGCategory Q'
  let T {n : ℕ} (x : D.Family n) : E.Family n :=
    ⟨fun i => ⟨_, hQ _ (x.1 i).property⟩, (mapComplexFamily P.ι (ofInduced x)).2⟩
  have hT {n : ℕ} (x : D.Family n) : E.IsCoherent (T x) ↔ D.IsCoherent x :=
    isCoherent_mapComplexFamily_iff P.ι (ofInduced x)
  have T_injective (n : ℕ) : Function.Injective (T (n := n)) := by
    rintro ⟨X, f⟩ ⟨Y, g⟩ h
    obtain rfl : X = Y := funext fun i => fullSubcategory_obj_injective Q
      (mapHomologicalComplex_ι_obj_injective
        (congrArg (fun z : E.Family n => (z.1 i).obj) h))
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext I a b m s k
    exact ObjectProperty.hom_ext _ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
      (eq_of_heq (Sigma.mk.inj h).2) I) a) b) m) s) k)
  obtain ⟨j, hj, -⟩ := M.existsUnique_hom (K := N.toSSet)
    (fun n s => ⟨T (N.equiv n s).1, (hT _).2 (N.equiv n s).2⟩) fun m n α s =>
      ofInduced_injective (fullSubcategory_obj_injective Q')
        ((congrArg (fun x => mapComplexFamily P.ι (ofInduced x)) (N.equiv_map m n α s)).trans
          (pullback_mapComplexFamily P.ι α.toOrderHom (ofInduced (N.equiv n s).1)).symm)
  have hj' (n : ℕ) (s : N.toSSet _⦋n⦌) := congrArg Subtype.val (hj n s)
  refine ⟨j, ?_, hj', fun n t => ⟨?_, fun h => ?_⟩⟩
  · rw [NatTrans.mono_iff_mono_app]
    rintro ⟨⟨n⟩⟩
    refine (mono_iff_injective _).2 fun s s' h => (N.equiv n).injective (Subtype.ext ?_)
    exact T_injective n
      ((hj' n s).symm.trans ((congrArg (fun z => (M.equiv n z).1) h).trans (hj' n s')))
  · rintro ⟨s, rfl⟩ i
    rw [hj']
    exact ⟨fun k => (((N.equiv n s).1.1 i).obj.X k).property, ((N.equiv n s).1.1 i).property⟩
  · choose h₁ h₂ using h
    let x : D.Family n := ⟨fun i => ⟨_, h₂ i⟩, fun I {_ _ _} h k =>
      ObjectProperty.homMk ((M.equiv n t).1.2 I h k)⟩
    refine ⟨(N.equiv n).symm ⟨x, (hT x).1 (M.equiv n t).2⟩, (M.equiv n).injective
      (Subtype.ext ((hj' n _).trans ?_))⟩
    exact congrArg (fun y => T y.1) (Equiv.apply_symm_apply (N.equiv n) _)

end FullSubcategory

end HigherAlgebra
