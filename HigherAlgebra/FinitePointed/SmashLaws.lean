module

public import HigherAlgebra.FinitePointed.Smash
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Strict associativity and units of the lexicographic smash

The two ways to number a triple of ordinary elements agree after transporting along
associativity of multiplication. The same is true for the unit on either side. These
identities give equalities of functors, including their action on maps that send
ordinary elements to the basepoint.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- The arities and the action on ordinary pairs determine the smash functor. -/
theorem smashFunctor_eq (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = obj (M.arity * N.arity))
    (ha : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (smashPair (i, j))) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map fun b ↦ smashPair (a, b))) :
    F = smashFunctor := by
  symm
  refine CategoryTheory.Functor.ext (fun X ↦ (h X.1 X.2).symm) ?_
  rintro ⟨M, N⟩ ⟨M', N'⟩ ⟨f, g⟩
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  | some k =>
    obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective k
    exact (smashFunctor_map_pair f g i j).trans (ha f g i j).symm

private theorem transport_index {A B : FinitePointed.{u}} (h : A = B)
    (i : ULift.{u} (Fin A.arity)) (j : ULift.{u} (Fin B.arity)) (e : i.down.val = j.down.val) :
    (eqToHom h).toFun (some i) = some j := by
  subst B
  rw [show i = j from ULift.ext (Fin.ext e)]
  rfl

private theorem functor_eq {C : Type u} [SmallCategory C] {F G : C ⥤ FinitePointed.{u}}
    (h : ∀ x, F.obj x = G.obj x)
    (ha : ∀ {x y} (f : x ⟶ y) (i : ULift.{u} (Fin (F.obj x).arity)),
      (eqToHom (h y)).toFun ((F.map f).toFun (some i)) =
        (G.map f).toFun ((eqToHom (h x)).toFun (some i))) : F = G := by
  refine CategoryTheory.Functor.ext h (fun x y f ↦ ?_)
  apply (cancel_mono (eqToHom (h y))).1
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  | some i => exact ha f i

private theorem assoc_index {l m n : ℕ} (i : ULift.{u} (Fin l)) (j : ULift.{u} (Fin m))
    (k : ULift.{u} (Fin n)) :
    (eqToHom (congrArg obj.{u} (Nat.mul_assoc l m n))).toFun
      (some (smashPair (smashPair (i, j), k))) = some (smashPair (i, smashPair (j, k))) := by
  apply transport_index
  change k.down.val + n * (j.down.val + m * i.down.val) =
    k.down.val + n * j.down.val + m * n * i.down.val
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm n m]

private theorem assoc :
    smashFunctor.{u}.prod (𝟭 _) ⋙ smashFunctor =
      prod.associator _ _ _ ⋙ (𝟭 _).prod smashFunctor ⋙ smashFunctor := by
  refine functor_eq (F := smashFunctor.prod (𝟭 _) ⋙ smashFunctor)
    (G := prod.associator _ _ _ ⋙ (𝟭 _).prod smashFunctor ⋙ smashFunctor)
    (fun _ ↦ congrArg obj (Nat.mul_assoc _ _ _)) ?_
  rintro ⟨⟨L, M⟩, N⟩ ⟨⟨L', M'⟩, N'⟩ ⟨⟨f, g⟩, h⟩ z
  obtain ⟨⟨ij, k⟩, rfl⟩ := smashPair.surjective z
  obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective ij
  change (eqToHom (congrArg obj.{u} (Nat.mul_assoc L'.arity M'.arity N'.arity))).toFun
    ((smashFunctor.map (CategoryTheory.Prod.mkHom
      (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) h)).toFun
        (some (smashPair (smashPair (i, j), k)))) =
    (smashFunctor.map (CategoryTheory.Prod.mkHom f
      (smashFunctor.map (CategoryTheory.Prod.mkHom g h)))).toFun
      ((eqToHom (congrArg obj.{u} (Nat.mul_assoc L.arity M.arity N.arity))).toFun
        (some (smashPair (smashPair (i, j), k))))
  rw [assoc_index]
  erw [smashFunctor_map_pair _ h (smashPair (i, j)) k,
    smashFunctor_map_pair f g i j, smashFunctor_map_pair f _ i (smashPair (j, k)),
    smashFunctor_map_pair g h j k]
  cases f.toFun (some i) <;> cases g.toFun (some j) <;> cases h.toFun (some k)
  all_goals first | exact Pointed.Hom.map_point _ | exact assoc_index _ _ _

private theorem left_index {m : ℕ} (i : ULift.{u} (Fin 1)) (j : ULift.{u} (Fin m)) :
    (eqToHom (congrArg obj.{u} (Nat.one_mul m))).toFun (some (smashPair (i, j))) = some j := by
  apply transport_index
  change j.down.val + m * i.down.val = j.down.val
  rw [Subsingleton.elim i.down 0, Fin.val_zero, Nat.mul_zero, Nat.add_zero]

private theorem right_index {m : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin 1)) :
    (eqToHom (congrArg obj.{u} (Nat.mul_one m))).toFun (some (smashPair (i, j))) = some i := by
  apply transport_index
  change j.down.val + 1 * i.down.val = i.down.val
  rw [Subsingleton.elim j.down 0, Fin.val_zero, Nat.zero_add, Nat.one_mul]

/-- With ⟨1⟩ as unit, the canonical smash is strictly associative and unital.
Rebracketing is only on the domain of the ternary functor. -/
theorem smashFunctor_strict :
    let unit := (Functor.const FinitePointed.{u}).obj (obj.{u} 1)
    smashFunctor.{u}.prod (𝟭 _) ⋙ smashFunctor =
      prod.associator _ _ _ ⋙ (𝟭 _).prod smashFunctor ⋙ smashFunctor ∧
    unit.prod' (𝟭 _) ⋙ smashFunctor = 𝟭 _ ∧ (𝟭 _).prod' unit ⋙ smashFunctor = 𝟭 _ := by
  intro unit
  refine ⟨assoc, ?_, ?_⟩
  · refine functor_eq (F := unit.prod' (𝟭 _) ⋙ smashFunctor) (G := 𝟭 _)
      (fun _ ↦ congrArg obj (Nat.one_mul _)) ?_
    intro M N f x
    obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective x
    change (eqToHom (congrArg obj.{u} (Nat.one_mul N.arity))).toFun
      ((smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (obj.{u} 1)) f)).toFun
        (some (smashPair (i, j)))) =
      f.toFun ((eqToHom (congrArg obj.{u} (Nat.one_mul M.arity))).toFun (some (smashPair (i, j))))
    erw [left_index, smashFunctor_map_pair]
    cases f.toFun (some j)
    · exact Pointed.Hom.map_point _
    · exact left_index _ _
  · refine functor_eq (F := (𝟭 _).prod' unit ⋙ smashFunctor) (G := 𝟭 _)
      (fun _ ↦ congrArg obj (Nat.mul_one _)) ?_
    intro M N f x
    obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective x
    change (eqToHom (congrArg obj.{u} (Nat.mul_one N.arity))).toFun
      ((smashFunctor.map (CategoryTheory.Prod.mkHom f (𝟙 (obj.{u} 1)))).toFun
        (some (smashPair (i, j)))) =
      f.toFun ((eqToHom (congrArg obj.{u} (Nat.mul_one M.arity))).toFun (some (smashPair (i, j))))
    erw [right_index, smashFunctor_map_pair]
    cases f.toFun (some i)
    · exact Pointed.Hom.map_point _
    · exact right_index _ _

end HigherAlgebra.FinitePointed
