module

public import HASpec.Ch04.S01.S02.I004
import HigherToposTheory.Chapter1.NerveReconstruction
import Mathlib.Data.Fin.VecNotation

public section

open CategoryTheory Opposite SSet SimplexCategory
open scoped Simplicial

universe u

namespace HABook

private abbrev milnor : MonCat.{u} ⥤ SSet.{u} :=
  MonCat.toCat ⋙ nerveFunctor.{u, 0}

private abbrev segalTuple (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) (i : Fin n) : X _⦋1⦌ :=
  X.map (mkOfSucc i).op x

private abbrev nerveTuple (M : Type u) [Monoid M] (n : ℕ)
    (x : (nerve (SingleObj M)) _⦋n⦌) (i : Fin n) : M :=
  x.map (homOfLE (Fin.castSucc_le_succ i))

private theorem nerveTuple_bijective (M : Type u) [Monoid M] (n : ℕ) :
    Function.Bijective (nerveTuple M n) := by
  constructor
  · intro x y h
    have objEq (i : Fin (n + 1)) : x.obj i = y.obj i := Subsingleton.elim _ _
    apply ComposableArrows.ext objEq
    intro i hi
    have eqToOne {a b : SingleObj M} (e : a = b) : (eqToHom e : M) = 1 := by
      cases e
      rfl
    have he : (x.map' i (i + 1) (hjn := hi) : M) = y.map' i (i + 1) (hjn := hi) :=
      congrFun h ⟨i, hi⟩
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToOne, one_mul, mul_one]
    exact he
  · intro t
    refine ⟨ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star M) t, ?_⟩
    funext i
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i i.isLt

private abbrev edge {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌)
    (i j : Fin (n + 1)) (h : i ≤ j) : X _⦋1⦌ :=
  X.map (mkOfLe i j h).op x

private theorem edge_map {X : SSet.{u}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (x : X _⦋n⦌) (i j : Fin (m + 1)) (h : i ≤ j) :
    edge (X.map f.op x) i j h =
      edge x (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h) := by
  have hf : mkOfLe i j h ≫ f =
      mkOfLe (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h) :=
    Hom.ext_one_left _ _
  have comm := congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ => X.map g.op x) hf
  simpa only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply] using comm

@[instance_reducible]
private noncomputable def vertexUnique {X : SSet.{u}} (h₀ : Function.Bijective (segalTuple X 0)) :
    Unique (X _⦋0⦌) where
  default := (h₀.surjective Fin.elim0).choose
  uniq _ := h₀.injective (Subsingleton.elim _ _)

private noncomputable def segalMul {X : SSet.{u}}
    (h₂ : Function.Bijective (segalTuple X 2)) (b a : X _⦋1⦌) : X _⦋1⦌ :=
  X.δ (1 : Fin 3) ((Equiv.ofBijective _ h₂).symm ![a, b])

private theorem segalMul_triangle {X : SSet.{u}}
    (h₂ : Function.Bijective (segalTuple X 2)) (x : X _⦋2⦌) :
    segalMul h₂ (segalTuple X 2 x 1) (segalTuple X 2 x 0) = X.δ (1 : Fin 3) x := by
  unfold segalMul
  have ht : ![segalTuple X 2 x 0, segalTuple X 2 x 1] = segalTuple X 2 x := by
    funext i
    fin_cases i <;> rfl
  rw [ht]
  exact congrArg (X.δ (1 : Fin 3)) ((Equiv.ofBijective _ h₂).symm_apply_apply x)

private theorem edge_comp {X : SSet.{u}} (h₂ : Function.Bijective (segalTuple X 2))
    {n : ℕ} (x : X _⦋n⦌) (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    segalMul h₂ (edge x j k hjk) (edge x i j hij) = edge x i k (hij.trans hjk) := by
  let t : X _⦋2⦌ := X.map (mkOfLeComp i j k hij hjk).op x
  have h := segalMul_triangle h₂ t
  change segalMul h₂ (X.map (mkOfSucc (1 : Fin 2)).op t)
      (X.map (mkOfSucc (0 : Fin 2)).op t) = X.map (δ (1 : Fin 3)).op t at h
  have e₁ : mkOfSucc (1 : Fin 2) = mkOfLe 1 2 (by decide) := Hom.ext_one_left _ _
  have e₀ : mkOfSucc (0 : Fin 2) = mkOfLe 0 1 (by decide) := Hom.ext_one_left _ _
  have e₂ : δ (1 : Fin 3) = mkOfLe 0 2 (by decide) := Hom.ext_one_left _ _
  rw [e₁, e₀, e₂] at h
  change segalMul h₂ (edge t 1 2 (by decide)) (edge t 0 1 (by decide)) =
      edge t 0 2 (by decide) at h
  dsimp only [t] at h
  rw [edge_map, edge_map, edge_map] at h
  exact h

private theorem edge_refl {X : SSet.{u}} [Unique (X _⦋0⦌)] {n : ℕ}
    (x : X _⦋n⦌) (i : Fin (n + 1)) :
    edge x i i le_rfl = X.σ (0 : Fin 1) (default : X _⦋0⦌) := by
  have hc : mkOfLe i i le_rfl = σ (0 : Fin 1) ≫ ⦋0⦌.const ⦋n⦌ i :=
    Hom.ext_one_left _ _
  change X.map (mkOfLe i i le_rfl).op x = _
  rw [hc, op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
  exact congrArg (X.σ (0 : Fin 1)) (Subsingleton.elim _ _)

private theorem edge_one {X : SSet.{u}} (x : X _⦋1⦌) :
    edge x 0 1 (by decide) = x := by
  change X.map (mkOfSucc (0 : Fin 1)).op x = _
  simp only [mkOfSucc_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply]

@[instance_reducible]
private noncomputable def segalMonoid {X : SSet.{u}} [Unique (X _⦋0⦌)]
    (h : ∀ n, Function.Bijective (segalTuple X n)) : Monoid (X _⦋1⦌) where
  one := X.σ (0 : Fin 1) (default : X _⦋0⦌)
  mul := segalMul (h 2)
  one_mul a := by
    change segalMul (h 2) (X.σ (0 : Fin 1) default) a = a
    simpa only [edge_refl, edge_one] using edge_comp (h 2) a 0 1 1 (by decide) le_rfl
  mul_one a := by
    change segalMul (h 2) a (X.σ (0 : Fin 1) default) = a
    simpa only [edge_refl, edge_one] using edge_comp (h 2) a 0 0 1 le_rfl (by decide)
  mul_assoc c b a := by
    change segalMul (h 2) (segalMul (h 2) c b) a = segalMul (h 2) c (segalMul (h 2) b a)
    obtain ⟨x, hx⟩ := (h 3).surjective ![a, b, c]
    have ha : edge x 0 1 (by decide) = a := congrFun hx 0
    have hb : edge x 1 2 (by decide) = b := congrFun hx 1
    have hc : edge x 2 3 (by decide) = c := congrFun hx 2
    rw [← ha, ← hb, ← hc]
    rw [edge_comp (h 2) x 1 2 3 (by decide) (by decide),
      edge_comp (h 2) x 0 1 3 (by decide) (by decide),
      edge_comp (h 2) x 0 1 2 (by decide) (by decide),
      edge_comp (h 2) x 0 2 3 (by decide) (by decide)]

private theorem segal_strict {X : SSet.{u}} [Unique (X _⦋0⦌)]
    (h : ∀ n, Function.Bijective (segalTuple X n)) : X.IsStrictSegal where
  segal n := by
    constructor
    · intro x y e
      exact (h n).injective (funext (fun i => SSet.Path.congr_arrow e i))
    · intro p
      obtain ⟨x, hx⟩ := (h n).surjective p.arrow
      exact ⟨x, SSet.Path.ext (Subsingleton.elim _ _) hx⟩

-- The functor represented by a simplex sends every interval to its restricted edge.
private noncomputable def comparisonSimplex {X : SSet.{u}} [Unique (X _⦋0⦌)]
    (h : ∀ n, Function.Bijective (segalTuple X n)) {n : ℕ} (x : X _⦋n⦌) :
    letI := segalMonoid h
    ComposableArrows (SingleObj (X _⦋1⦌)) n :=
  let := segalMonoid h
  { obj := fun _ => SingleObj.star _
    map := fun {i j} f => edge x i j (leOfHom f)
    map_id := fun i => edge_refl x i
    map_comp := fun {i j k} f g => (edge_comp (h 2) x i j k (leOfHom f) (leOfHom g)).symm }

private noncomputable def segalComparison {X : SSet.{u}} [Unique (X _⦋0⦌)]
    (h : ∀ n, Function.Bijective (segalTuple X n)) :
    letI := segalMonoid h
    X ⟶ nerve (SingleObj (X _⦋1⦌)) :=
  let := segalMonoid h
  { app := fun d => ↾fun x => comparisonSimplex h (n := d.unop.len) x
    naturality := by
      rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
      apply ConcreteCategory.hom_ext
      intro x
      change comparisonSimplex h (X.map f x) =
        (comparisonSimplex h x).whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
      refine CategoryTheory.Functor.ext (F := comparisonSimplex h (X.map f x))
        (G := (comparisonSimplex h x).whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)
        (fun _ => rfl) ?_
      intro i j g
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact edge_map f.unop x i j (leOfHom g) }

private theorem comparison_bijective {X : SSet.{u}} [Unique (X _⦋0⦌)]
    (h : ∀ n, Function.Bijective (segalTuple X n)) (n : ℕ) :
    letI := segalMonoid h
    Function.Bijective ((segalComparison h).app (op ⦋n⦌)) := by
  let := segalMonoid h
  let f := (segalComparison h).app (op ⦋n⦌)
  have he : nerveTuple (X _⦋1⦌) n ∘ f = segalTuple X n := by
    funext x i
    change edge x i.castSucc i.succ (Fin.castSucc_le_succ i) = _
    have e : mkOfLe i.castSucc i.succ (Fin.castSucc_le_succ i) = mkOfSucc i :=
      Hom.ext_one_left _ _
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋n⦌ => X.map k.op x) e
  exact ((nerveTuple_bijective (X _⦋1⦌) n).of_comp_iff' f).mp (he ▸ h n)

end HABook
