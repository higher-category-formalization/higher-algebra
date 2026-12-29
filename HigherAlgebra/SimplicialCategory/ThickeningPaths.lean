module

public import HigherAlgebra.Combinatorics.FlagSum
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# The mapping spaces of the simplicial thickening of a finite linear order

Let `J` be a finite linear order. The objects of the simplicial category `SimplicialThickening J`
are the elements of `J`. The mapping space from `a` to `b` is the nerve of the category of paths,
and a path is a subset with least element `a` and greatest element `b`. We identify this mapping
space with the nerve of the partially ordered set `EndpointSets a b` of these finite subsets.

For `Fin (n + 1)`, `HigherToposTheory.CoherentSimplexHomSpaces.homIsoNerveSubsetPoset` and
`eComp_comp_homIsoNerveSubsetPoset` give the same description with a poset of sets. Here `J` is any
finite linear order and the poset consists of finite subsets of `J`.

So a simplex `t` of dimension `m` is an increasing chain `pathSets t` of `m + 1` finite subsets. The
identity of `a` is the constant chain at `{a}`, composition is the union of subsets, and an
increasing map acts by taking images. A simplex is nondegenerate if its chain is strictly
increasing.

Let `i` list `m` different elements strictly between `a` and `b`. The nondegenerate simplices of
dimension `m` that go from `{a, b}` to `{a, b} ∪ {i 0, …, i (m - 1)}` are the flags of the
rearrangements of `i`. So they are indexed by the permutations of `Fin m`, see
`existsUnique_flagSimplices`.
-/

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open scoped Simplicial

universe v

namespace HigherAlgebra.SimplicialCategory

variable {J : Type v} [LinearOrder J]

/-- The finite subsets with least element `a` and greatest element `b`. -/
abbrev EndpointSets (a b : J) : Type v :=
  {S : Finset J // IsLeast (S : Set J) a ∧ IsGreatest (S : Set J) b}

/-- The path of a finite subset with least element `a` and greatest element `b`. -/
def pathOfSet {a b : J} (S : EndpointSets a b) : Path a b where
  I := (S.1 : Set J)
  left := S.2.1.1
  right := S.2.2.1
  left_le := S.2.1.2
  le_right := S.2.2.2

variable {a b c : J}

private theorem composableArrows_path_ext {m : ℕ} {s t : ComposableArrows (Path a b) m}
    (h : ∀ r, (s.obj r).I = (t.obj r).I) : s = t :=
  CategoryTheory.Functor.ext (fun r => Path.ext (h r)) fun _ _ _ =>
    InducedCategory.Hom.ext (Subsingleton.elim _ _)

variable [Finite J]

/-- The finite subset of a path. -/
noncomputable def setOfPath (p : Path a b) : EndpointSets a b :=
  ⟨p.I.toFinite.toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨p.left, p.left_le⟩, ⟨p.right, p.le_right⟩⟩⟩

private theorem coe_setOfPath (p : Path a b) : ((setOfPath p).1 : Set J) = p.I := by
  simp [setOfPath]

private theorem setOfPath_pathOfSet (S : EndpointSets a b) : setOfPath (pathOfSet S) = S :=
  Subtype.ext (Finset.coe_injective (coe_setOfPath _))

private theorem pathOfSet_setOfPath (p : Path a b) : pathOfSet (setOfPath p) = p :=
  Path.ext (coe_setOfPath p)

/-- The functor from paths to finite subsets. -/
noncomputable def setOfPathFunctor (a b : J) : (mk a ⟶ mk b) ⥤ EndpointSets a b where
  obj p := setOfPath p
  map f := homOfLE <| by
    change (setOfPath _).1 ⊆ (setOfPath _).1
    rw [← Finset.coe_subset, coe_setOfPath, coe_setOfPath]
    exact f.1.1.1

/-- The functor from finite subsets to paths. -/
def pathOfSetFunctor (a b : J) : EndpointSets a b ⥤ (mk a ⟶ mk b) where
  obj S := pathOfSet S
  map f := ⟨⟨⟨Finset.coe_subset.2 (leOfHom f)⟩⟩⟩

/-- The mapping space from `a` to `b` is the nerve of the partially ordered set of finite subsets
with least element `a` and greatest element `b`. -/
noncomputable def homIsoNerve (a b : J) : (mk a ⟶[SSet.{v}] mk b) ≅ nerve (EndpointSets a b) where
  hom := nerveMap (setOfPathFunctor a b)
  inv := nerveMap (pathOfSetFunctor a b)
  hom_inv_id := by
    exact NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      composableArrows_path_ext fun _ => congrArg Path.I (pathOfSet_setOfPath _)
  inv_hom_id := by
    exact NatTrans.ext <| funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext
        (fun r => setOfPath_pathOfSet
          ((x : ComposableArrows (EndpointSets a b) Δ.unop.len).obj r))
        fun _ _ _ => Subsingleton.elim _ _

section PathSets

variable {m : ℕ}

/-- The chain of finite subsets of a simplex of the mapping space. -/
noncomputable def pathSets (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)) : Finset J :=
  (((homIsoNerve a b).hom.app (op ⦋m⦌) t).obj r).1

/-- The elements of the subsets of a simplex. -/
theorem coe_pathSets (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)) :
    (pathSets t r : Set J) = ((t : ComposableArrows (Path a b) m).obj r).I :=
  coe_setOfPath _

/-- The subsets of a simplex have least element `a` and greatest element `b`. -/
theorem pathSets_mem (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)) :
    IsLeast (pathSets t r : Set J) a ∧ IsGreatest (pathSets t r : Set J) b :=
  (((homIsoNerve a b).hom.app (op ⦋m⦌) t).obj r).2

/-- The subsets of a simplex form an increasing chain. -/
theorem monotone_pathSets (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) : Monotone (pathSets t) :=
  ((homIsoNerve a b).hom.app (op ⦋m⦌) t).monotone

/-- A simplex is determined by its subsets. -/
theorem pathSets_injective :
    Function.Injective (pathSets : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌ → Fin (m + 1) → Finset J) :=
  fun s t h => composableArrows_path_ext fun r => by
    rw [← coe_pathSets, ← coe_pathSets, h]

/-- Every increasing chain of finite subsets with least element `a` and greatest element `b` belongs
to a simplex. -/
theorem exists_pathSets_eq {S : Fin (m + 1) → Finset J} (hS : Monotone S)
    (h : ∀ r, IsLeast (S r : Set J) a ∧ IsGreatest (S r : Set J) b) :
    ∃ t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌, pathSets t = S := by
  let y : ComposableArrows (EndpointSets a b) m :=
    Monotone.functor (f := fun r => (⟨S r, h r⟩ : EndpointSets a b)) fun r s hrs => hS hrs
  exact ⟨(homIsoNerve a b).inv.app (op ⦋m⦌) y,
    funext fun r => congrArg Subtype.val (setOfPath_pathOfSet (y.obj r))⟩

/-- The subsets of the identity of `a` are `{a}`. -/
theorem pathSets_id (z : (𝟙_ SSet.{v}) _⦋m⦌) (r : Fin (m + 1)) :
    pathSets ((eId SSet.{v} (mk a)).app (op ⦋m⦌) z) r = {a} := by
  apply Finset.coe_injective
  rw [coe_pathSets, coe_singleton]
  rfl

/-- The subsets of a composite are the unions of the subsets. -/
theorem pathSets_comp (s : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (t : (mk b ⟶[SSet.{v}] mk c) _⦋m⦌)
    (r : Fin (m + 1)) :
    pathSets ((eComp SSet.{v} (mk a) (mk b) (mk c)).app (op ⦋m⦌) (s, t)) r =
      pathSets s r ∪ pathSets t r := by
  apply Finset.coe_injective
  rw [coe_pathSets, coe_union, coe_pathSets, coe_pathSets]
  rfl

/-- The subsets of the image of a simplex under an increasing map are the images of the subsets. -/
theorem pathSets_functorMap {K : Type v} [LinearOrder K] [Finite K] (α : J →o K)
    (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)) :
    pathSets (a := α a) (b := α b)
      ((nerveMap (functorMap α (mk a) (mk b))).app (op ⦋m⦌) t) r = (pathSets t r).image α := by
  apply Finset.coe_injective
  rw [coe_pathSets, coe_image, coe_pathSets]
  rfl

/-- A simplex is nondegenerate if and only if its chain of subsets is strictly increasing. -/
theorem mem_nonDegenerate_iff_strictMono_pathSets (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) :
    t ∈ (mk a ⟶[SSet.{v}] mk b).nonDegenerate m ↔ StrictMono (pathSets t) := by
  rw [← SSet.nonDegenerate_iff_of_mono (homIsoNerve a b).hom,
    PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
  exact Iff.rfl

omit [Finite J] in
/-- The sets of a flag that starts at `{a, b}` and adds elements between `a` and `b` have least
element `a` and greatest element `b`. -/
private theorem flag_mem {i : Fin m → J} (hab : a ≤ b) (hi : ∀ j, a ≤ i j ∧ i j ≤ b)
    (r : Fin (m + 1)) :
    IsLeast (flag {a, b} i r : Set J) a ∧ IsGreatest (flag {a, b} i r : Set J) b := by
  have h (x) (hx : x ∈ flag {a, b} i r) : a ≤ x ∧ x ≤ b := by
    rw [mem_flag, mem_insert, mem_singleton] at hx
    rcases hx with (rfl | rfl) | ⟨l, -, rfl⟩
    exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩, hi l]
  exact ⟨⟨mem_flag.2 (by simp), fun x hx => (h x hx).1⟩,
    ⟨mem_flag.2 (by simp), fun x hx => (h x hx).2⟩⟩

/-- Let `i` list `m` different elements strictly between `a` and `b`. There is exactly one family of
simplices `τ σ`, indexed by the permutations of `Fin m`, whose subsets are the flags of the
rearrangements of `i`. This family is injective. Its image consists of the nondegenerate simplices
of dimension `m` from `{a, b}` to `{a, b} ∪ {i 0, …, i (m - 1)}`. -/
theorem existsUnique_flagSimplices {i : Fin m → J} (hab : a < b) (hi : Function.Injective i)
    (hi' : ∀ j, a < i j ∧ i j < b) :
    ∃! τ : Equiv.Perm (Fin m) → (mk a ⟶[SSet.{v}] mk b) _⦋m⦌,
      (∀ σ r, pathSets (τ σ) r = {a, b} ∪ image (fun j => i (σ j)) {j | j.castSucc < r}) ∧
      Function.Injective τ ∧
      Set.range τ = {t | t ∈ (mk a ⟶[SSet.{v}] mk b).nonDegenerate m ∧
        pathSets t 0 = {a, b} ∧ pathSets t (Fin.last m) = {a, b} ∪ univ.image i} := by
  have hA (j) : i j ∉ ({a, b} : Finset J) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(hi' j).1.ne', (hi' j).2.ne⟩
  choose τ hτ using fun σ : Equiv.Perm (Fin m) =>
    exists_pathSets_eq (monotone_flag {a, b} fun j => i (σ j))
      (flag_mem hab.le fun j => ⟨(hi' (σ j)).1.le, (hi' (σ j)).2.le⟩)
  refine ⟨τ, ⟨fun σ r => congrFun (hτ σ) r, fun σ σ' h => ?_, Set.ext fun t => ⟨?_, ?_⟩⟩, ?_⟩
  · exact injective_flag_perm hi hA ((hτ σ).symm.trans ((congrArg _ h).trans (hτ σ')))
  · rintro ⟨σ, rfl⟩
    rw [Set.mem_ofPred_eq, mem_nonDegenerate_iff_strictMono_pathSets, hτ, flag_zero, flag_perm_last]
    exact ⟨strictMono_flag (hi.comp σ.injective) fun j => hA _, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨σ, hσ⟩ := exists_flag_perm_eq
      ((mem_nonDegenerate_iff_strictMono_pathSets t).1 h1) h2 h3
    exact ⟨σ, pathSets_injective ((hτ σ).trans hσ)⟩
  · rintro τ' ⟨h, -, -⟩
    exact funext fun σ => pathSets_injective (funext fun r =>
      (h σ r).trans (congrFun (hτ σ) r).symm)

end PathSets

end HigherAlgebra.SimplicialCategory
