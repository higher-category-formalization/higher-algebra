module

public import HigherAlgebra.FinitePointed.DisjointMaps
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Pairings of operations

Let `π : E ⥤ Fin∗` be a functor of ordinary categories. A map from `s` to an object over `⟨1⟩` is an
operation whose inputs are the components of `s` that are not sent to the basepoint. We define three
structures.

* `IsSymmetricMonoidalFibration π`: the functor `π` has coCartesian lifts, and a map in `E` to an
  object over `⟨n⟩` is the same as a family of maps to its `n` components.
* `TensorData π U t o`: coCartesian maps that present `t x y` as a tensor product of `x` and `y` and
  `o` as a unit object.
* `OperationPairing π U`: a description of a symmetric monoidal structure on a category `H` with a
  functor `U : H ⥤ E`. For two operations `a : s ⟶ x` and `b : s ⟶ y` with disjoint inputs there is
  an operation `s ⟶ x ⊗ y`, and it is compatible with the structure isomorphisms.

The images of two lifts are disjoint if and only if the lifted maps are (`areDisjoint_map_iff`).
If there are maps between all objects, then a pairing extends to all pairs of maps
(`OperationPairing.exists_total`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open HigherAlgebra.FinitePointed

universe u v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {E : Type u₁} [Category.{v₁} E] {H : Type u₂} [Category.{v₂} H]

/-- The functor `π` to the category of finite pointed sets has coCartesian lifts, and objects and
maps over `N` decompose along the morphisms `ρ N i`. -/
structure IsSymmetricMonoidalFibration (π : E ⥤ FinitePointed.{u}) : Prop where
  /-- Every map out of the image of an object has a coCartesian lift. -/
  exists_lift (s : E) {N : FinitePointed.{u}} (f : π.obj s ⟶ N) :
    ∃ (t : E) (k : s ⟶ t), π.IsStronglyCocartesian f k
  /-- Every family of objects over `⟨1⟩` is the family of components of an object. -/
  exists_family (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → E)
    (hz : ∀ i, π.obj (z i) = FinitePointed.obj 1) :
    ∃ (y : E) (e : ∀ i, y ⟶ z i), π.obj y = N ∧ ∀ i, π.IsStronglyCocartesian (ρ N i) (e i)
  /-- Maps to an object over `N` are families of maps to its components. -/
  existsUnique_hom {N : FinitePointed.{u}} {z : ULift.{u} (Fin N.arity) → E} {y : E}
    (e : ∀ i, y ⟶ z i) (hy : π.obj y = N) (he : ∀ i, π.IsStronglyCocartesian (ρ N i) (e i))
    {s : E} (f : π.obj s ⟶ N) (w : ∀ i, s ⟶ z i) (hw : ∀ i, π.IsHomLift (f ≫ ρ N i) (w i)) :
    ∃! a : s ⟶ y, π.IsHomLift f a ∧ ∀ i, a ≫ e i = w i

/-- If `a` and `b` are lifts of `f` and `g`, then their images in the base are disjoint if and only
if `f` and `g` are disjoint. -/
theorem areDisjoint_map_iff {π : E ⥤ FinitePointed.{u}} {s t w : E}
    {M N K : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ K} {a : s ⟶ t} {b : s ⟶ w}
    (ha : π.IsHomLift f a) (hb : π.IsHomLift g b) :
    AreDisjoint (π.map a) (π.map b) ↔ AreDisjoint f g := by
  obtain rfl := IsHomLift.domain_eq π f a
  obtain rfl := IsHomLift.codomain_eq π f a
  obtain rfl := IsHomLift.codomain_eq π g b
  rw [IsHomLift.eq_of_isHomLift π f a, IsHomLift.eq_of_isHomLift π g b]

/-- Objects `t x y` and `o` of `H` that are a tensor product of `x` and `y` and a unit object: the
targets of coCartesian maps out of a sum of `x` and `y` over the map `⟨2⟩ ⟶ ⟨1⟩` that sends only the
basepoint to the basepoint, and out of an object over `⟨0⟩`. -/
structure TensorData (π : E ⥤ FinitePointed.{u}) (U : H ⥤ E) (t : H → H → H) (o : H) where
  /-- The sum of two objects. -/
  sum (x y : H) : E
  /-- The projection to the first object. -/
  fst (x y : H) : sum x y ⟶ U.obj x
  /-- The projection to the second object. -/
  snd (x y : H) : sum x y ⟶ U.obj y
  /-- The map to the tensor product. -/
  mul (x y : H) : sum x y ⟶ U.obj (t x y)
  isStronglyCocartesian_fst (x y : H) :
    π.IsStronglyCocartesian (ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) (fst x y)
  isStronglyCocartesian_snd (x y : H) :
    π.IsStronglyCocartesian (ρ (FinitePointed.obj 2) ⟨(1 : Fin 2)⟩) (snd x y)
  isStronglyCocartesian_mul (x y : H) :
    π.IsStronglyCocartesian (allToOne (FinitePointed.obj 2)) (mul x y)
  /-- An object over `⟨0⟩`. -/
  empty : E
  /-- The map to the unit object. -/
  one : empty ⟶ U.obj o
  isStronglyCocartesian_one : π.IsStronglyCocartesian (collapse (FinitePointed.obj 0)) one

/-- The two projections of a sum have disjoint images in the base. -/
theorem TensorData.areDisjoint {π : E ⥤ FinitePointed.{u}} {U : H ⥤ E} {t : H → H → H} {o : H}
    (D : TensorData π U t o) (x y : H) : AreDisjoint (π.map (D.fst x y)) (π.map (D.snd x y)) :=
  (areDisjoint_map_iff (D.isStronglyCocartesian_fst x y).toIsHomLift
    (D.isStronglyCocartesian_snd x y).toIsHomLift).2 (areDisjoint_ρ (by simp))

/-- A pairing of operations that describes a symmetric monoidal structure on the fiber `H` of `π`
over `⟨1⟩`. Two maps `a : s ⟶ x` and `b : s ⟶ y` with disjoint images in the base have a pairing
`s ⟶ x ⊗ y`, and there is a map `s ⟶ 𝟙` without inputs. The conditions determine the tensor product
of maps and the structure isomorphisms, because the pairing of coCartesian maps is coCartesian. -/
structure OperationPairing (π : E ⥤ FinitePointed.{u}) (U : H ⥤ E) [MonoidalCategory H]
    [SymmetricCategory H] where
  /-- The pairing of two maps with disjoint images in the base. -/
  pair {s : E} {x y : H} (a : s ⟶ U.obj x) (b : s ⟶ U.obj y)
    (h : AreDisjoint (π.map a) (π.map b)) : s ⟶ U.obj (x ⊗ y)
  /-- The map to the unit object without inputs. -/
  unit (s : E) : s ⟶ U.obj (𝟙_ H)
  /-- The pairing lies over the join of the images. -/
  isHomLift_pair {s : E} {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : AreDisjoint (π.map a) (π.map b)) {N : FinitePointed.{u}} {f g : N ⟶ FinitePointed.obj 1}
    (ha : π.IsHomLift f a) (hb : π.IsHomLift g b) : π.IsHomLift (join f g) (pair a b h)
  /-- The pairing of the two projections of a sum of two objects is coCartesian. -/
  isStronglyCocartesian_pair {s : E} {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : AreDisjoint (π.map a) (π.map b)) (hs : π.obj s = FinitePointed.obj 2)
    (ha : π.IsStronglyCocartesian (π.map a) a) (hb : π.IsStronglyCocartesian (π.map b) b)
    (ha' : π.IsHomLift (ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) a)
    (hb' : π.IsHomLift (ρ (FinitePointed.obj 2) ⟨(1 : Fin 2)⟩) b) :
    π.IsStronglyCocartesian (π.map (pair a b h)) (pair a b h)
  /-- The pairing is natural in the source. -/
  comp_pair {s t : E} (k : t ⟶ s) {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : AreDisjoint (π.map a) (π.map b)) (h' : AreDisjoint (π.map (k ≫ a)) (π.map (k ≫ b))) :
    k ≫ pair a b h = pair (k ≫ a) (k ≫ b) h'
  /-- The pairing is natural in the targets. -/
  pair_tensorHom {s : E} {x y x' y' : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (φ : x ⟶ x')
    (ψ : y ⟶ y') (h : AreDisjoint (π.map a) (π.map b))
    (h' : AreDisjoint (π.map (a ≫ U.map φ)) (π.map (b ≫ U.map ψ))) :
    pair a b h ≫ U.map (φ ⊗ₘ ψ) = pair (a ≫ U.map φ) (b ≫ U.map ψ) h'
  /-- The braiding exchanges the two maps. -/
  pair_braiding {s : E} {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : AreDisjoint (π.map a) (π.map b)) : pair a b h ≫ U.map (β_ x y).hom = pair b a h.symm
  /-- The associator changes the bracketing of three maps. -/
  pair_associator {s : E} {x y z : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z}
    (hab : AreDisjoint (π.map a) (π.map b)) (hbc : AreDisjoint (π.map b) (π.map c))
    (h : AreDisjoint (π.map (pair a b hab)) (π.map c))
    (h' : AreDisjoint (π.map a) (π.map (pair b c hbc))) :
    pair (pair a b hab) c h ≫ U.map (α_ x y z).hom = pair a (pair b c hbc) h'
  /-- The map to the unit object lies over the map to the basepoint. -/
  isHomLift_unit (s : E) : π.IsHomLift (collapse (π.obj s)) (unit s)
  /-- The map to the unit object is coCartesian. -/
  isStronglyCocartesian_unit (s : E) : π.IsStronglyCocartesian (π.map (unit s)) (unit s)
  /-- The map to the unit object is natural in the source. -/
  comp_unit {s t : E} (k : t ⟶ s) : k ≫ unit s = unit t
  /-- The left unitor removes the map to the unit object. -/
  unit_pair_leftUnitor {s : E} {x : H} (a : s ⟶ U.obj x)
    (h : AreDisjoint (π.map (unit s)) (π.map a)) :
    pair (unit s) a h ≫ U.map (λ_ x).hom = a
  /-- The right unitor removes the map to the unit object. -/
  pair_unit_rightUnitor {s : E} {x : H} (a : s ⟶ U.obj x)
    (h : AreDisjoint (π.map a) (π.map (unit s))) :
    pair a (unit s) h ≫ U.map (ρ_ x).hom = a

/-- The composite of a map `k` and a pairing is the pairing of the composites. -/
theorem OperationPairing.exists_comp_pair_eq [MonoidalCategory H] [SymmetricCategory H]
    {π : E ⥤ FinitePointed.{u}} {U : H ⥤ E} (m : OperationPairing π U) {s t : E} (k : t ⟶ s)
    {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : AreDisjoint (π.map a) (π.map b))
    {a' : t ⟶ U.obj x} {b' : t ⟶ U.obj y} (ha : k ≫ a = a') (hb : k ≫ b = b') :
    ∃ h' : AreDisjoint (π.map a') (π.map b'), k ≫ m.pair a b h = m.pair a' b' h' := by
  subst ha hb
  exact ⟨by simpa only [π.map_comp] using h.precomp _, m.comp_pair k h _⟩

/-- The pairing extends to all pairs of maps if every object has a map to every object of `H`. The
values on pairs with images that are not disjoint are arbitrary. -/
theorem OperationPairing.exists_total [MonoidalCategory H] [SymmetricCategory H]
    {π : E ⥤ FinitePointed.{u}} {U : H ⥤ E}
    (m : OperationPairing π U) (hne : ∀ s x, Nonempty (s ⟶ U.obj x)) :
    ∃ (M : ∀ {s : E} {x y : H}, (s ⟶ U.obj x) → (s ⟶ U.obj y) → (s ⟶ U.obj (x ⊗ y)))
      (η : ∀ s : E, s ⟶ U.obj (𝟙_ H)),
      (∀ (N : FinitePointed.{u}) (f g : N ⟶ FinitePointed.obj 1), AreDisjoint f g →
        ∀ (s : E) (x y : H) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y),
          π.IsHomLift f a → π.IsHomLift g b → π.IsHomLift (join f g) (M a b) ∧
          (∀ (t : E) (k : t ⟶ s), k ≫ M a b = M (k ≫ a) (k ≫ b)) ∧
          (∀ (x' y' : H) (φ : x ⟶ x') (ψ : y ⟶ y'),
            M a b ≫ U.map (φ ⊗ₘ ψ) = M (a ≫ U.map φ) (b ≫ U.map ψ)) ∧
          M a b ≫ U.map (β_ x y).hom = M b a ∧
          ∀ h : N ⟶ FinitePointed.obj 1, AreDisjoint f h → AreDisjoint g h →
            ∀ (z : H) (c : s ⟶ U.obj z), π.IsHomLift h c →
              M (M a b) c ≫ U.map (α_ x y z).hom = M a (M b c)) ∧
      (∀ (s : E) (x y : H) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y),
        π.IsHomLift (FinitePointed.ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) a →
        π.IsHomLift (FinitePointed.ρ (FinitePointed.obj 2) ⟨(1 : Fin 2)⟩) b →
          π.IsStronglyCocartesian (π.map a) a → π.IsStronglyCocartesian (π.map b) b →
            π.IsStronglyCocartesian (π.map (M a b)) (M a b)) ∧
      ∀ s : E, π.IsHomLift (collapse (π.obj s)) (η s) ∧
        π.IsStronglyCocartesian (π.map (η s)) (η s) ∧
        (∀ (t : E) (k : t ⟶ s), k ≫ η s = η t) ∧
        ∀ (f : π.obj s ⟶ FinitePointed.obj 1) (x : H) (a : s ⟶ U.obj x), π.IsHomLift f a →
          M (η s) a ≫ U.map (λ_ x).hom = a ∧ M a (η s) ≫ U.map (ρ_ x).hom = a := by
  classical
  let M {s : E} {x y : H} (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) : s ⟶ U.obj (x ⊗ y) :=
    if h : AreDisjoint (π.map a) (π.map b) then m.pair a b h else (hne _ _).some
  have hM {s : E} {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
      (h : AreDisjoint (π.map a) (π.map b)) : M a b = m.pair a b h := dite_eq_left h
  refine ⟨M, m.unit, fun N f g hfg s x y a b ha hb ↦ ?_, fun s x y a b ha hb hac hbc ↦ ?_,
    fun s ↦ ⟨m.isHomLift_unit s, m.isStronglyCocartesian_unit s, fun t k ↦ m.comp_unit k,
      fun f x a ha ↦ ?_⟩⟩
  · have hab := (areDisjoint_map_iff ha hb).2 hfg
    have hm := m.isHomLift_pair hab ha hb
    simp only [hM hab]
    refine ⟨hm, fun t k ↦ ?_, fun x' y' φ ψ ↦ ?_, ?_, fun h hfh hgh z c hc ↦ ?_⟩
    · have h' : AreDisjoint (π.map (k ≫ a)) (π.map (k ≫ b)) := by
        rw [π.map_comp, π.map_comp]
        exact hab.precomp _
      rw [hM h', m.comp_pair k hab h']
    · have h' : AreDisjoint (π.map (a ≫ U.map φ)) (π.map (b ≫ U.map ψ)) := by
        rw [π.map_comp, π.map_comp]
        exact hab.postcomp _ _
      rw [hM h', m.pair_tensorHom φ ψ hab h']
    · rw [hM hab.symm, m.pair_braiding]
    · have hbc := (areDisjoint_map_iff hb hc).2 hgh
      have h₁ := (areDisjoint_map_iff hm hc).2 (hfh.join_left hgh)
      have h₂ := (areDisjoint_map_iff ha (m.isHomLift_pair hbc hb hc)).2
        (hfg.symm.join_left hfh.symm).symm
      rw [hM h₁, hM hbc, hM h₂, m.pair_associator hab hbc h₁ h₂]
  · have hab := (areDisjoint_map_iff ha hb).2 (areDisjoint_ρ (N := FinitePointed.obj 2)
      (i := ⟨(0 : Fin 2)⟩) (j := ⟨(1 : Fin 2)⟩) (by simp))
    simp only [hM hab]
    exact m.isStronglyCocartesian_pair hab
      (IsHomLift.domain_eq π (FinitePointed.ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) a) hac hbc ha hb
  · have h := (areDisjoint_map_iff (m.isHomLift_unit s) ha).2 (areDisjoint_collapse f)
    simp only [hM h, hM h.symm]
    exact ⟨m.unit_pair_leftUnitor a h, m.pair_unit_rightUnitor a h.symm⟩

end HigherAlgebra
