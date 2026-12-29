module

public import HigherAlgebra.DGCategory.CoherentEquivalence
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import HigherAlgebra.DGCategory.LocallyPresentable
import HigherAlgebra.DGCategory.Presentation
import HigherAlgebra.FactorizationSystems.CorepresentableLifting

/-!
# Generators for the fibrations of differential graded categories

The fibrations of small differential graded categories, and also the fibrations that are
quasi-equivalences, are characterized by the right lifting property with respect to a small family
of morphisms. The morphisms are maps between differential graded categories that corepresent
objects, pairs of objects, cycles, arrows and coherent homotopy equivalences.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.DGCat

open DGCategory

variable (k : Type u) [CommRing k]

private abbrev point : DGCat.{u, u} k ⥤ Type u := (Functor.const _).obj PUnit

private abbrev objects : DGCat.{u, u} k ⥤ Type u where
  obj E := E.carrier
  map F := ↾(DGFunctor.obj F)

private abbrev objectPairs : DGCat.{u, u} k ⥤ Type u where
  obj E := E.carrier × E.carrier
  map F := ↾(Prod.map (DGFunctor.obj F) (DGFunctor.obj F))

private abbrev cycles (n : ℤ) : DGCat.{u, u} k ⥤ Type u where
  obj E := {f : E.Arrow n // IsCycle f.hom}
  map F := ↾fun f => ⟨Arrow.map F f.1, DGFunctor.isCycle_mapHom F f.2⟩

private abbrev coherentEquivalences : DGCat.{u, u} k ⥤ Type u where
  obj E := E.CoherentEquivalence
  map F := ↾(CoherentEquivalence.map F)

private instance : (point k).IsCorepresentable :=
  isCorepresentable_of_labelling (O := PEmpty) (G := fun _ _ _ => PEmpty) (point k)
    (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ _ _ => rfl)
    (fun _ _ => Labelling.ext_of_arrow nofun nofun)
    fun _ _ _ => ⟨⟨⟩, Labelling.ext_of_arrow nofun nofun⟩

private instance : (objects k).IsCorepresentable :=
  isCorepresentable_of_labelling (O := PUnit) (G := fun _ _ _ => PEmpty) (objects k)
    (fun _ X => ⟨fun _ => X, nofun⟩) (fun _ _ _ h => congrArg (fun φ => φ.obj ⟨⟩) h)
    (fun _ _ => Labelling.ext_of_arrow (fun _ => rfl) nofun)
    fun _ φ _ => ⟨φ.obj ⟨⟩, Labelling.ext_of_arrow (fun _ => rfl) nofun⟩

private instance : (objectPairs k).IsCorepresentable :=
  isCorepresentable_of_labelling (O := ULift Bool) (G := fun _ _ _ => PEmpty) (objectPairs k)
    (fun _ X => ⟨fun b => bif b.1 then X.2 else X.1, nofun⟩)
    (fun _ _ _ h => Prod.ext (congrArg (fun φ => φ.obj ⟨false⟩) h)
      (congrArg (fun φ => φ.obj ⟨true⟩) h))
    (fun _ _ => Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) nofun)
    fun _ φ _ => ⟨(φ.obj ⟨false⟩, φ.obj ⟨true⟩),
      Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) nofun⟩

private inductive CycleGen (n : ℤ) : ULift.{u} Bool → ULift.{u} Bool → ℤ → Type u
  | mk : CycleGen n ⟨false⟩ ⟨true⟩ n

private theorem eq_of_mapHom_eq {O : Type u} {G : O → O → ℤ → Type u} {T : DGCat.{u, u} k ⥤ Type u}
    {l : ∀ E, T.obj E → Labelling G E} {E : DGCat.{u, u} k} {φ : Labelling G E}
    (h : ∀ (n : ℤ) (f g : E.Arrow n), (∀ (E' : DGCat.{u, u} k) (F : E ⟶ E') (t : T.obj E'),
      l E' t = φ.map F → Arrow.map F f = Arrow.map F g) → f = g)
    {X Y : E.carrier} {n : ℤ} {f g : (E.str.Map X Y).X n}
    (h' : ∀ (E' : DGCat.{u, u} k) (F : E ⟶ E') (t : T.obj E'), l E' t = φ.map F →
      DGFunctor.mapHom F f = DGFunctor.mapHom F g) : f = g :=
  Arrow.mk_injective (h _ _ _ fun E' F t ht => congrArg (Arrow.mk _ _) (h' E' F t ht))

private instance (n : ℤ) : (cycles k n).IsCorepresentable :=
  isCorepresentable_of_labelling (G := CycleGen n) (cycles k n)
    (fun E f => ⟨fun b => bif b.1 then f.1.tgt else f.1.src, fun | .mk => f.1.hom⟩)
    (fun E f g h => Subtype.ext (congrArg (fun φ => φ.arrow .mk) h))
    (fun F f => Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) fun | .mk => rfl)
    fun E φ h => ⟨⟨φ.arrow .mk, fun m => eq_of_mapHom_eq k h fun E' F t ht => by
      rw [DGFunctor.mapHom_d, DGFunctor.mapHom_zero]
      exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d n m (ψ.hom .mk) = 0) (t.2 m)⟩,
        Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) fun | .mk => rfl⟩

private inductive EquivalenceGen : ULift.{u} Bool → ULift.{u} Bool → ℤ → Type u
  | hom : EquivalenceGen ⟨false⟩ ⟨true⟩ 0
  | inv : EquivalenceGen ⟨true⟩ ⟨false⟩ 0
  | left : EquivalenceGen ⟨false⟩ ⟨false⟩ 1
  | right : EquivalenceGen ⟨true⟩ ⟨true⟩ 1
  | coh : EquivalenceGen ⟨false⟩ ⟨true⟩ 2

private def equivalenceLabelling (E : DGCat.{u, u} k) (s : E.CoherentEquivalence) :
    Labelling EquivalenceGen E where
  obj b := bif b.1 then s.tgt else s.src
  hom
    | .hom => s.hom
    | .inv => s.inv
    | .left => s.left
    | .right => s.right
    | .coh => s.coh

private instance : (coherentEquivalences k).IsCorepresentable := by
  refine isCorepresentable_of_labelling (coherentEquivalences k) (equivalenceLabelling k)
    (fun E s t h => ?_)
    (fun F f => Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) fun g => by cases g <;> rfl)
    fun E φ h => ⟨⟨φ.obj ⟨false⟩, φ.obj ⟨true⟩, φ.hom .hom, φ.hom .inv, φ.hom .left, φ.hom .right,
      φ.hom .coh, ?_, ?_, ?_, ?_, ?_⟩,
      Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) fun g => by cases g <;> rfl⟩
  · obtain ⟨X, Y, _, _, _, _, _, _, _, _, _, _⟩ := s
    obtain ⟨X', Y', _, _, _, _, _, _, _, _, _, _⟩ := t
    obtain rfl : X = X' := congrArg (fun φ => φ.obj ⟨false⟩) h
    obtain rfl : Y = Y' := congrArg (fun φ => φ.obj ⟨true⟩) h
    have key {a b : ULift.{u} Bool} {n : ℤ} (g : EquivalenceGen a b n) :=
      congrArg (fun φ => φ.arrow g) h
    obtain rfl := Arrow.mk_injective (key .hom)
    obtain rfl := Arrow.mk_injective (key .inv)
    obtain rfl := Arrow.mk_injective (key .left)
    obtain rfl := Arrow.mk_injective (key .right)
    obtain rfl := Arrow.mk_injective (key .coh)
    rfl
  · refine eq_of_mapHom_eq k h fun E' F t ht => ?_
    rw [DGFunctor.mapHom_d, DGFunctor.mapHom_zero]
    exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d 0 (-1) (ψ.hom .hom) = 0) t.d_hom
  · refine eq_of_mapHom_eq k h fun E' F t ht => ?_
    rw [DGFunctor.mapHom_d, DGFunctor.mapHom_zero]
    exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d 0 (-1) (ψ.hom .inv) = 0) t.d_inv
  · refine eq_of_mapHom_eq k h fun E' F t ht => ?_
    rw [DGFunctor.mapHom_d, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp, DGFunctor.mapHom_one]
    exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d 1 0 (ψ.hom .left) =
      E'.str.comp (add_zero 0) (ψ.hom .inv) (ψ.hom .hom) - E'.str.one _) t.d_left
  · refine eq_of_mapHom_eq k h fun E' F t ht => ?_
    rw [DGFunctor.mapHom_d, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp, DGFunctor.mapHom_one]
    exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d 1 0 (ψ.hom .right) =
      E'.str.comp (add_zero 0) (ψ.hom .hom) (ψ.hom .inv) - E'.str.one _) t.d_right
  · refine eq_of_mapHom_eq k h fun E' F t ht => ?_
    rw [DGFunctor.mapHom_d, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp, DGFunctor.mapHom_comp]
    exact ht.rec (motive := fun ψ _ => (E'.str.Map _ _).d 2 1 (ψ.hom .coh) =
      E'.str.comp (add_zero 1) (ψ.hom .right) (ψ.hom .hom) -
        E'.str.comp (zero_add 1) (ψ.hom .hom) (ψ.hom .left)) t.d_coh

private noncomputable def trivialGenerator : ULift.{u} (Option ℤ) → Σ A B : DGCat.{u, u} k, A ⟶ B
  | ⟨none⟩ => ⟨_, _, coreprMap (T₁ := point k) (T₂ := objects k) { app _ := ↾fun _ => ⟨⟩ }⟩
  | ⟨some n⟩ => ⟨_, _, coreprMap (T₁ := cycles k n) (T₂ := arrows k (n + 1))
      { app E := ↾fun f : E.Arrow (n + 1) =>
          ⟨⟨f.src, f.tgt, (E.str.Map _ _).d (n + 1) n f.hom⟩, (isBoundary_d _ _ _).isCycle⟩
        naturality E E' F := by
          refine ConcreteCategory.hom_ext _ _ fun ⟨X, Y, f⟩ => Subtype.ext ?_
          exact congrArg (Arrow.mk (DGFunctor.obj F X) (DGFunctor.obj F Y))
            (DGFunctor.mapHom_d F n f).symm }⟩

private noncomputable def generator : ULift.{u} (Option ℤ) → Σ A B : DGCat.{u, u} k, A ⟶ B
  | ⟨none⟩ => ⟨_, _, coreprMap (T₁ := objects k) (T₂ := coherentEquivalences k)
      { app _ := ↾CoherentEquivalence.src }⟩
  | ⟨some n⟩ => ⟨_, _, coreprMap (T₁ := objectPairs k) (T₂ := arrows k n)
      { app E := ↾fun f : E.Arrow n => (f.src, f.tgt) }⟩

private theorem rlp_trivialGenerator {D E : DGCat.{u, u} k} (F : D ⟶ E) :
    (∀ i, HasLiftingProperty (trivialGenerator k i).2.2 F) ↔
      DGFunctor.IsFibration F ∧ DGFunctor.IsQuasiEquivalence F := by
  rw [DGFunctor.isFibration_and_isQuasiEquivalence_iff, ULift.forall, Option.forall]
  refine and_congr ?_ ⟨fun h X Y n m hm f hf g hg => ?_, fun h n => ?_⟩
  · refine (hasLiftingProperty_coreprMap_iff _ F).trans
      ⟨fun h Y => ?_, fun h _ Y _ => ?_⟩
    · obtain ⟨X, -, hX⟩ := h ⟨⟩ Y rfl
      exact ⟨X, hX⟩
    · obtain ⟨X, hX⟩ := h Y
      exact ⟨X, rfl, hX⟩
  · subst hm
    obtain ⟨⟨X', Y', f'⟩, h₁, h₂⟩ := (hasLiftingProperty_coreprMap_iff _ F).1 (h n)
      ⟨⟨X, Y, f⟩, hf⟩ ⟨_, _, g⟩ (Subtype.ext (congrArg (Arrow.mk _ _) hg.symm))
    have h₁ := congrArg Subtype.val h₁
    obtain rfl : X' = X := (Arrow.mk.inj h₁).1
    obtain rfl : Y' = Y := (Arrow.mk.inj h₁).2.1
    exact ⟨f', Arrow.mk_injective h₁, Arrow.mk_injective h₂⟩
  · refine (hasLiftingProperty_coreprMap_iff _ F).2 ?_
    rintro ⟨⟨X, Y, f⟩, hf⟩ ⟨X', Y', g⟩ hg
    have hg := congrArg Subtype.val hg
    obtain rfl : DGFunctor.obj F X = X' := (Arrow.mk.inj hg).1
    obtain rfl : DGFunctor.obj F Y = Y' := (Arrow.mk.inj hg).2.1
    obtain ⟨f', h₁, h₂⟩ := h X Y n (n + 1) rfl f hf g (Arrow.mk_injective hg).symm
    exact ⟨⟨X, Y, f'⟩, Subtype.ext (congrArg (Arrow.mk _ _) h₁), congrArg (Arrow.mk _ _) h₂⟩

private theorem rlp_generator {D E : DGCat.{u, u} k} (F : D ⟶ E) :
    (∀ i, HasLiftingProperty (generator k i).2.2 F) ↔ DGFunctor.IsFibration F := by
  rw [isFibration_iff_coherentEquivalence, ULift.forall, Option.forall, and_comm]
  refine and_congr ⟨fun h X Y n g => ?_, fun h n => ?_⟩ (hasLiftingProperty_coreprMap_iff _ F)
  · obtain ⟨⟨X', Y', f⟩, h₁, h₂⟩ := (hasLiftingProperty_coreprMap_iff _ F).1 (h n)
      (X, Y) ⟨_, _, g⟩ rfl
    obtain rfl : X' = X := congrArg Prod.fst h₁
    obtain rfl : Y' = Y := congrArg Prod.snd h₁
    exact ⟨f, Arrow.mk_injective h₂⟩
  · refine (hasLiftingProperty_coreprMap_iff _ F).2 ?_
    rintro ⟨X, Y⟩ ⟨X', Y', g⟩ hg
    obtain rfl : DGFunctor.obj F X = X' := congrArg Prod.fst hg
    obtain rfl : DGFunctor.obj F Y = Y' := congrArg Prod.snd hg
    obtain ⟨f, hf⟩ := h X Y n g
    exact ⟨⟨X, Y, f⟩, rfl, congrArg (Arrow.mk _ _) hf⟩

/-- The fibrations and the fibrations that are quasi-equivalences are given by the right lifting
property with respect to small families of morphisms. -/
theorem exists_generators : ∃ I J : MorphismProperty (DGCat.{u, u} k),
    MorphismProperty.IsSmall.{u} I ∧ MorphismProperty.IsSmall.{u} J ∧
      I.rlp = fibrations k ⊓ quasiEquivalences k ∧ J.rlp = fibrations k := by
  refine ⟨.ofHoms fun i => (trivialGenerator k i).2.2, .ofHoms fun i => (generator k i).2.2,
    MorphismProperty.isSmall_ofHoms _, MorphismProperty.isSmall_ofHoms _, ?_, ?_⟩
  · ext D E F
    refine Iff.trans ⟨fun h i => h _ ⟨i⟩, ?_⟩ (rlp_trivialGenerator k F)
    rintro h _ _ _ ⟨i⟩
    exact h i
  · ext D E F
    refine Iff.trans ⟨fun h i => h _ ⟨i⟩, ?_⟩ (rlp_generator k F)
    rintro h _ _ _ ⟨i⟩
    exact h i

end HigherAlgebra.DGCat
