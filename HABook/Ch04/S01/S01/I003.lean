module

public import HASpec.Ch04.S01.S01.I003
import HigherAlgebra.ColoredOperad.Associative
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.NerveFiberIso

public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HABook

-- The reviewed statement uses relations, while the mounted operad uses linear order structures.
private abbrev IsOrder {I : Type u} (r : I → I → Prop) : Prop :=
  (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a)

private abbrev OrderRel (I : Type u) := {r : I → I → Prop // IsOrder r}

private def orderRel {I : Type u} (o : LinearOrder I) : OrderRel I :=
  ⟨o.le, @le_refl I o.toPreorder, fun _ _ _ ↦ @le_trans I o.toPreorder _ _ _,
    fun _ _ ↦ @le_antisymm I o.toPartialOrder _ _, o.le_total⟩

@[instance_reducible]
private noncomputable def linearOrder {I : Type u} (r : OrderRel I) : LinearOrder I := by
  classical
  exact
    { le := r.1
      le_refl := r.2.1
      le_trans := r.2.2.1
      le_antisymm := r.2.2.2.1
      le_total := r.2.2.2.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }

private theorem linearOrder_orderRel {I : Type u} (o : LinearOrder I) :
    linearOrder (orderRel o) = o := by
  apply LinearOrder.ext_lt
  intro a b
  rw [@lt_iff_le_not_ge _ (linearOrder (orderRel o)).toPreorder,
    @lt_iff_le_not_ge _ o.toPreorder]
  rfl

private theorem orderRel_substitution {I J : Type u} {F : J → Type u}
    (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinearOrder (F j)) (ψ : LinearOrder J) (a b : I) :
    (orderRel (ColoredOperad.substitutionOrder e φ ψ)).1 a b ↔
      ψ.le (e.symm a).1 (e.symm b).1 ∧
        ∀ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2 := by
  let _ : LinearOrder J := ψ
  let _ : ∀ j, LinearOrder (F j) := φ
  change toLex (e.symm a) ≤ toLex (e.symm b) ↔ _
  rw [Sigma.Lex.le_def]
  change (e.symm a).1 < (e.symm b).1 ∨
      (∃ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2) ↔ _
  constructor
  · rintro (hlt | ⟨h, hh⟩)
    · exact ⟨hlt.le, fun h ↦ (hlt.ne h).elim⟩
    · exact ⟨h.le, fun _ ↦ hh⟩
  · rintro ⟨hle, hh⟩
    exact (lt_or_eq_of_le hle).imp id fun h ↦ ⟨h, hh h⟩


open FinitePointed

-- Restriction and recombination identify a single relation with one order on each fiber.
private def restrictOrder {S T : FinitePointed.{u}} {α : S ⟶ T} {r : _}
    (hr : IsFiberwiseOrder α r) (j : ULift.{u} (Fin T.arity)) : OrderRel (Fiber α j) :=
  ⟨fun a b ↦ r a.1 b.1, fun a ↦ hr.2.1 _ _ a.2, fun _ _ _ ↦ hr.2.2.1 _ _ _,
    fun _ _ ha hb ↦ Subtype.ext (hr.2.2.2.1 _ _ ha hb),
    fun a b ↦ hr.2.2.2.2 _ _ _ a.2 b.2⟩

private def combineOrders {S T : FinitePointed.{u}} (α : S ⟶ T)
    (r : ∀ j, OrderRel (Fiber α j)) :
    {l // IsFiberwiseOrder α l} := by
  refine ⟨fun a b ↦ ∃ (j : ULift.{u} (Fin T.arity)) (ha : α.toFun (some a) = some j) (hb : α.toFun (some b) = some j),
    (r j).1 ⟨a, ha⟩ ⟨b, hb⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨j, ha, hb, -⟩
    exact ⟨j, ha, hb⟩
  · exact fun a j ha ↦ ⟨j, ha, ha, (r j).2.1 _⟩
  · rintro a b c ⟨j, ha, hb, hab⟩ ⟨k, hb', hc, hbc⟩
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨j, ha, hc, (r j).2.2.1 _ _ _ hab hbc⟩
  · rintro a b ⟨j, ha, hb, hab⟩ ⟨k, hb', ha', hba⟩
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact congrArg Subtype.val ((r j).2.2.2.1 _ _ hab hba)
  · intro a b j ha hb
    exact ((r j).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp
      (fun h ↦ ⟨j, ha, hb, h⟩) (fun h ↦ ⟨j, hb, ha, h⟩)

private noncomputable def orderedHomEquiv (A B : AssociativeOperators.{u}) :
    (A ⟶ B) ≃ (Σ α : A.1 ⟶ B.1, ∀ j, OrderRel (Fiber α j)) where
  toFun f := ⟨f.1.1, restrictOrder f.2⟩
  invFun f :=
    let r := combineOrders f.1 f.2
    ⟨⟨f.1, r.1⟩, r.2⟩
  left_inv f := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a b
    apply propext
    refine ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ?_⟩
    obtain ⟨j, ha, hb⟩ := f.2.1 a b h
    exact ⟨j, ha, hb, h⟩
  right_inv f := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    funext a b
    apply propext
    refine ⟨?_, fun h ↦ ⟨j, a.2, b.2, h⟩⟩
    rintro ⟨k, ha, _, h⟩
    obtain rfl := Option.some.inj (ha.symm.trans a.2)
    exact h

private theorem compOrderAt {A B C : AssociativeOperators.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : ULift.{u} (Fin C.1.arity)) (i j : Fiber g.1.1 k) (a : Fiber f.1.1 i.1)
    (b : Fiber f.1.1 j.1) :
    (f ≫ g).1.2 a.1 b.1 ↔ g.1.2 i.1 j.1 ∧ (i = j → f.1.2 a.1 b.1) := by
  change (∃ i' j', f.1.1.toFun (some a.1) = some i' ∧ f.1.1.toFun (some b.1) = some j' ∧
    g.1.2 i' j' ∧ (i' = j' → f.1.2 a.1 b.1)) ↔ _
  constructor
  · rintro ⟨i', j', ha, hb, h, h'⟩
    obtain rfl := Option.some.inj (ha.symm.trans a.2)
    obtain rfl := Option.some.inj (hb.symm.trans b.2)
    exact ⟨h, fun e ↦ h' (congrArg Subtype.val e)⟩
  · exact fun ⟨h, h'⟩ ↦ ⟨i.1, j.1, a.2, b.2, h, fun e ↦ h' (Subtype.ext e)⟩

private theorem isIso_nerveMap_of_bijective {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (hF : Function.Bijective F.obj) : IsIso (nerveMap F) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((nerveMap F).app n) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    change Function.Bijective (fun s : ComposableArrows C n.unop.len ↦ s ⋙ F)
    constructor
    · intro s t h
      refine CategoryTheory.Functor.ext (fun i ↦ hF.1 (Functor.congr_obj h i)) fun i j f ↦ F.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h f
    · intro s
      choose X hX using fun i ↦ hF.2 (s.obj i)
      let t : ComposableArrows C n.unop.len :=
        { obj := X
          map := fun f ↦ F.preimage (eqToHom (hX _) ≫ s.map f ≫ eqToHom (hX _).symm)
          map_id := fun _ ↦ F.map_injective (by simp)
          map_comp := fun _ _ ↦ F.map_injective (by simp) }
      exact ⟨t, CategoryTheory.Functor.ext hX fun _ _ _ ↦ by simp [t]⟩
  exact NatIso.isIso_of_isIso_app _

private theorem nerveMap_over {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (p : C ⥤ FinitePointed.{u}) (q : D ⥤ FinitePointed.{u}) (h : F ⋙ q = p) :
    nerveMap F ≫ nerveMap q = nerveMap p := by
  rw [← h]
  apply SSet.hom_ext
  intro n
  ext s
  rfl

private theorem operad_of_nerveIso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}} (e : X ≅ Y)
    (h : e.hom ≫ q = p) (hp : Operad.IsInfinityOperad p) : Operad.IsInfinityOperad q := by
  have sq : IsPullback e.inv q p (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨((Iso.inv_comp_eq e).2 h.symm).trans (Category.comp_id _).symm⟩
  obtain ⟨_, hq, _, _⟩ := hp.of_isPullback_nerve sq Operad.isInfinityOperad_id
  rwa [Category.comp_id] at hq

private theorem unaryFiber :
    Nonempty (Quasicategory.nerveFiber (nerveMap.{u,u} AssociativeOperators.projection)
      (FinitePointed.obj 1) ≅ (Δ[0] : SSet.{u})) := by
  let A := AssociativeOperators.of (FinitePointed.obj.{u} 1)
  let c : AssociativeOperators.projection.Fiber (FinitePointed.obj 1) := ⟨A, rfl⟩
  have hc (x : AssociativeOperators.projection.Fiber (FinitePointed.obj 1)) : x = c := by
    obtain ⟨⟨S, color⟩, h⟩ := x
    change S = FinitePointed.obj 1 at h
    subst S
    rfl
  -- An order over an identity has one input in each fiber.
  have hid (f : c ⟶ c) : f = 𝟙 c := by
    have hf : f.1.1.1 = 𝟙 (FinitePointed.obj 1) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ AssociativeOperators.projection _ _ _ f.1 f.2).symm
    apply CategoryTheory.Functor.Fiber.hom_ext
    apply Subtype.ext
    refine Prod.ext hf ?_
    funext a b
    apply propext
    change f.1.1.2 a b ↔ a = b
    refine ⟨fun _ ↦ (eq_up_zero a).trans (eq_up_zero b).symm, fun h ↦ ?_⟩
    subst b
    exact f.1.2.2.1 a a (by rw [hf]; rfl)
  let G : ULift.{u} (Fin 1) ⥤ AssociativeOperators.projection.Fiber (FinitePointed.obj 1) :=
    (CategoryTheory.Functor.const _).obj c
  have : G.Full :=
    ⟨fun {a b} f ↦ by
      obtain rfl : b = a := Subsingleton.elim b a
      exact ⟨𝟙 _, (hid f).symm⟩⟩
  have : G.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨e, -⟩ := Quasicategory.exists_iso_nerveFiber G
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨⟨0⟩, (hc x).symm⟩⟩
  exact ⟨e.symm ≪≫ (stdSimplex.isoNerve 0).symm⟩

/-- Higher Algebra, Definition 4.1.1.3 and Remarks 4.1.1.4–5. -/
theorem associativeOperad : HASpec.associativeOperad.{u} := by
  unfold HASpec.associativeOperad
  intro IsLinOrd LinOrd assocMul assocOne assocComp IsColoredOperad fiber split compRel hasLift
    compLinOrd AssocObj toFP assocCat assocProj AssocNerve assocMap nerveOfOperators inert ρ
    isInfinityOperad
  have subst_eq {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → PUnit.{u + 1}} {W : ∀ j, F j → PUnit.{u + 1}}
      {Y : J → PUnit.{u + 1}} {Z : PUnit.{u + 1}} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, OrderRel (F j)) (ψ : OrderRel J) :
      assocComp e (Y := Y) (Z := Z) h φ ψ =
        orderRel (ColoredOperad.substitutionOrder e (fun j ↦ linearOrder (φ j)) (linearOrder ψ)) := by
    apply Subtype.ext
    funext a b
    exact propext (orderRel_substitution e (fun j ↦ linearOrder (φ j)) (linearOrder ψ) a b).symm
  have unit_eq (a : PUnit.{u+1}) :
      assocOne a = orderRel (ColoredOperad.associative.{u}.one PUnit.unit) := by
    apply Subtype.ext
    funext x y
    apply propext
    exact ⟨fun _ ↦ (Subsingleton.elim x y) ▸
      (orderRel (ColoredOperad.associative.{u}.one PUnit.unit)).2.1 x, fun _ ↦ trivial⟩
  have colored : IsColoredOperad PUnit.{u + 1} assocMul assocOne assocComp := by
    refine ⟨?_, ?_, ?_⟩
    · intro I _ X Y φ
      simp only [subst_eq, unit_eq, linearOrder_orderRel]
      exact congrArg orderRel (ColoredOperad.associative.{u}.comp_one
          (X := fun _ : I ↦ PUnit.unit) (Y := PUnit.unit) (linearOrder φ))
    · intro I _ X Y φ
      simp only [subst_eq, unit_eq, linearOrder_orderRel]
      exact congrArg orderRel (ColoredOperad.associative.{u}.one_comp
          (X := fun _ : I ↦ PUnit.unit) (Y := PUnit.unit) (linearOrder φ))
    · intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
      have assoc := ColoredOperad.associative.{u}.assoc g f h r hr
        (W := fun _ ↦ PUnit.unit) (X := fun _ ↦ PUnit.unit) (Y := fun _ ↦ PUnit.unit)
        (Z := PUnit.unit) (fun j ↦ linearOrder (φ j)) (fun k ↦ linearOrder (ψ k)) (linearOrder χ)
      simp only [subst_eq, linearOrder_orderRel]
      exact congrArg orderRel assoc
  -- Forget the unique color and restrict the relation to each finite fiber.
  let : Category.{u} AssocObj := assocCat
  let F : AssociativeOperators.{u} ⥤ AssocObj :=
    { obj := fun A ↦ ⟨A.1.arity⟩
      map := fun {A B} f ↦ orderedHomEquiv A B f
      map_id := fun A ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j
        apply Subtype.ext
        funext a b
        apply propext
        exact ⟨fun _ ↦ trivial, fun _ ↦ congrArg Subtype.val
          ((fiber_id_eq j a).trans (fiber_id_eq j b).symm)⟩
      map_comp := fun {A B C} f g ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext k
        apply Subtype.ext
        funext a b
        apply propext
        change (f ≫ g).1.2 a.1 b.1 ↔
          compRel f.1.1 g.1.1 (restrictOrder f.2) (restrictOrder g.2) k a b
        constructor
        · intro h i j ha hb
          exact (compOrderAt f g k i j ⟨a.1, ha⟩ ⟨b.1, hb⟩).1 h
        · intro h
          obtain ⟨i, ha⟩ := hasLift f.1.1 g.1.1 a
          obtain ⟨j, hb⟩ := hasLift f.1.1 g.1.1 b
          exact (compOrderAt f g k i j ⟨a.1, ha⟩ ⟨b.1, hb⟩).2 (h i j ha hb) }
  let hF : F.FullyFaithful :=
    { preimage := fun {A B} f ↦ (orderedHomEquiv A B).symm f
      map_preimage := fun {A B} f ↦ (orderedHomEquiv A B).apply_symm_apply f
      preimage_map := fun {A B} f ↦ (orderedHomEquiv A B).symm_apply_apply f }
  let : F.Full := hF.full
  let : F.Faithful := hF.faithful
  have F_bijective : Function.Bijective F.obj := by
    constructor
    · rintro ⟨⟨m⟩, x⟩ ⟨⟨n⟩, y⟩ h
      obtain rfl : m = n := congrArg ULift.down h
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim x y))
    · intro n
      exact ⟨AssociativeOperators.of (toFP n), rfl⟩
  let : IsIso (nerveMap F) := isIso_nerveMap_of_bijective F F_bijective
  let e : nerve AssociativeOperators.{u} ≅ AssocNerve := asIso (nerveMap F)
  have he : e.hom ≫ assocMap = nerveMap AssociativeOperators.projection :=
    nerveMap_over F _ assocProj rfl
  refine ⟨colored, ?_, inferInstance, ?_, ?_⟩
  · refine ⟨inferInstanceAs (SmallCategory AssociativeOperators.{u}), orderedHomEquiv, ?_, ?_, ?_⟩
    · intro A
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j
      apply Subtype.ext
      funext a b
      apply propext
      have hab := congrArg Subtype.val ((fiber_id_eq j a).trans (fiber_id_eq j b).symm)
      change a.1 = b.1 ↔ True ∧ (_ → True)
      exact ⟨fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ ↦ hab⟩
    · intro A B C f g
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext k
      apply Subtype.ext
      funext a b
      apply propext
      obtain ⟨⟨i, a⟩, rfl⟩ := (split f.1.1 g.1.1 k).surjective a
      obtain ⟨⟨j, b⟩, rfl⟩ := (split f.1.1 g.1.1 k).surjective b
      let s := split f.1.1 g.1.1 k
      change (AssociativeOperators.comp (A := A) (B := B) (C := C) f g).1.2 a.1 b.1 ↔
        g.1.2 (s.symm (s ⟨i, a⟩)).1.1 (s.symm (s ⟨j, b⟩)).1.1 ∧
          ∀ h : (s.symm (s ⟨i, a⟩)).1 = (s.symm (s ⟨j, b⟩)).1,
            f.1.2 (h ▸ (s.symm (s ⟨i, a⟩)).2).1 (s.symm (s ⟨j, b⟩)).2.1
      rw [s.symm_apply_apply, s.symm_apply_apply]
      change (AssociativeOperators.comp (A := A) (B := B) (C := C) f g).1.2 a.1 b.1 ↔
        g.1.2 i.1 j.1 ∧ ∀ h : i = j, f.1.2 (h ▸ a : Fiber f.1.1 j.1).1 b.1
      refine (compOrderAt f g k i j a b).trans (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
      · intro h e
        cases e
        exact h rfl
      · intro h e
        cases e
        exact h rfl
    · exact ⟨e, he⟩
  · change Operad.IsInfinityOperad assocMap
    exact operad_of_nerveIso e he Operad.isInfinityOperad_associative
  · let vertex : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
    let p := nerveMap.{u,u} AssociativeOperators.projection
    let j := pullback.map p vertex assocMap vertex e.hom (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using he.symm)
      (by simp)
    have : IsIso j := by
      dsimp only [j]
      infer_instance
    obtain ⟨i⟩ := unaryFiber.{u}
    exact ⟨(asIso j).symm ≪≫ i⟩

end HABook
