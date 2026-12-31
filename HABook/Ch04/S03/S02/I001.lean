module

public import HASpec.Ch04.S03.S02.I001
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.ColoredOperad.OperatorsProducts
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject

public section

open CategoryTheory HigherAlgebra MonoidalCategory Opposite SSet
open CategoryTheory.Functor (IsHomLift IsStronglyCocartesian)
open HigherAlgebra.ColoredOperad
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (nerveEdge IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HABook

open HASpec.Bimodules

private theorem pairingSlices :
    (lift (𝟙 LM.{u}) (SSet.const (nerveEquiv.symm objRM_m.{u})) ≫ prMap = lmIncl) ∧
    (lift (SSet.const (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) ≫ prMap = rmIncl) :=
  ⟨prMap_slice_RM, prMap_slice_LM⟩

/-- Legal inputs consist of one algebra color, or a unique module input with the two algebra
colors on its left and right. -/
private def ColorWord {I : Type u} (color : I → BMColor) (l : List I) (target : BMColor) : Prop :=
  (target = bmAMinus → ∀ i ∈ l, color i = bmAMinus) ∧
  (target = bmAPlus → ∀ i ∈ l, color i = bmAPlus) ∧
  (target = bmMod → ∃ (ls : List I) (m : I) (rs : List I),
    l = ls ++ [m] ++ rs ∧ (∀ i ∈ ls, color i = bmAMinus) ∧ color m = bmMod ∧
      ∀ i ∈ rs, color i = bmAPlus)

private theorem color_cases (c : BMColor) : c = bmAMinus ∨ c = bmMod ∨ c = bmAPlus := by
  fin_cases c <;> decide

private theorem colorWord_one {I : Type u} (color : I → BMColor) (i : I) :
    ColorWord color [i] (color i) := by
  refine ⟨?_, ?_, fun h ↦ ⟨[], i, [], rfl, by simp, h, by simp⟩⟩
  · intro h j hj
    simpa only [List.mem_singleton.1 hj] using h
  · intro h j hj
    simpa only [List.mem_singleton.1 hj] using h

private theorem colorWord_map {I J : Type u} (f : I → J) (c : J → BMColor)
    (l : List I) (y : BMColor) :
    ColorWord (c ∘ f) l y ↔ ColorWord c (l.map f) y := by
  have uniform (l' : List I) (z : BMColor) :
      (∀ i ∈ l', c (f i) = z) ↔ ∀ j ∈ l'.map f, c j = z := by
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact h i hi
    · exact fun h i hi ↦ h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
  constructor
  · rintro ⟨hm, hp, hM⟩
    refine ⟨fun hy ↦ (uniform _ _).1 (hm hy), fun hy ↦ (uniform _ _).1 (hp hy), fun hy ↦ ?_⟩
    obtain ⟨ls, m, rs, rfl, hl, hc, hr⟩ := hM hy
    exact ⟨ls.map f, f m, rs.map f, by simp, (uniform _ _).1 hl, hc, (uniform _ _).1 hr⟩
  · rintro ⟨hm, hp, hM⟩
    refine ⟨fun hy ↦ (uniform _ _).2 (hm hy), fun hy ↦ (uniform _ _).2 (hp hy), fun hy ↦ ?_⟩
    obtain ⟨ls, m, rs, he, hl, hc, hr⟩ := hM hy
    obtain ⟨l', r, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 he
    obtain ⟨t, ms, rfl, h₃, h₄⟩ := List.map_eq_append_iff.1 h₁
    obtain ⟨m', rfl, rfl⟩ := List.map_eq_singleton_iff.1 h₄
    exact ⟨t, m', r, rfl, (uniform _ _).2 (h₃ ▸ hl), hc, (uniform _ _).2 (h₂ ▸ hr)⟩

private theorem colorWord_flatMap {I J : Type u} {c : I → BMColor} {d : J → BMColor}
    (g : J → List I) (h : ∀ j, ColorWord c (g j) (d j))
    {l : List J} {y : BMColor} (hl : ColorWord d l y) : ColorWord c (l.flatMap g) y := by
  have minus {l' : List J} (hx : ∀ j ∈ l', d j = bmAMinus) :
      ∀ i ∈ l'.flatMap g, c i = bmAMinus := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
    exact (h j).1 (hx j hj) i hij
  have plus {l' : List J} (hx : ∀ j ∈ l', d j = bmAPlus) :
      ∀ i ∈ l'.flatMap g, c i = bmAPlus := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
    exact (h j).2.1 (hx j hj) i hij
  refine ⟨fun hy ↦ minus (hl.1 hy), fun hy ↦ plus (hl.2.1 hy), fun hy ↦ ?_⟩
  obtain ⟨ls, m, rs, rfl, hl, hm, hr⟩ := hl.2.2 hy
  obtain ⟨a, b, d, he, ha, hb, hd⟩ := (h m).2.2 hm
  refine ⟨ls.flatMap g ++ a, b, d ++ rs.flatMap g, ?_, ?_, hb, ?_⟩
  · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      he, List.append_assoc]
  · simp only [List.mem_append]
    exact fun i hi ↦ hi.elim (minus hl i) (ha i)
  · simp only [List.mem_append]
    exact fun i hi ↦ hi.elim (hd i) (plus hr i)

private def OrderedOperation {C : Type} (code : C → BMColor)
    (I : Type u) [Finite I] (X : I → C) (y : C) : Type u :=
  { l : List I // l.Nodup ∧ (∀ i : I, i ∈ l) ∧ ColorWord (code ∘ X) l (code y) }

private def orderedOperad {C : Type} (code : C → BMColor) :
    ColoredOperad C (OrderedOperation.{u} code) where
  one x := ⟨[PUnit.unit], List.nodup_singleton _, fun ⟨⟩ ↦ List.mem_singleton_self _,
    colorWord_one (fun _ : PUnit ↦ code x) PUnit.unit⟩
  comp := by
    intro I J _ _ F _ e X W Y Z he φ ψ
    refine ⟨ψ.1.flatMap (fun j ↦ (φ j).1.map (fun i ↦ e ⟨j,i⟩)), ?_, ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨?_, ?_⟩
      · exact fun j _ ↦ (φ j).2.1.map (fun _ _ h ↦
          eq_of_heq (Sigma.mk.inj (e.injective h)).2)
      · refine ψ.2.1.imp (fun {j k} hne a ha hb ↦ ?_)
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨i', _, h⟩ := List.mem_map.1 hb
        exact hne (congrArg Sigma.fst (e.injective h)).symm
    · intro i
      obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
      exact List.mem_flatMap.2 ⟨j, ψ.2.2.1 j, List.mem_map.2 ⟨a, (φ j).2.2.1 a, rfl⟩⟩
    · refine colorWord_flatMap _ (fun j ↦ (colorWord_map _ _ _ _).1 ?_) ψ.2.2.2
      have hcolors : (code ∘ X) ∘ (fun i : F j ↦ e ⟨j, i⟩) = code ∘ W j :=
        funext fun i ↦ congrArg code (he j i).symm
      rw [hcolors]
      exact (φ j).2.2.2
  comp_one := by
    intro I _ X Y φ
    apply Subtype.ext
    change ((φ.1.map fun i ↦ i) ++ []) = φ.1
    simp
  one_comp := by
    intro I _ X Y φ
    apply Subtype.ext
    change (φ.1.flatMap fun i ↦ [i]) = φ.1
    simp
  assoc := by
    intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
    apply Subtype.ext
    change (χ.1.flatMap fun k ↦
        ((ψ k).1.flatMap fun a ↦ ((φ (f ⟨k,a⟩)).1.map fun x ↦ r k ⟨a,x⟩)).map
          (fun b ↦ h ⟨k,b⟩)) =
      (χ.1.flatMap (fun k ↦ (ψ k).1.map fun a ↦ f ⟨k,a⟩)).flatMap
        (fun j ↦ (φ j).1.map fun x ↦ g ⟨j,x⟩)
    simp only [List.map_flatMap, List.map_map, List.flatMap_assoc, List.flatMap_map, Function.comp_def,
      hr]


/-! ### Comparison with the native ordered-fiber categories -/

section Comparison

variable {C : Type} (code : C → BMColor)

private def eraseOrder {A B : (orderedOperad.{u} code).Operators} (f : A ⟶ B) :
    AssocHom ⟨A.1⟩ ⟨B.1⟩ :=
  ⟨(f.1, fun j ↦ (f.2 j).1.map Subtype.val),
    fun j ↦ (f.2 j).2.1.map Subtype.val_injective,
    fun j i ↦ ⟨fun hi ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hi; exact x.2,
      fun hi ↦ List.mem_map.2 ⟨⟨i, hi⟩, (f.2 j).2.2.1 ⟨i, hi⟩, rfl⟩⟩⟩

private theorem eraseOrder_injective {A B : (orderedOperad.{u} code).Operators} :
    Function.Injective (eraseOrder code (A := A) (B := B)) := by
  rintro ⟨f, xs⟩ ⟨g, ys⟩ h
  have : f = g := congrArg (fun x : AssocHom ⟨A.1⟩ ⟨B.1⟩ ↦ x.1.1) h
  subst g
  refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ Subtype.ext ?_))
  have h' := congrArg (fun x : AssocHom ⟨A.1⟩ ⟨B.1⟩ ↦ x.1.2 j) h
  exact (List.map_injective_iff.2 Subtype.val_injective) h'

private theorem eraseAttached {I : Type u} {p : I → Prop} (l : List I)
    (h : ∀ i ∈ l, p i) : (l.pmap (fun i hi ↦ (⟨i, hi⟩ : Subtype p)) h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) (ih _)

private def restoreOrder {A B : (orderedOperad.{u} code).Operators}
    (f : AssocHom ⟨A.1⟩ ⟨B.1⟩)
    (hf : ∀ j, ColorWord (code ∘ A.2) (f.1.2 j) (code (B.2 j))) : A ⟶ B :=
  ⟨f.1.1, fun j ↦ by
    let l : List (FinitePointed.Fiber f.1.1 j) :=
      (f.1.2 j).pmap Subtype.mk (fun i hi ↦ (f.2.2 j i).1 hi)
    have hl : l.map Subtype.val = f.1.2 j := by
      exact eraseAttached _ _
    refine ⟨l, List.Nodup.of_map _ (hl.symm ▸ f.2.1 j), ?_, ?_⟩
    · intro i
      have hi : i.1 ∈ l.map Subtype.val := hl.symm ▸ (f.2.2 j i.1).2 i.2
      obtain ⟨a, ha, he⟩ := List.mem_map.1 hi
      exact Subtype.ext he ▸ ha
    · apply (colorWord_map Subtype.val (code ∘ A.2) l _).2
      rw [hl]
      exact hf j⟩

private theorem eraseOrder_restoreOrder {A B : (orderedOperad.{u} code).Operators}
    (f : AssocHom ⟨A.1⟩ ⟨B.1⟩) (hf : ∀ j, ColorWord (code ∘ A.2) (f.1.2 j) (code (B.2 j))) :
    eraseOrder code (restoreOrder code f hf) = f := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change ((f.1.2 j).pmap Subtype.mk _).map Subtype.val = f.1.2 j
  exact eraseAttached _ _

private theorem eraseOrder_valid {A B : (orderedOperad.{u} code).Operators} (f : A ⟶ B) (j) :
    ColorWord (code ∘ A.2) ((eraseOrder code f).1.2 j) (code (B.2 j)) :=
  (colorWord_map Subtype.val (code ∘ A.2) _ _).1 (f.2 j).2.2.2

private theorem completeSingleton {A : Type u} (a : A) (l : List A) (hd : l.Nodup)
    (ha : a ∈ l) (hu : ∀ i ∈ l, i = a) : l = [a] := by
  cases l with
  | nil => cases ha
  | cons b t =>
    have hb := hu b List.mem_cons_self
    subst b
    cases t with
    | nil => rfl
    | cons c r =>
      have hc := hu c (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ((List.nodup_cons.1 hd).1 (hc ▸ List.mem_cons_self)).elim

private theorem eraseOrder_id (A : (orderedOperad.{u} code).Operators) :
    eraseOrder code (𝟙 A) = assocId ⟨A.1⟩ := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j ↦ ?_)
  let l := (eraseOrder code (𝟙 A)).1.2 j
  have hmem : j ∈ l := ((eraseOrder code (𝟙 A)).2.2 j j).2 rfl
  have hall : ∀ i ∈ l, i = j :=
    fun i hi ↦ Option.some.inj (((eraseOrder code (𝟙 A)).2.2 j i).1 hi)
  exact completeSingleton j l ((eraseOrder code (𝟙 A)).2.1 j) hmem hall

private theorem eraseOrder_comp {A B D : (orderedOperad.{u} code).Operators}
    (f : A ⟶ B) (g : B ⟶ D) :
    eraseOrder code (f ≫ g) = assocComp (eraseOrder code f) (eraseOrder code g) := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun k ↦ ?_)
  change (((g.2 k).1.flatMap fun j ↦ (f.2 j.1).1.map
    (fun i ↦ FinitePointed.sigmaFiberComp f.1 g.1 k ⟨j,i⟩)).map Subtype.val) =
    ((g.2 k).1.map Subtype.val).flatMap (fun j ↦ (f.2 j).1.map Subtype.val)
  simp only [List.map_flatMap, List.map_map, List.flatMap_map]
  rfl

/-- The native categories forget to the same ordered fibers. The color condition determines
which ordered maps admit a lift. -/
private structure OperatorPresentation (E : Type u) [SmallCategory E] (C : Type) (code : C → BMColor) where
  forget : E ⥤ AssocObj.{u}
  color : ∀ a : E, ULift.{u} (Fin (forget.obj a).base.arity) → C
  obj_surjective : Function.Surjective
    (fun a ↦ (⟨(forget.obj a).base, color a⟩ : (orderedOperad.{u} code).Operators))
  map_injective : ∀ {a b : E}, Function.Injective (forget.map (X := a) (Y := b))
  realizes : ∀ {a b : E} (f : forget.obj a ⟶ forget.obj b),
    (∀ j, ColorWord (code ∘ color a) (f.1.2 j) (code (color b j))) ↔
      ∃ g : a ⟶ b, forget.map g = f

private abbrev OperatorPresentation.compareObj {E : Type u} [SmallCategory E]
    (P : OperatorPresentation E C code) (a : E) : (orderedOperad.{u} code).Operators :=
  Operators.of (orderedOperad.{u} code) (P.forget.obj a).base (P.color a)

private def OperatorPresentation.compareHom {E : Type u} [SmallCategory E]
    (P : OperatorPresentation E C code) {a b : E} (f : a ⟶ b) :
    P.compareObj code a ⟶ P.compareObj code b :=
  restoreOrder code (A := P.compareObj code a) (B := P.compareObj code b) (P.forget.map f)
    ((P.realizes (P.forget.map f)).2 ⟨f, rfl⟩)

private theorem OperatorPresentation.erase_compareHom {E : Type u} [SmallCategory E]
    (P : OperatorPresentation E C code) {a b : E} (f : a ⟶ b) :
    eraseOrder code (P.compareHom code f) = P.forget.map f :=
  eraseOrder_restoreOrder code (A := P.compareObj code a) (B := P.compareObj code b)
    (P.forget.map f) _

private def OperatorPresentation.compare {E : Type u} [SmallCategory E]
    (P : OperatorPresentation E C code) : E ⥤ (orderedOperad.{u} code).Operators where
  obj := P.compareObj code
  map := P.compareHom code
  map_id a := by
    apply eraseOrder_injective code
    calc
      _ = P.forget.map (𝟙 a) := P.erase_compareHom code _
      _ = assocId ⟨(P.forget.obj a).base⟩ := P.forget.map_id a
      _ = _ := (eraseOrder_id code (P.compareObj code a)).symm
  map_comp f g := by
    apply eraseOrder_injective code
    calc
      _ = P.forget.map (f ≫ g) := P.erase_compareHom code _
      _ = P.forget.map f ≫ P.forget.map g := P.forget.map_comp f g
      _ = assocComp (eraseOrder code (P.compareHom code f))
          (eraseOrder code (P.compareHom code g)) :=
        congrArg₂ assocComp (P.erase_compareHom code f).symm (P.erase_compareHom code g).symm
      _ = _ := (eraseOrder_comp code _ _).symm

private theorem OperatorPresentation.map_bijective {E : Type u} [SmallCategory E]
    (P : OperatorPresentation E C code) (a b : E) :
    Function.Bijective ((P.compare code).map (X := a) (Y := b)) := by
  constructor
  · intro f g h
    apply P.map_injective
    exact (P.erase_compareHom code f).symm.trans
      ((congrArg (eraseOrder code) h).trans (P.erase_compareHom code g))
  · intro f
    obtain ⟨g, hg⟩ := (P.realizes (eraseOrder code f)).1 (eraseOrder_valid code f)
    exact ⟨g, eraseOrder_injective code ((P.erase_compareHom code g).trans hg)⟩

end Comparison


private theorem homLift_iff {E : Type u} [SmallCategory E] (F : E ⥤ FinitePointed.{u})
    {a b : E} {f : F.obj a ⟶ F.obj b} (g : a ⟶ b) : F.IsHomLift f g ↔ F.map g = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ F a b f g h).symm,
    fun h ↦ h ▸ Functor.IsHomLift.map (p := F) g⟩

private theorem reflectStronglyCocartesian {E D : Type u} [SmallCategory E] [SmallCategory D]
    (G : E ⥤ D) (Q : D ⥤ FinitePointed.{u})
    (hG : ∀ a b : E, Function.Bijective (G.map (X := a) (Y := b)))
    {a b : E} {S T : FinitePointed.{u}} {f : S ⟶ T} (g : a ⟶ b)
    (hg : Q.IsStronglyCocartesian f (G.map g)) : (G ⋙ Q).IsStronglyCocartesian f g := by
  have hlift := hg.1
  cases hlift
  refine { toIsHomLift := Functor.IsHomLift.map (p := G ⋙ Q) g, universal_property' := ?_ }
  intro c k ψ hψ
  have hψ' : Q.IsHomLift (Q.map (G.map g) ≫ k) (G.map ψ) :=
    (homLift_iff Q _).2 ((homLift_iff (G ⋙ Q) ψ).1 hψ)
  obtain ⟨χ, ⟨hχ, hcomp⟩, huniq⟩ := hg.universal_property' k (G.map ψ)
  obtain ⟨v, hv⟩ := (hG b c).2 χ
  refine ⟨v, ⟨(homLift_iff (G ⋙ Q) v).2 ?_, (hG a c).1 ?_⟩, ?_⟩
  · exact (congrArg Q.map hv).trans ((homLift_iff Q χ).1 hχ)
  · rw [G.map_comp, hv, hcomp]
  · rintro w ⟨hw, hh⟩
    apply (hG b c).1
    rw [hv]
    exact huniq (G.map w)
      ⟨(homLift_iff Q _).2 ((homLift_iff (G ⋙ Q) w).1 hw), by
        rw [← G.map_comp, hh]⟩

private theorem operators_inertLift {C : Type} {code : C → BMColor}
    {A : (orderedOperad.{u} code).Operators} {N : FinitePointed.{u}} (f : A.1 ⟶ N)
    (hf : FinitePointed.IsInert f) :
    ∃ (B : (orderedOperad.{u} code).Operators) (g : A ⟶ B),
      (orderedOperad code).projection.IsStronglyCocartesian f g := by
  choose s hs using fun j ↦
    Nat.card_eq_one_iff_exists.1 ((FinitePointed.isInert_iff_card_fiber f).1 hf j)
  exact ⟨_, _, Operators.isStronglyCocartesian_lift A f s hs⟩

private theorem operators_toSingleStrong {C : Type} {code : C → BMColor}
    (A : (orderedOperad.{u} code).Operators) (i : ULift.{u} (Fin A.1.arity)) :
    (orderedOperad code).projection.IsStronglyCocartesian (FinitePointed.ρ A.1 i)
      (Operators.toSingle A.2 i) := by
  exact Operators.isStronglyCocartesian_lift A (FinitePointed.ρ A.1 i) _ (FinitePointed.fiberρ_eq i)

private theorem map_homLift {E D : Type u} [SmallCategory E] [SmallCategory D]
    (G : E ⥤ D) (Q : D ⥤ FinitePointed.{u}) {a b : E} {S T : FinitePointed.{u}}
    {f : S ⟶ T} (g : a ⟶ b) (h : (G ⋙ Q).IsHomLift f g) :
    Q.IsHomLift f (G.map g) := by
  cases h
  exact Functor.IsHomLift.map (p := Q) _

/-! ### CoCartesian lifts and decomposition into single colors -/

private theorem operators_family {C : Type} {code : C → BMColor}
    (B : (orderedOperad.{u} code).Operators) :
    let Q := (orderedOperad.{u} code).projection
    ∃ (z : ULift.{u} (Fin (Q.obj B).arity) → (orderedOperad.{u} code).Operators)
      (e : ∀ i, B ⟶ z i),
      (∀ i, Q.IsStronglyCocartesian (FinitePointed.ρ (Q.obj B) i) (e i)) ∧
      ∀ (A : (orderedOperad.{u} code).Operators) (f : Q.obj A ⟶ Q.obj B)
        (g : ∀ i, A ⟶ z i), (∀ i, Q.IsHomLift (f ≫ FinitePointed.ρ (Q.obj B) i) (g i)) →
        ∃! h : A ⟶ B, Q.IsHomLift f h ∧ ∀ i, h ≫ e i = g i := by
  let Q := (orderedOperad.{u} code).projection
  refine ⟨fun i ↦ Operators.single (orderedOperad.{u} code) (B.2 i),
    fun i ↦ Operators.toSingle B.2 i, operators_toSingleStrong B, ?_⟩
  intro A f g hg
  obtain ⟨h, ⟨hf, he⟩, hu⟩ := Operators.existsUnique_comp_toSingle_eq
    (A := A) (X := B.2) f g (fun i ↦ (homLift_iff Q (g i)).1 (hg i))
  exact ⟨h, ⟨(homLift_iff Q h).2 hf, he⟩,
    fun k ⟨hk, he'⟩ ↦ hu k ⟨(homLift_iff Q k).1 hk, he'⟩⟩

private theorem operators_objects {C : Type} {code : C → BMColor}
    (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → (orderedOperad.{u} code).Operators)
    (hz : ∀ i, (orderedOperad.{u} code).projection.obj (z i) = FinitePointed.obj 1) :
    ∃ (B : (orderedOperad.{u} code).Operators) (e : ∀ i, B ⟶ z i),
      (orderedOperad.{u} code).projection.obj B = N ∧
        ∀ i, (orderedOperad.{u} code).projection.IsStronglyCocartesian (FinitePointed.ρ N i) (e i) := by
  choose c hc using fun i ↦ Operators.exists_eq_single (A := z i) (hz i)
  obtain rfl : (fun i ↦ Operators.single (orderedOperad.{u} code) (c i)) = z := funext hc
  let B := Operators.of (orderedOperad.{u} code) N c
  exact ⟨B, fun i ↦ Operators.toSingle c i, rfl, operators_toSingleStrong B⟩

private theorem nerveOperad_of_operatorComparison {E D : Type u} [SmallCategory E] [SmallCategory D]
    (G : E ⥤ D) (Q : D ⥤ FinitePointed.{u})
    (hG : ∀ a b : E, Function.Bijective (G.map (X := a) (Y := b)))
    (hobj : Function.Surjective G.obj)
    (lifts : ∀ (a : D) (N : FinitePointed.{u}) (f : Q.obj a ⟶ N), FinitePointed.IsInert f →
      ∃ (b : D) (g : a ⟶ b), Q.IsStronglyCocartesian f g)
    (family : ∀ b : D, ∃ (z : ULift.{u} (Fin (Q.obj b).arity) → D) (e : ∀ i, b ⟶ z i),
      (∀ i, Q.IsStronglyCocartesian (FinitePointed.ρ (Q.obj b) i) (e i)) ∧
      ∀ (a : D) (f : Q.obj a ⟶ Q.obj b) (g : ∀ i, a ⟶ z i),
        (∀ i, Q.IsHomLift (f ≫ FinitePointed.ρ (Q.obj b) i) (g i)) →
        ∃! h : a ⟶ b, Q.IsHomLift f h ∧ ∀ i, h ≫ e i = g i)
    (objects : ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → D),
      (∀ i, Q.obj (z i) = FinitePointed.obj 1) →
      ∃ (b : D) (e : ∀ i, b ⟶ z i), Q.obj b = N ∧
        ∀ i, Q.IsStronglyCocartesian (FinitePointed.ρ N i) (e i)) :
    Operad.IsInfinityOperad (nerveMap.{u, u} (G ⋙ Q)) := by
  refine Operad.isInfinityOperad_nerveMap.{u} (G ⋙ Q) ?_ ?_ ?_
  · intro a N f hf
    obtain ⟨b, g, hg⟩ := lifts (G.obj a) N f hf
    obtain ⟨b', rfl⟩ := hobj b
    obtain ⟨g', rfl⟩ := (hG a b').2 g
    exact ⟨b', g', reflectStronglyCocartesian G Q hG _ hg⟩
  · intro b
    obtain ⟨z, e, he, hfam⟩ := family (G.obj b)
    choose z' hz' using fun i ↦ hobj (z i)
    obtain rfl : (fun i ↦ G.obj (z' i)) = z := funext hz'
    choose e' he' using fun i ↦ (hG b (z' i)).2 (e i)
    obtain rfl : (fun i ↦ G.map (e' i)) = e := funext he'
    refine ⟨z', e', fun i ↦ reflectStronglyCocartesian G Q hG _ (he i), ?_⟩
    intro a f g hg
    obtain ⟨h, ⟨hbase, hh⟩, hu⟩ := hfam (G.obj a) f (fun i ↦ G.map (g i))
      (fun i ↦ map_homLift G Q _ (hg i))
    obtain ⟨h', rfl⟩ := (hG a b).2 h
    refine ⟨h', ⟨(homLift_iff (G ⋙ Q) h').2 ((homLift_iff Q _).1 hbase), ?_⟩, ?_⟩
    · intro i
      apply (hG a (z' i)).1
      rw [G.map_comp]
      exact hh i
    · rintro k ⟨hk, hk'⟩
      apply (hG a b).1
      exact hu (G.map k) ⟨map_homLift G Q _ hk, fun i ↦
        (G.map_comp k (e' i)).symm.trans (congrArg G.map (hk' i))⟩
  · intro N z hz
    obtain ⟨b, e, hb, he⟩ := objects N (fun i ↦ G.obj (z i)) hz
    obtain ⟨b', rfl⟩ := hobj b
    choose e' he' using fun i ↦ (hG b' (z i)).2 (e i)
    obtain rfl : (fun i ↦ G.map (e' i)) = e := funext he'
    exact ⟨b', e', hb, fun i ↦ reflectStronglyCocartesian G Q hG _ (he i)⟩

private theorem OperatorPresentation.infinityOperad {E : Type u} [SmallCategory E]
    {C : Type} {code : C → BMColor} (P : OperatorPresentation E C code) :
    isInfinityOperad (nerve E) (nerveMap.{u, u} (P.forget ⋙ assocForget)) :=
  nerveOperad_of_operatorComparison (P.compare code) (orderedOperad.{u} code).projection
    (P.map_bijective code) P.obj_surjective (fun a _ f ↦ operators_inertLift (A := a) f)
    operators_family operators_objects

/-! ### The three color families -/

private def lmCode (b : Bool) : BMColor := if b then bmMod else bmAMinus
private def rmCode (b : Bool) : BMColor := if b then bmMod else bmAPlus

private theorem lmWord_iff {I : Type u} (c : I → Bool) (l : List I) (y : Bool) :
    ColorWord (lmCode ∘ c) l (lmCode y) ↔
      (y = false → ∀ i ∈ l, c i = false) ∧
      (y = true → ∃ (ls : List I) (m : I),
        l = ls ++ [m] ∧ (∀ i ∈ ls, c i = false) ∧ c m = true) := by
  unfold ColorWord
  have minus (b : Bool) : lmCode b = bmAMinus ↔ b = false := by cases b <;> decide
  have middle (b : Bool) : lmCode b = bmMod ↔ b = true := by cases b <;> decide
  have plus (b : Bool) : lmCode b ≠ bmAPlus := by cases b <;> decide
  simp only [Function.comp_apply, minus, middle, plus, false_implies, true_and]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hy ↦ ?_⟩
    obtain ⟨ls, m, rs, he, hl, hm, hr⟩ := h' hy
    have hrs : rs = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ hr i hi
    exact ⟨ls, m, by simpa [hrs] using he, hl, hm⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hy ↦ ?_⟩
    obtain ⟨ls, m, he, hl, hm⟩ := h' hy
    exact ⟨ls, m, [], by simpa using he, hl, hm, by simp⟩

private theorem rmWord_iff {I : Type u} (c : I → Bool) (l : List I) (y : Bool) :
    ColorWord (rmCode ∘ c) l (rmCode y) ↔
      (y = false → ∀ i ∈ l, c i = false) ∧
      (y = true → ∃ (m : I) (rs : List I),
        l = m :: rs ∧ c m = true ∧ ∀ i ∈ rs, c i = false) := by
  unfold ColorWord
  have minus (b : Bool) : rmCode b ≠ bmAMinus := by cases b <;> decide
  have middle (b : Bool) : rmCode b = bmMod ↔ b = true := by cases b <;> decide
  have plus (b : Bool) : rmCode b = bmAPlus ↔ b = false := by cases b <;> decide
  simp only [Function.comp_apply, minus, middle, plus, false_implies, true_and]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hy ↦ ?_⟩
    obtain ⟨ls, m, rs, he, hl, hm, hr⟩ := h' hy
    have hls : ls = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ hl i hi
    exact ⟨m, rs, by simpa [hls] using he, hm, hr⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hy ↦ ?_⟩
    obtain ⟨m, rs, he, hm, hr⟩ := h' hy
    exact ⟨[], m, rs, he, by simp, hm, hr⟩

private def lmPresentation : OperatorPresentation LMObj.{u} Bool lmCode where
  forget :=
    { obj := fun a ↦ ⟨a.base⟩
      map := fun f ↦ f.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  color a := a.isModule
  obj_surjective := fun ⟨s, c⟩ ↦ ⟨⟨s, c⟩, rfl⟩
  map_injective := fun {_ _} {_ _} h ↦ Subtype.ext h
  realizes := by
    intro a b f
    simp only [lmWord_iff]
    constructor
    · intro h
      refine ⟨⟨f, ⟨fun i j hi hij ↦ ?_, fun j ↦ (h j).2⟩⟩, rfl⟩
      cases hj : b.isModule j
      · have hf := (h j).1 hj i ((f.2.2 j i).2 hij)
        simp [hi] at hf
      · rfl
    · rintro ⟨g, rfl⟩ j
      refine ⟨fun hj i hi ↦ ?_, g.2.2 j⟩
      cases h : a.isModule i
      · rfl
      · have hb := g.2.1 i j h ((g.1.2.2 j i).1 hi)
        simp [hj] at hb

private def rmPresentation : OperatorPresentation RMObj.{u} Bool rmCode where
  forget :=
    { obj := fun a ↦ ⟨a.base⟩
      map := fun f ↦ f.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  color a := a.isModule
  obj_surjective := fun ⟨s, c⟩ ↦ ⟨⟨s, c⟩, rfl⟩
  map_injective := fun {_ _} {_ _} h ↦ Subtype.ext h
  realizes := by
    intro a b f
    simp only [rmWord_iff]
    constructor
    · intro h
      refine ⟨⟨f, ⟨fun i j hi hij ↦ ?_, fun j ↦ (h j).2⟩⟩, rfl⟩
      cases hj : b.isModule j
      · have hf := (h j).1 hj i ((f.2.2 j i).2 hij)
        simp [hi] at hf
      · rfl
    · rintro ⟨g, rfl⟩ j
      refine ⟨fun hj i hi ↦ ?_, g.2.2 j⟩
      cases h : a.isModule i
      · rfl
      · have hb := g.2.1 i j h ((g.1.2.2 j i).1 hi)
        simp [hj] at hb

private def bmPresentation : OperatorPresentation BMObj.{u} BMColor id where
  forget :=
    { obj := fun a ↦ ⟨a.base⟩
      map := fun f ↦ f.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  color a := a.color
  obj_surjective := fun ⟨s, c⟩ ↦ ⟨⟨s, c⟩, rfl⟩
  map_injective := fun {_ _} {_ _} h ↦ Subtype.ext h
  realizes := by
    intro a b f
    constructor
    · intro h
      have h' (j) := h j
      exact ⟨⟨f, ⟨fun j ↦ (h' j).1, fun j ↦ (h' j).2.1, fun j ↦ (h' j).2.2⟩⟩, rfl⟩
    · rintro ⟨g, rfl⟩ j
      exact ⟨g.2.1 j, g.2.2.1 j, g.2.2.2 j⟩

private theorem lm_operad : isInfinityOperad LM.{u} lmMap :=
  lmPresentation.infinityOperad

private theorem rm_operad : isInfinityOperad RM.{u} rmMap :=
  rmPresentation.infinityOperad

private theorem bm_operad : isInfinityOperad BM.{u} bmMap :=
  bmPresentation.infinityOperad

private theorem singletonWord {I : Type u} (c : I → BMColor) (i : I) (y : BMColor)
    (h : ColorWord c [i] y) : c i = y := by
  obtain ⟨ha, hb, hc⟩ := h
  rcases color_cases y with e | e | e
  · exact (ha e i List.mem_cons_self).trans e.symm
  · obtain ⟨ls, m, rs, he, _, hm, _⟩ := hc e
    have hmem : m ∈ [i] := he.symm ▸ (by simp : m ∈ ls ++ [m] ++ rs)
    exact (List.mem_singleton.1 hmem) ▸ hm.trans e.symm
  · exact (hb e i List.mem_cons_self).trans e.symm

private theorem bmOperators_stronglyCocartesian
    {A B : (orderedOperad.{u} (id : BMColor → BMColor)).Operators} (f : A ⟶ B)
    (hf : FinitePointed.IsInert f.1) :
    (orderedOperad (id : BMColor → BMColor)).projection.IsStronglyCocartesian f.1 f := by
  obtain ⟨N, Y⟩ := B
  obtain ⟨base, fibers⟩ := f
  change A.1 ⟶ N at base
  change FinitePointed.IsInert base at hf
  choose s hs using fun j ↦
    Nat.card_eq_one_iff_exists.1 ((FinitePointed.isInert_iff_card_fiber base).1 hf j)
  have hlist (j) : (fibers j).1 = [s j] :=
    completeSingleton (s j) _ (fibers j).2.1 ((fibers j).2.2.1 _) (fun i _ ↦ hs j i)
  have hcolor : Y = fun j ↦ A.2 (s j).1 := by
    funext j
    have h := (fibers j).2.2.2
    rw [hlist j] at h
    exact (singletonWord (fun i : FinitePointed.Fiber base j ↦ A.2 i.1) (s j) (Y j) h).symm
  subst Y
  have hc := Operators.isStronglyCocartesian_lift A base s hs
  have he : (⟨base, fibers⟩ : A ⟶ Operators.of (orderedOperad (id : BMColor → BMColor))
      N (fun j ↦ A.2 (s j).1)) = Operators.lift A base s hs := by
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ Subtype.ext ?_))
    rw [hlist j]
    symm
    exact completeSingleton (s j) _ ((Operators.lift A base s hs).2 j).2.1
      (((Operators.lift A base s hs).2 j).2.2.1 _) (fun i _ ↦ hs j i)
  exact he.symm ▸ hc

private theorem bmStronglyCocartesian {X Y : BMObj.{u}} (f : X ⟶ Y)
    (hf : inert (bmForget.map f)) : bmForget.IsStronglyCocartesian (bmForget.map f) f := by
  let G := bmPresentation.{u}.compare id
  let Q := (orderedOperad.{u} (id : BMColor → BMColor)).projection
  change (G ⋙ Q).IsStronglyCocartesian (bmForget.map f) f
  exact reflectStronglyCocartesian G Q (bmPresentation.map_bijective id) f
    (bmOperators_stronglyCocartesian (G.map f) hf)

/-! ### Inertia of the pairing on native edges -/

private theorem inertPreimage {S T : FinitePointed.{u}} {f : S ⟶ T} (hf : inert f)
    (j : ULift.{u} (Fin T.arity)) :
    ∃ i : ULift.{u} (Fin S.arity), f.toFun (some i) = some j := by
  obtain ⟨x, hx, _⟩ := hf j
  cases x with
  | none => rw [f.map_point] at hx; cases hx
  | some i => exact ⟨i, hx⟩

private theorem prBaseMap_inert {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : LMHom X X') (β : RMHom Y Y')
    (hα : inert α.1.1.1) (hβ : inert β.1.1.1)
    (hcα : ∀ i j, α.1.1.1.toFun (some i) = some j → X.isModule i = X'.isModule j)
    (hcβ : ∀ i j, β.1.1.1.toFun (some i) = some j → Y.isModule i = Y'.isModule j) :
    inert (prBaseMap α β) := by
  intro k
  let p := prPair X' Y' k
  obtain ⟨i, hi⟩ := inertPreimage hα (⟨p.1⟩)
  obtain ⟨j, hj⟩ := inertPreimage hβ (⟨p.2⟩)
  have hmem : (i.down, j.down) ∈ prElems X Y := by
    rw [mem_prElems, hcα i _ hi, hcβ j _ hj]
    exact (mem_prElems X' Y' p).1 (prPair_mem X' Y' k)
  let l := prIdx X Y (i.down, j.down) hmem
  have hl : (prBaseMap α β).toFun (some l) = some k := by
    apply (prBaseMap_eq_some_iff α β l k).2
    rw [prPair_prIdx]
    exact ⟨hi, hj⟩
  refine ⟨some l, hl, ?_⟩
  intro a ha
  cases a with
  | none => rw [(prBaseMap α β).map_point] at ha; cases ha
  | some a =>
    obtain ⟨ha₁, ha₂⟩ := (prBaseMap_eq_some_iff α β a k).1 ha
    have hi' := Option.some.inj ((hα ⟨p.1⟩).unique ha₁ hi)
    have hj' := Option.some.inj ((hβ ⟨p.2⟩).unique ha₂ hj)
    apply congrArg some
    have he : prPair X Y a = (i.down, j.down) :=
      Prod.ext (congrArg ULift.down hi') (congrArg ULift.down hj')
    have he' : ∀ (q : Fin X.base.arity × Fin Y.base.arity) (hq : q ∈ prElems X Y),
        q = (i.down, j.down) → prIdx X Y q hq = l := by
      rintro _ _ rfl
      rfl
    exact (prIdx_prPair X Y a).symm.trans (he' _ (prPair_mem X Y a) he)

private theorem lm_color_of_inert {X X' : LMObj.{u}} (α : LMHom X X') (hα : inert α.1.1.1)
    (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin X'.base.arity))
    (hij : α.1.1.1.toFun (some i) = some j) : X.isModule i = X'.isModule j := by
  cases h : X'.isModule j
  · cases h' : X.isModule i
    · rfl
    · exact Bool.noConfusion (h.symm.trans (α.2.1 i j h' hij))
  · obtain ⟨es, m, hm, _, hmod⟩ := α.2.2 j h
    have hmem : m ∈ α.1.1.2 j := by simp [hm]
    have heq := Option.some.inj ((hα j).unique hij ((α.1.2.2 j m).1 hmem))
    simpa only [heq] using hmod

private theorem rm_color_of_inert {Y Y' : RMObj.{u}} (β : RMHom Y Y') (hβ : inert β.1.1.1)
    (i : ULift.{u} (Fin Y.base.arity)) (j : ULift.{u} (Fin Y'.base.arity))
    (hij : β.1.1.1.toFun (some i) = some j) : Y.isModule i = Y'.isModule j := by
  cases h : Y'.isModule j
  · cases h' : Y.isModule i
    · rfl
    · exact Bool.noConfusion (h.symm.trans (β.2.1 i j h' hij))
  · obtain ⟨m, es, hm, hmod, _⟩ := β.2.2 j h
    have hmem : m ∈ β.1.1.2 j := by simp [hm]
    have heq := Option.some.inj ((hβ j).unique hij ((β.1.2.2 j m).1 hmem))
    simpa only [heq] using hmod

private theorem exists_nerveEdge {C : Type u} [SmallCategory C]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve C) : ∃ (a b : C) (f : a ⟶ b), e = nerveEdge f := by
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨a, b, f, SSet.yonedaEquiv.injective (hf.trans (Equiv.apply_symm_apply _ _).symm)⟩

private theorem inert_of_nerveEdge {C : Type u} [SmallCategory C] (F : C ⥤ FinitePointed.{u})
    {a b : C} (f : a ⟶ b) (hf : inertEdge (nerveMap.{u, u} F) (nerveEdge.{u} f)) : inert (F.map f) := by
  obtain ⟨⟨M, N, g, hg, hgi⟩, _⟩ := hf
  have hmap : nerveEdge.{u} f ≫ nerveMap.{u, u} F = nerveEdge.{u} (F.map f) := by
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F f))
  rw [hmap] at hg
  have hg' : ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ g :=
    SSet.yonedaEquiv.symm.injective hg
  have hM : F.obj a = M := congrArg (fun t : ComposableArrows FinitePointed 1 ↦ t.obj 0) hg'
  have hN : F.obj b = N := congrArg (fun t : ComposableArrows FinitePointed 1 ↦ t.obj 1) hg'
  subst M N
  rwa [Quasicategory.mk₁_injective hg']

private theorem prMap_nerveEdge {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : X ⟶ X') (β : Y ⟶ Y') :
    lift (nerveEdge α) (nerveEdge β) ≫ prMap = nerveEdge (prHom α β) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hl := SSet.yonedaEquiv_comp (lift (nerveEdge α) (nerveEdge β)) (fst LM RM)
  have hr := SSet.yonedaEquiv_comp (lift (nerveEdge α) (nerveEdge β)) (snd LM RM)
  rw [CartesianMonoidalCategory.lift_fst] at hl
  rw [CartesianMonoidalCategory.lift_snd] at hr
  change nerveBifunctorSimplex prFunctor
    ((fst LM RM).app _ (SSet.yonedaEquiv (lift (nerveEdge α) (nerveEdge β))))
    ((snd LM RM).app _ (SSet.yonedaEquiv (lift (nerveEdge α) (nerveEdge β)))) = _
  rw [← hl, ← hr]
  have eα : SSet.yonedaEquiv (nerveEdge α) = ComposableArrows.mk₁ α :=
    Equiv.apply_symm_apply _ _
  have eβ : SSet.yonedaEquiv (nerveEdge β) = ComposableArrows.mk₁ β :=
    Equiv.apply_symm_apply _ _
  refine (congrArg₂ (nerveBifunctorSimplex prFunctor) eα eβ).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (prHom α β : prObj X Y ⟶ prObj X' Y') = 𝟙 (prObj X Y : BMObj.{u}) ≫ (prHom α β : prObj X Y ⟶ prObj X' Y') ≫ 𝟙 (prObj X' Y' : BMObj.{u})
  simp

private theorem pairing_preserves_inert
    (bmCocartesian : ∀ {X Y : BMObj.{u}} (f : X ⟶ Y), inert (bmForget.map f) →
      IsCocartesianEdge bmMap (nerveEdge f))
    (e₁ : (Δ[1] : SSet.{u}) ⟶ LM.{u}) (e₂ : (Δ[1] : SSet.{u}) ⟶ RM.{u})
    (h₁ : inertEdge lmMap e₁) (h₂ : inertEdge rmMap e₂) :
    inertEdge bmMap (lift e₁ e₂ ≫ prMap) := by
  obtain ⟨X, X', α, rfl⟩ := exists_nerveEdge e₁
  obtain ⟨Y, Y', β, rfl⟩ := exists_nerveEdge e₂
  have hα := inert_of_nerveEdge lmForget α h₁
  have hβ := inert_of_nerveEdge rmForget β h₂
  have h : inert (bmForget.map (prHom α β)) :=
    prBaseMap_inert α β hα hβ (lm_color_of_inert α hα) (rm_color_of_inert β hβ)
  rw [prMap_nerveEdge]
  exact ⟨⟨_, _, _, Quasicategory.nerveEdge_comp_nerveMap bmForget _, h⟩,
    bmCocartesian _ h⟩

/-- Higher Algebra, Construction 4.3.2.1. The native bimodule pairing has the stated strict
slices and preserves pairs of inert edges. Its three categories of operators give ∞-operads. -/
theorem bimodulePairingConstruction : HASpec.bimodulePairingConstruction.{u} := by
  refine ⟨lm_operad, rm_operad, bm_operad, pairingSlices.1, pairingSlices.2, ?_⟩
  refine pairing_preserves_inert (fun {_ _} f hf ↦ ?_)
  exact @HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap _ _ _ _ bmForget _ _ f
    (bmStronglyCocartesian f hf)

end HABook
