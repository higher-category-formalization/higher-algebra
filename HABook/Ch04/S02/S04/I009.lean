module

public import HASpec.Ch04.S02.S04.I009
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S01.S03.I019
import all HABook.Ch04.S02.S02.I008
import all HABook.Ch04.S02.S02.I012
import all HABook.Ch04.S02.S02.I016
import all HABook.Ch04.S02.S02.I020
import all HASpec.Ch04.S05.S01.I003
import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FreeResolution
import HigherAlgebra.Fibrations.InitialVertexSections
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.RelativeCocartesianEdge
import HigherAlgebra.Operad.UnitalAlgebrasUnder
import all HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherAlgebra.Quasicategory.MapsOverConeRestriction
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import all HigherAlgebra.Quasicategory.MapsOverPrecompositionFibers
import all HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.OverMappingPrecomposition
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Flatten
import Mathlib.Order.RelClasses

/-!
# Modules over a trivial algebra

The statement uses an encoding of `LM⊗` in which a morphism carries, for each element of the target,
the list of the elements of its fiber. Corollary 4.2.2.16 uses the encoding with a strict linear
order on each fiber. A list without repetitions is the same as a linear order on its set of
elements, so the two encodings are isomorphic. This is the first section.

Let `A` be an algebra whose unit is an equivalence. By Corollary 4.2.2.16 the left modules over `A`
are the `A∞`-left modules over the restriction of `A` to `N(Δᵒᵖ)`. These are the sections over
`N(Δᵒᵖ) × Δ¹` with that restriction that send every edge to a coCartesian edge. The sections over
`N(Δᵒᵖ)` with this property form a contractible simplicial set, because `[0]` is initial and lies
over `⟨0⟩`. The object `([0], 0)` is initial as well, so evaluation there is an equivalence to the
fiber over `m`.
-/

section

open CategoryTheory HigherAlgebra

universe u

namespace HABook.LeftModuleEncodings

open HASpec

section Lists

variable {α : Type*} {l : List α} {x y z : α}

private theorem pair_cons {a : α} :
    List.Sublist [x, y] (a :: l) ↔ List.Sublist [x, y] l ∨ x = a ∧ y ∈ l := by
  rw [List.sublist_cons_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨r, hr, hs⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hr
    exact ⟨rfl, List.singleton_sublist.1 hs⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨[y], rfl, List.singleton_sublist.2 hy⟩

private theorem mem_of_pair (h : List.Sublist [x, y] l) : x ∈ l ∧ y ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

private theorem pair_irrefl (hl : l.Nodup) : ¬ List.Sublist [x, x] l := fun h ↦ by
  simpa using hl.sublist h

private theorem pair_trans (hl : l.Nodup) (h : List.Sublist [x, y] l)
    (h' : List.Sublist [y, z] l) : List.Sublist [x, z] l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [pair_cons] at h h' ⊢
    rcases h' with h' | ⟨rfl, hz⟩
    · rcases h with h | ⟨rfl, hy⟩
      · exact Or.inl (ih hl.2 h h')
      · exact Or.inr ⟨rfl, (mem_of_pair h').2⟩
    · rcases h with h | ⟨rfl, hy⟩
      · exact absurd (mem_of_pair h).2 hl.1
      · exact absurd hy hl.1

private theorem pair_total (hx : x ∈ l) (hy : y ∈ l) (h : x ≠ y) :
    List.Sublist [x, y] l ∨ List.Sublist [y, x] l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [pair_cons, pair_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd rfl h
      · exact Or.inl (Or.inr ⟨rfl, hy⟩)
    · rcases List.mem_cons.1 hy with hy | hy
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
      · exact (ih hx hy).imp Or.inl Or.inl

end Lists

/-- The linear orders on the fibers given by the lists of a morphism. -/
private def orderHom {X Y : FreeLeftModules.AssocObj.{u}} (f : FreeLeftModules.AssocHom X Y) :
    Ch04S05S01.AssocHom ⟨X.base⟩ ⟨Y.base⟩ where
  toFinStar := f.1.1
  lt x y := ∃ j, List.Sublist [x, y] (f.1.2 j)
  same_fiber := fun ⟨j, h⟩ ↦
    ⟨j, (f.2.2 j _).1 (mem_of_pair h).1, (f.2.2 j _).1 (mem_of_pair h).2⟩
  irrefl _ := fun ⟨j, h⟩ ↦ pair_irrefl (f.2.1 j) h
  trans := by
    rintro x y z ⟨j, h⟩ ⟨k, h'⟩
    obtain rfl : j = k := Option.some.inj
      (((f.2.2 j _).1 (mem_of_pair h).2).symm.trans ((f.2.2 k _).1 (mem_of_pair h').1))
    exact ⟨j, pair_trans (f.2.1 j) h h'⟩
  total {x y i} hx hy h :=
    (pair_total ((f.2.2 i x).2 hx) ((f.2.2 i y).2 hy) h).imp (⟨i, ·⟩) (⟨i, ·⟩)

/-- Two morphisms agree if they have the same map and one order contains the other. -/
private theorem hom_ext_of_le {M N : Ch04S05S01.AssocOperad.{u}} {f g : Ch04S05S01.AssocHom M N}
    (h : f.toFinStar = g.toFinStar) (h' : ∀ x y, f.lt x y → g.lt x y) : f = g := by
  refine Ch04S05S01.AssocHom.ext h fun x y ↦ ⟨h' x y, fun hg ↦ ?_⟩
  obtain ⟨i, hx, hy⟩ := g.same_fiber hg
  have hne : x ≠ y := fun e ↦ g.irrefl y (e ▸ hg)
  exact (f.total (h ▸ hx) (h ▸ hy) hne).resolve_right fun hf ↦
    g.irrefl x (g.trans hg (h' _ _ hf))

/-- From lists to linear orders, on `Assoc⊗`. -/
private def assocOrder : FreeLeftModules.AssocObj.{u} ⥤ Ch04S05S01.AssocOperad.{u} where
  obj X := ⟨X.base⟩
  map f := orderHom f
  map_id X := (hom_ext_of_le (f := Ch04S05S01.AssocHom.id ⟨X.base⟩)
    (g := orderHom (FreeLeftModules.assocId X)) rfl fun _ _ h ↦ h.elim).symm
  map_comp {X Y Z} f g := by
    refine (hom_ext_of_le (f := Ch04S05S01.AssocHom.comp (orderHom f) (orderHom g))
      (g := orderHom (FreeLeftModules.assocComp f g)) rfl ?_).symm
    rintro x y ⟨i, j, hi, hj, ⟨k, h⟩ | ⟨rfl, ⟨k, hk⟩, ⟨j, h⟩⟩⟩
    · refine ⟨k, ?_⟩
      refine List.Sublist.trans ?_ (h.flatMap f.1.2)
      have := List.Sublist.append (List.singleton_sublist.2 ((f.2.2 i x).2 hi))
        (List.singleton_sublist.2 ((f.2.2 j y).2 hj))
      simpa using this
    · obtain rfl : i = j := Option.some.inj (hi.symm.trans ((f.2.2 j _).1 (mem_of_pair h).1))
      refine ⟨k, h.trans ?_⟩
      have := (List.singleton_sublist.2 ((g.2.2 k i).2 hk)).flatMap f.1.2
      rwa [List.flatMap_singleton] at this

private instance : assocOrder.{u}.Faithful where
  map_injective {X Y f g} h := by
    have h₁ : f.1.1 = g.1.1 := congrArg Ch04S05S01.AssocHom.toFinStar h
    have h₂ (x y) : (∃ j, List.Sublist [x, y] (f.1.2 j)) ↔ ∃ j, List.Sublist [x, y] (g.1.2 j) :=
      iff_of_eq (congrArg
        (fun k : Ch04S05S01.AssocHom ⟨X.base⟩ ⟨Y.base⟩ ↦ k.lt x y) h)
    refine Subtype.ext (Prod.ext h₁ (funext fun j ↦ ?_))
    have hp : (f.1.2 j).Perm (g.1.2 j) :=
      (List.perm_ext_iff_of_nodup (f.2.1 j) (g.2.1 j)).2 fun i ↦ by
        rw [f.2.2 j i, g.2.2 j i, h₁]
    refine hp.eq_of_pairwise (le := fun x y ↦ ∃ j, List.Sublist [x, y] (f.1.2 j)) ?_
      (List.pairwise_iff_forall_sublist.2 fun h ↦ ⟨j, h⟩)
      (List.pairwise_iff_forall_sublist.2 fun h ↦ (h₂ _ _).2 ⟨j, h⟩)
    intro x y _ _ hx hy
    exact ((orderHom f).irrefl x ((orderHom f).trans hx hy)).elim

/-- A finite type with a strict linear order is listed in increasing order. -/
private theorem exists_sorted {T : Type u} [Finite T] (r : T → T → Prop) [IsStrictTotalOrder T r] :
    ∃ l : List T, l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise r := by
  classical
  have := Fintype.ofFinite T
  let _ : LinearOrder T := linearOrderOfSTO r
  exact ⟨(Finset.univ : Finset T).sort (· ≤ ·), Finset.sort_nodup _ _,
    fun a ↦ (Finset.mem_sort _).2 (Finset.mem_univ a),
    (Finset.sortedLT_sort (Finset.univ : Finset T)).pairwise⟩

/-- Every strict linear order on the fibers comes from lists. -/
private theorem exists_orderHom {X Y : FreeLeftModules.AssocObj.{u}}
    (g : Ch04S05S01.AssocHom ⟨X.base⟩ ⟨Y.base⟩) : ∃ f : FreeLeftModules.AssocHom X Y,
      orderHom f = g := by
  classical
  have key (j : ULift.{u} (Fin Y.base.arity)) : ∃ l : List (ULift.{u} (Fin X.base.arity)),
      l.Nodup ∧ (∀ i, i ∈ l ↔ g.toFinStar.toFun (some i) = some j) ∧ l.Pairwise g.lt := by
    let T := {i : ULift.{u} (Fin X.base.arity) // g.toFinStar.toFun (some i) = some j}
    let r : T → T → Prop := fun a b ↦ g.lt a.1 b.1
    have : IsStrictTotalOrder T r :=
      { irrefl := fun a ↦ g.irrefl a.1
        trans := fun _ _ _ ↦ g.trans
        trichotomous := fun a b h h' ↦ by
          by_contra hne
          exact (g.total a.2 b.2 fun e ↦ hne (Subtype.ext e)).elim h h' }
    obtain ⟨l, hl, hm, hp⟩ := exists_sorted r
    refine ⟨l.map Subtype.val, hl.map Subtype.val_injective, fun i ↦ ?_, List.pairwise_map.2 hp⟩
    rw [List.mem_map]
    exact ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨i, h⟩, hm _, rfl⟩⟩
  choose l hl hm hp using key
  refine ⟨⟨(g.toFinStar, l), hl, hm⟩, hom_ext_of_le rfl ?_⟩
  rintro x y ⟨j, h⟩
  exact List.pairwise_iff_forall_sublist.1 (hp j) h

private instance : assocOrder.{u}.Full where
  map_surjective g := exists_orderHom g

/-- From lists to linear orders, on `LM⊗`. -/
private def lmOrder : FreeLeftModules.LMObj.{u} ⥤ Ch04S05S01.LMOperad.{u} where
  obj X := ⟨X.base, {i | X.isModule i = true}⟩
  map {X Y} f :=
    { toAssoc := orderHom f.1
      maps_marked := fun {s t} hs h ↦ f.2.1 s t hs h
      unique_marked := fun {t} ht ↦ by
        obtain ⟨es, m, hl, hes, hm⟩ := f.2.2 t ht
        refine ⟨m, ⟨hm, (f.1.2.2 t m).1 (by rw [hl]; simp)⟩, fun s ⟨hs, hst⟩ ↦ ?_⟩
        have h := (f.1.2.2 t s).2 hst
        rw [hl, List.mem_append, List.mem_singleton] at h
        exact h.resolve_left fun h' ↦ by
          have h₁ := hes s h'
          have h₂ : X.isModule s = true := hs
          rw [h₂] at h₁
          cases h₁
      marked_is_max := fun {s t x} hs ht hst hxt hne ↦ by
        obtain ⟨es, m, hl, hes, hm⟩ := f.2.2 t ht
        have mem {i} (hi : f.1.1.1.toFun (some i) = some t) : i ∈ es ∨ i = m := by
          have h := (f.1.2.2 t i).2 hi
          rwa [hl, List.mem_append, List.mem_singleton] at h
        have hsm : s = m := (mem hst).resolve_left fun h' ↦ by
          have h₁ := hes s h'
          have h₂ : X.isModule s = true := hs
          rw [h₂] at h₁
          cases h₁
        subst hsm
        refine ⟨t, ?_⟩
        rw [hl]
        exact List.Sublist.append (List.singleton_sublist.2 ((mem hxt).resolve_right hne))
          (List.Sublist.refl [s]) }
  map_id X := Ch04S05S01.LMHom.ext (assocOrder.map_id ⟨X.base⟩)
  map_comp f g := Ch04S05S01.LMHom.ext (assocOrder.map_comp f.1 g.1)

private instance : lmOrder.{u}.Faithful where
  map_injective h :=
    Subtype.ext (assocOrder.map_injective (congrArg Ch04S05S01.LMHom.toAssoc h))

private instance : lmOrder.{u}.Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := exists_orderHom (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) g.toAssoc
    have h₁ : f.1.1 = g.toAssoc.toFinStar := congrArg Ch04S05S01.AssocHom.toFinStar hf
    have h₂ (x y) : (∃ j, List.Sublist [x, y] (f.1.2 j)) ↔ g.toAssoc.lt x y :=
      iff_of_eq (congrArg
        (fun k : Ch04S05S01.AssocHom ⟨X.base⟩ ⟨Y.base⟩ ↦ k.lt x y) hf)
    refine ⟨⟨f, fun i j hi hij ↦ g.maps_marked hi (h₁ ▸ hij), fun j hj ↦ ?_⟩,
      Ch04S05S01.LMHom.ext hf⟩
    obtain ⟨m, ⟨hm, hmj⟩, hu⟩ := g.unique_marked (t := j) hj
    have hmem : m ∈ f.1.2 j := (f.2.2 j m).2 (h₁ ▸ hmj)
    obtain ⟨es, r, hl⟩ := List.append_of_mem hmem
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons b r =>
        have hb : b ∈ f.1.2 j := by
          rw [hl]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hbm : b ≠ m := by
          rintro rfl
          have := f.2.1 j
          rw [hl] at this
          exact (List.nodup_cons.1 (List.nodup_append.1 this).2.1).1 List.mem_cons_self
        have h₃ := g.marked_is_max hm hj hmj (h₁ ▸ (f.2.2 j b).1 hb) hbm
        refine (g.toAssoc.irrefl m (g.toAssoc.trans ((h₂ m b).1 ⟨j, ?_⟩) h₃)).elim
        rw [hl]
        exact (((List.nil_sublist r).cons_cons b).cons_cons m).trans
          (List.sublist_append_right es (m :: b :: r))
    subst hr
    refine ⟨es, m, hl, fun i hi ↦ ?_, hm⟩
    have hij : g.toAssoc.toFinStar.toFun (some i) = some j :=
      h₁ ▸ (f.2.2 j i).1 (by
        rw [hl]
        exact List.mem_append_left _ hi)
    cases hx : X.isModule i with
    | false => rfl
    | true =>
      obtain rfl : i = m := hu i ⟨hx, hij⟩
      have := f.2.1 j
      rw [hl] at this
      exact ((List.nodup_append.1 this).2.2 i hi i List.mem_cons_self rfl).elim

/-- The lists of a morphism that is given by linear orders. -/
private noncomputable def listHom {M N : Ch04S05S01.AssocOperad.{u}} (g : M ⟶ N) :
    (⟨M.obj⟩ : FreeLeftModules.AssocObj.{u}) ⟶ ⟨N.obj⟩ :=
  (exists_orderHom (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) g).choose

private theorem map_listHom {M N : Ch04S05S01.AssocOperad.{u}} (g : M ⟶ N) :
    assocOrder.map (listHom g) = g :=
  (exists_orderHom (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) g).choose_spec

/-- From linear orders to lists, on `Assoc⊗`. -/
private noncomputable def assocList :
    Ch04S05S01.AssocOperad.{u} ⥤ FreeLeftModules.AssocObj.{u} where
  obj M := ⟨M.obj⟩
  map g := listHom g
  map_id M := assocOrder.map_injective ((map_listHom _).trans (assocOrder.map_id ⟨M.obj⟩).symm)
  map_comp g h := assocOrder.map_injective ((map_listHom _).trans
    ((congrArg₂ (· ≫ ·) (map_listHom g) (map_listHom h)).symm.trans
      (assocOrder.map_comp (listHom g) (listHom h)).symm))

private theorem assocOrder_assocList : assocOrder.{u} ⋙ assocList = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq (assocOrder.map_injective (map_listHom (assocOrder.map f)))

private theorem assocList_assocOrder : assocList.{u} ⋙ assocOrder = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ g ↦ heq_of_eq (map_listHom g)

/-- Two morphisms between equal objects of `LM⊗` agree if their underlying morphisms agree. -/
private theorem lm_map_ext {C : Type u} [SmallCategory C] {F G : C ⥤ Ch04S05S01.LMOperad.{u}}
    (h : ∀ X, F.obj X = G.obj X) (h' : F ⋙ Ch04S05S01.lmToAssoc = G ⋙ Ch04S05S01.lmToAssoc) :
    F = G :=
  CategoryTheory.Functor.ext h fun X Y f ↦ by
    have : Ch04S05S01.lmToAssoc.{u}.Faithful := ⟨fun h ↦ Ch04S05S01.LMHom.ext h⟩
    apply Ch04S05S01.lmToAssoc.map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h' f

open Classical in
/-- The object of `LMObj` with a given set of marked elements. -/
private noncomputable def lmListObj (M : Ch04S05S01.LMOperad.{u}) : FreeLeftModules.LMObj.{u} :=
  ⟨M.obj, fun i ↦ decide (i ∈ M.marked)⟩

private theorem lmOrder_obj_lmListObj (M : Ch04S05S01.LMOperad.{u}) :
    lmOrder.obj (lmListObj M) = M :=
  congrArg (Ch04S05S01.LMOperad.mk M.obj) (Set.ext fun _ ↦ by
    classical
    exact decide_eq_true_iff)

private theorem lmListObj_lmOrder_obj (X : FreeLeftModules.LMObj.{u}) :
    lmListObj (lmOrder.obj X) = X :=
  congrArg (FreeLeftModules.LMObj.mk X.base) (funext fun i ↦ by
    classical
    exact Bool.eq_iff_iff.2 decide_eq_true_iff)

/-- From linear orders to lists, on `LM⊗`. -/
private noncomputable def lmList : Ch04S05S01.LMOperad.{u} ⥤ FreeLeftModules.LMObj.{u} where
  obj := lmListObj
  map {M N} g := lmOrder.preimage (eqToHom (lmOrder_obj_lmListObj M) ≫ g ≫
    eqToHom (lmOrder_obj_lmListObj N).symm)
  map_id M := lmOrder.map_injective (by simp)
  map_comp g h := lmOrder.map_injective (by simp)

private theorem lmList_lmOrder : lmList.{u} ⋙ lmOrder = 𝟭 _ :=
  CategoryTheory.Functor.ext lmOrder_obj_lmListObj fun _ _ _ ↦ lmOrder.map_preimage _

private theorem map_eqToHom_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X X' Y Y' : C} (h : X' = X) (f : X ⟶ Y) (h' : Y = Y') :
    F.map (eqToHom h ≫ f ≫ eqToHom h') =
      eqToHom (congrArg F.obj h) ≫ F.map f ≫ eqToHom (congrArg F.obj h') := by
  subst h h'
  simp

private theorem lmOrder_lmList : lmOrder.{u} ⋙ lmList = 𝟭 _ :=
  CategoryTheory.Functor.ext lmListObj_lmOrder_obj fun X Y f ↦ lmOrder.map_injective
    ((lmOrder.map_preimage _).trans (map_eqToHom_comp lmOrder (lmListObj_lmOrder_obj X) f
      (lmListObj_lmOrder_obj Y).symm).symm)

/-- The two encodings of `Assoc⊗` have isomorphic nerves. -/
private noncomputable def assocEncodingIso : FreeLeftModules.Assoc.{u} ≅ Ch04S05S01.assocNerve.{u} where
  hom := nerveMap assocOrder
  inv := nerveMap assocList
  hom_inv_id := congrArg (fun F ↦ nerveMap F) assocOrder_assocList
  inv_hom_id := congrArg (fun F ↦ nerveMap F) assocList_assocOrder

/-- The two encodings of `LM⊗` have isomorphic nerves. -/
private noncomputable def lmEncodingIso : FreeLeftModules.LM.{u} ≅ Ch04S05S01.lmNerve.{u} where
  hom := nerveMap lmOrder
  inv := nerveMap lmList
  hom_inv_id := congrArg (fun F ↦ nerveMap F) lmOrder_lmList
  inv_hom_id := congrArg (fun F ↦ nerveMap F) lmList_lmOrder

/-- The isomorphisms are compatible with the inclusions `Assoc⊗ ⟶ LM⊗`. -/
private theorem assocIncl_lmEncodingIso_hom :
    FreeLeftModules.assocIncl.{u} ≫ lmEncodingIso.hom =
      assocEncodingIso.hom ≫ Ch04S05S01.assocToLMMap :=
  congrArg (fun F ↦ nerveMap F) (show FreeLeftModules.assocToLM.{u} ⋙ lmOrder =
      assocOrder ⋙ Ch04S05S01.assocToLM from
    lm_map_ext (fun X ↦ congrArg (Ch04S05S01.LMOperad.mk X.base)
      (Set.eq_empty_of_forall_notMem fun _ h ↦ by cases h)) rfl)

/-- The isomorphism for `LM⊗` is compatible with the projections to `N(Fin∗)`. -/
private theorem lmEncodingIso_hom_lmProj :
    lmEncodingIso.{u}.hom ≫ Ch04S05S01.lmProj = FreeLeftModules.lmMap := by
  exact rfl

/-- The isomorphism for `LM⊗` respects the object `𝔪`. -/
private theorem lmEncodingIso_hom_objM :
    lmEncodingIso.{u}.hom.app (Opposite.op (SimplexCategory.mk 0))
        (ComposableArrows.mk₀ FreeLeftModules.objM) =
      ComposableArrows.mk₀ (⟨FinitePointed.obj 1, Set.univ⟩ : Ch04S05S01.LMOperad.{u}) := by
  have h : lmOrder.obj FreeLeftModules.objM = ⟨FinitePointed.obj 1, Set.univ⟩ :=
    congrArg (Ch04S05S01.LMOperad.mk (FinitePointed.obj 1)) (Set.eq_univ_of_forall fun _ ↦ rfl)
  exact ComposableArrows.ext₀ h

/-- There is at most one morphism out of `⟨0⟩` in `Assoc⊗`. -/
private theorem assocOperad_hom_ext_zero {N : Ch04S05S01.AssocOperad.{u}}
    (f g : (⟨FinitePointed.obj 0⟩ : Ch04S05S01.AssocOperad.{u}) ⟶ N) : f = g := by
  refine Ch04S05S01.AssocHom.ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun x ↦ x.down.elim0
  cases x with
  | none => exact f.toFinStar.map_point.trans g.toFinStar.map_point.symm
  | some x => exact x.down.elim0

/-- The isomorphism for `Assoc⊗` respects the unit morphism `⟨0⟩ ⟶ ⟨1⟩`. -/
private theorem nerveEdge_unitMorAssoc_assocEncodingIso_hom
    (f : (⟨FinitePointed.obj 0⟩ : Ch04S05S01.AssocOperad.{u}) ⟶ ⟨FinitePointed.obj 1⟩) :
    HigherToposTheory.nerveEdge FreeLeftModules.unitMorAssoc.{u} ≫ assocEncodingIso.hom =
      HigherToposTheory.nerveEdge f := by
  rw [assocOperad_hom_ext_zero f (assocOrder.map FreeLeftModules.unitMorAssoc)]
  exact Quasicategory.nerveEdge_comp_nerveMap _ _

end HABook.LeftModuleEncodings

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet MonoidalCategory
open CartesianMonoidalCategory (lift lift_whiskerLeft)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HABook HABook.GammaProof HABook.GammaRestriction
open HigherAlgebra.Quasicategory HigherAlgebra.Operad HigherToposTheory.NerveSimplices
open Ch04S08S04I010Helpers (DeltaOp deltaHom deltaObj cutMapFun)
open Ch04S08S04I001Helpers (AssocOperators)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

private abbrev left (n : ℕ) : ΓSource.{u} := HABook.GammaProof.point.{u} n 0
private abbrev right (n : ℕ) : ΓSource.{u} := HABook.GammaProof.point.{u} n 1
private abbrev step : (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ :=
  homOfLE (show (0 : Fin 2) ≤ 1 by decide)

/-- An edge of `N(Δᵒᵖ) × Δ¹` as an arrow of the product category. -/
private theorem sourceEdge {x y : DeltaOp.{u}} (f : x ⟶ y)
    {k l : ULift.{u} (Fin 2)} (j : k ⟶ l)
    (v : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (hv : v ≫ (stdSimplex.isoNerve 1).hom = nerveEdge j) :
    lift (nerveEdge f) v ≫ compareSource.{u} =
      nerveEdge (show ((x, k) : ΓSource.{u}) ⟶ (y, l) from (f, j)) := by
  rw [compareSource, ← Category.assoc, lift_whiskerLeft, hv]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveProdComparison_app]
  have ha : ((SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge j))).1 :
      ComposableArrows DeltaOp.{u} 1) = ComposableArrows.mk₁ f := by
    have h := congrArg SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift_fst (nerveEdge f) (nerveEdge j))
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  have hb : ((SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge j))).2 :
      ComposableArrows (ULift.{u} (Fin 2)) 1) = ComposableArrows.mk₁ j := by
    have h := congrArg SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift_snd (nerveEdge f) (nerveEdge j))
    rw [SSet.yonedaEquiv_comp] at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  rw [ha, hb]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (show ((x, k) : ΓSource.{u}) ⟶ (y, l) from (f, j)) =
    𝟙 _ ≫ (show ((x, k) : ΓSource.{u}) ⟶ (y, l) from (f, j)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem edgeRight {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveEdge (AsSmall.up.map α.op) ≫ deltaOpInclOne.{u} ≫ compareSource =
      nerveEdge (show right n ⟶ right m from (AsSmall.up.map α.op, 𝟙 _)) := by
  rw [← Category.assoc]
  change (nerveEdge (AsSmall.up.map α.op) ≫ lift (𝟙 deltaOpNerve.{u})
    (stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫ SSet.const delta1VertexOne.{u})) ≫
      compareSource = _
  rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const, SSet.comp_const]
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]) delta1VertexOne.{u}]
  exact sourceEdge _ _ _ (intervalConstant 1)

private theorem edgeLeft {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    lift (nerveEdge (AsSmall.up.map α.op))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const delta1VertexZero.{u}) ≫ compareSource =
      nerveEdge (show left n ⟶ left m from (AsSmall.up.map α.op, 𝟙 _)) :=
  sourceEdge _ _ _ (intervalConstant 0)

private theorem edgeVertical (n : ℕ) :
    lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
      SSet.const (ComposableArrows.mk₀ (standardSimplex.{u} n) : deltaOpNerve.{u} _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ compareSource =
      nerveEdge (show left n ⟶ right n from (𝟙 _, step.{u})) := by
  rw [constantSimplex]
  exact sourceEdge _ _ _ intervalIdentity

private theorem compareSource_isIso : IsIso compareSource.{u} := by
  unfold compareSource
  infer_instance

private theorem source_eq (x : ΓSource.{u}) : ∃ n, x = left n ∨ x = right n := by
  rcases x with ⟨x, ⟨k⟩⟩
  refine ⟨(deltaObj x).len, ?_⟩
  fin_cases k
  · exact Or.inl (Prod.ext (standardSimplex_eq x).symm rfl)
  · exact Or.inr (Prod.ext (standardSimplex_eq x).symm rfl)

private instance (x : DeltaOp.{u}) : Unique (standardSimplex.{u} 0 ⟶ x) where
  default := AsSmall.up.map (SimplexCategory.const (deltaObj x) ⦋0⦌ 0).op
  uniq f := by
    have h : (AsSmall.down.map f).unop = SimplexCategory.const (deltaObj x) ⦋0⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    exact congrArg (fun g ↦ AsSmall.up.map (Quiver.Hom.op g)) h

private theorem hom_ext_left {x : ΓSource.{u}} (f g : left 0 ⟶ x) : f = g :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private theorem hom_ext_right {x : DeltaOp.{u}}
    (f g : right 0 ⟶ ((x, ⟨1⟩) : ΓSource.{u})) : f = g :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

section

variable {D : Type u} [SmallCategory D] {O : SSet.{u}} [O.Quasicategory]
  {q : O ⟶ lmNerve.{u}} {A : nerve D ⟶ O}

omit [O.Quasicategory] in
private theorem mapEdge {x y : D} (f : x ⟶ y) :
    SSet.yonedaEquiv.symm ((nerve.edgeMk f).map A).edge = nerveEdge f ≫ A :=
  (SSet.yonedaEquiv_symm_comp _ _).symm

omit [O.Quasicategory] in
private theorem comp_iff {S : SSet.{u}} [S.Quasicategory] {q : O ⟶ S} [InnerFibration q]
    {x y z : D} (f : x ⟶ y) (g : y ⟶ z)
    (hf : IsCocartesianEdge q (nerveEdge f ≫ A)) :
    IsCocartesianEdge q (nerveEdge g ≫ A) ↔ IsCocartesianEdge q (nerveEdge (f ≫ g) ≫ A) := by
  let τ := ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map A
  have h := isCocartesianEdge_iff_of_compStruct (p := q) τ
    ((mapEdge f).symm ▸ hf)
  rwa [mapEdge, mapEdge] at h

/-- An edge goes to a coCartesian edge if its composites with the inert projections do. -/
private theorem isCocartesianEdge_of_projections (hq : IsCocartesianFibration q)
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (hO : IsInfinityOperad (q ≫ lmProj)) {Φ : D ⥤ LMOperad.{u}} (w : A ≫ q = nerveMap Φ)
    {x y : D} (f : x ⟶ y)
    (h : ∀ j : ULift.{u} (Fin (Φ.obj y).obj.arity), ∃ (b : D) (g : y ⟶ b),
      Arrow.mk (inertBase.map (Φ.map g)) = Arrow.mk (finStarRho (Φ.obj y).obj j) ∧
      IsCocartesianEdge (q ≫ lmProj) (nerveEdge g ≫ A) ∧
      IsCocartesianEdge q (nerveEdge (f ≫ g) ≫ A)) :
    IsCocartesianEdge q (nerveEdge f ≫ A) := by
  choose b g hg hc hd using h
  let e := (nerve.edgeMk f).map A
  obtain ⟨y', a, ha, hac⟩ := exists_cocartesian_edge hq (e.map q) rfl
  have hA : A ≫ q ≫ lmProj = nerveMap (Φ ⋙ inertBase) := by
    rw [← Category.assoc, w]
    rfl
  have key := (hF.isCocartesianEdge_iff_forall_ρ hO.1 hO.2.1 (e := e) hac ha
    (N := (Φ.obj y).obj)
    ((congrArg (fun k : nerve D ⟶ _ ↦ k.app (op ⦋0⦌) (ComposableArrows.mk₀ y)) hA).trans
      (nerveMap_app_mk₀ _ y))
    (c := fun j ↦ (nerve.edgeMk (g j)).map A) (fun j ↦ ⟨?_, ?_⟩)
    (d := fun j ↦ (nerve.edgeMk (f ≫ g j)).map A)
    (fun j ↦ ((nerve.nonempty_compStruct_iff f (g j) (f ≫ g j)).2 rfl).some.map A)).2
    (fun j ↦ ?_)
  · exact mapEdge (A := A) f ▸ key
  · refine (symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_
    rw [mapEdge, Category.assoc, hA]
    exact (edge_map (Φ ⋙ inertBase) (g j)).trans (congrArg edgeEquiv (hg j))
  · exact (mapEdge (A := A) (g j)).symm ▸ hc j
  · exact (mapEdge (A := A) (f ≫ g j)).symm ▸ hd j

/-- If the unit is an equivalence, then an algebra sends every edge of `N(Δᵒᵖ)` to a coCartesian
edge. -/
private theorem isCocartesianEdge_algebra {A : deltaOpNerve.{u} ⟶ O}
    (hq : IsCocartesianFibration q)
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (hO : IsInfinityOperad (q ≫ lmProj)) (w : A ≫ q = cutMap ≫ assocToLMMap)
    (hA : IsAInfAlgebra (q ≫ lmProj) A)
    (hu : ∀ f : standardSimplex.{u} 0 ⟶ standardSimplex 1, IsCocartesianEdge q (nerveEdge f ≫ A))
    {x y : DeltaOp.{u}} (f : x ⟶ y) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h (y : DeltaOp.{u}) (f : standardSimplex.{u} 0 ⟶ y) :
      IsCocartesianEdge q (nerveEdge f ≫ A) := by
    obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = y := ⟨_, standardSimplex_eq y⟩
    refine isCocartesianEdge_of_projections hq hF hO (Φ := cutFunctor ⋙ assocToLM) w f fun j ↦
      ⟨standardSimplex 1, AsSmall.up.map (adjacent j.down).op, ?_,
        (hA _ ⟨1, n, adjacent j.down, rfl, adjacentInert j.down⟩).2, hu _⟩
    exact congrArg Arrow.mk ((congrArg AssocOperators.projection.map (U11 (adjacent j.down))).trans
      (cutAdjacent j.down))
  exact (comp_iff default f (h x _)).2 (h y _)

end

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ lmNerve.{u}} {A : nerve ΓSource.{u} ⟶ O}

/-- **Modules over a trivial algebra.** If the unit of the underlying algebra is an equivalence,
then an A∞-module sends every edge of `N(Δᵒᵖ) × Δ¹` to a coCartesian edge. -/
private theorem isCocartesianEdge_of_unit (hq : IsCocartesianFibration q)
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (hO : IsInfinityOperad (q ≫ lmProj)) (w : A ≫ q = nerveMap Γ)
    (hA : IsAInfModule q (compareSource ≫ A))
    (hu : ∀ f : right 0 ⟶ right 1, IsCocartesianEdge q (nerveEdge f ≫ A))
    {x y : ΓSource.{u}} (f : x ⟶ y) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have rel {e : (Δ[1] : SSet.{u}) ⟶ O} (he : IsCocartesianEdge (q ≫ lmProj) e)
      (hi : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q ≫ lmProj = nerveEdge f ∧
        FinitePointed.IsInert f) : IsCocartesianEdge q e :=
    ((hF.isInertEdge_iff e).1 ⟨hi, he⟩).1
  -- The three families of inert edges.
  have hV (n : ℕ) : isInertEdge (q ≫ lmProj)
      (nerveEdge (show left n ⟶ right n from (𝟙 _, step.{u})) ≫ A) := by
    have h := hA.2.2 n
    rwa [← Category.assoc, edgeVertical] at h
  have hL (n : ℕ) : isInertEdge (q ≫ lmProj) (nerveEdge
      (show left n ⟶ left 0 from (AsSmall.up.map (inertLast n).op, 𝟙 _)) ≫ A) := by
    have h := hA.2.1 0 n (inertLast n) (fun i ↦ Fin.elim0 i) rfl
    rwa [← Category.assoc, edgeLeft] at h
  have hR {n : ℕ} (j : Fin n) : isInertEdge (q ≫ lmProj) (nerveEdge
      (show right n ⟶ right 1 from (AsSmall.up.map (adjacent j).op, 𝟙 _)) ≫ A) := by
    have h := hA.1 (nerveEdge (AsSmall.up.map (adjacent j).op))
      ⟨1, n, adjacent j, rfl, adjacentInert j⟩
    rwa [← Category.assoc, ← Category.assoc, Category.assoc _ deltaOpInclOne, edgeRight] at h
  -- Edges from `[0]` over the algebra.
  have h₁ (n : ℕ) (f : right 0 ⟶ right n) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
    refine isCocartesianEdge_of_projections hq hF hO w f fun j ↦
      ⟨right 1, (AsSmall.up.map (adjacent j.down).op, 𝟙 _), ?_, (hR j.down).2, hu _⟩
    exact congrArg Arrow.mk ((congrArg AssocOperators.projection.map (U11 (adjacent j.down))).trans
      (cutAdjacent j.down))
  have hv : IsCocartesianEdge q (nerveEdge (show left 0 ⟶ right 0 from (𝟙 _, step.{u})) ≫ A) :=
    rel (hV 0).2 (hV 0).1
  have h₂ (n : ℕ) (f : left 0 ⟶ right n) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
    let g : right.{u} 0 ⟶ right n := (default, 𝟙 _)
    rw [hom_ext_left f ((show left.{u} 0 ⟶ right 0 from (𝟙 _, step.{u})) ≫ g)]
    exact (comp_iff _ g hv).1 (h₁ n g)
  have hid : IsCocartesianEdge q (nerveEdge (𝟙 (left 0)) ≫ A) := by
    have := isIso_homMk_edgeMk_map A (𝟙 (left.{u} 0))
    exact mapEdge (A := A) (𝟙 (left.{u} 0)) ▸
      isCocartesianEdge_of_isIso_homMk q ((nerve.edgeMk (𝟙 (left.{u} 0))).map A)
  have h₃ (n : ℕ) (f : left 0 ⟶ left n) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
    refine isCocartesianEdge_of_projections hq hF hO w f fun ⟨j⟩ ↦ ?_
    induction j using Fin.lastCases with
    | last =>
      refine ⟨left 0, (AsSmall.up.map (inertLast n).op, 𝟙 _), ?_, (hL n).2, ?_⟩
      · exact congrArg Arrow.mk
          ((congrArg AssocOperators.projection.map (U00 (inertLast n))).trans
            ((congrArg cutMapFun (inertJoin n)).trans (cutAdjacent (Fin.last n))))
      · rw [hom_ext_left (f ≫ _) (𝟙 _)]
        exact hid
    | cast j =>
      have : InnerFibration (q ≫ lmProj.{u}) :=
        (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
      refine ⟨right 1, (AsSmall.up.map (adjacent j).op, step.{u}), ?_, ?_, h₂ 1 _⟩
      · exact congrArg Arrow.mk
          ((congrArg AssocOperators.projection.map (U01 (adjacent j))).trans
            ((congrArg cutMapFun (inertCast j)).trans (cutAdjacent j.castSucc)))
      · let t : left.{u} n ⟶ right n := (𝟙 _, step.{u})
        let g : right.{u} n ⟶ right 1 := (AsSmall.up.map (adjacent j).op, 𝟙 _)
        have hc : (show left.{u} n ⟶ right 1 from
            (AsSmall.up.map (adjacent j).op, step.{u})) = t ≫ g :=
          Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _)
        exact (congrArg (fun k ↦ IsCocartesianEdge (q ≫ lmProj) (nerveEdge k ≫ A)) hc).mpr
          ((comp_iff (q := q ≫ lmProj) t g (hV n).2).1 (hR j).2)
  have h₄ (x : ΓSource.{u}) (f : left 0 ⟶ x) : IsCocartesianEdge q (nerveEdge f ≫ A) := by
    obtain ⟨n, rfl | rfl⟩ := source_eq x
    · exact h₃ n f
    · exact h₂ n f
  let z : left 0 ⟶ x := (default, homOfLE (Fin.zero_le _))
  exact (comp_iff z f (h₄ x z)).2 (h₄ y _)

end HABook.TrivialAlgebraModules

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd comp_lift lift_whiskerRight
  lift_whiskerRight_assoc whiskerRight_fst whiskerRight_fst_assoc whiskerRight_snd)
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

variable {A B B₁ X S T Y Y₁ : SSet.{u}}

/-- The maps over `b` with the property `Q` whose restriction along `i` is `t`. -/
private noncomputable abbrev restricted (b : B ⟶ S) (p : X ⟶ S) (Q : (B ⟶ X) → Prop) (i : A ⟶ B)
    (t : A ⟶ X) : SSet.{u} :=
  pullback (mapsOverInclusion b p Q ≫ (pre i).app X) (functionSpaceDiagramPoint t)

/-- These maps inside the simplicial set of all maps. -/
private noncomputable def restrictedInclusion (b : B ⟶ S) (p : X ⟶ S) (Q : (B ⟶ X) → Prop)
    (i : A ⟶ B) (t : A ⟶ X) : restricted b p Q i t ⟶ (ihom B).obj X :=
  pullback.fst _ _ ≫ mapsOverInclusion b p Q

private instance mono_restrictedInclusion (b : B ⟶ S) (p : X ⟶ S) (Q : (B ⟶ X) → Prop)
    (i : A ⟶ B) (t : A ⟶ X) : Mono (restrictedInclusion b p Q i t) :=
  ⟨fun _ _ h ↦ pullback.hom_ext ((cancel_mono (mapsOverInclusion b p Q)).1
    (by simpa only [restrictedInclusion, Category.assoc] using h))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

private theorem curry_pre (i : A ⟶ B) (h : B ⊗ T ⟶ X) :
    curry h ≫ (pre i).app X = curry (i ▷ T ≫ h) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pre_app, uncurry_curry]

private theorem restricted_iff {b : B ⟶ S} {p : X ⟶ S} {Q : (B ⟶ X) → Prop} {i : A ⟶ B}
    {t : A ⟶ X} (h : B ⊗ T ⟶ X) :
    (∃ g : T ⟶ restricted b p Q i t, g ≫ restrictedInclusion b p Q i t = curry h) ↔
      (h ≫ p = fst _ _ ≫ b ∧ ∀ v : T _⦋0⦌, Q (lift (𝟙 B) (SSet.const v) ≫ h)) ∧
        i ▷ T ≫ h = fst _ _ ≫ t := by
  have ht : curry (i ▷ T ≫ h) = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint t ↔
      i ▷ T ≫ h = fst _ _ ≫ t := by
    simpa using curry_comp_ihom_map_eq_iff (p := 𝟙 X) (a := t) (i ▷ T ≫ h)
  rw [← exists_comp_mapsOverInclusion_iff, ← ht]
  constructor
  · rintro ⟨g, hg⟩
    rw [restrictedInclusion] at hg
    refine ⟨⟨g ≫ pullback.fst _ _, by rw [Category.assoc, hg]⟩, ?_⟩
    rw [← curry_pre, ← hg, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rintro ⟨⟨g, hg⟩, h'⟩
    refine ⟨pullback.lift g (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
    · rw [← Category.assoc, hg, curry_pre, h']
    · rw [restrictedInclusion, ← Category.assoc, pullback.lift_fst, hg]

private theorem families_restrict (β : B₁ ⟶ B) (h : B ⊗ T ⟶ X) (v : T _⦋0⦌) :
    lift (𝟙 B₁) (SSet.const v) ≫ β ▷ T ≫ h = β ≫ lift (𝟙 B) (SSet.const v) ≫ h := by
  rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id,
    SSet.comp_const]

/-- Two simplicial sets of maps with the same families are isomorphic. -/
private theorem exists_iso_of_families (ι : Y ⟶ (ihom B).obj X) (ι₁ : Y₁ ⟶ (ihom B₁).obj X)
    [Mono ι] [Mono ι₁] (β : B₁ ≅ B)
    (h₁ : ∀ (T : SSet.{u}) (h : B ⊗ T ⟶ X), (∃ g : T ⟶ Y, g ≫ ι = curry h) →
      ∃ g : T ⟶ Y₁, g ≫ ι₁ = curry (β.hom ▷ T ≫ h))
    (h₂ : ∀ (T : SSet.{u}) (h : B₁ ⊗ T ⟶ X), (∃ g : T ⟶ Y₁, g ≫ ι₁ = curry h) →
      ∃ g : T ⟶ Y, g ≫ ι = curry (β.inv ▷ T ≫ h)) :
    ∃ e : Y ≅ Y₁, e.hom ≫ ι₁ = ι ≫ (pre β.hom).app X := by
  obtain ⟨f, hf⟩ := h₁ Y (uncurry ι) ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩
  obtain ⟨g, hg⟩ := h₂ Y₁ (uncurry ι₁) ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩
  rw [← curry_pre, curry_uncurry] at hf hg
  have hp : (pre β.hom).app X ≫ (pre β.inv).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, β.inv_hom_id, pre_id, NatTrans.id_app]
  have hp' : (pre β.inv).app X ≫ (pre β.hom).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, β.hom_inv_id, pre_id, NatTrans.id_app]
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono ι, Category.assoc, hg, reassoc_of% hf, hp, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono ι₁, Category.assoc, hf, reassoc_of% hg, hp', Category.comp_id,
      Category.id_comp]

/-- Evaluation of maps at a vertex. -/
private noncomputable def evalAt (X : SSet.{u}) (v : B _⦋0⦌) : (ihom B).obj X ⟶ X :=
  lift (SSet.const v) (𝟙 _) ≫ (ihom.ev B).app X

private theorem curry_evalAt (v : B _⦋0⦌) (h : B ⊗ T ⟶ X) :
    curry h ≫ evalAt X v = lift (SSet.const v) (𝟙 T) ≫ h := by
  have hh : B ◁ curry h ≫ (ihom.ev B).app X = h := by
    rw [← uncurry_eq, uncurry_curry]
  conv_rhs => rw [← hh]
  rw [evalAt, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

private theorem comp_evalAt (v : B _⦋0⦌) (f : T ⟶ (ihom B).obj X) :
    f ≫ evalAt X v = lift (SSet.const v) (𝟙 T) ≫ uncurry f := by
  rw [← curry_evalAt, curry_uncurry]

private theorem pre_evalAt (φ : A ⟶ B) (v : A _⦋0⦌) :
    (pre φ).app X ≫ evalAt X v = evalAt X (φ.app _ v) := by
  rw [← Category.id_comp ((pre φ).app X), comp_evalAt, uncurry_pre_app, lift_whiskerRight_assoc,
    SSet.const_comp, ← comp_evalAt, Category.id_comp]

/-- The maps from a point over `s` form the fiber over `s`. -/
private theorem exists_pointFiberIso {p : X ⟶ S} {s : S _⦋0⦌} {a : (Δ[0] : SSet.{u}) ⟶ S}
    (ha : a = SSet.const s) (Q : ((Δ[0] : SSet.{u}) ⟶ X) → Prop) (hQ : ∀ F, Q F) :
    ∃ e : (mapsOverSubcomplex a p Q : SSet.{u}) ≅ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S),
      e.hom ≫ pullback.fst _ _ =
        mapsOverInclusion _ _ _ ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0) := by
  subst ha
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have hb (T : SSet.{u}) (f : T ⟶ Δ[0]) : f ≫ b = SSet.const s := SSet.comp_const _ _
  have hu := ((exists_comp_mapsOverInclusion_iff (a := b) (p := p) (Q := Q)
    (uncurry (mapsOverInclusion b p Q))).1
      ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩).1
  obtain ⟨g, hg⟩ := (exists_comp_mapsOverInclusion_iff (a := b) (p := p) (Q := Q)
    (snd (Δ[0] : SSet.{u}) (pullback p b) ≫ pullback.fst p b)).2
      ⟨by rw [Category.assoc, pullback.condition, hb, hb, SSet.comp_const], fun _ ↦ hQ _⟩
  let f : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ pullback p b :=
    pullback.lift (mapsOverInclusion _ _ _ ≫ evalAt X o) (stdSimplex.isTerminalObj₀.from _) (by
      rw [comp_evalAt, Category.assoc, hu, hb, hb, SSet.comp_const])
  have hf : f ≫ pullback.fst p b = mapsOverInclusion _ _ _ ≫ evalAt X o := pullback.lift_fst _ _ _
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono (mapsOverInclusion b p Q), Category.assoc, hg, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hf, comp_evalAt, ← Category.assoc]
    have : snd (Δ[0] : SSet.{u}) (mapsOverSubcomplex b p Q : SSet.{u}) ≫
        lift (SSet.const o) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    rw [this, Category.id_comp]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hf, reassoc_of% hg, curry_evalAt, ← Category.assoc, lift_snd]

end HABook.TrivialAlgebraModules

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategory HigherAlgebra.Operad
open HASpec.Ch04S05S01 HABook.GammaProof
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint leftAnodyneExtensions)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

variable {A B X S : SSet.{u}} {q : X ⟶ S}

/-- Every edge goes to a coCartesian edge. -/
private abbrev AllCocartesian (q : X ⟶ S) (F : B ⟶ X) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ B, IsCocartesianEdge q (e ≫ F)

private theorem allCocartesian_point [X.Quasicategory] [S.Quasicategory] [InnerFibration q]
    (F : (Δ[0] : SSet.{u}) ⟶ X) : AllCocartesian q F := by
  intro e
  let x : X _⦋0⦌ := SSet.yonedaEquiv F
  have := isIso_homMk_edgeMk_map (SSet.const x : nerve ΓSource.{u} ⟶ X) (𝟙 (left.{u} 0))
  have h := isCocartesianEdge_of_isIso_homMk q
    ((nerve.edgeMk (𝟙 (left.{u} 0))).map (SSet.const x : nerve ΓSource.{u} ⟶ X))
  rw [mapEdge, SSet.comp_const] at h
  have hF : F = SSet.const x := by
    rw [← SSet.comp_const F x]
    exact (SSet.yonedaEquiv.symm_apply_apply F).symm.trans (by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  rw [hF, SSet.comp_const]
  exact h

private theorem restriction_categoricalEquivalences (hq : IsCocartesianFibration q) {i : A ⟶ B}
    (hi : leftAnodyneExtensions i) {b : B ⟶ S} {a : A ⟶ S} (w : i ≫ b = a)
    {θ : (mapsOverSubcomplex b q (AllCocartesian q) : SSet.{u}) ⟶
      (mapsOverSubcomplex a q (AllCocartesian q) : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X) :
    categoricalEquivalences θ := by
  subst w
  exact HigherToposTheory.categoricalEquivalences_of_trivialKanFibrations'
    (trivialKanFibrations_mapsOver_of_leftAnodyneExtensions hq hi hθ)

/-- Evaluation at an initial vertex is an equivalence from the coCartesian sections to the
fiber. -/
private theorem exists_evaluationEquivalence [X.Quasicategory] [S.Quasicategory] [InnerFibration q]
    (hq : IsCocartesianFibration q) {v : B _⦋0⦌}
    (hv : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B)) (b : B ⟶ S) {s : S _⦋0⦌}
    (hs : b.app _ v = s) :
    ∃ r : (mapsOverSubcomplex b q (AllCocartesian q) : SSet.{u}) ⟶
        pullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S),
      r ≫ pullback.fst _ _ = mapsOverInclusion _ _ _ ≫ evalAt X v ∧ categoricalEquivalences r := by
  subst hs
  obtain ⟨θ, hθ⟩ := exists_mapsOverSubcomplex_precomp (p := q)
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) (b := b) (SSet.const_comp _ _) (Q := AllCocartesian q)
    (Q' := AllCocartesian q) (fun F _ h e ↦ by rw [← Category.assoc]; exact h _)
  have eθ := restriction_categoricalEquivalences hq hv (SSet.const_comp _ _) hθ
  obtain ⟨e, he⟩ := exists_pointFiberIso (p := q) (s := b.app _ v) rfl
    (AllCocartesian q) allCocartesian_point
  refine ⟨θ ≫ e.hom, ?_, categoricalEquivalences.comp_mem _ _ eθ
    (MorphismProperty.of_isIso categoricalEquivalences _)⟩
  rw [Category.assoc, he, reassoc_of% hθ, pre_evalAt, const_app_zero]

/-- If the sections over `A` form a contractible simplicial set, then prescribing the
restriction to `A` does not change the sections over `B`. -/
private theorem restricted_fst_categoricalEquivalences [X.Quasicategory] [S.Quasicategory]
    (hq : IsCocartesianFibration q) (i : A ⟶ B) [Mono i] {a : A ⟶ S} {b : B ⟶ S} (hi : i ≫ b = a)
    (t : A ⟶ X) (ht : t ≫ q = a) (hR : AllCocartesian q t)
    (hc : categoricalEquivalences (stdSimplex.isTerminalObj₀.from
      (mapsOverSubcomplex a q (AllCocartesian q) : SSet.{u}))) :
    categoricalEquivalences (pullback.fst
      (mapsOverInclusion b q (AllCocartesian q) ≫ (pre i).app X)
      (functionSpaceDiagramPoint t)) := by
  have hp : categoricalFibrations q := hq.categoricalFibrations_of_arbitrary_base
  have : InnerFibration q := ((quasicategoryIsofibrations_iff q).1
    (categoricalFibrations_le_quasicategoryIsofibrations q hp)).1
  have := quasicategory_mapsOverSubcomplex a q (AllCocartesian q)
  have := quasicategory_mapsOverSubcomplex b q (AllCocartesian q)
  have := isClosedUnderIsomorphisms_mapsOver_isCocartesianEdge (q := q) b
  obtain ⟨r, hr⟩ := exists_mapsOverSubcomplex_precomp i hi (Q := AllCocartesian q)
    (Q' := AllCocartesian q) (p := q) (fun F _ h e ↦ by rw [← Category.assoc]; exact h _)
  obtain ⟨v, hv, -⟩ := exists_mapsOverInclusion_app_eq t ht hR
  let w := SSet.yonedaEquiv.symm v
  have hw : w ≫ mapsOverInclusion a q (AllCocartesian q) = functionSpaceDiagramPoint t := by
    rw [SSet.yonedaEquiv_symm_comp, hv]
  have ew : categoricalEquivalences w := by
    refine categoricalEquivalences.of_postcomp w (stdSimplex.isTerminalObj₀.from _) hc ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (w ≫ _) (𝟙 _)]
    exact categoricalEquivalences.id_mem _
  have sq := restrictionPullback r w _ hr hw
  have sq' : IsPullback r (𝟙 _) (𝟙 _) r := IsPullback.of_vert_isIso ⟨by simp⟩
  have hf := restrictionFibration hp i hi hr
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap sq.flip sq' hf hf
    (r := w) (p := 𝟙 _) (q := 𝟙 _) rfl
    (by rw [Category.comp_id, Category.id_comp]) ew (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _) sq.w rfl

private abbrev emptyObject : LMOperad.{u} := ⟨FinitePointed.obj 0, ∅⟩

/-- There is only one object of `LM⊗` over `⟨0⟩`, and it has only one endomorphism. -/
private theorem emptyObject_isPullback : IsPullback
    (SSet.const (ComposableArrows.mk₀ emptyObject.{u}) : (Δ[0] : SSet.{u}) ⟶ lmNerve.{u}) (𝟙 _)
    lmProj (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))) := by
  have hom {a b c d : LMOperad.{u}} (f : a ⟶ b) (g : c ⟶ d) (ha : a = emptyObject)
      (hc : c = emptyObject) (hb : b = emptyObject) (hd : d = emptyObject) : HEq f g := by
    subst ha hc hb hd
    exact heq_of_eq (U_inj (congrArg (fun k ↦ U (assocToLM.map k))
      (HABook.LeftModuleEncodings.assocOperad_hom_ext_zero (LMHom.toAssoc f) (LMHom.toAssoc g))))
  have obj (a : LMOperad.{u}) (ha : a.obj = FinitePointed.obj 0) : a = emptyObject := by
    obtain ⟨a, m⟩ := a
    obtain rfl : a = FinitePointed.obj 0 := ha
    exact congrArg (LMOperad.mk _) (Set.ext fun x ↦ x.down.elim0)
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ ?_)
    (fun s ↦ Category.comp_id _) fun s m _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  refine (SSet.comp_const _ _).trans ?_
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have h := congrArg (fun k : s.pt ⟶ FinitePointed.nerve.{u} ↦ k.app n x) s.condition
  let F : ComposableArrows LMOperad.{u} _ := s.fst.app n x
  have hF (k) : F.obj k = emptyObject :=
    obj _ (congrArg (fun G : ComposableArrows FinitePointed.{u} _ ↦ G.obj k) h)
  exact (CategoryTheory.Functor.hext (fun k ↦ (hF k).symm)
    fun k l _ ↦ hom _ _ rfl (hF k) rfl (hF l))

/-- The fiber over the object `⟨0⟩` of `LM⊗` is contractible. -/
private theorem emptyFiber [X.Quasicategory] {q : X ⟶ lmNerve.{u}}
    (hO : IsInfinityOperad (q ≫ lmProj)) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from (pullback q
      (SSet.const (ComposableArrows.mk₀ emptyObject.{u}) : (Δ[0] : SSet.{u}) ⟶ lmNerve.{u}))) := by
  have sq := (IsPullback.of_hasPullback q (SSet.const (ComposableArrows.mk₀ emptyObject.{u}) :
    (Δ[0] : SSet.{u}) ⟶ lmNerve.{u})).flip.paste_horiz emptyObject_isPullback.flip
  have h := hO.categoricalEquivalences_nerveFiber_zero
  let e := sq.flip.isoPullback
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (e.hom ≫ stdSimplex.isTerminalObj₀.from _)]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso categoricalEquivalences _) h

end HABook.TrivialAlgebraModules

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategory HASpec.FreeLeftModules
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

private theorem overMap_eq {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk p)
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F)
  rw [Equiv.symm_apply_apply] at h
  change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
    (SSet.yonedaEquiv.symm F)).val = fst P Δ[0] ≫ _ at h
  delta overMap
  rw [h, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem algOver_eq {P X : SSet.{u}} (a : P ⟶ LM.{u}) (q : X ⟶ LM.{u}) :
    AlgOver lmMap a q = mapsOverSubcomplex a q (isOperadMap (a ≫ lmMap) (q ≫ lmMap)) := by
  unfold AlgOver mapsOverSubcomplex
  apply congrArg (fullSubcategory (FunOver a q))
  funext F
  rw [overMap_eq]

/-- A vertex of the simplicial set of maps over `S`, as a map from the point. -/
private theorem const_fst {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    (SSet.const F : (Δ[0] : SSet.{u}) ⟶ FunOver a p) ≫
      pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) =
        functionSpaceDiagramPoint (overMap F) := by
  apply SSet.yonedaEquiv.injective
  rw [overMap_eq, overMappingSpaceVertexEquiv_left, SSet.const_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (SSet.yonedaEquiv_symm_zero _).symm ▸ Equiv.apply_symm_apply _ _

private theorem restrictToAlgFun_fst {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    restrictToAlgFun q ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint assocIncl) =
      ((LMod q).ι ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 LM.{u}))) ≫
        (pre assocIncl).app O := by
  apply uncurry_injective
  rw [uncurry_pre_app]
  exact congrArg Subtype.val (Equiv.apply_symm_apply
    (overMappingSpaceHomEquiv (Over.mk assocIncl) (Over.mk q) (LMod q : SSet.{u})) _)

private theorem forgetToFiberM_fst {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    forgetToFiberM q ≫ fiberMProj q =
      ((LMod q).ι ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 LM.{u}))) ≫
        evalAt O (nerveEquiv.symm objM) := by
  refine Eq.trans ?_ (comp_evalAt (B := LM.{u}) (nerveEquiv.symm objM) _).symm
  refine (pullback.lift_fst _ _ _).trans ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ uncurry ((LMod q).ι ≫
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 LM.{u})))) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rfl
  · rfl

/-- The strict fiber in the statement, as maps with a prescribed restriction. -/
private theorem exists_strictFiberIso {P A X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    {Q : (P ⟶ X) → Prop} {K : (FunOver a p).Subcomplex} (hK : K = mapsOverSubcomplex a p Q)
    {i : A ⟶ P} {a' : A ⟶ S} {r : (K : SSet.{u}) ⟶ FunOver a' p}
    (hr : r ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint a') =
      (K.ι ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint a)) ≫ (pre i).app X)
    {x : (Δ[0] : SSet.{u}) ⟶ FunOver a' p} {t : A ⟶ X}
    (hx : x ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint a') =
      functionSpaceDiagramPoint t) :
    ∃ e : pullback r x ≅ restricted a p Q i t, e.hom ≫ restrictedInclusion a p Q i t =
      pullback.fst r x ≫ K.ι ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint a) := by
  subst hK
  have := mono_overMappingSpace_fst a' p
  have sq := restrictionPullback r x _ hr hx
  refine ⟨(IsPullback.of_hasPullback r x).isoIsPullback _ _ sq, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ mapsOverInclusion a p Q) (IsPullback.isoIsPullback_hom_fst _ _ _ sq))

end HABook.TrivialAlgebraModules

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategory HigherAlgebra.Operad HABook.LeftModuleEncodings
open HASpec.Ch04S05S01 HABook.GammaProof HABook.GammaRestriction HABook.ModuleFiber
open HASpec.WeaklyEnriched (IsAInfAlgebra IsAInfModule)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint leftAnodyneExtensions)
open Ch04S08S04I010Helpers (DeltaOp)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ lmNerve.{u}}

/-- For a fixed algebra with trivial unit, the `A∞`-modules are the coCartesian sections. -/
private theorem isAInfModule_iff (hq : IsCocartesianFibration q)
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (hO : IsInfinityOperad (q ≫ lmProj)) {F : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ O}
    (w : F ≫ q = γMap) (hu : ∀ f : standardSimplex.{u} 0 ⟶ standardSimplex 1,
      IsCocartesianEdge q (nerveEdge f ≫ deltaOpInclOne ≫ F)) :
    IsAInfModule q F ↔ AllCocartesian q F := by
  constructor
  · intro hA e
    have := compareSource_isIso.{u}
    have hF' : compareSource.{u} ≫ inv compareSource ≫ F = F := IsIso.hom_inv_id_assoc _ _
    obtain ⟨a, b, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (e ≫ compareSource)
    have h := isCocartesianEdge_of_unit (A := inv compareSource ≫ F) hq hF hO
      (by rw [Category.assoc, w, IsIso.inv_comp_eq, gammaOrdinary]) (by rwa [hF'])
      (fun f ↦ by
        have he : nerveEdge f = nerveEdge f.1 ≫ deltaOpInclOne ≫ compareSource :=
          (edgeRight (AsSmall.down.map f.1).unop).symm
        rw [he, Category.assoc, Category.assoc, hF']
        exact hu f.1) f
    have he : nerveEdge f ≫ inv compareSource ≫ F = e ≫ F := by
      change NerveSimplices.edge f ≫ _ = _
      rw [hf, Category.assoc, hF']
    rwa [he] at h
  · intro hA
    have hG := (restrictSection (𝟙 lmNerve.{u}) (𝟙 lmNerve.{u}) (Category.id_comp _)
      (by
        refine ⟨by rw [Category.id_comp, Category.id_comp], fun e he ↦ ?_⟩
        simpa only [Category.id_comp, Category.comp_id] using he)).2
    rw [Category.comp_id] at hG
    have key (e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))
        (he : isInertEdge (𝟙 _ ≫ lmProj) (e ≫ γMap)) : isInertEdge (q ≫ lmProj) (e ≫ F) := by
      rw [Category.id_comp] at he
      refine (hF.isInertEdge_iff _).2 ⟨hA e, ?_⟩
      rw [Category.assoc, w]
      exact he
    refine ⟨fun e he ↦ ?_, fun m n α hα hl ↦ key _ (hG.2.1 m n α hα hl), fun n ↦ key _ (hG.2.2 n)⟩
    have h := hG.1 e he
    rw [← Category.assoc] at h ⊢
    exact key _ h

private noncomputable abbrev start : (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (ComposableArrows.mk₀ (standardSimplex 0), delta1VertexZero)

private theorem start_leftAnodyne : leftAnodyneExtensions
    (SSet.const start.{u} : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) := by
  have := compareSource_isIso.{u}
  have h : LeanFormalizations.Quasicategories.IsInitial (nerve ΓSource.{u})
      (nerveEquiv.symm (left 0)) :=
    (isInitial_nerve_iff_nonempty_isInitial _).2 ⟨IsInitial.ofUniqueHom
      (fun x ↦ (default, homOfLE (Fin.zero_le _))) fun _ _ ↦ hom_ext_left _ _⟩
  have : leftAnodyneExtensions.{u}.IsMultiplicative := by
    unfold leftAnodyneExtensions
    infer_instance
  have : leftAnodyneExtensions.{u}.RespectsIso := by
    unfold leftAnodyneExtensions
    infer_instance
  have h' := leftAnodyneExtensions.comp_mem _ _ h.leftAnodyneExtensions_point
    (MorphismProperty.of_isIso leftAnodyneExtensions (inv compareSource.{u}))
  have he : SSet.const (nerveEquiv.symm (left.{u} 0)) ≫ inv compareSource.{u} =
      (SSet.const start.{u} : (Δ[0] : SSet.{u}) ⟶ _) := by
    rw [IsIso.comp_inv_eq, SSet.const_comp]
    refine congrArg SSet.const ?_
    simp only [compareSource, NatTrans.comp_app, ConcreteCategory.comp_apply,
      nerveProdComparison_app]
    exact ComposableArrows.ext₀ rfl
  rwa [he] at h'

private theorem zero_leftAnodyne : leftAnodyneExtensions
    (SSet.const (nerveEquiv.symm (standardSimplex.{u} 0)) : (Δ[0] : SSet.{u}) ⟶ deltaOpNerve.{u}) :=
  ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨IsInitial.ofUniqueHom
    (fun _ ↦ default) fun _ _ ↦ Subsingleton.elim _ _⟩).leftAnodyneExtensions_point

/-- The `A∞`-modules over an algebra with trivial unit are equivalent to the coCartesian
sections. -/
private theorem exists_moduleSectionEquivalence (hq : IsCocartesianFibration q)
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (hO : IsInfinityOperad (q ≫ lmProj)) {t : deltaOpNerve.{u} ⟶ O}
    (ht : t ≫ q = cutMap ≫ assocToLMMap) (hA : IsAInfAlgebra (q ≫ lmProj) t)
    (hu : ∀ f : standardSimplex.{u} 0 ⟶ standardSimplex 1, IsCocartesianEdge q (nerveEdge f ≫ t)) :
    ∃ r : restricted γMap q (IsAInfModule q) deltaOpInclOne t ⟶
        (mapsOverSubcomplex γMap q (AllCocartesian q) : SSet.{u}),
      r ≫ mapsOverInclusion _ _ _ = restrictedInclusion _ _ _ _ _ ∧ categoricalEquivalences r := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : Mono deltaOpInclOne.{u} := monoOne
  have hR : AllCocartesian q t := fun e ↦ by
    obtain ⟨a, b, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists e
    rw [← hf]
    exact isCocartesianEdge_algebra hq hF hO ht hA hu f
  have change_iff (T : SSet.{u}) (h : (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u})) ⊗ T ⟶ O)
      (h₁ : h ≫ q = fst _ _ ≫ γMap) (h₂ : deltaOpInclOne ▷ T ≫ h = fst _ _ ≫ t) (v : T _⦋0⦌) :
      IsAInfModule q (lift (𝟙 _) (SSet.const v) ≫ h) ↔
        AllCocartesian q (lift (𝟙 _) (SSet.const v) ≫ h) := by
    have hr : deltaOpInclOne ≫ lift (𝟙 _) (SSet.const v) ≫ h = t := by
      rw [← families_restrict, h₂, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    refine isAInfModule_iff hq hF hO ?_ fun f ↦ ?_
    · rw [Category.assoc, h₁, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [hr]
      exact hu f
  obtain ⟨e, he⟩ := exists_iso_of_families
    (restrictedInclusion γMap q (IsAInfModule q) deltaOpInclOne t)
    (restrictedInclusion γMap q (AllCocartesian q) deltaOpInclOne t) (Iso.refl _)
    (fun T h hg ↦ by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := restricted_iff h |>.1 hg
      rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, restricted_iff]
      exact ⟨⟨h₁, fun v ↦ (change_iff T h h₁ h₃ v).1 (h₂ v)⟩, h₃⟩)
    (fun T h hg ↦ by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := restricted_iff h |>.1 hg
      rw [Iso.refl_inv, id_whiskerRight, Category.id_comp, restricted_iff]
      exact ⟨⟨h₁, fun v ↦ (change_iff T h h₁ h₃ v).2 (h₂ v)⟩, h₃⟩)
  rw [Iso.refl_hom, pre_id, NatTrans.id_app, Category.comp_id] at he
  obtain ⟨z, -, ez⟩ := exists_evaluationEquivalence hq zero_leftAnodyne (cutMap ≫ assocToLMMap)
    (s := ComposableArrows.mk₀ emptyObject) (ComposableArrows.ext₀ rfl)
  have hc := categoricalEquivalences.comp_mem _ _ ez (emptyFiber hO)
  rw [stdSimplex.isTerminalObj₀.hom_ext (z ≫ _) (stdSimplex.isTerminalObj₀.from _)] at hc
  have ef := restricted_fst_categoricalEquivalences hq deltaOpInclOne.{u} (b := γMap) square t ht hR
    hc
  refine ⟨e.hom ≫ pullback.fst _ _, ?_, categoricalEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso categoricalEquivalences _) ef⟩
  rw [← he, restrictedInclusion, Category.assoc]

end HABook.TrivialAlgebraModules

end

section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategory HigherAlgebra.Operad HABook.LeftModuleEncodings
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint (isOperadMap_iff_precomp_iso)
open HABook.ModuleFamilyProof (lmOperad)
open HABook.AssociativeRestriction (assocOperad)
open HASpec.Ch04S05S01 (assocNerve lmNerve assocProj lmProj assocToLMMap assocToLMMap_comp_lmProj
  deltaOpNerve deltaOpInclOne γMap cutMap cutFunctor)
open HASpec.FreeLeftModules HABook.GammaProof HABook.ModuleFiber
open HASpec.WeaklyEnriched (IsAInfAlgebra IsAInfModule)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.TrivialAlgebraModules

/-- Corollary 4.2.2.16 for the base change of `q` along `Assoc⊗ ⟶ LM⊗`. -/
private theorem exists_comparison {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ lmNerve.{u}}
    (hq : IsCocartesianFibration q) (hO : IsInfinityOperad (q ≫ lmProj))
    (hF : HigherAlgebra.Operad.IsOperadFibration (q ≫ lmProj) lmProj q)
    (t : assocNerve.{u} ⟶ O) (ht : t ≫ q = assocToLMMap)
    (hA : IsOperadMap assocProj (q ≫ lmProj) t) :
    IsAInfAlgebra (q ≫ lmProj) (cutMap ≫ t) ∧
    ∃ θ : restricted (𝟙 lmNerve.{u}) q (IsOperadMap lmProj (q ≫ lmProj)) assocToLMMap t ⟶
        restricted γMap q (IsAInfModule q) deltaOpInclOne (cutMap ≫ t),
      θ ≫ restrictedInclusion _ _ _ _ _ = restrictedInclusion _ _ _ _ _ ≫ (pre γMap).app O ∧
        categoricalEquivalences θ := by
  have sq := IsPullback.of_hasPullback q assocToLMMap.{u}
  have hp := HigherToposTheory.isCocartesianFibration_of_isPullback sq hq
  have := quasicategory_of_isPullback_isCocartesianFibration sq hq
  have hC := IsInfinityOperad.of_isPullback sq assocOperad lmOperad assocInclusion hq hO
  have hp' : HigherAlgebra.Operad.IsOperadFibration (pullback.snd q assocToLMMap ≫ assocProj)
      assocProj (pullback.snd q assocToLMMap) :=
    isOperadFibration_of_isCocartesianFibration assocOperad.1 hp
  let M := pullback q (SSet.const
    (ComposableArrows.mk₀ (⟨FinitePointed.obj 1, Set.univ⟩ : HASpec.Ch04S05S01.LMOperad.{u})) :
      (Δ[0] : SSet.{u}) ⟶ lmNerve.{u})
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : InnerFibration (pullback.snd q (SSet.const
    (ComposableArrows.mk₀ (⟨FinitePointed.obj 1, Set.univ⟩ : HASpec.Ch04S05S01.LMOperad.{u})) :
      (Δ[0] : SSet.{u}) ⟶ lmNerve.{u})) := inferInstance
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : M.Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  let A : assocNerve.{u} ⟶ pullback q assocToLMMap.{u} :=
    pullback.lift t (𝟙 _) (by rw [ht, Category.id_comp])
  have hAj : A ≫ pullback.fst _ _ = t := pullback.lift_fst _ _ _
  have hAp : A ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have hA' : IsOperadMap assocProj (pullback.snd q assocToLMMap ≫ assocProj) A :=
    ⟨by rw [← Category.assoc, hAp, Category.id_comp], fun e he ↦
      (inertOverAssoc ⟨hC, hp'⟩ ⟨hO, hF⟩ sq _).2 (by
        rw [Category.assoc, hAj]; exact hA.2 e he)⟩
  obtain ⟨hinf, hθ⟩ := HABook.leftModulesFiberComparison (pullback q assocToLMMap) M O
    (pullback.snd _ _) q (pullback.fst _ _) (pullback.fst _ _) ⟨hC, hp'⟩
    ⟨hO, hF⟩ sq (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from M) (pullback.snd _ _)]
      exact IsPullback.of_hasPullback _ _) A hAp hA'
  refine ⟨fun e he ↦ ?_, ?_⟩
  · have h := (inertOverAssoc ⟨hC, hp'⟩ ⟨hO, hF⟩ sq _).1 (hinf e he)
    rwa [Category.assoc, Category.assoc, hAj] at h
  · have key (t₁ : assocNerve.{u} ⟶ O) (t₂ : deltaOpNerve.{u} ⟶ O) (h₁ : A ≫ pullback.fst _ _ = t₁)
        (h₂ : (cutMap ≫ A) ≫ pullback.fst _ _ = t₂) :
        ∃ θ : restricted (𝟙 lmNerve.{u}) q (IsOperadMap lmProj (q ≫ lmProj)) assocToLMMap t₁ ⟶
            restricted γMap q (IsAInfModule q) deltaOpInclOne t₂,
          θ ≫ restrictedInclusion _ _ _ _ _ =
            restrictedInclusion _ _ _ _ _ ≫ (pre γMap).app O ∧ categoricalEquivalences θ := by
      subst h₁ h₂
      obtain ⟨θ, hθ, eθ⟩ := hθ
      exact ⟨θ, hθ.trans (Category.assoc _ _ _).symm, eθ.categoricalEquivalences⟩
    exact key _ _ hAj (by rw [Category.assoc, hAj])

end HABook.TrivialAlgebraModules

open HABook.TrivialAlgebraModules in
/-- Higher Algebra, Proposition 4.2.4.9. Left modules over an algebra whose unit is an equivalence
are the objects of the underlying ∞-category. -/
public theorem HABook.modulesOverTrivialAlgebra : HASpec.modulesOverTrivialAlgebra.{u} := by
  intro O _ q ⟨hq, hO⟩ A hA
  -- Pass to the other encoding of `LM⊗`.
  let q' : O ⟶ lmNerve.{u} := q ≫ lmEncodingIso.hom
  have sq : IsPullback (𝟙 O) q' q lmEncodingIso.inv := IsPullback.of_horiz_isIso
    ⟨by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have hq' : IsCocartesianFibration q' :=
    HigherToposTheory.isCocartesianFibration_of_isPullback sq hq
  have hlm : q' ≫ lmProj = q ≫ lmMap := by
    rw [Category.assoc, lmEncodingIso_hom_lmProj]
  have hO' : IsInfinityOperad (q' ≫ lmProj) := by
    rw [hlm]
    exact hO
  have hF : HigherAlgebra.Operad.IsOperadFibration (q' ≫ lmProj) lmProj q' :=
    isOperadFibration_of_isCocartesianFibration lmOperad.1 hq'
  let A₀ := (AlgC q).ι.app (op ⦋0⦌) A
  let t : assocNerve.{u} ⟶ O := assocEncodingIso.inv ≫ overMap A₀
  have hincl : assocToLMMap ≫ lmEncodingIso.inv = assocEncodingIso.inv ≫ assocIncl := by
    rw [Iso.comp_inv_eq, Category.assoc, assocIncl_lmEncodingIso_hom, Iso.inv_hom_id_assoc]
  have ht : t ≫ q' = assocToLMMap := by
    rw [Category.assoc, ← Category.assoc (overMap A₀), overMap_over, assocIncl_lmEncodingIso_hom,
      Iso.inv_hom_id_assoc]
  have hlm' : lmEncodingIso.inv ≫ lmMap = lmProj := by
    rw [← lmEncodingIso_hom_lmProj, Iso.inv_hom_id_assoc]
  have htop : IsOperadMap assocProj (q' ≫ lmProj) t := by
    rw [hlm]
    refine (isOperadMap_iff_precomp_iso assocProj (assocIncl ≫ lmMap) _ assocEncodingIso.symm ?_
      (overMap A₀)).2 ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 A.2)
    rw [Iso.symm_hom, ← Category.assoc, ← hincl, Category.assoc, hlm', assocToLMMap_comp_lmProj]
  -- The strict fiber in the statement, in the other encoding.
  obtain ⟨e₀, he₀⟩ := exists_strictFiberIso (algOver_eq (𝟙 LM.{u}) q) (restrictToAlgFun_fst q)
    (const_fst A₀)
  have hop {F : LM.{u} ⟶ O} : IsOperadMap (𝟙 _ ≫ lmMap) (q ≫ lmMap) F ↔
      IsOperadMap lmProj (q' ≫ lmProj) (lmEncodingIso.inv ≫ F) := by
    rw [hlm, Category.id_comp]
    exact (isOperadMap_iff_precomp_iso lmProj lmMap _ lmEncodingIso.symm hlm' F).symm
  obtain ⟨e₁, he₁⟩ := exists_iso_of_families
    (restrictedInclusion (𝟙 LM.{u}) q (isOperadMap (𝟙 _ ≫ lmMap) (q ≫ lmMap)) assocIncl
      (overMap A₀))
    (restrictedInclusion (𝟙 lmNerve.{u}) q' (IsOperadMap lmProj (q' ≫ lmProj)) assocToLMMap t)
    lmEncodingIso.symm
    (fun T h hg ↦ by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := restricted_iff h |>.1 hg
      refine (restricted_iff _).2 ⟨⟨?_, fun v ↦ ?_⟩, ?_⟩
      · rw [Iso.symm_hom, Category.assoc, ← Category.assoc h, h₁, Category.comp_id,
          CartesianMonoidalCategory.whiskerRight_fst_assoc, Iso.inv_hom_id]
      · rw [families_restrict]
        exact hop.1 (h₂ v)
      · rw [Iso.symm_hom, ← comp_whiskerRight_assoc, hincl, comp_whiskerRight_assoc, h₃,
          CartesianMonoidalCategory.whiskerRight_fst_assoc])
    (fun T h hg ↦ by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := restricted_iff h |>.1 hg
      refine (restricted_iff _).2 ⟨⟨?_, fun v ↦ ?_⟩, ?_⟩
      · rw [← cancel_mono lmEncodingIso.hom, Iso.symm_inv, Category.assoc, Category.assoc]
        refine (congrArg (lmEncodingIso.hom ▷ T ≫ ·) h₁).trans ?_
        rw [Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst, Category.comp_id]
      · rw [families_restrict]
        refine hop.2 ?_
        rw [Iso.symm_inv, Iso.inv_hom_id_assoc]
        exact h₂ v
      · rw [Iso.symm_inv, ← comp_whiskerRight_assoc, assocIncl_lmEncodingIso_hom,
          comp_whiskerRight_assoc, h₃, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          Iso.hom_inv_id_assoc])
  obtain ⟨hinf, θ, hθ, eθ⟩ := exists_comparison hq' hO' hF t ht htop
  -- The unit condition.
  have hu (f : standardSimplex.{u} 0 ⟶ standardSimplex 1) :
      IsCocartesianEdge q' (nerveEdge f ≫ cutMap ≫ t) := by
    refine (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq
      _).2 ?_
    have he : nerveEdge f ≫ cutMap ≫ t = nerveEdge unitMorAssoc ≫ overMap A₀ := by
      have h := nerveEdge_unitMorAssoc_assocEncodingIso_hom (cutFunctor.map f)
      rw [← Iso.eq_comp_inv] at h
      rw [h, Category.assoc, ← Category.assoc (nerveEdge f)]
      exact congrArg (· ≫ t) (Quasicategory.nerveEdge_comp_nerveMap cutFunctor f)
    rw [Category.comp_id, he]
    exact hA
  obtain ⟨m, hm₁, em⟩ :=
    exists_moduleSectionEquivalence hq' hF hO' (by rw [Category.assoc, ht]) hinf hu
  -- Evaluate the coCartesian sections at the initial vertex.
  have : InnerFibration q' :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q').1 hq').1
  obtain ⟨ρ, hρ⟩ := exists_mapsOverSubcomplex_precomp (p := q')
    (SSet.const start.{u} : (Δ[0] : SSet.{u}) ⟶ _) (b := γMap) rfl (Q := AllCocartesian q')
    (Q' := AllCocartesian q') (fun F _ h e ↦ by rw [← Category.assoc]; exact h _)
  have eρ := HigherToposTheory.categoricalEquivalences_of_trivialKanFibrations'
    (trivialKanFibrations_mapsOver_of_leftAnodyneExtensions hq' start_leftAnodyne hρ)
  obtain ⟨e₂, he₂⟩ := exists_pointFiberIso (p := q') (SSet.const_comp start.{u} γMap)
    (AllCocartesian q') allCocartesian_point
  let r := m ≫ ρ ≫ e₂.hom
  have hr : r ≫ pullback.fst _ _ = restrictedInclusion _ _ _ _ _ ≫ evalAt O start := by
    rw [Category.assoc, Category.assoc, he₂, reassoc_of% hρ, pre_evalAt, const_app_zero,
      reassoc_of% hm₁]
  have er : categoricalEquivalences r := categoricalEquivalences.comp_mem _ _ em <|
    categoricalEquivalences.comp_mem _ _ eρ (MorphismProperty.of_isIso categoricalEquivalences _)
  -- The fiber over `m`.
  have hm : γMap.app _ start = lmEncodingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm objM.{u}) := by
    refine Eq.trans ?_ lmEncodingIso_hom_objM.symm
    have h : HASpec.Ch04S05S01.γObj.{u} 0 0 = ⟨FinitePointed.obj 1, Set.univ⟩ :=
      congrArg (HASpec.Ch04S05S01.LMOperad.mk _) (Set.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ ULift.ext (Subsingleton.elim (α := Fin 1) _ _)⟩)
    exact ComposableArrows.ext₀ h
  have hm' : lmEncodingIso.inv.app (op ⦋0⦌) (γMap.app _ start) = nerveEquiv.symm objM.{u} := by
    rw [hm]
    exact ConcreteCategory.congr_hom (congr_app lmEncodingIso.hom_inv_id _) _
  have sqm : IsPullback (pullback.fst q' (SSet.const (γMap.app _ start) :
      (Δ[0] : SSet.{u}) ⟶ lmNerve.{u})) (pullback.snd _ _) q
      (SSet.const (nerveEquiv.symm objM)) := by
    have h := (IsPullback.of_hasPullback q' (SSet.const (γMap.app _ start) :
      (Δ[0] : SSet.{u}) ⟶ lmNerve.{u})).paste_horiz sq
    rw [Category.comp_id, SSet.const_comp, hm'] at h
    exact h
  let κ := sqm.isoPullback
  have hκ : κ.hom ≫ fiberMProj q = pullback.fst _ _ := sqm.isoPullback_hom_fst
  have h : forgetToFiberMA q A = e₀.hom ≫ e₁.hom ≫ θ ≫ r ≫ κ.hom := by
    have : Mono (fiberMProj q) := ⟨fun _ _ h ↦
      pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    rw [← cancel_mono (fiberMProj q)]
    simp only [Category.assoc]
    rw [hκ, hr, reassoc_of% hθ, pre_evalAt, reassoc_of% he₁, pre_evalAt, reassoc_of% he₀]
    rw [Iso.symm_hom, hm']
    exact congrArg (pullback.fst _ _ ≫ ·) (forgetToFiberM_fst q)
  rw [h]
  exact IsCategoricalEquivalence.of_categoricalEquivalences _ <|
    categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso categoricalEquivalences _) <|
    categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso categoricalEquivalences _) <|
    categoricalEquivalences.comp_mem _ _ eθ <|
    categoricalEquivalences.comp_mem _ _ er (MorphismProperty.of_isIso categoricalEquivalences _)

end
