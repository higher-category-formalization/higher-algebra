module

public import HigherAlgebra.ModelCategory.SimplicialResolutions
public import HigherAlgebra.SimplicialCategory.SimplicialObjectTensor
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.QuillenTheoremA
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Maps to injectively fibrant simplicial objects

Let `Y` be a simplicial object of a model category `A`. For an object `x` we consider the simplicial
set `mapsTo Y` of maps `x ⟶ Y`, whose `n`-simplices are the maps from `x` to the object of
`n`-simplices of `Y`. Assume that `Y` is injectively fibrant. We prove the following.

* Restriction along a trivial cofibration is a trivial Kan fibration
  (`trivialKanFibrations_mapsTo_map`).
* Restriction along a weak equivalence between cofibrant objects is a weak homotopy equivalence
  (`simplicialGeometricWeakEquivalences_mapsTo_map`).
* If `X` receives a map from the constant simplicial object at `x` that is a trivial cofibration in
  each degree, then the mapping space of simplicial objects from `X` to `Y` is equivalent to the
  simplicial set of maps `x ⟶ Y` (`trivialKanFibrations_mapsToOfHom`).

All three follow from an extension property for families of maps indexed by the simplices of a
simplicial set (`IsInjectivelyFibrantSimplicialObject.exists_homObj`). To prove it, we use tensors
of simplicial objects with simplicial sets: the corner map of a monomorphism of simplicial sets and
a trivial cofibration is again a trivial cofibration in each degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Prod Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HigherAlgebra

/-- The simplicial set of maps from an object `x` to a simplicial object `Y`, whose `n`-simplices
are the maps `x ⟶ Y _⦋n⦌`, as a functor of `x`. -/
abbrev mapsTo {A : Type u} [Category.{v} A] (Y : SimplicialObject A) : Aᵒᵖ ⥤ SSet.{v} :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj Y

variable {A : Type u} [Category.{v} A] [ModelCategory A]

private theorem trivialCofibrations_corner {x x' X X' P : A} {i : x ⟶ x'}
    (hi : trivialCofibrations A i) {K L : Type w} {ι : K → L} (hι : Function.Injective ι)
    {a : L → (x ⟶ X)} (ha : IsColimit (Cofan.mk X a))
    {a' : L → (x' ⟶ X')} (ha' : IsColimit (Cofan.mk X' a'))
    {inl : K → (x' ⟶ P)} {inr : X ⟶ P} (hP : ∀ k, i ≫ inl k = a (ι k) ≫ inr)
    (hext : ∀ {Z : A} {f g : P ⟶ Z}, (∀ k, inl k ≫ f = inl k ≫ g) → inr ≫ f = inr ≫ g → f = g)
    {j : P ⟶ X'} (hl : ∀ k, inl k ≫ j = a' (ι k)) (hr : ∀ l, a l ≫ inr ≫ j = i ≫ a' l) :
    trivialCofibrations A j := by
  rw [← fibrations_llp] at hi ⊢
  intro E Z p hp
  have := hi p hp
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' (l : L) : CommSq (a l ≫ inr ≫ t) i p (a' l ≫ b) :=
    ⟨by rw [Category.assoc, Category.assoc, sq.w, ← reassoc_of% (hr l)]⟩
  have key (l : L) : ∃ c : x' ⟶ E, c ≫ p = a' l ≫ b ∧ i ≫ c = a l ≫ inr ≫ t ∧
      ∀ k, ι k = l → inl k ≫ t = c := by
    by_cases h : ∃ k, ι k = l
    · obtain ⟨k, rfl⟩ := h
      refine ⟨inl k ≫ t, ?_, ?_, fun k' hk' ↦ by rw [hι hk']⟩
      · rw [Category.assoc, sq.w, reassoc_of% (hl k)]
      · rw [reassoc_of% (hP k)]
    · exact ⟨(sq' l).lift, (sq' l).fac_right, (sq' l).fac_left, fun k hk ↦ (h ⟨k, hk⟩).elim⟩
  choose c hc₁ hc₂ hc₃ using key
  have hc (l : L) : a' l ≫ Cofan.IsColimit.desc ha' c = c l := Cofan.IsColimit.fac ha' c l
  refine ⟨⟨⟨Cofan.IsColimit.desc ha' c, ?_, ?_⟩⟩⟩
  · refine hext (fun k ↦ ?_) (Cofan.IsColimit.hom_ext ha _ _ fun l ↦ ?_)
    · rw [reassoc_of% (hl k), hc, hc₃ _ k rfl]
    · change a l ≫ _ = a l ≫ _
      rw [reassoc_of% (hr l), hc, hc₂]
  · refine Cofan.IsColimit.hom_ext ha' _ _ fun l ↦ ?_
    change a' l ≫ _ = a' l ≫ _
    rw [reassoc_of% (hc l), hc₁]

/-- Let `i : X ⟶ X'` be a map of simplicial objects that is a trivial cofibration in each degree,
and let `Y` be injectively fibrant. Let `ι : K ⟶ L` be a monomorphism of simplicial sets with
finitely many simplices in each degree. A family of maps `X' ⟶ Y` indexed by `K` and a compatible
family of maps `X ⟶ Y` indexed by `L` have a common extension. -/
theorem IsInjectivelyFibrantSimplicialObject.exists_homObj {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) {X X' : SimplicialObject A} {i : X ⟶ X'}
    (hi : ∀ n, trivialCofibrations A (i.app n)) {K L : SSet.{w}} (ι : K ⟶ L) [Mono ι]
    [∀ n, Finite (L _⦋n⦌)] (f : Functor.HomObj X' Y K) (g : Functor.HomObj X Y L)
    (h : ∀ n (k : K.obj n), i.app n ≫ f.app n k = g.app n (ι.app n k)) :
    ∃ e : Functor.HomObj X' Y L, (∀ n (k : K.obj n), e.app n (ι.app n k) = f.app n k) ∧
      ∀ n (l : L.obj n), i.app n ≫ e.app n l = g.app n l := by
  have hι (n) : Function.Injective (ι.app n) := (mono_iff_injective _).1 inferInstance
  have (n : ℕ) : Finite (K _⦋n⦌) := Finite.of_injective _ (hι _)
  obtain ⟨XK, a, ha⟩ := exists_isSimplicialTensor (K := K) X
  obtain ⟨XL, b, hb⟩ := exists_isSimplicialTensor (K := L) X
  obtain ⟨XK', a', ha'⟩ := exists_isSimplicialTensor (K := K) X'
  obtain ⟨XL', b', hb'⟩ := exists_isSimplicialTensor (K := L) X'
  let s : XK ⟶ XK' := ha.homObjEquiv _
    ((Functor.HomObj.ofNatTrans i).comp ((ha'.homObjEquiv _).symm (𝟙 _)))
  let t : XK ⟶ XL := ha.homObjEquiv _ (((hb.homObjEquiv _).symm (𝟙 _)).map ι)
  let c₁ : XK' ⟶ XL' := ha'.homObjEquiv _ (((hb'.homObjEquiv _).symm (𝟙 _)).map ι)
  let c₂ : XL ⟶ XL' := hb.homObjEquiv _
    ((Functor.HomObj.ofNatTrans i).comp ((hb'.homObjEquiv _).symm (𝟙 _)))
  have hs (n : ℕ) (k) : a n k ≫ s.app (op ⦋n⦌) = i.app (op ⦋n⦌) ≫ a' n k :=
    (ha.ι_homObjEquiv _ _ n k).trans (congrArg (i.app (op ⦋n⦌) ≫ ·) (Category.comp_id (a' n k)))
  have ht (n : ℕ) (k) : a n k ≫ t.app (op ⦋n⦌) = b n (ι.app _ k) :=
    (ha.ι_homObjEquiv _ _ n k).trans (Category.comp_id (b n (ι.app _ k)))
  have hc₁ (n : ℕ) (k) : a' n k ≫ c₁.app (op ⦋n⦌) = b' n (ι.app _ k) :=
    (ha'.ι_homObjEquiv _ _ n k).trans (Category.comp_id (b' n (ι.app _ k)))
  have hc₂ (n : ℕ) (l) : b n l ≫ c₂.app (op ⦋n⦌) = i.app (op ⦋n⦌) ≫ b' n l :=
    (hb.ι_homObjEquiv _ _ n l).trans (congrArg (i.app (op ⦋n⦌) ≫ ·) (Category.comp_id (b' n l)))
  have hsc : s ≫ c₁ = t ≫ c₂ := by
    ext ⟨⟨n⟩⟩
    refine ha.hom_ext fun k ↦ ?_
    change a n k ≫ s.app _ ≫ c₁.app _ = a n k ≫ t.app _ ≫ c₂.app _
    rw [reassoc_of% (hs n k), reassoc_of% (ht n k), hc₁, hc₂]
  let F₁ : XK' ⟶ Y := ha'.homObjEquiv _ f
  let F₂ : XL ⟶ Y := hb.homObjEquiv _ g
  have hF₁ (n : ℕ) (k) : a' n k ≫ F₁.app (op ⦋n⦌) = f.app _ k := ha'.ι_homObjEquiv _ _ n k
  have hF₂ (n : ℕ) (l) : b n l ≫ F₂.app (op ⦋n⦌) = g.app _ l := hb.ι_homObjEquiv _ _ n l
  have hsF : s ≫ F₁ = t ≫ F₂ := by
    ext ⟨⟨n⟩⟩
    refine ha.hom_ext fun k ↦ ?_
    change a n k ≫ s.app _ ≫ F₁.app _ = a n k ≫ t.app _ ≫ F₂.app _
    rw [reassoc_of% (hs n k), reassoc_of% (ht n k), hF₁, hF₂, h]
  let P : SimplicialObject A := pushout s t
  let j : P ⟶ XL' := pushout.desc c₁ c₂ hsc
  have hj₁ (n) : (pushout.inl s t).app n ≫ j.app n = c₁.app n :=
    NatTrans.congr_app (pushout.inl_desc c₁ c₂ hsc) n
  have hj₂ (n) : (pushout.inr s t).app n ≫ j.app n = c₂.app n :=
    NatTrans.congr_app (pushout.inr_desc c₁ c₂ hsc) n
  obtain ⟨G, hG⟩ := hY j (fun n ↦ by
    obtain ⟨⟨n⟩⟩ := n
    refine trivialCofibrations_corner (hi (op ⦋n⦌)) (hι (op ⦋n⦌)) (hb.isColimit n).some
      (hb'.isColimit n).some (inl := fun k ↦ a' n k ≫ (pushout.inl s t).app (op ⦋n⦌))
      (inr := (pushout.inr s t).app (op ⦋n⦌)) (fun k ↦ ?_) (fun {Z u v} h₁ h₂ ↦ ?_)
      (fun k ↦ ?_) (fun l ↦ ?_)
    · rw [← reassoc_of% (hs n k), ← reassoc_of% (ht n k)]
      exact congrArg (a n k ≫ ·) (NatTrans.congr_app (pushout.condition (f := s) (g := t)) _)
    · refine ((IsPushout.of_hasPushout s t).map ((evaluation _ _).obj (op ⦋n⦌))).hom_ext
        (ha'.hom_ext fun k ↦ ?_) h₂
      exact (Category.assoc _ _ _).symm.trans ((h₁ k).trans (Category.assoc _ _ _))
    · rw [Category.assoc, hj₁, hc₁]
    · rw [hj₂, hc₂]) (pushout.desc F₁ F₂ hsF)
  have hG₁ : c₁ ≫ G = F₁ := by
    rw [← pushout.inl_desc c₁ c₂ hsc, Category.assoc]
    exact (congrArg (pushout.inl s t ≫ ·) hG).trans (pushout.inl_desc _ _ _)
  have hG₂ : c₂ ≫ G = F₂ := by
    rw [← pushout.inr_desc c₁ c₂ hsc, Category.assoc]
    exact (congrArg (pushout.inr s t ≫ ·) hG).trans (pushout.inr_desc _ _ _)
  refine ⟨(hb'.homObjEquiv _).symm G, ?_, ?_⟩
  · rintro ⟨⟨n⟩⟩ k
    change b' n (ι.app _ k) ≫ G.app (op ⦋n⦌) = _
    rw [← hc₁, Category.assoc, ← hF₁, ← hG₁]
    rfl
  · rintro ⟨⟨n⟩⟩ l
    change i.app (op ⦋n⦌) ≫ b' n l ≫ G.app (op ⦋n⦌) = _
    rw [← Category.assoc, ← hc₂, Category.assoc, ← hF₂, ← hG₂]
    rfl

/-! ### Comparison with mapping spaces -/

/-- Let `i` be a map from the constant simplicial object at `x` to `X`. Restriction along `i` is a
map from the mapping space of simplicial objects `X ⟶ Y` to the simplicial set of maps `x ⟶ Y`. -/
def mapsToOfHom {x : A} {X : SimplicialObject A} (i : (SimplicialObject.const A).obj x ⟶ X)
    (Y : SimplicialObject A) : (X ⟶[SSet.{v}] Y) ⟶ (mapsTo Y).obj (op x) where
  app n := ↾fun φ : Functor.HomObj X Y (coyoneda.obj (op n)) ↦ i.app n ≫ φ.app n (𝟙 n)
  naturality n m f := by
    ext φ
    let φ : Functor.HomObj X Y (coyoneda.obj (op n)) := φ
    change i.app m ≫ φ.app m (f ≫ 𝟙 m) = (i.app n ≫ φ.app n (𝟙 n)) ≫ Y.map f
    have h := φ.naturality f (𝟙 n)
    have h' : (coyoneda.obj (op n)).map f (𝟙 n) = f ≫ 𝟙 m :=
      (Category.id_comp f).trans (Category.comp_id f).symm
    rw [h'] at h
    have hi : i.app m = i.app n ≫ X.map f := (Category.id_comp _).symm.trans (i.naturality f)
    rw [Category.assoc, ← h, hi, Category.assoc]

/-- If `Y` is injectively fibrant and `i` is a trivial cofibration in each degree, then
`mapsToOfHom i Y` is a trivial Kan fibration. -/
theorem trivialKanFibrations_mapsToOfHom {x : A} {X : SimplicialObject A}
    (i : (SimplicialObject.const A).obj x ⟶ X) (hi : ∀ n, trivialCofibrations A (i.app n))
    {Y : SimplicialObject A} (hY : IsInjectivelyFibrantSimplicialObject Y) :
    trivialKanFibrations (mapsToOfHom i Y) := by
  rw [trivialKanFibrations_iff]
  refine fun n ↦ ⟨fun {a b} sq ↦ ?_⟩
  let f : Functor.HomObj X Y (∂Δ[n] : SSet.{v}) := Functor.functorHomEquiv X Y _ a
  let g : Functor.HomObj ((SimplicialObject.const A).obj x) Y (Δ[n] : SSet.{v}) :=
    { app m l := b.app m l
      naturality {m m'} α l := by
        refine (Category.id_comp _).trans ?_
        exact b.naturality_apply α l }
  obtain ⟨e, he, he'⟩ := hY.exists_homObj hi (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι f g
    fun m k ↦ congrArg (fun h : (∂Δ[n] : SSet.{v}) ⟶ (mapsTo Y).obj (op x) ↦ h.app m k) sq.w
  refine ⟨⟨⟨(Functor.functorHomEquiv X Y _).symm e, ?_, ?_⟩⟩⟩
  · apply (Functor.functorHomEquiv X Y _).injective
    change ((Functor.functorHomEquiv X Y _) ((Functor.functorHomEquiv X Y _).symm e)).map _ = f
    rw [Equiv.apply_symm_apply]
    exact Functor.HomObj.ext (funext₂ he)
  · ext m l
    change i.app m ≫ ((Functor.functorHomEquiv X Y _)
      ((Functor.functorHomEquiv X Y _).symm e)).app m l = _
    rw [Equiv.apply_symm_apply]
    exact he' m l

/-- If `Y` is injectively fibrant, then restriction along a trivial cofibration `x ⟶ x'` is a
trivial Kan fibration from the simplicial set of maps `x' ⟶ Y` to that of maps `x ⟶ Y`. -/
theorem trivialKanFibrations_mapsTo_map {x x' : A} (i : x ⟶ x') (hi : trivialCofibrations A i)
    {Y : SimplicialObject A} (hY : IsInjectivelyFibrantSimplicialObject Y) :
    trivialKanFibrations ((mapsTo Y).map i.op) := by
  rw [trivialKanFibrations_iff]
  have hom (K : SSet.{v}) {z : A} (a : K ⟶ (mapsTo Y).obj (op z)) :
      ∃ φ : Functor.HomObj ((SimplicialObject.const A).obj z) Y K, ∀ m k, φ.app m k = a.app m k :=
    ⟨{ app m l := a.app m l
       naturality α l := (Category.id_comp _).trans (a.naturality_apply α l) }, fun _ _ ↦ rfl⟩
  refine fun n ↦ ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨f, hf⟩ := hom _ a
  obtain ⟨g, hg⟩ := hom _ b
  obtain ⟨e, he, he'⟩ := hY.exists_homObj (i := (SimplicialObject.const A).map i) (fun _ ↦ hi)
    (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι f g (fun m k ↦ by
      rw [hf, hg]
      exact congrArg (fun h : (∂Δ[n] : SSet.{v}) ⟶ (mapsTo Y).obj (op x) ↦ h.app m k) sq.w)
  let l : (Δ[n] : SSet.{v}) ⟶ (mapsTo Y).obj (op x') :=
    { app m := ↾fun k ↦ e.app m k
      naturality m m' α := by
        ext k
        exact (Category.id_comp _).symm.trans (e.naturality α k) }
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · ext m k
    exact (he m k).trans (hf m k)
  · ext m k
    exact (he' m k).trans (hg m k)

/-- If `Y` is injectively fibrant, then restriction along a weak equivalence between cofibrant
objects is a weak homotopy equivalence on the simplicial sets of maps to `Y`. -/
theorem simplicialGeometricWeakEquivalences_mapsTo_map {x x' : A} [IsCofibrant x] [IsCofibrant x']
    (f : x ⟶ x') [WeakEquivalence f] {Y : SimplicialObject A}
    (hY : IsInjectivelyFibrantSimplicialObject Y) :
    simplicialGeometricWeakEquivalences ((mapsTo Y).map f.op) := by
  have hW : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let h := Classical.arbitrary (CofibrantBrownFactorization f)
  have hi := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_mapsTo_map h.i ⟨h.hi, mem_weakEquivalences _⟩ hY)
  have hs := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_mapsTo_map h.s ⟨mem_cofibrations _, mem_weakEquivalences _⟩ hY)
  have hp : simplicialGeometricWeakEquivalences ((mapsTo Y).map h.p.op) := by
    refine hW.of_postcomp _ _ hs ?_
    have hps : (mapsTo Y).map h.p.op ≫ (mapsTo Y).map h.s.op = 𝟙 _ := by
      rw [← Functor.map_comp, ← op_comp, h.s_p]
      exact (mapsTo Y).map_id _
    rw [hps, simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    exact MorphismProperty.id_mem _ _
  rw [← h.fac, op_comp, Functor.map_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hp hi

end HigherAlgebra
