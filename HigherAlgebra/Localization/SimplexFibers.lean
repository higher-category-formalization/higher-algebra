module

public import HigherAlgebra.Localization.FiberwiseEquivalences
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Fibers of simplicial objects over simplices

Let `B` be a simplicial object in the category of simplicial sets over `K`. For an `n`-simplex `τ`
of `K`, the `n`-simplices over `τ` of the values of `B` form a simplicial set `simplexFiber B τ`.

We show that a map `f : B ⟶ B'` gives an equivalence of the diagonals after inverting any set of
edges of `K` if it is a weak homotopy equivalence on these simplicial sets for all simplices of `K`.
The reason is that the base changes of the diagonals are also the diagonals of bisimplicial sets
that are coproducts of these simplicial sets in every degree.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.BisimplicialDiagonal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {K : SSet.{u}}

/-- The simplicial set of the `n`-simplices over `τ` of the values of `B`. -/
@[expose] def simplexFiber (B : SimplexCategoryᵒᵖ ⥤ Over K) {n : SimplexCategoryᵒᵖ}
    (τ : K.obj n) : SSet.{u} where
  obj m := {c : (B.obj m).left.obj n // (B.obj m).hom.app n c = τ}
  map {m _} β := ↾fun c ↦ ⟨(B.map β).left.app n c.1,
    (ConcreteCategory.congr_hom
      (congrArg (fun g : (B.obj m).left ⟶ K ↦ g.app n) (Over.w (B.map β))) c.1).trans c.2⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext (ConcreteCategory.congr_hom
    (congrArg (fun g : B.obj m ⟶ B.obj m ↦ g.left.app n) (B.map_id m)) c.1)
  map_comp {m _ k} β γ := ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext
    (ConcreteCategory.congr_hom
      (congrArg (fun g : B.obj m ⟶ B.obj k ↦ g.left.app n) (B.map_comp β γ)) c.1)

/-- The map between the simplicial sets of simplices over `τ`. -/
@[expose] def simplexFiberMap {B B' : SimplexCategoryᵒᵖ ⥤ Over K} (f : B ⟶ B')
    {n : SimplexCategoryᵒᵖ} (τ : K.obj n) : simplexFiber B τ ⟶ simplexFiber B' τ where
  app m := ↾fun c ↦ ⟨(f.app m).left.app n c.1,
    (ConcreteCategory.congr_hom
      (congrArg (fun g : (B.obj m).left ⟶ K ↦ g.app n) (Over.w (f.app m))) c.1).trans c.2⟩
  naturality {m l} β := ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext
    (ConcreteCategory.congr_hom
      (congrArg (fun g : B.obj m ⟶ B'.obj l ↦ g.left.app n) (f.naturality β)) c.1)

section Coproducts

attribute [local instance] kanQuillenModelCategory

/-- A coproduct of weak homotopy equivalences is a weak homotopy equivalence. -/
private theorem weakEquivalence_sigmaMap {I : Type u} {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, WeakEquivalence (f i)) : WeakEquivalence (Limits.Sigma.map f) := by
  have hc (X : SSet.{u}) : IsCofibrant X :=
    (isCofibrant_iff _).2 ((cofibration_iff _).2 (inferInstanceAs (Mono (initial.to X))))
  let d (i : I) : CofibrantBrownFactorization (f i) :=
    Classical.choice inferInstance
  have ht {A B : I → SSet.{u}} (g : ∀ i, A i ⟶ B i) (hg : ∀ i, trivialCofibrations _ (g i)) :
      WeakEquivalence (Limits.Sigma.map g) := by
    have : (trivialCofibrations SSet.{u}).IsStableUnderCoproductsOfShape I := by
      rw [← fibrations_llp]
      infer_instance
    exact ((mem_trivialCofibrations_iff _).1
      (MorphismProperty.IsStableUnderColimitsOfShape.condition _ _ _ _ (coproductIsCoproduct A)
        (coproductIsCoproduct B) (Discrete.natTrans (fun i ↦ g i.as))
        (fun i ↦ hg i.as) _ (fun i ↦ Sigma.ι_map g i.as))).2
  have hp : WeakEquivalence (Limits.Sigma.map (fun i ↦ (d i).p)) := by
    have := ht (fun i ↦ (d i).s) (fun i ↦ (mem_trivialCofibrations_iff _).2
      ⟨inferInstance, inferInstance⟩)
    apply weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
      (f := Limits.Sigma.map (fun i ↦ (d i).s))
    ext i
    simp
  have hi := ht (fun i ↦ (d i).i) (fun i ↦
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩)
  rw [show Limits.Sigma.map f =
    Limits.Sigma.map (fun i ↦ (d i).i) ≫ Limits.Sigma.map (fun i ↦ (d i).p) by ext i; simp]
  infer_instance

private theorem weakEquivalence_cofan {I : Type u} {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, simplicialGeometricWeakEquivalences (f i)) {c : Cofan X} {d : Cofan Y}
    (hc : IsColimit c) (hd : IsColimit d) (g : c.pt ⟶ d.pt)
    (hg : ∀ i, c.inj i ≫ g = f i ≫ d.inj i) :
    simplicialGeometricWeakEquivalences g := by
  have h := (weakEquivalence_iff _).1
    (weakEquivalence_sigmaMap f fun i ↦ (weakEquivalence_iff _).2 (hf i))
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk ((coproductIsCoproduct X).coconePointUniqueUpToIso hc)
      ((coproductIsCoproduct Y).coconePointUniqueUpToIso hd) ?_)).1 h
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  have h₁ : Sigma.ι X i ≫ ((coproductIsCoproduct X).coconePointUniqueUpToIso hc).hom = c.inj i :=
    (coproductIsCoproduct X).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
  have h₂ : Sigma.ι Y i ≫ ((coproductIsCoproduct Y).coconePointUniqueUpToIso hd).hom = d.inj i :=
    (coproductIsCoproduct Y).comp_coconePointUniqueUpToIso_hom hd ⟨i⟩
  refine Eq.trans ?_ ((congrArg (· ≫ g) h₁).trans ((hg i).trans ?_))
  · exact (Category.assoc _ _ _).symm
  · rw [← h₂]
    exact (Sigma.ι_map_assoc _ _ _).symm

end Coproducts

section BaseChange

variable {D A : SSet.{u}} (L : K ⟶ D) (p : A ⟶ D)

/-- The pairs of an `n`-simplex of the `m`-th value of `B` and an `n`-simplex of `A` with the same
image in `D`. -/
@[ext] private structure Pair (B : SimplexCategoryᵒᵖ ⥤ Over K) (n m : SimplexCategoryᵒᵖ) where
  fst : (B.obj m).left.obj n
  snd : A.obj n
  eq : L.app n ((B.obj m).hom.app n fst) = p.app n snd

private theorem hom_app_left {S T : Over K} (f : S ⟶ T) (n : SimplexCategoryᵒᵖ)
    (c : S.left.obj n) : T.hom.app n (f.left.app n c) = S.hom.app n c :=
  ConcreteCategory.congr_hom (congrArg (fun g : S.left ⟶ K ↦ g.app n) (Over.w f)) c

private theorem left_app_congr {S T : Over K} {f g : S ⟶ T} (h : f = g) (n : SimplexCategoryᵒᵖ)
    (c : S.left.obj n) : f.left.app n c = g.left.app n c := by rw [h]

/-- The base change of a simplicial object over `K` as a bisimplicial set. The first direction is
the one of the simplicial sets over `K`. -/
private def twist (B : SimplexCategoryᵒᵖ ⥤ Over K) : Diagram.{u} where
  obj n :=
    { obj m := Pair L p B n m
      map β := ↾fun z ↦ ⟨(B.map β).left.app n z.fst, z.snd, by rw [hom_app_left, z.eq]⟩
      map_id m := ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Pair.ext ?_ rfl
        exact left_app_congr (B.map_id m) n z.fst
      map_comp β γ := ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Pair.ext ?_ rfl
        exact left_app_congr (B.map_comp β γ) n z.fst }
  map {n n'} α :=
    { app m := ↾fun z ↦ ⟨(B.obj m).left.map α z.fst, A.map α z.snd,
        (congrArg (L.app n') ((B.obj m).hom.naturality_apply α z.fst)).trans
          ((L.naturality_apply α _).trans ((congrArg (D.map α) z.eq).trans
            (p.naturality_apply α _).symm))⟩
      naturality _ _ β := ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Pair.ext ?_ rfl
        exact ((B.map β).left.naturality_apply α z.fst).symm }
  map_id n := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Pair.ext (ConcreteCategory.congr_hom ((B.obj m).left.map_id n) z.fst)
      (ConcreteCategory.congr_hom (A.map_id n) z.snd)
  map_comp α β := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Pair.ext (ConcreteCategory.congr_hom ((B.obj m).left.map_comp α β) z.fst)
      (ConcreteCategory.congr_hom (A.map_comp α β) z.snd)

private def twistMap {B B' : SimplexCategoryᵒᵖ ⥤ Over K} (f : B ⟶ B') :
    twist L p B ⟶ twist L p B' where
  app n :=
    { app m := ↾fun z : Pair L p B n m ↦ (⟨(f.app m).left.app n z.fst, z.snd, by
        rw [hom_app_left, z.eq]⟩ : Pair L p B' n m)
      naturality _ _ β := ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Pair.ext ?_ rfl
        exact left_app_congr (f.naturality β) n z.fst }
  naturality _ _ α := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Pair.ext ?_ rfl
    exact (f.app m).left.naturality_apply α z.fst

private def twistFst (B : SimplexCategoryᵒᵖ ⥤ Over K) :
    diagonal.obj (twist L p B) ⟶ (diagonalOver B).left where
  app n := ↾fun z : Pair L p B n n ↦ z.fst
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun z : Pair L p B _ _ ↦
    (B.map α).left.naturality_apply α z.fst

private def twistSnd (B : SimplexCategoryᵒᵖ ⥤ Over K) : diagonal.obj (twist L p B) ⟶ A where
  app n := ↾fun z : Pair L p B n n ↦ z.snd
  naturality _ _ _ := rfl

private theorem isPullback_twist (B : SimplexCategoryᵒᵖ ⥤ Over K) :
    IsPullback (twistFst L p B) (twistSnd L p B) ((diagonalOver B).hom ≫ L) p :=
  IsPullback.of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun z : Pair L p B n n ↦ z.eq,
      fun _ _ h ↦ Pair.ext h.1 h.2, fun c a h ↦ ⟨(⟨c, a, h⟩ : Pair L p B n n), rfl, rfl⟩⟩

/-- In every degree the bisimplicial set is a coproduct of the simplicial sets of simplices over a
simplex of `K`. -/
private def twistCofan (B : SimplexCategoryᵒᵖ ⥤ Over K) (n : SimplexCategoryᵒᵖ) :
    Cofan (fun e : {e : K.obj n × A.obj n // L.app n e.1 = p.app n e.2} ↦ simplexFiber B e.1.1) :=
  Cofan.mk ((twist L p B).obj n) fun e ↦
    { app m := ↾fun c ↦ (⟨c.1, e.1.2, (congrArg (L.app n) c.2).trans e.2⟩ : Pair L p B n m)
      naturality _ _ _ := rfl }

private theorem inj_app_eq {B : SimplexCategoryᵒᵖ ⥤ Over K} {n m : SimplexCategoryᵒᵖ}
    {I : Type u} {τ : I → K.obj n} (s : Cofan fun i ↦ simplexFiber B (τ i)) {i j : I} (h : i = j)
    {c : (simplexFiber B (τ i)).obj m} {d : (simplexFiber B (τ j)).obj m} (hc : c.1 = d.1) :
    (s.inj i).app m c = (s.inj j).app m d := by
  subst h
  exact congrArg _ (Subtype.ext hc)

/-- The index of the summand of a pair. -/
private def Pair.index {B : SimplexCategoryᵒᵖ ⥤ Over K} {n m : SimplexCategoryᵒᵖ}
    (z : Pair L p B n m) : {e : K.obj n × A.obj n // L.app n e.1 = p.app n e.2} :=
  ⟨((B.obj m).hom.app n z.fst, z.snd), z.eq⟩

private def isColimitTwistCofan (B : SimplexCategoryᵒᵖ ⥤ Over K) (n : SimplexCategoryᵒᵖ) :
    IsColimit (twistCofan L p B n) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app m := ↾fun z : Pair L p B n m ↦ (s.inj (z.index L p)).app m ⟨z.fst, rfl⟩
        naturality m l β := ConcreteCategory.hom_ext _ _ fun z : Pair L p B n m ↦ by
          refine Eq.trans ?_ ((s.inj (z.index L p)).naturality_apply β ⟨z.fst, rfl⟩)
          exact inj_app_eq s (Subtype.ext (congrArg (Prod.mk · z.snd)
            (hom_app_left (B.map β) n z.fst))) rfl })
    (fun s e ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
      inj_app_eq s (by exact Subtype.ext (congrArg (Prod.mk · e.1.2) c.2)) (by rfl))
    (fun s g hg ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z : Pair L p B n m ↦
      ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app m) (hg (z.index L p))) ⟨z.fst, rfl⟩)

end BaseChange

/-- A map of simplicial objects over `K` that is a weak homotopy equivalence on the simplicial sets
over every simplex of `K` gives an equivalence of the diagonals after inverting any set of edges. -/
theorem isEquivalenceAfterInverting_diagonalOverMap_of_simplexFibers
    {W : Set ((Δ[1] : SSet.{u}) ⟶ K)} {B B' : SimplexCategoryᵒᵖ ⥤ Over K} (f : B ⟶ B')
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (τ : K.obj n),
      simplicialGeometricWeakEquivalences (simplexFiberMap f τ)) :
    IsEquivalenceAfterInverting W (diagonalOverMap f) := by
  refine isEquivalenceAfterInverting_of_isPullback fun D _ L _ A p _ ↦ ?_
  refine ⟨_, _, _, _, _, _, diagonal.map (twistMap L p f), isPullback_twist L p B,
    isPullback_twist L p B', rfl, rfl, ?_⟩
  let := kanQuillenModelCategory.{u}
  refine (weakEquivalence_iff _).1
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence (twistMap L p f)
      fun n ↦ (weakEquivalence_iff _).2 ?_)
  exact weakEquivalence_cofan
    (fun e : {e : K.obj n × A.obj n // L.app n e.1 = p.app n e.2} ↦ simplexFiberMap f e.1.1)
    (fun e ↦ hf n _) (isColimitTwistCofan L p B n) (isColimitTwistCofan L p B' n)
    ((twistMap L p f).app n) fun e ↦ rfl

end HigherAlgebra.Localization
