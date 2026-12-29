module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.GrothendieckAbelian.FibrantComplex
public import HigherAlgebra.Homology.BoundedChainComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# Bounded injective complexes inside the unbounded derived infinity-category

Higher Algebra, Remark 1.3.5.10 (September 18, 2017, p. 126), with Variant 1.3.2.8.
We use chain indices. Thus the bounded injective complexes vanish in sufficiently
high degrees. Fullness is tested on all simplices of the differential graded nerve.
-/

open CategoryTheory Limits Opposite HigherToposTheory HigherAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial ZeroObject

universe u v w

namespace HigherAlgebra.GrothendieckAbelian

noncomputable section

variable {A : Type u} [Category.{v} A] [Abelian A]

private abbrev Inj (A : Type u) [Category.{v} A] := (isInjective A).FullSubcategory

private abbrev Plus (A : Type u) [Category.{v} A] [Abelian A] :=
  (Homology.boundedAbove (Inj A)).FullSubcategory

private abbrev underlying (K : Plus A) : ChainComplex A ℤ :=
  ((isInjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj K.obj

private def fibrant (K : ChainComplex A ℤ) : Prop :=
  (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : K ⟶ 0)

private lemma vanish (J : Inj A) : IsZero J ↔ IsZero J.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ congrArg InducedCategory.Hom.hom h, fun h ↦ ObjectProperty.hom_ext _ h⟩

private lemma underlying_injective (K : Plus A) (n : ℤ) : Injective ((underlying K).X n) :=
  (K.obj.X n).property

private lemma underlying_bounded (K : Plus A) : Homology.boundedAbove A (underlying K) := by
  obtain ⟨a, ha⟩ := (Homology.boundedAbove_iff K.obj).mp K.property
  exact (Homology.boundedAbove_iff _).mpr ⟨a, fun n hn ↦ (vanish _).mp (ha n hn)⟩

private lemma underlying_fibrant (K : Plus A) : fibrant (underlying K) := by
  obtain ⟨a, ha⟩ := (Homology.boundedAbove_iff _).mp (underlying_bounded K)
  exact rlp_of_injective_X (underlying_injective K) a ha

private lemma underlying_inj :
    Function.Injective (underlying (A := A)) := by
  intro X Y h
  apply ObjectProperty.FullSubcategory.ext
  have hX : X.obj.X = Y.obj.X := funext fun i ↦
    ObjectProperty.FullSubcategory.ext (congrArg (fun K : ChainComplex A ℤ ↦ K.X i) h)
  refine HomologicalComplex.ext hX fun i j _ ↦ ?_
  apply ObjectProperty.hom_ext
  have he (U V : ChainComplex A ℤ) (e : U = V) :
      U.d i j ≫ eqToHom (congrArg (fun T : ChainComplex A ℤ ↦ T.X j) e) =
        eqToHom (congrArg (fun T : ChainComplex A ℤ ↦ T.X i) e) ≫ V.d i j := by
    subst e
    simp
  have h' := he _ _ h
  change (X.obj.d i j).hom ≫ (eqToHom (congrFun hX j)).hom =
    (eqToHom (congrFun hX i)).hom ≫ (Y.obj.d i j).hom
  rw [ObjectProperty.eqToHom_hom, ObjectProperty.eqToHom_hom]
  exact h'

private def decorate (M : ChainComplex A ℤ) (hi : ∀ n, Injective (M.X n)) :
    ChainComplex (Inj A) ℤ where
  X i := ⟨M.X i, hi i⟩
  d i j := ObjectProperty.homMk (M.d i j)
  shape i j h := ObjectProperty.hom_ext _ (M.shape i j h)
  d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (M.d_comp_d i j k)

/-- Bounded complexes of injectives land in the fibrant objects. Conversely,
a fibrant complex vanishing in high degrees lifts to a unique such complex. -/
public theorem boundedInjectiveNerve_iff_bounded_fibrant (M : ChainComplex A ℤ) :
    (∃! K : (Homology.boundedAbove (isInjective A).FullSubcategory).FullSubcategory,
      ((isInjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj K.obj = M) ↔
    Homology.boundedAbove A M ∧
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : M ⟶ 0) := by
  constructor
  · rintro ⟨K, rfl, -⟩
    exact ⟨underlying_bounded K, underlying_fibrant K⟩
  · rintro ⟨hb, hf⟩
    have hi (i : ℤ) : Injective (M.X i) :=
      injective_X_of_rlp hf (j := i - 1) (by simp) (by lia)
    have hc : Homology.boundedAbove _ (decorate M hi) := by
      obtain ⟨a, ha⟩ := (Homology.boundedAbove_iff _).mp hb
      exact (Homology.boundedAbove_iff _).mpr ⟨a, fun i h ↦ (vanish _).mpr (ha i h)⟩
    let K : Plus A := ⟨decorate M hi, hc⟩
    have hK : underlying K = M := by
      refine HomologicalComplex.ext rfl fun i j _ ↦ ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact ⟨K, hK, fun L h ↦ underlying_inj (h.trans hK.symm)⟩

variable (A) in
/-- The differential graded category whose nerve models D⁺(A). Its objects are bounded
above chain complexes in the full subcategory of injectives. Its mapping complexes
are the ambient ones, identified degreewise in `boundedInjectiveInclusion_mappingComplex`. -/
@[expose] public def boundedInjectiveDG : DGCategory.{max u v, v} ℤ
    (Homology.boundedAbove (isInjective A).FullSubcategory).FullSubcategory :=
  let F := fun K : (Homology.boundedAbove (isInjective A).FullSubcategory).FullSubcategory ↦
    ((isInjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj K.obj
  let D := chainComplexDGCategory A
  { Map X Y := D.Map (F X) (F Y)
    comp {X Y Z _ _ _} h := D.comp (X := F X) (Y := F Y) (Z := F Z) h
    one X := D.one (F X)
    leibniz := D.leibniz
    comp_one := D.comp_one
    one_comp := D.one_comp
    assoc := D.assoc }

variable (A) in
/-- D⁺(A), the differential graded nerve of bounded above complexes of injectives. -/
public abbrev boundedInjectiveNerve : SSet.{max u v} := (boundedInjectiveDG A).nerve

private abbrev ambient (A : Type u) [Category.{v} A] [Abelian A] := chainComplexDGCategory A

variable (A) in
/-- The full differential graded nerve on complexes fibrant for the injective model
structure, using the right lifting property of the actual map to the zero complex. -/
@[expose] public def fibrantComplexNerve : (chainComplexDGCategory A).nerve.Subcomplex :=
  fullSubcategory (chainComplexDGCategory A).nerve fun x ↦
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp
      (0 : (chainComplexDGCategory A).nerveModel.vertex
        (SSet.HomotopyCategory.objEquiv x) ⟶ 0)

private def forgetSimplex {n : ℕ} (x : (boundedInjectiveDG A).CoherentFamily n) :
    (ambient A).CoherentFamily n :=
  ⟨⟨fun i ↦ underlying (x.1.1 i), fun I {_ _ _} h ↦ x.1.2 I h⟩, x.2⟩

private lemma forgetSimplex_inj {n : ℕ} : Function.Injective (forgetSimplex (A := A) (n := n)) := by
  rintro ⟨⟨X, x⟩, hx⟩ ⟨⟨Y, y⟩, hy⟩ e
  have h : X = Y := funext fun i ↦
    underlying_inj (congrArg (fun s ↦ s.val.fst i) e)
  subst Y
  apply Subtype.ext
  exact Sigma.ext rfl (Sigma.mk.inj (congrArg Subtype.val e)).2

private lemma cast_id {X Y : Plus A} (h : X = Y) {q : ℤ} (hq : q = 0)
    (e : (((boundedInjectiveDG A).Map X X).X 0 : Type v) =
      (((boundedInjectiveDG A).Map X Y).X q : Type v))
    (e' : (((ambient A).Map (underlying X) (underlying X)).X 0 : Type v) =
      (((ambient A).Map (underlying X) (underlying Y)).X q : Type v)) :
    cast e ((boundedInjectiveDG A).one X) = cast e' ((ambient A).one (underlying X)) := by
  subst h hq
  rfl

private def forgetNerve (A : Type u) [Category.{v} A] [Abelian A] :
    boundedInjectiveNerve A ⟶ (ambient A).nerve where
  app _ := ↾fun x ↦ forgetSimplex x
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext I i j q h
    change ((boundedInjectiveDG A).pullback f.unop.toOrderHom x.val).2 I h =
      ((ambient A).pullback f.unop.toOrderHom (forgetSimplex x).val).2 I h
    unfold DGCategory.pullback
    dsimp only
    split_ifs with hi hj
    · rfl
    · exact cast_id (congrArg x.val.fst hj.2) (by grind) _ _
    · rfl

private lemma forget_mem {d : SimplexCategoryᵒᵖ} (x : (boundedInjectiveNerve A).obj d) :
    (forgetNerve A).app d x ∈ (fibrantComplexNerve A).obj d := by
  intro v
  exact underlying_fibrant (x.val.fst (v.toOrderHom 0))

/-- The simplicial inclusion induced by forgetting the witnesses of injectivity and
boundedness on the vertices. It retains every higher coherence. -/
public def boundedInjectiveInclusion (A : Type u) [Category.{v} A] [Abelian A] :
    boundedInjectiveNerve A ⟶ (fibrantComplexNerve A : SSet) :=
  SSet.Subcomplex.lift (forgetNerve A) (by
    rintro d y ⟨x, rfl⟩
    exact forget_mem x)

private lemma fibrant_bounded_of_lift {K : ChainComplex A ℤ} :
    (∃ J : Plus A, underlying J = K) ↔ Homology.boundedAbove A K ∧ fibrant K := by
  rw [fibrant, ← boundedInjectiveNerve_iff_bounded_fibrant]
  exact ⟨fun ⟨J, hJ⟩ ↦ ⟨J, hJ, fun L h ↦ underlying_inj (h.trans hJ.symm)⟩,
    ExistsUnique.exists⟩

private lemma simplex_lift {d : SimplexCategoryᵒᵖ} (s : (ambient A).nerve.obj d)
    (h : ∀ i, ∃ L : Plus A, underlying L = s.val.fst i) :
    ∃ t : (boundedInjectiveNerve A).obj d, (forgetNerve A).app d t = s := by
  obtain ⟨⟨K, f⟩, hf⟩ := s
  choose L hL using h
  have hK : K = fun i ↦ underlying (L i) := funext fun i ↦ (hL i).symm
  subst K
  exact ⟨⟨⟨L, f⟩, hf⟩, rfl⟩

/-- An `n`-simplex of the derived category is in the image exactly when all its
vertices vanish in sufficiently high degrees. The bound can depend on the vertex. -/
public theorem boundedInjectiveInclusion_range (A : Type u) [Category.{v} A] [Abelian A] :
    SSet.Subcomplex.range (boundedInjectiveInclusion A) =
      fullSubcategory (fibrantComplexNerve A : SSet) (fun y ↦
        Homology.boundedAbove A ((chainComplexDGCategory A).nerveModel.vertex
          (SSet.HomotopyCategory.objEquiv y).val)) := by
  apply Subfunctor.ext
  funext d
  apply Set.ext
  intro s
  constructor
  · rintro ⟨x, rfl⟩ v
    exact underlying_bounded (x.val.fst (v.toOrderHom 0))
  · intro hs
    have hf := s.property
    obtain ⟨t, ht⟩ := simplex_lift s.val (fun i ↦
      fibrant_bounded_of_lift.mpr
        ⟨hs (SimplexCategory.const _ _ i), hf (SimplexCategory.const _ _ i)⟩)
    exact ⟨t, Subtype.ext ht⟩

private lemma full_range :
    SSet.Subcomplex.range (boundedInjectiveInclusion A) =
      fullVertexImage (boundedInjectiveInclusion A) := by
  apply Subfunctor.ext
  funext d
  apply Set.ext
  intro s
  rw [boundedInjectiveInclusion_range]
  change _ ↔ ∀ v : ⦋0⦌ ⟶ d.unop,
    (fibrantComplexNerve A : SSet).map v.op s ∈
      Set.range ((boundedInjectiveInclusion A).app (op ⦋0⦌))
  change (∀ v : ⦋0⦌ ⟶ d.unop,
    Homology.boundedAbove A ((chainComplexDGCategory A).nerveModel.vertex
      (((fibrantComplexNerve A : SSet).map v.op s).val))) ↔ _
  apply forall_congr'
  intro v
  let y := (fibrantComplexNerve A : SSet).map v.op s
  change Homology.boundedAbove A ((chainComplexDGCategory A).nerveModel.vertex y.val) ↔
    y ∈ (SSet.Subcomplex.range (boundedInjectiveInclusion A)).obj _
  rw [boundedInjectiveInclusion_range, mem_fullSubcategory_obj_zero]
  exact Iff.rfl

private lemma inclusion_inj (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((boundedInjectiveInclusion A).app d) :=
  fun _ _ h ↦ forgetSimplex_inj (congrArg Subtype.val h)

private lemma comparison_iso : IsIso (toFullVertexImage (boundedInjectiveInclusion A)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun d ↦ ?_)
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  let f := boundedInjectiveInclusion A
  have e (x : (boundedInjectiveNerve A).obj d) :
      ((toFullVertexImage f).app d x).val = f.app d x :=
    congrArg (fun g : boundedInjectiveNerve A ⟶ (fibrantComplexNerve A : SSet) ↦
      g.app d x) (toFullVertexImage_ι f)
  constructor
  · intro x y h
    apply inclusion_inj d
    exact (e x).symm.trans ((congrArg Subtype.val h).trans (e y))
  · rintro ⟨s, hs⟩
    rw [← full_range] at hs
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, Subtype.ext ((e x).trans hx)⟩

/-- For every Grothendieck abelian category, D⁺(A)
embeds fully in the derived category. The factor to the full subcategory on its
actual vertices is an isomorphism of simplicial sets. -/
public theorem exists_boundedInjectiveNerve_full (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    EnoughInjectives A ∧
    (boundedInjectiveNerve A).Quasicategory ∧
    (fibrantComplexNerve A : SSet).Quasicategory ∧
    Mono (boundedInjectiveInclusion A) ∧
    IsIso (toFullVertexImage (boundedInjectiveInclusion A)) ∧
    SimplicialMap.IsFullyFaithful (boundedInjectiveInclusion A) := by
  have ha : (chainComplexDGCategory A).nerve.Quasicategory :=
    (chainComplexDGCategory A).nerveModel.quasicategory
  have hb : (boundedInjectiveNerve A).Quasicategory :=
    (boundedInjectiveDG A).nerveModel.quasicategory
  have hc : (fibrantComplexNerve A : SSet).Quasicategory :=
    fullSubcategory_quasicategory _
  have hi := comparison_iso (A := A)
  refine ⟨IsGrothendieckAbelian.enoughInjectives.{w}, hb, hc, ?_, hi,
    (isCategoricalEquivalence_toFullVertexImage_iff _).mp (.of_isIso _)⟩
  constructor
  intro W f g h
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  exact inclusion_inj d (congrArg (fun q : W ⟶ (fibrantComplexNerve A : SSet) ↦ q.app d s) h)

open MappingComplex

private def families (K L : Plus A) (p : ℤ) :
    Family K.obj L.obj p ≃+ Family (underlying K) (underlying L) p where
  toFun f n := (f n).hom
  invFun f n := ObjectProperty.homMk (f n)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma entry_family {K L : Plus A} {p : ℤ} (f : Family K.obj L.obj p)
    (i j : ℤ) (h : i + p = j) :
    (entry f i j h).hom = entry (families K L p f) i j h := by
  subst j
  rw [entry_rfl, entry_rfl]
  rfl

private lemma differential_family {K L : Plus A} {p q : ℤ} (h : q + 1 = p)
    (f : Family K.obj L.obj p) :
    families K L q (differential h f) = differential h (families K L p f) := by
  funext n
  change (f n ≫ L.obj.d (n + p) (n + q) -
    p.negOnePow • K.obj.d n (n - 1) ≫ entry f (n - 1) (n + q) (by lia)).hom = _
  simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change (f n).hom ≫ (L.obj.d (n + p) (n + q)).hom -
    p.negOnePow • (K.obj.d n (n - 1)).hom ≫ (entry f (n - 1) (n + q) (by lia)).hom = _
  rw [entry_family]
  rfl

private lemma composition_family {K L N : Plus A} {p q r : ℤ} (h : p + q = r)
    (g : Family L.obj N.obj p) (f : Family K.obj L.obj q) :
    families K N r (compose h g f) = compose h (families L N p g) (families K L q f) := by
  funext n
  change (f n).hom ≫ (entry g (n + q) (n + r) (by lia)).hom = _
  rw [entry_family]
  rfl

private lemma identity_family (K : Plus A) :
    families K K 0 (MappingComplex.identity K.obj) = MappingComplex.identity (underlying K) := by
  funext n
  change (eqToHom _ : K.obj.X n ⟶ K.obj.X (n + 0)).hom = _
  rw [ObjectProperty.eqToHom_hom]
  rfl

/-- For objects of the source, forgetting the injective witnesses identifies the
printed mapping families with those of the ambient category, additively in every
degree and compatibly with the differential, composition and identities. -/
public theorem boundedInjectiveInclusion_mappingComplex (A : Type u) [Category.{v} A] [Abelian A] :
    let B := (Homology.boundedAbove (isInjective A).FullSubcategory).FullSubcategory
    let F := fun K : B ↦ ((isInjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj K.obj
    ∃ e : ∀ K L : B, ∀ n : ℤ, Family K.obj L.obj n ≃+ Family (F K) (F L) n,
      (∀ K L p f i, e K L p f i = (f i).hom) ∧
      (∀ K L p q (h : q + 1 = p) f, e K L q (differential h f) =
        differential h (e K L p f)) ∧
      (∀ K L N p q r (h : p + q = r) g f, e K N r (compose h g f) =
        compose h (e L N p g) (e K L q f)) ∧
      (∀ K, e K K 0 (MappingComplex.identity K.obj) = MappingComplex.identity (F K)) := by
  exact ⟨families, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ h f ↦ differential_family h f,
    fun _ _ _ _ _ _ h g f ↦ composition_family h g f, identity_family⟩

/-- On any simplex the inclusion forgets the witnesses on the objects and keeps
all the coefficient families, in particular the degree-zero cycles on edges. -/
public theorem boundedInjectiveInclusion_app (A : Type u) [Category.{v} A] [Abelian A]
    {n : ℕ} (s : (boundedInjectiveDG A).CoherentFamily n) :
    (((boundedInjectiveInclusion A).app (op ⦋n⦌) s).val :
      (chainComplexDGCategory A).CoherentFamily n).1 =
        ⟨fun i ↦ ((isInjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)).obj
          (s.val.fst i).obj, fun I {_ _ _} h ↦ s.val.snd I h⟩ := by
  rfl

end

end HigherAlgebra.GrothendieckAbelian
