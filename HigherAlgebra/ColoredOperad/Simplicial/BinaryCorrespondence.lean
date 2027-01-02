module

public import HigherAlgebra.ColoredOperad.OperatorsProducts
public import HigherAlgebra.ColoredOperad.Simplicial.NerveFiber
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.TensorFunctor
public import HigherAlgebra.SimplicialCategory.NerveFiberwiseCocartesian
public import HigherAlgebra.SimplicialCategory.MappingSubcategory
import HigherAlgebra.SimplicialSet.DegreewiseBijections
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
-- The body of `discreteSimplicialIntervalEndpoint` is not exposed and has no public lemma. We need
-- its values at the two objects of the interval.
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
-- We need the private lemma `map_lift`: the simplicial operators preserve the inert morphisms with
-- units as components.
import all HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad

/-!
# The correspondence of binary operations

Let `S` be a fibrant simplicial colored operad and `Y` a color. The binary operations `(X, Y) → Z`
are the mixed mapping spaces of a correspondence between the underlying ∞-category of `S` and itself
(`binaryCorrespondence`). It is the nerve of a simplicial category with two copies of the colors,
which is given by subcomplexes of mapping spaces of the category of operators (`binarySubcategory`).

* A universal operation `(X, Y) → Z` (`IsUniversalBinary`) gives a coCartesian edge of the
  correspondence (`isCocartesianEdge_binaryEdge`).
  If each `X` has one, then the correspondence is a coCartesian fibration over the interval
  (`isCocartesianFibration_sideProjection`).
* If each `Z` has an evaluation `(X, Y) → Z` (`IsEvaluation`), then the correspondence is a
  Cartesian fibration (`isCartesianFibration_sideProjection`). This is the criterion
  `HigherToposTheory.isCartesianFibration_simplicialCorrespondenceProjection_iff` for
  correspondences of simplicial categories.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.CoherentNerve (baseMap baseObj constSimplex toNerve)
open HigherAlgebra.ColoredOperad.Operators (toSingle vertical)
open HigherAlgebra.FinitePointed (allToOne)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.SimplicialCategory
open scoped Simplicial

universe v

namespace HigherAlgebra.SimplicialColoredOperad

variable {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
  (S : SimplicialColoredOperad O Mul)

/-- The pair `(X, Y)` as a family of colors. -/
def pair (X Y : O) (i : ULift.{v} (Fin (FinitePointed.obj.{v} 2).arity)) : O :=
  Fin.cases (motive := fun _ : Fin 2 ↦ O) X (fun _ ↦ Y) i.down

/-- The pair `(X, Y)` as an object of the category of operators. -/
abbrev pairObj (X Y : O) : S.operators := Operators.of S (FinitePointed.obj.{v} 2) (pair X Y)

/-- The projection of the pair `(X, Y)` to one of its members. -/
abbrev pairProj (X Y : O) (i : Fin 2) (n : SimplexCategoryᵒᵖ) :
    (S.pairObj X Y ⟶[SSet.{v}] Operators.single S (pair X Y ⟨i⟩)).obj n :=
  toSingle (C := S.degree n) (pair X Y) ⟨i⟩

/-- The simplicial operators take the projections of a pair to each other. -/
theorem map_pairProj (X Y : O) (i : Fin 2) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (S.pairObj X Y ⟶[SSet.{v}] Operators.single S (pair X Y ⟨i⟩)).map a (S.pairProj X Y i m) =
      S.pairProj X Y i n :=
  map_lift (S := S) (Operators.of S _ (pair X Y)) _ _ _ a

/-- The simplicial category whose objects are two copies of the colors, denoted `X` and `Z`. The
maps from `X` to `X'` are the maps `(X, Y) → (X', Y)` with the unit on `Y`, those from `X` to `Z`
are the operations `(X, Y) → Z`, and those from `Z` to `Z'` are the unary operations. -/
noncomputable def binarySubcategory (Y : O) : MappingSubcategory S.operators (O ⊕ O) where
  obj := Sum.elim (fun X ↦ S.pairObj X Y) (Operators.single S)
  Hom a b := match a, b with
    | .inl X, .inl X' =>
      homFiber S.forget (A := S.pairObj X Y) (B := S.pairObj X' Y) (𝟙 (FinitePointed.obj.{v} 2)) ⊓
        { obj n := {g | CoherentNerve.comp g (S.pairProj X' Y 1 n) = S.pairProj X Y 1 n}
          map s g hg := by
            change _ = _ at hg ⊢
            rw [← map_pairProj S X Y 1 s, ← hg, ← map_pairProj S X' Y 1 s]
            exact (Operators.map_comp s (A := S.pairObj X Y) (B := S.pairObj X' Y) g _).symm }
    | .inl X, .inr Z => homFiber S.forget (A := S.pairObj X Y) (B := Operators.single S Z)
        (allToOne (FinitePointed.obj.{v} 2))
    | .inr _, .inl _ => ⊥
    | .inr W, .inr Z => homFiber S.forget (A := Operators.single S W) (B := Operators.single S Z)
        (𝟙 (FinitePointed.obj.{v} 1))
  id_mem a n x := by
    have h (A : S.operators) : (eId SSet.{v} A).app n x =
      ColoredOperad.Operators.id (C := S.degree n) A := Operators.id_app A n x
    rcases a with X | Z
    · refine ⟨congrArg Sigma.fst (h (S.pairObj X Y)), ?_⟩
      exact (congrArg (CoherentNerve.comp · (S.pairProj X Y 1 n)) (h (S.pairObj X Y))).trans
        (Category.id_comp (obj := (S.degree n).Operators) _)
    · exact congrArg Sigma.fst (h (Operators.single S Z))
  comp_mem {a b c n f g} hf hg := by
    have hc {A B D : S.operators} {α : A.1 ⟶ B.1} {β : B.1 ⟶ D.1} {γ : A.1 ⟶ D.1}
        {f : (A ⟶[SSet.{v}] B).obj n} {g : (B ⟶[SSet.{v}] D).obj n}
        (hf : f ∈ (homFiber S.forget α).obj n) (hg : g ∈ (homFiber S.forget β).obj n)
        (h : α ≫ β = γ) : CoherentNerve.comp f g ∈ (homFiber S.forget γ).obj n := by
      subst h
      exact congrArg₂ (· ≫ ·) hf hg
    rcases a with X | X <;> rcases b with X' | X' <;> rcases c with X'' | X'' <;>
      try first
        | exact False.elim hf
        | exact False.elim hg
    · refine ⟨hc hf.1 hg.1 (Category.comp_id _), ?_⟩
      have h₁ := hf.2
      have h₂ := hg.2
      change _ = _ at h₁ h₂ ⊢
      refine (Category.assoc (obj := (S.degree n).Operators) _ _ _).trans ?_
      exact (congrArg (CoherentNerve.comp f) h₂).trans h₁
    · exact hc hf.1 hg (Category.id_comp _)
    · exact hc hf hg (Category.comp_id _)
    · exact hc hf hg (Category.comp_id _)

variable {S}

/-- The simplicial operators commute with `vertical`. -/
private theorem map_vertical {N : FinitePointed.{v}} {X X' : ULift.{v} (Fin N.arity) → O}
    {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n)
    (φ : ∀ j, (Mul PUnit (fun _ ↦ X j) (X' j)).obj m) :
    (Operators.Map (.of S N X) (.of S N X')).map s (vertical (S.degree m) φ) =
      vertical (S.degree n) fun j ↦ (Mul PUnit (fun _ ↦ X j) (X' j)).map s (φ j) :=
  Sigma.ext rfl (heq_of_eq (funext fun j ↦ S.map_degree_relabel s
    (ColoredOperad.Operators.fiberIdEquiv j) (X := fun i ↦ X i.1) (X' := fun _ ↦ X j)
    (fun i ↦ congrArg X (Option.some.inj i.2)) (φ j)))

/-- The pair of a simplex `φ` and the unit of `Y`. -/
def pairOps {X X' Y : O} {n : SimplexCategoryᵒᵖ} (φ : (Mul PUnit (fun _ ↦ X) X').obj n)
    (j : ULift.{v} (Fin (FinitePointed.obj.{v} 2).arity)) :
    (Mul PUnit (fun _ ↦ pair X Y j) (pair X' Y j)).obj n :=
  Fin.cases (motive := fun k : Fin 2 ↦ (Mul PUnit (fun _ ↦ pair X Y ⟨k⟩) (pair X' Y ⟨k⟩)).obj n)
    φ (fun _ ↦ (S.degree n).one Y) j.down

/-- A property of the members of a pair can be checked on the two members. -/
theorem forall_pair {p : ULift.{v} (Fin (FinitePointed.obj.{v} 2).arity) → Prop}
    (h₀ : p ⟨(0 : Fin 2)⟩) (h₁ : p ⟨(1 : Fin 2)⟩) (j) : p j := by
  obtain ⟨j⟩ := j
  change Fin 2 at j
  fin_cases j
  · exact h₀
  · exact h₁

variable (S) in
/-- The functor `X ↦ (X, Y)` from the underlying category to the category of operators. -/
noncomputable def pairWith (Y : O) : EnrichedCat.of SSet.{v} S.Underlying ⟶ S.operators where
  obj X := S.pairObj X.down Y
  map X X' :=
    { app n := ↾fun φ ↦ vertical (S.degree n) (pairOps (S := S) φ.down)
      naturality m n s := ConcreteCategory.hom_ext _ _ fun φ ↦ by
        refine Eq.trans ?_ (map_vertical (S := S) s _).symm
        exact congrArg (vertical (S.degree n)) (funext
          (forall_pair rfl (S.map_degree_one s Y).symm)) }
  map_id X := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Eq.trans ?_ (Operators.id_app (S.pairObj X.down Y) n x).symm
    exact congrArg (vertical (S.degree n)) (funext (forall_pair rfl rfl))
  map_comp X X' X'' := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Eq.trans ?_ (ColoredOperad.Operators.vertical_comp (C := S.degree n)
      (pairOps (S := S) x.1.down) (pairOps (S := S) x.2.down))
    exact congrArg (vertical (S.degree n)) (funext (forall_pair rfl
      (Category.id_comp (obj := (S.degree n).Underlying) _).symm))

/-- The projections of pairs are natural. -/
theorem pairWith_comp_pairProj {X X' : S.Underlying} (Y : O) (i : Fin 2) {n : SimplexCategoryᵒᵖ}
    (φ : (X ⟶[SSet.{v}] X').obj n) :
    CoherentNerve.comp (((S.pairWith Y).map X X').app n φ) (S.pairProj X'.down Y i n) =
      CoherentNerve.comp (S.pairProj X.down Y i n) (vertical (C := S.degree n)
        (S := FinitePointed.obj.{v} 1) fun _ ↦ pairOps (S := S) φ.down ⟨i⟩) :=
  ColoredOperad.Operators.vertical_comp_lift _ _ _ _

/-- Composition with the unit of `Y` changes nothing. -/
private theorem comp_id_single (A : S.operators) (Y : O) (n : SimplexCategoryᵒᵖ)
    (g : (A ⟶[SSet.{v}] Operators.single S Y).obj n) :
    CoherentNerve.comp g (vertical (C := S.degree n) (S := FinitePointed.obj.{v} 1)
      (X := fun _ ↦ Y) (Y := fun _ ↦ Y) fun _ ↦ (S.degree n).one Y) = g :=
  Category.comp_id (obj := (S.degree n).Operators) _

variable (S) in
/-- The functor `X ↦ (X, Y)` to the source of the correspondence. -/
noncomputable def sourceFunctor (Y : O) :
    EnrichedCat.of SSet.{v} S.Underlying ⟶ (S.binarySubcategory Y).category :=
  (S.binarySubcategory Y).lift (fun X ↦ .inl X.down) (S.pairWith Y).map (S.pairWith Y).map_id
    (S.pairWith Y).map_comp fun _ _ _ φ ↦
      ⟨rfl, by exact (pairWith_comp_pairProj Y 1 φ).trans (comp_id_single _ _ _ _)⟩

variable (S) in
/-- The inclusion of the underlying category as the target of the correspondence. -/
noncomputable def targetFunctor (Y : O) :
    EnrichedCat.of SSet.{v} S.Underlying ⟶ (S.binarySubcategory Y).category :=
  (S.binarySubcategory Y).lift (fun X ↦ .inr X.down) S.inclusion.map S.inclusion.map_id
    S.inclusion.map_comp fun _ _ _ _ ↦ rfl

/-- The functor `X ↦ (X, Y)` is fully faithful onto the source of the correspondence. -/
theorem sourceFunctor_bijective (Y : O) (X X' : S.Underlying) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (((S.sourceFunctor Y).map X X').app n) := by
  refine ⟨fun φ ψ h ↦ ?_, fun ⟨g, hg, hg'⟩ ↦ ?_⟩
  · have := ColoredOperad.Operators.vertical_injective (C := S.degree n) (congrArg Subtype.val h)
    exact ULift.ext (congrFun this ⟨(0 : Fin 2)⟩)
  · obtain ⟨φ, rfl⟩ := ColoredOperad.Operators.exists_vertical_eq (C := S.degree n) g hg
    refine ⟨⟨φ ⟨(0 : Fin 2)⟩⟩, Subtype.ext (congrArg (vertical (S.degree n))
      (funext (forall_pair rfl ?_)))⟩
    have h := (ColoredOperad.Operators.existsUnique_lift_comp_eq (C := S.degree n)
      (S.pairObj X.down Y) _ _ (FinitePointed.fiberρ_eq ⟨(1 : Fin 2)⟩) (D := Operators.single S Y)
      (𝟙 _) (S.pairProj X.down Y 1 n) rfl).unique
      (y₁ := vertical (S.degree n) (S := FinitePointed.obj.{v} 1) fun _ ↦ φ ⟨(1 : Fin 2)⟩)
      (y₂ := vertical (S.degree n) fun _ ↦ (S.degree n).one Y)
      ⟨rfl, (ColoredOperad.Operators.vertical_comp_lift _ _ _ φ).symm.trans hg'⟩
      ⟨rfl, comp_id_single _ _ _ _⟩
    exact (congrFun (ColoredOperad.Operators.vertical_injective (C := S.degree n) h)
      ⟨(0 : Fin 1)⟩).symm

/-- The underlying category is a full subcategory of the correspondence. -/
theorem targetFunctor_bijective (Y : O) (X X' : S.Underlying) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (((S.targetFunctor Y).map X X').app n) := by
  refine ⟨fun φ ψ h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have := ColoredOperad.Operators.vertical_injective (C := S.degree n) (congrArg Subtype.val h)
    exact ULift.ext (congrFun this ⟨(0 : Fin 1)⟩)
  · obtain ⟨φ, rfl⟩ := ColoredOperad.Operators.exists_vertical_eq (C := S.degree n) g hg
    exact ⟨⟨φ ⟨(0 : Fin 1)⟩⟩, Subtype.ext (congrArg (vertical (S.degree n))
      (funext fun j ↦ by rw [FinitePointed.eq_up_zero j]))⟩

/-! ### The projection to the interval -/

variable (S) in
/-- The simplicial functor from the correspondence to the ordered set `{0, 1}`. -/
noncomputable def sideFunctor (Y : O) : (S.binarySubcategory Y).category ⟶
    discreteSimplicialCategory (Cat.of (ULift.{v} (Fin 2))) :=
  (S.binarySubcategory Y).toThin (Sum.elim (fun _ ↦ ⟨0⟩) fun _ ↦ ⟨1⟩) (by
    rintro (_ | _) (_ | _) n ⟨f, hf⟩
    · exact ⟨𝟙 _⟩
    · exact ⟨homOfLE (by decide : (0 : Fin 2) ≤ 1)⟩
    · exact False.elim hf
    · exact ⟨𝟙 _⟩)

variable (S) in
/-- The projection of the correspondence to the interval. -/
noncomputable def sideProjection (Y : O) :
    simplicialNerveFunctor.obj (S.binarySubcategory Y).category ⟶ Δ[1] :=
  toNerve (S.sideFunctor Y) ≫ (stdSimplex.isoNerve 1).inv

/-- A fully faithful functor onto one side of the correspondence gives the fiber of the
projection. -/
private theorem isPullback_sideProjection (Y : O) {F : EnrichedCat.of SSet.{v} S.Underlying ⟶
    (S.binarySubcategory Y).category} (i : Fin 2) (hF : Function.Injective F.obj)
    (hi : ∀ b, CoherentNerve.baseObj (S.sideFunctor Y) b = ⟨i⟩ ↔ ∃ a, F.obj a = b)
    (hmap : ∀ a b n, Function.Bijective ((F.map a b).app n)) :
    IsPullback (simplicialNerveFunctor.map F) (stdSimplex.isTerminalObj₀.from _)
      (S.sideProjection Y) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  have h := (isPullback_toNerve_const (S.sideFunctor Y) F ⟨i⟩ hF hi hmap
    (stdSimplex.isTerminalObj₀.from _)).paste_vert (IsPullback.of_vert_isIso
      (snd := 𝟙 _) (f := (stdSimplex.isoNerve 1).inv)
      (g := SSet.const (stdSimplex.obj₀Equiv.symm i)) ⟨by
        refine (SSet.const_comp _ _).trans (.trans ?_ (Category.id_comp _).symm)
        exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective rfl)⟩)
  rwa [Category.comp_id] at h

/-- The fiber of the correspondence over `0` is the nerve of the underlying category. -/
theorem isPullback_sourceFunctor (Y : O) :
    IsPullback (simplicialNerveFunctor.map (S.sourceFunctor Y)) (stdSimplex.isTerminalObj₀.from _)
      (S.sideProjection Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine isPullback_sideProjection Y 0 (fun X X' h ↦ ULift.ext (Sum.inl.inj h)) ?_
    (sourceFunctor_bijective Y)
  have hne : (⟨1⟩ : ULift.{v} (Fin 2)) ≠ ⟨0⟩ := by decide
  rintro (X | Z)
  · exact ⟨fun _ ↦ ⟨⟨X⟩, rfl⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (hne h).elim, fun ⟨_, h⟩ ↦ nomatch h⟩

/-- The fiber of the correspondence over `1` is the nerve of the underlying category. -/
theorem isPullback_targetFunctor (Y : O) :
    IsPullback (simplicialNerveFunctor.map (S.targetFunctor Y)) (stdSimplex.isTerminalObj₀.from _)
      (S.sideProjection Y) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine isPullback_sideProjection Y 1 (fun X X' h ↦ ULift.ext (Sum.inr.inj h)) ?_
    (targetFunctor_bijective Y)
  have hne : (⟨0⟩ : ULift.{v} (Fin 2)) ≠ ⟨1⟩ := by decide
  rintro (X | Z)
  · exact ⟨fun h ↦ (hne h).elim, fun ⟨_, h⟩ ↦ nomatch h⟩
  · exact ⟨fun _ ↦ ⟨⟨Z⟩, rfl⟩, fun _ ↦ rfl⟩

variable (S) in
/-- The underlying ∞-category of an operadic nerve, its fiber over `⟨1⟩`. -/
noncomputable abbrev underlyingNerve : SSet.{v} :=
  strictFiber S.operadicNerveProjection (ComposableArrows.mk₀ (FinitePointed.obj.{v} 1))

variable (S) in
/-- The underlying ∞-category is the nerve of the underlying simplicial category. -/
noncomputable def underlyingFiberIso :
    simplicialNerveFunctor.obj (.of SSet.{v} S.Underlying) ≅ S.underlyingNerve :=
  (S.isPullback_inclusion (stdSimplex.isTerminalObj₀.from _)).isoIsPullback _ _
    (IsPullback.of_hasPullback _ _)

variable (S) in
/-- The correspondence between the underlying ∞-category and itself whose mixed mapping spaces are
the spaces of binary operations `(X, Y) → Z`. -/
noncomputable def binaryCorrespondence (Y : O) :
    IntervalCorrespondence S.underlyingNerve S.underlyingNerve where
  total := simplicialNerveFunctor.obj (S.binarySubcategory Y).category
  projection := S.sideProjection Y
  source := S.underlyingFiberIso.inv ≫
    ((isPullback_sourceFunctor Y).isoIsPullback _ _ (IsPullback.of_hasPullback _ _)).hom
  target := S.underlyingFiberIso.inv ≫
    ((isPullback_targetFunctor Y).isoIsPullback _ _ (IsPullback.of_hasPullback _ _)).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-! ### Lifts of the edge of the interval -/

/-- An edge from the source to the target lies over the edge of the interval. -/
theorem edge_comp_sideProjection {X Y Z : O}
    (e : CoherentNerveEdge (C := (S.binarySubcategory Y).category) (.inl X) (.inr Z)) :
    e.val ≫ S.sideProjection Y = 𝟙 _ := by
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((CoherentNerve.toNerve_app_yonedaEquiv (S.sideFunctor Y) e).trans ?_))
  refine nerve.ext_of_isThin (C := ULift.{v} (Fin 2)) (n := op ⦋1⦌) (funext fun k ↦ ?_)
  fin_cases k <;> rfl

private theorem const_lift {M : SSet.{v}} {p : M ⟶ Δ[1]} {x : Δ[0] ⟶ M} {j i : Fin 2}
    (hx : x ≫ p = stdSimplex.δ j ≫ SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    stdSimplex.δ j ≫ SSet.const (SSet.yonedaEquiv x) = x ∧
      (SSet.const (SSet.yonedaEquiv x) : Δ[1] ⟶ M) ≫ p =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  have hv : SSet.const (SSet.yonedaEquiv x) = x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h := congrArg SSet.yonedaEquiv (hx.trans (SSet.comp_const _ _))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact ⟨(SSet.comp_const _ _).trans hv, (SSet.const_comp _ _).trans (congrArg SSet.const h)⟩

/-- The correspondence is a coCartesian fibration if each object of the source is the source of a
coCartesian edge to the target. -/
theorem isCocartesianFibration_sideProjection (Y : O) [InnerFibration (S.sideProjection Y)]
    (h : ∀ X, ∃ Z, ∃ e : CoherentNerveEdge (C := (S.binarySubcategory Y).category) (.inl X)
      (.inr Z), IsCocartesianEdge (S.sideProjection Y) e.val) :
    IsCocartesianFibration (S.sideProjection Y) := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨inferInstance, fun g x hx ↦ ?_⟩
  rcases stdSimplex_one_edge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · obtain ⟨z, hz, -⟩ := (isPullback_sourceFunctor Y).exists_lift x (𝟙 _) (by
      rw [hx, Category.comp_id, stdSimplex.δ_one_eq_const, Category.id_comp])
    obtain ⟨Z, e, he⟩ := h ((coherentNerveVertexEquiv _) (SSet.yonedaEquiv z)).down
    refine ⟨e.val, SSet.yonedaEquiv.injective ((coherentNerveVertexEquiv _).injective ?_),
      edge_comp_sideProjection e, he⟩
    refine e.2.1.trans (.trans ?_ (congrArg (coherentNerveVertexEquiv _ ∘ SSet.yonedaEquiv) hz))
    exact ((congrArg (coherentNerveVertexEquiv _) (SSet.yonedaEquiv_comp _ _)).trans
      (coherentNerveVertexEquiv_naturality (S.sourceFunctor Y) _)).symm
  · exact ⟨_, (const_lift hx).1, (const_lift hx).2, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)⟩

/-- A vertex `u` of a mapping space of the correspondence, as an edge. -/
noncomputable def binaryEdge {X Y Z : O} (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌)
    (hu : u.1 = allToOne.{v} (FinitePointed.obj.{v} 2)) :
    CoherentNerveEdge (C := (S.binarySubcategory Y).category) (.inl X) (.inr Z) :=
  (coherentNerveEdgeEquiv _ _).symm ⟨u, hu⟩

/-- The vertex of the mapping space that corresponds to `binaryEdge u`. -/
theorem coherentNerveEdgeEquiv_binaryEdge {X Y Z : O}
    (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌)
    (hu : u.1 = allToOne.{v} (FinitePointed.obj.{v} 2)) :
    coherentNerveEdgeEquiv _ _ (binaryEdge u hu) = ⟨u, hu⟩ :=
  Equiv.apply_symm_apply _ _

/-- The mapping spaces of the correspondence are Kan complexes. -/
theorem kanComplex_binarySubcategory (hS : S.IsFibrant) (Y : O)
    (A B : (S.binarySubcategory Y).category) : (A ⟶[SSet.{v}] B).KanComplex := by
  have hK (A B : S.operators) : (A ⟶[SSet.{v}] B).KanComplex := hS.kanComplex_map A B
  rcases A with X | Z <;> rcases B with X' | Z'
  · exact SSet.KanComplex.of_bijective _ (sourceFunctor_bijective Y ⟨X⟩ ⟨X'⟩)
      (fun s x ↦ NatTrans.naturality_apply ((S.sourceFunctor Y).map _ _) s x)
      (.of_bijective (fun _ ↦ ULift.up) (fun _ ↦ ULift.up_bijective) (fun _ _ ↦ rfl) (hS _ _ _))
  · exact kanComplex_homFiber S.forget _
  · refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
    exact (f.app _ (SSet.horn.distinguishedVertex i)).2.elim
  · exact kanComplex_homFiber S.forget _

/-- The operation `u : (X, Y) → Z` is universal: for each family `D` of colors and each map `g` from
`⟨1⟩` to its index set, composition with `u` is a weak equivalence on the maps `Z → D` over `g`. -/
def IsUniversalBinary {X Y Z : O} (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌) :
    Prop :=
  u.1 = allToOne.{v} (FinitePointed.obj.{v} 2) ∧
    ∀ (D : S.operators) (g : baseObj S.forget (Operators.single S Z) ⟶ baseObj S.forget D),
      simplicialGeometricWeakEquivalences (precompFiberMap S.forget u g)

/-- The operation `u : (X, Y) → Z` is an evaluation: in each simplicial degree, composition with `u`
is a bijection from the operations `X' → X` to the operations `(X', Y) → Z`. This is stronger than a
weak equivalence of the spaces of operations. -/
def IsEvaluation {X Y Z : O} (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌) : Prop :=
  u.1 = allToOne.{v} (FinitePointed.obj.{v} 2) ∧
    ∀ X' n (f : (S.pairObj X' Y ⟶[SSet.{v}] Operators.single S Z).obj n),
      f.1 = allToOne.{v} (FinitePointed.obj.{v} 2) → ∃! φ : (Mul PUnit (fun _ ↦ X') X).obj n,
        CoherentNerve.comp (vertical (S.degree n) (pairOps (S := S) (Y := Y) φ))
          (constSimplex u n) = f

/-- If `u : (X, Y) → Z` is universal, then it gives a coCartesian edge of the correspondence. -/
theorem isCocartesianEdge_binaryEdge (hS : S.IsFibrant) {X Y Z : O}
    (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌)
    (h : IsUniversalBinary u) :
    IsCocartesianEdge (S.sideProjection Y) (binaryEdge u h.1).val := by
  obtain ⟨hu, h⟩ := h
  refine (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback (a := 𝟙 _)
      (p := toNerve (S.sideFunctor Y)) (b := (stdSimplex.isoNerve 1).hom)
      (IsPullback.of_horiz_isIso ⟨by simp [sideProjection]⟩) _
      ((isCocartesianEdge_iff_shared _ _).1 ?_))
  rw [Category.comp_id]
  refine isCocartesianEdge_toNerve_of_fiberWeakEquivalence _
    (kanComplex_binarySubcategory hS Y) _ ?_
  rintro (X' | Z') g
  · exact absurd (@leOfHom (ULift.{v} (Fin 2)) _ _ _ g : (1 : Fin 2) ≤ 0) (by decide)
  · rw [coherentNerveEdgeEquiv_binaryEdge]
    refine weakEquivalence_of_bijective (h (Operators.single S Z') (𝟙 _))
      (SSet.Subcomplex.lift (Subcomplex.ι _ ≫ Subcomplex.ι _) ?_)
      (SSet.Subcomplex.lift (Subcomplex.ι _ ≫ Subcomplex.ι _) ?_) ?_ ?_ rfl
    · rintro n _ ⟨x, rfl⟩
      exact x.1.2
    · rintro n _ ⟨x, rfl⟩
      exact x.1.2.trans (hu.symm.trans (Category.comp_id _).symm)
    · refine fun n ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨⟨⟨x.1, x.2⟩, Subsingleton.elim _ _⟩, rfl⟩⟩
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val hxy))
    · refine fun n ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨⟨⟨x.1, ?_⟩, Subsingleton.elim _ _⟩, rfl⟩⟩
      · have h' := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext h')
      · exact x.2.trans ((Category.comp_id _).trans hu)

/-- The projection to the interval is that of `sideFunctor` as a correspondence of simplicial
categories. -/
private theorem simplicialCorrespondenceProjection_sideFunctor (Y : O) :
    simplicialCorrespondenceProjection (S.sideFunctor Y) = S.sideProjection Y := by
  refine (Iso.eq_comp_inv _).2 (nerve_hom_ext_of_vertices fun x ↦ ?_)
  refine (congrArg (fun z ↦ ((stdSimplex.isoNerve 1).hom.app (op ⦋0⦌) z).obj 0)
    (simplicialCorrespondenceProjection_vertex (S.sideFunctor Y) x)).trans ?_
  exact (congrArg (fun c : ComposableArrows (ULift.{v} (Fin 2)) 0 ↦ c.obj 0)
    (((CoherentNerve.edgeOver_toNerve_iff (S.sideFunctor Y) (Edge.id x) _).2 rfl).source)).symm

/-- The projection of the correspondence to the interval is an inner fibration. -/
theorem innerFibration_sideProjection (hS : S.IsFibrant) (Y : O) :
    InnerFibration (S.sideProjection Y) :=
  simplicialCorrespondenceProjection_sideFunctor (S := S) Y ▸
    simplicialCorrespondenceProjection_innerFibration _ (kanComplex_binarySubcategory hS Y)

/-- The correspondence is a Cartesian fibration if each `Z` has an evaluation `(X, Y) → Z`. -/
theorem isCartesianFibration_sideProjection (hS : S.IsFibrant) (Y : O)
    (h : ∀ Z, ∃ (X : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsEvaluation u) : IsCartesianFibration (S.sideProjection Y) := by
  have h₀ (X : O) : discreteSimplicialIntervalEndpoint ((S.sideFunctor Y).obj (.inl X)) = 0 := rfl
  have h₁ (Z : O) : discreteSimplicialIntervalEndpoint ((S.sideFunctor Y).obj (.inr Z)) = 1 := rfl
  rw [← simplicialCorrespondenceProjection_sideFunctor,
    isCartesianFibration_simplicialCorrespondenceProjection_iff _
      (kanComplex_binarySubcategory hS Y)]
  rintro (Z | Z) hZ
  · exact absurd ((h₀ Z).symm.trans hZ) (by decide)
  obtain ⟨X, u, hu, h⟩ := h Z
  let e : 𝟙_ SSet.{v} ⟶ ((show (S.binarySubcategory Y).category from .inl X) ⟶[SSet.{v}] .inr Z) :=
    (SSet.unitHomEquiv _).symm ⟨u, hu⟩
  refine ⟨.inl X, h₀ X, e, ?_⟩
  rintro (X' | X') hX'
  · refine @hasSimplicialHomotopyInverse_of_isIso _ _ _ (isIso_of_bijective _ fun n ↦ ?_)
    refine ((sourceFunctor_bijective Y ⟨X'⟩ ⟨X⟩ n).of_comp_iff _).1 ?_
    let k (φ) := (simplicialCorrespondencePostcompose _ e).app n
      (((S.sourceFunctor Y).map ⟨X'⟩ ⟨X⟩).app n φ)
    have hk (φ) : (k φ).1 = CoherentNerve.comp
        (vertical (S.degree n) (pairOps (S := S) (Y := Y) φ.down)) (constSimplex u n) :=
      congrArg (fun g ↦ (g.app n (((S.sourceFunctor Y).map ⟨X'⟩ ⟨X⟩).app n φ)).1)
        (simplicialCorrespondencePostcompose_formula _ e)
    refine ⟨fun φ ψ hφ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · exact ULift.ext ((h X' n _ (k φ).2).unique (hk φ).symm
        ((hk ψ).symm.trans (congrArg Subtype.val hφ.symm)))
    · obtain ⟨φ, hφ, -⟩ := h X' n f hf
      exact ⟨⟨φ⟩, Subtype.ext ((hk ⟨φ⟩).trans hφ)⟩
  · exact absurd ((h₁ X').symm.trans hX') (by decide)

end HigherAlgebra.SimplicialColoredOperad
