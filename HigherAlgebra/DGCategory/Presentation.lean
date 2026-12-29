module

public import HigherAlgebra.DGCategory.Elements
public import Mathlib.CategoryTheory.Yoneda

/-!
# Differential graded categories with prescribed maps

Let `O` be a type and let `G a b n` be a type for `a b : O` and every integer `n`. A labelling of a
differential graded category `E` by `O` and `G` consists of an object of `E` for every `a : O` and a
homogeneous element of degree `n`, between the corresponding objects, for every element of
`G a b n`. Labellings can be composed with differential graded functors.

Suppose that `T : DGCat k ⥤ Type` is a functor whose values are certain labellings. We prove that
`T` is corepresentable if a labelling `φ` of `E` belongs to `T` as soon as the functors `F` out of
`E` for which `φ` followed by `F` belongs to `T` distinguish the arrows of `E`. This applies to
labellings that satisfy equations.

The corepresenting category is built from formal expressions in the elements of `G`, modulo the
equations that hold in all values of `T`. In particular all laws of a differential graded category
hold because they hold in every differential graded category.
-/

open CategoryTheory

universe u

namespace HigherAlgebra.DGCat

variable {k : Type u} [CommRing k] {O : Type u}

@[expose] public section

/-- A labelling of a differential graded category by types `O` and `G`. -/
@[ext]
structure Labelling (G : O → O → ℤ → Type u) (E : DGCat.{u, u} k) where
  /-- The object with a given label. -/
  obj : O → E.carrier
  /-- The homogeneous element with a given label. -/
  hom : ∀ {a b : O} {n : ℤ}, G a b n → (E.str.Map (obj a) (obj b)).X n

variable {G : O → O → ℤ → Type u}

/-- The composite of a labelling and a differential graded functor. -/
def Labelling.map {E E' : DGCat.{u, u} k} (φ : Labelling G E) (F : E ⟶ E') : Labelling G E' where
  obj a := DGFunctor.obj F (φ.obj a)
  hom g := DGFunctor.mapHom F (φ.hom g)

/-- The labelling of a labelled arrow. -/
def Labelling.arrow {E : DGCat.{u, u} k} (φ : Labelling G E) {a b : O} {n : ℤ} (g : G a b n) :
    E.Arrow n :=
  ⟨φ.obj a, φ.obj b, φ.hom g⟩

/-- Two labellings agree if they agree on objects and on arrows. -/
theorem Labelling.ext_of_arrow {E : DGCat.{u, u} k} {φ ψ : Labelling G E}
    (hobj : ∀ a, φ.obj a = ψ.obj a)
    (h : ∀ {a b : O} {n : ℤ} (g : G a b n), φ.arrow g = ψ.arrow g) : φ = ψ := by
  obtain ⟨obj, hom⟩ := φ
  obtain ⟨obj', hom'⟩ := ψ
  obtain rfl : obj = obj' := funext hobj
  obtain rfl : @hom = @hom' := by
    funext a b n g
    exact Arrow.mk_injective (h g)
  rfl

end

variable {G : O → O → ℤ → Type u}

namespace Presentation

variable (k) in
/-- Formal expressions in labels. -/
private inductive Expr (G : O → O → ℤ → Type u) : O → O → ℤ → Type u
  | gen {a b : O} {n : ℤ} (g : G a b n) : Expr G a b n
  | zero (a b : O) (n : ℤ) : Expr G a b n
  | add {a b : O} {n : ℤ} (x y : Expr G a b n) : Expr G a b n
  | smul {a b : O} {n : ℤ} (r : k) (x : Expr G a b n) : Expr G a b n
  | comp {a b c : O} {p q n : ℤ} (h : p + q = n) (y : Expr G b c p) (x : Expr G a b q) :
      Expr G a c n
  | one (a : O) : Expr G a a 0
  | d {a b : O} {n : ℤ} (m : ℤ) (x : Expr G a b n) : Expr G a b m

/-- The value of an expression for a given labelling. -/
private def Expr.eval {E : DGCat.{u, u} k} (φ : Labelling G E) :
    ∀ {a b : O} {n : ℤ}, Expr k G a b n → (E.str.Map (φ.obj a) (φ.obj b)).X n
  | _, _, _, .gen g => φ.hom g
  | _, _, _, .zero _ _ _ => 0
  | _, _, _, .add x y => x.eval φ + y.eval φ
  | _, _, _, .smul r x => r • x.eval φ
  | _, _, _, .comp h y x => E.str.comp h (y.eval φ) (x.eval φ)
  | _, _, _, .one a => E.str.one (φ.obj a)
  | _, _, _, .d m x => (E.str.Map _ _).d _ m (x.eval φ)

/-- A class of labellings. -/
private abbrev LabellingClass (k : Type u) [CommRing k] (G : O → O → ℤ → Type u) :=
  ∀ E : DGCat.{u, u} k, Labelling G E → Prop

variable (P : LabellingClass k G)

/-- Expressions modulo the equations that hold for all labellings in a class. -/
private def Hom (a b : O) (n : ℤ) : Type u :=
  Quot fun x y : Expr k G a b n => ∀ E (φ : Labelling G E), P E φ → x.eval φ = y.eval φ

namespace Hom

variable {P} {a b c : O} {n : ℤ}

/-- The value of a class of expressions for a labelling in the class. -/
private def eval {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ) (x : Hom P a b n) :
    (E.str.Map (φ.obj a) (φ.obj b)).X n :=
  Quot.lift (Expr.eval φ) (fun _ _ h => h E φ hφ) x

/-- Two classes of expressions agree if they have the same values for all labellings in `P`. -/
private theorem ext {x y : Hom P a b n}
    (h : ∀ E (φ : Labelling G E) (hφ : P E φ), x.eval φ hφ = y.eval φ hφ) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- The class of the formal zero. -/
private instance : Zero (Hom P a b n) := ⟨Quot.mk _ (.zero a b n)⟩

/-- The sum of two classes is the class of the formal sum. -/
private instance : Add (Hom P a b n) :=
  ⟨Quot.map₂ .add (fun x _ _ h E φ hφ => congrArg (x.eval φ + ·) (h E φ hφ))
    (fun _ _ y h E φ hφ => congrArg (· + y.eval φ) (h E φ hφ))⟩

/-- The scalar multiple of a class is the class of the formal multiple. -/
private instance : SMul k (Hom P a b n) :=
  ⟨fun r => Quot.map (.smul r) fun _ _ h E φ hφ => congrArg (r • ·) (h E φ hφ)⟩

/-- The negative of a class is its multiple by `-1`. -/
private instance : Neg (Hom P a b n) := ⟨fun x => (-1 : k) • x⟩

/-- The composite of two classes of expressions. -/
private def comp {p q : ℤ} (h : p + q = n) : Hom P b c p → Hom P a b q → Hom P a c n :=
  Quot.map₂ (.comp h) (fun _ _ _ h' E φ hφ => congrArg (E.str.comp h _) (h' E φ hφ))
    (fun _ _ _ h' E φ hφ => congrArg (fun g => E.str.comp h g _) (h' E φ hφ))

/-- The differential of a class of expressions. -/
private def d (m : ℤ) : Hom P a b n → Hom P a b m :=
  Quot.map (.d m) fun _ _ h E φ hφ => congrArg ((E.str.Map _ _).d n m) (h E φ hφ)

section

variable {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ)

/-- The value of zero is zero. -/
@[simp]
private theorem eval_zero : (0 : Hom P a b n).eval φ hφ = 0 := rfl

/-- The value of a sum is the sum of the values. -/
@[simp]
private theorem eval_add (x y : Hom P a b n) : (x + y).eval φ hφ = x.eval φ hφ + y.eval φ hφ := by
  induction x using Quot.ind
  induction y using Quot.ind
  rfl

/-- The value of a multiple is the multiple of the value. -/
@[simp]
private theorem eval_smul (r : k) (x : Hom P a b n) : (r • x).eval φ hφ = r • x.eval φ hφ := by
  induction x using Quot.ind
  rfl

/-- The value of a negative is the negative of the value. -/
@[simp]
private theorem eval_neg (x : Hom P a b n) : (-x).eval φ hφ = -x.eval φ hφ :=
  (eval_smul φ hφ (-1) x).trans (neg_one_smul k _)

/-- The value of a composite is the composite of the values. -/
@[simp]
private theorem eval_comp {p q : ℤ} (h : p + q = n) (y : Hom P b c p) (x : Hom P a b q) :
    (comp h y x).eval φ hφ = E.str.comp h (y.eval φ hφ) (x.eval φ hφ) := by
  induction x using Quot.ind
  induction y using Quot.ind
  rfl

/-- The value of a differential is the differential of the value. -/
@[simp]
private theorem eval_d (m : ℤ) (x : Hom P a b n) :
    (d m x).eval φ hφ = (E.str.Map _ _).d n m (x.eval φ hφ) := by
  induction x using Quot.ind
  rfl

end

/-- The classes of expressions form an abelian group. -/
private instance : AddCommGroup (Hom P a b n) where
  add_assoc x y z := ext fun _ _ _ => by simp [add_assoc]
  zero_add x := ext fun _ _ _ => by simp
  add_zero x := ext fun _ _ _ => by simp
  add_comm x y := ext fun _ _ _ => by simp [add_comm]
  neg_add_cancel x := ext fun _ _ _ => by simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The classes of expressions form a module. -/
private instance : Module k (Hom P a b n) where
  one_smul x := ext fun _ _ _ => by simp
  mul_smul r s x := ext fun _ _ _ => by simp [mul_smul]
  smul_zero r := ext fun _ _ _ => by simp
  smul_add r x y := ext fun _ _ _ => by simp
  add_smul r s x := ext fun _ _ _ => by simp [add_smul]
  zero_smul x := ext fun _ _ _ => by simp

/-- The value of a class of expressions is linear. -/
private def evalLinear {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ) :
    Hom P a b n →ₗ[k] (E.str.Map (φ.obj a) (φ.obj b)).X n where
  toFun := eval φ hφ
  map_add' := eval_add φ hφ
  map_smul' := eval_smul φ hφ

/-- Values commute with signs. -/
@[simp]
private theorem eval_units_smul {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ) (r : ℤˣ)
    (x : Hom P a b n) : (r • x).eval φ hφ = r • x.eval φ hφ :=
  map_zsmul (evalLinear φ hφ) (r : ℤ) x

end Hom

/-- The differential graded category with objects `O` whose homogeneous elements are the
expressions modulo the equations that hold for all labellings in `P`. -/
private def category : DGCategory.{u, u} k O where
  Map a b :=
    { X n := ModuleCat.of k (Hom P a b n)
      d n m := ModuleCat.ofHom
        { toFun := Hom.d m
          map_add' _ _ := Hom.ext fun _ _ _ => by simp
          map_smul' _ _ := Hom.ext fun _ _ _ => by simp }
      shape n m h := by
        ext x
        refine Hom.ext fun E φ hφ => (Hom.eval_d φ hφ m x).trans ?_
        rw [(E.str.Map _ _).shape n m h]
        rfl
      d_comp_d' i j l _ _ := by
        ext x
        exact Hom.ext fun E φ hφ => (Hom.eval_d φ hφ l _).trans
          ((congrArg _ (Hom.eval_d φ hφ j x)).trans (E.str.d_d i j l _)) }
  comp {a b c p q n} h := LinearMap.mk₂ k (Hom.comp h : Hom P b c p → Hom P a b q → Hom P a c n)
    (fun _ _ _ => Hom.ext fun _ _ _ => by simp) (fun _ _ _ => Hom.ext fun _ _ _ => by simp)
    (fun _ _ _ => Hom.ext fun _ _ _ => by simp) (fun _ _ _ => Hom.ext fun _ _ _ => by simp)
  one a := (Quot.mk _ (.one a) : Hom P a a 0)
  leibniz {a b c p q n} h y x := Hom.ext (x := Hom.d (n - 1) (Hom.comp h y x))
    (y := Hom.comp _ (Hom.d (p - 1) y) x + p.negOnePow • Hom.comp _ y (Hom.d (q - 1) x))
    fun E φ hφ => by
      simp only [Hom.eval_d, Hom.eval_comp, Hom.eval_add, Hom.eval_units_smul]
      exact E.str.leibniz h _ _
  comp_one x := Hom.ext fun E φ hφ => (Hom.eval_comp φ hφ _ x _).trans (E.str.comp_one _)
  one_comp {a b p} x := Hom.ext (x := Hom.comp (zero_add p) (Quot.mk _ (.one b)) x) (y := x)
    fun E φ hφ => (Hom.eval_comp φ hφ _ _ x).trans (E.str.one_comp _)
  assoc hrq hqp ha hb x y z := Hom.ext
    (x := Hom.comp ha (Hom.comp hrq z y) x) (y := Hom.comp hb z (Hom.comp hqp y x))
    fun E φ hφ => by
      simp only [Hom.eval_comp]
      exact E.str.assoc hrq hqp ha hb _ _ _

/-- The differential graded category with objects `O` that belongs to a class of labellings. -/
private def cat : DGCat.{u, u} k := ⟨O, category P⟩

/-- The labelling of `cat P`. -/
private def label : Labelling G (cat P) where
  obj a := a
  hom g := (Quot.mk _ (.gen g) : Hom P _ _ _)

variable {P}

/-- The functor out of `cat P` that belongs to a labelling in the class. -/
private def desc {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ) : cat P ⟶ E :=
  DGFunctor.ofMapHom (D₁ := category P) φ.obj (fun x => Hom.eval φ hφ x) (Hom.eval_add φ hφ)
    (Hom.eval_smul φ hφ) (fun _ => Hom.eval_d φ hφ) (fun _ => rfl) (Hom.eval_comp φ hφ)

/-- A functor out of `cat P` sends the class of an expression to the value of the expression for the
labelling that belongs to the functor. -/
private theorem mapHom_mk {E : DGCat.{u, u} k} (F : cat P ⟶ E)
    {a b : O} {n : ℤ} (x : Expr k G a b n) :
    DGFunctor.mapHom F (X := a) (Y := b) (Quot.mk _ x : Hom P a b n) =
      x.eval ((label P).map F) := by
  induction x with
  | gen g => rfl
  | zero a b n => exact DGFunctor.mapHom_zero F
  | add x y hx hy => exact (DGFunctor.mapHom_add F _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul r x hx => exact (DGFunctor.mapHom_smul F r _).trans (congrArg (r • ·) hx)
  | comp h y x hy hx =>
    exact (DGFunctor.mapHom_comp F h _ _).trans (congrArg₂ (fun y x => E.str.comp h y x) hy hx)
  | one a => exact DGFunctor.mapHom_one F a
  | d m x hx => exact (DGFunctor.mapHom_d F m _).trans (congrArg _ hx)

/-- Functors out of `cat P` are determined by the labelling of their target. -/
private theorem cat_hom_ext {E : DGCat.{u, u} k} {F F' : cat P ⟶ E}
    (h : (label P).map F = (label P).map F') : F = F' := by
  have hobj : DGFunctor.obj F = DGFunctor.obj F' := congrArg Labelling.obj h
  refine DGFunctor.ext_of_heq (congrFun hobj) fun {a b n} x => ?_
  induction x using Quot.ind with | mk x
  have key {φ ψ : Labelling G E} (h : φ = ψ) : x.eval φ ≍ x.eval ψ := by rw [h]
  exact (heq_of_eq (mapHom_mk F x)).trans ((key h).trans (heq_of_eq (mapHom_mk F' x)).symm)

/-- The functors to labellings in the class distinguish the arrows of `cat P`. -/
private theorem arrow_ext {n : ℤ} {f g : (cat P).Arrow n} (hsrc : f.src = g.src)
    (htgt : f.tgt = g.tgt)
    (h : ∀ E (φ : Labelling G E) (hφ : P E φ), Arrow.map (desc φ hφ) f = Arrow.map (desc φ hφ) g) :
    f = g := by
  obtain ⟨a, b, f⟩ := f
  obtain ⟨a', b', g⟩ := g
  obtain rfl : a = a' := hsrc
  obtain rfl : b = b' := htgt
  exact congrArg _ (Hom.ext (P := P) fun E φ hφ => Arrow.mk_injective (h E φ hφ))

/-- Two labels are equivalent if they label the same object in all labellings of the class. -/
private def Obj (P : LabellingClass k G) : Type u :=
  Quot fun a b : O => ∀ E (φ : Labelling G E), P E φ → φ.obj a = φ.obj b

/-- The labels of homogeneous elements between classes of labels of objects. -/
private inductive Gen (P : LabellingClass k G) : Obj P → Obj P → ℤ → Type u
  | mk {a b : O} {n : ℤ} (g : G a b n) : Gen P (Quot.mk _ a) (Quot.mk _ b) n

/-- A labelling by classes of labels defines a labelling. -/
private def pull {E : DGCat.{u, u} k} (ψ : Labelling (Gen P) E) : Labelling G E where
  obj a := ψ.obj (Quot.mk _ a)
  hom g := ψ.hom (.mk g)

/-- A labelling in the class defines a labelling by classes of labels. -/
private def push {E : DGCat.{u, u} k} (φ : Labelling G E) (hφ : P E φ) : Labelling (Gen P) E where
  obj := Quot.lift φ.obj fun _ _ h => h E φ hφ
  hom | .mk g => φ.hom g

/-- A labelling by classes of labels is determined by the labelling that it defines. -/
private theorem pull_injective {E : DGCat.{u, u} k} {ψ ψ' : Labelling (Gen P) E}
    (h : pull ψ = pull ψ') : ψ = ψ' := by
  refine Labelling.ext_of_arrow (fun a => ?_) fun g => ?_
  · induction a using Quot.ind with | mk a
    exact congrArg (fun φ : Labelling G E => φ.obj a) h
  · obtain ⟨g⟩ := g
    exact congrArg (fun φ : Labelling G E => φ.arrow g) h

end Presentation

public section

open Presentation in
/-- Suppose that a labelling belongs to a class `P` whenever the functors that send it into `P`
distinguish arrows. Then there is a universal labelling in `P`. -/
theorem exists_universal_labelling (P : ∀ E : DGCat.{u, u} k, Labelling G E → Prop)
    (hP : ∀ (E : DGCat.{u, u} k) (φ : Labelling G E),
      (∀ (n : ℤ) (f g : E.Arrow n),
        (∀ (E' : DGCat.{u, u} k) (F : E ⟶ E'), P E' (φ.map F) → Arrow.map F f = Arrow.map F g) →
          f = g) → P E φ) :
    ∃ (L : DGCat.{u, u} k) (l : Labelling G L), P L l ∧
      (∀ (E : DGCat.{u, u} k) (φ : Labelling G E), P E φ → ∃ F : L ⟶ E, l.map F = φ) ∧
      ∀ (E : DGCat.{u, u} k) (F F' : L ⟶ E), l.map F = l.map F' → F = F' := by
  let P' : LabellingClass k (Gen P) := fun E ψ => P E (pull ψ)
  refine ⟨cat P', pull (label P'), hP _ _ fun n f g h => ?_, fun E φ hφ =>
    ⟨desc (P := P') (push φ hφ) hφ, rfl⟩, fun E F F' h => cat_hom_ext (pull_injective h)⟩
  have key {a b : Obj P} (hab : ∀ E (φ : Labelling G E) (hφ : P E φ),
      (push φ hφ).obj a = (push φ hφ).obj b) : a = b := by
    induction a using Quot.ind
    induction b using Quot.ind
    exact Quot.sound hab
  refine arrow_ext (key fun E φ hφ => ?_) (key fun E φ hφ => ?_) fun E ψ hψ => h E (desc ψ hψ) hψ
  · exact congrArg Arrow.src (h E (desc (P := P') (push φ hφ) hφ) hφ)
  · exact congrArg Arrow.tgt (h E (desc (P := P') (push φ hφ) hφ) hφ)

/-- Let `T` be a functor whose values are certain labellings by `O` and `G`. Suppose that a
labelling is a value of `T` whenever the functors that send it to a value of `T` distinguish arrows.
Then `T` is corepresentable. -/
theorem isCorepresentable_of_labelling (T : DGCat.{u, u} k ⥤ Type u)
    (l : ∀ E, T.obj E → Labelling G E) (hl : ∀ E, Function.Injective (l E))
    (hmap : ∀ {E E' : DGCat.{u, u} k} (F : E ⟶ E') (t : T.obj E), l E' (T.map F t) = (l E t).map F)
    (hT : ∀ (E : DGCat.{u, u} k) (φ : Labelling G E),
      (∀ (n : ℤ) (f g : E.Arrow n),
        (∀ (E' : DGCat.{u, u} k) (F : E ⟶ E') (t : T.obj E'), l E' t = φ.map F →
          Arrow.map F f = Arrow.map F g) → f = g) → ∃ t, l E t = φ) :
    T.IsCorepresentable := by
  obtain ⟨L, _, ⟨t, rfl⟩, hex, huniq⟩ := exists_universal_labelling (k := k) (G := G)
    (fun E φ => ∃ t, l E t = φ) fun E φ h => hT E φ fun n f g h' =>
      h n f g fun E' F ⟨t, ht⟩ => h' E' F t ht
  refine ⟨L, ⟨⟨fun {E} => Equiv.ofBijective (fun F : L ⟶ E => T.map F t) ⟨?_, ?_⟩, ?_⟩⟩⟩
  · intro F F' h
    exact huniq E F F' ((hmap F t).symm.trans ((congrArg (l E) h).trans (hmap F' t)))
  · intro t'
    obtain ⟨F, hF⟩ := hex E _ ⟨t', rfl⟩
    exact ⟨F, hl E ((hmap F t).trans hF)⟩
  · intro E E' g F
    exact ConcreteCategory.congr_hom (T.map_comp F g) t

end

end HigherAlgebra.DGCat
