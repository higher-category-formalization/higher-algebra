module

public import HigherAlgebra.DGCategory.Cat
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Differential graded functors on homogeneous elements

For a differential graded functor `F` and a homogeneous element `f` of a complex of morphisms, the
image of `f` is `F.mapHom f`. We record how `mapHom` acts on sums, differentials, identities and
composites, and construct differential graded functors from their action on elements.

An arrow of degree `n` in a differential graded category is an element of degree `n` of one of the
complexes of morphisms, together with its source and target. The arrows of degree `n` form a functor
`arrows k n` from `DGCat k` to types. A differential graded functor is determined by its action on
arrows, and it is an isomorphism if it is bijective on arrows of every degree.
-/

@[expose] public section

open CategoryTheory

universe w₁ w₂ w₃ w v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂} {C₃ : Type w₃}

namespace DGCategory

variable (D : DGCategory.{w₁, v} k C₁)

/-- The square of the differential is zero, for arbitrary indices. -/
@[simp]
theorem d_d {X Y : C₁} (i j l : ℤ) (f : (D.Map X Y).X i) :
    (D.Map X Y).d j l ((D.Map X Y).d i j f) = 0 :=
  congrArg (fun φ => φ.hom f) ((D.Map X Y).d_comp_d i j l)

end DGCategory

namespace DGFunctor

variable {D₁ : DGCategory.{w₁, v} k C₁} {D₂ : DGCategory.{w₂, v} k C₂}
  {D₃ : DGCategory.{w₃, v} k C₃}

section

variable (F : DGFunctor D₁ D₂) {X Y Z : C₁} {n : ℤ}

/-- The image of a homogeneous element under a differential graded functor. -/
def mapHom (f : (D₁.Map X Y).X n) : (D₂.Map (F.obj X) (F.obj Y)).X n :=
  (F.map X Y).f n f

/-- A differential graded functor preserves sums of homogeneous elements. -/
@[simp]
theorem mapHom_add (f g : (D₁.Map X Y).X n) : F.mapHom (f + g) = F.mapHom f + F.mapHom g :=
  map_add ((F.map X Y).f n).hom f g

/-- A differential graded functor preserves scalar multiples of homogeneous elements. -/
@[simp]
theorem mapHom_smul (a : k) (f : (D₁.Map X Y).X n) : F.mapHom (a • f) = a • F.mapHom f :=
  map_smul ((F.map X Y).f n).hom a f

/-- A differential graded functor preserves zero elements. -/
@[simp]
theorem mapHom_zero : F.mapHom (0 : (D₁.Map X Y).X n) = 0 :=
  map_zero ((F.map X Y).f n).hom

/-- A differential graded functor preserves negatives of homogeneous elements. -/
@[simp]
theorem mapHom_neg (f : (D₁.Map X Y).X n) : F.mapHom (-f) = -F.mapHom f :=
  map_neg ((F.map X Y).f n).hom f

/-- A differential graded functor preserves differences of homogeneous elements. -/
@[simp]
theorem mapHom_sub (f g : (D₁.Map X Y).X n) : F.mapHom (f - g) = F.mapHom f - F.mapHom g :=
  map_sub ((F.map X Y).f n).hom f g

/-- A differential graded functor commutes with signs. -/
@[simp]
theorem mapHom_units_smul (a : ℤˣ) (f : (D₁.Map X Y).X n) :
    F.mapHom (a • f) = a • F.mapHom f :=
  map_zsmul ((F.map X Y).f n).hom (a : ℤ) f

/-- A differential graded functor preserves finite sums of homogeneous elements. -/
@[simp]
theorem mapHom_sum {ι : Type*} (s : Finset ι) (f : ι → (D₁.Map X Y).X n) :
    F.mapHom (∑ i ∈ s, f i) = ∑ i ∈ s, F.mapHom (f i) :=
  map_sum ((F.map X Y).f n).hom f s

/-- A differential graded functor commutes with the differentials. -/
@[simp]
theorem mapHom_d (m : ℤ) (f : (D₁.Map X Y).X n) :
    F.mapHom ((D₁.Map X Y).d n m f) = (D₂.Map _ _).d n m (F.mapHom f) :=
  (ComplexPairing.d_hom_apply (F.map X Y) n m f).symm

/-- A differential graded functor preserves identity elements. -/
@[simp]
theorem mapHom_one (X : C₁) : F.mapHom (D₁.one X) = D₂.one (F.obj X) :=
  F.map_one X

/-- A differential graded functor preserves composites of homogeneous elements. -/
@[simp]
theorem mapHom_comp {p q : ℤ} (h : p + q = n) (g : (D₁.Map Y Z).X p) (f : (D₁.Map X Y).X q) :
    F.mapHom (D₁.comp h g f) = D₂.comp h (F.mapHom g) (F.mapHom f) :=
  F.map_comp h g f

end

/-- A differential graded functor from its action on objects and on homogeneous elements. -/
def ofMapHom (obj : C₁ → C₂)
    (map : ∀ {X Y : C₁} {n : ℤ}, (D₁.Map X Y).X n → (D₂.Map (obj X) (obj Y)).X n)
    (map_add : ∀ {X Y : C₁} {n : ℤ} (f g : (D₁.Map X Y).X n), map (f + g) = map f + map g)
    (map_smul : ∀ {X Y : C₁} {n : ℤ} (a : k) (f : (D₁.Map X Y).X n), map (a • f) = a • map f)
    (map_d : ∀ {X Y : C₁} (n m : ℤ) (f : (D₁.Map X Y).X n),
      map ((D₁.Map X Y).d n m f) = (D₂.Map _ _).d n m (map f))
    (map_one : ∀ X : C₁, map (D₁.one X) = D₂.one (obj X))
    (map_comp : ∀ {X Y Z : C₁} {p q n : ℤ} (h : p + q = n) (g : (D₁.Map Y Z).X p)
      (f : (D₁.Map X Y).X q), map (D₁.comp h g f) = D₂.comp h (map g) (map f)) :
    DGFunctor D₁ D₂ where
  obj := obj
  map X Y :=
    { f n := ModuleCat.ofHom ⟨⟨map, map_add⟩, map_smul⟩
      comm' n m _ := by ext f; exact (map_d n m f).symm }
  map_one := map_one
  map_comp := map_comp

/-- Two differential graded functors agree if they agree on objects and on elements. -/
theorem ext_of_heq {F G : DGFunctor D₁ D₂} (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y : C₁} {n : ℤ} (f : (D₁.Map X Y).X n), F.mapHom f ≍ G.mapHom f) : F = G := by
  obtain ⟨obj, map, _, _⟩ := F
  obtain ⟨obj', map', _, _⟩ := G
  obtain rfl : obj = obj' := funext hobj
  obtain rfl : map = map' := by
    funext X Y
    ext n f
    exact eq_of_heq (hmap f)
  rfl

end DGFunctor

namespace DGCat

variable {D E E' : DGCat.{w, v} k}

/-- An arrow of degree `n`: an element of degree `n` of a complex of morphisms, together with its
source and target. -/
@[ext]
structure Arrow (D : DGCat.{w, v} k) (n : ℤ) where
  /-- The source. -/
  src : D.carrier
  /-- The target. -/
  tgt : D.carrier
  /-- The element. -/
  hom : (D.str.Map src tgt).X n

namespace Arrow

variable {n : ℤ}

/-- Two elements of the same complex agree if the corresponding arrows agree. -/
theorem mk_injective {X Y : D.carrier} {f g : (D.str.Map X Y).X n}
    (h : (⟨X, Y, f⟩ : D.Arrow n) = ⟨X, Y, g⟩) : f = g :=
  eq_of_heq (Arrow.mk.inj h).2.2

/-- The identity of an object as an arrow of degree `0`. -/
def one (X : D.carrier) : D.Arrow 0 := ⟨X, X, D.str.one X⟩

/-- The image of an arrow under a differential graded functor. -/
def map (F : D ⟶ E) (f : D.Arrow n) : E.Arrow n :=
  ⟨DGFunctor.obj F f.src, DGFunctor.obj F f.tgt, DGFunctor.mapHom F f.hom⟩

/-- The image of an arrow that is given by its source, target and element. -/
@[simp]
theorem map_mk (F : D ⟶ E) {X Y : D.carrier} (f : (D.str.Map X Y).X n) :
    map F ⟨X, Y, f⟩ = ⟨DGFunctor.obj F X, DGFunctor.obj F Y, DGFunctor.mapHom F f⟩ :=
  rfl

/-- The image of the identity of an object is the identity of the image. -/
@[simp]
theorem map_one (F : D ⟶ E) (X : D.carrier) : map F (one X) = one (DGFunctor.obj F X) :=
  Arrow.ext rfl rfl (heq_of_eq (DGFunctor.mapHom_one F X))

/-- The identity functor sends every arrow to itself. -/
theorem map_id (f : D.Arrow n) : map (𝟙 D) f = f := rfl

/-- The image of an arrow under a composite functor. -/
theorem map_comp (F : D ⟶ E) (G : E ⟶ E') (f : D.Arrow n) : map (F ≫ G) f = map G (map F f) :=
  rfl

end Arrow

/-- The image of an object under a composite functor. -/
@[simp]
theorem comp_obj (F : D ⟶ E) (G : E ⟶ E') (X : D.carrier) :
    DGFunctor.obj (F ≫ G) X = DGFunctor.obj G (DGFunctor.obj F X) :=
  rfl

/-- The image of a homogeneous element under a composite functor. -/
@[simp]
theorem comp_mapHom (F : D ⟶ E) (G : E ⟶ E') {X Y : D.carrier} {n : ℤ}
    (f : (D.str.Map X Y).X n) :
    DGFunctor.mapHom (F ≫ G) f = DGFunctor.mapHom G (DGFunctor.mapHom F f) :=
  rfl

/-- Two differential graded functors agree if they agree on arrows. -/
theorem hom_ext {F G : D ⟶ E} (h : ∀ (n : ℤ) (f : D.Arrow n), Arrow.map F f = Arrow.map G f) :
    F = G :=
  DGFunctor.ext_of_heq (fun X => (Arrow.mk.inj (h 0 (.one X))).1)
    fun f => (Arrow.mk.inj (h _ ⟨_, _, f⟩)).2.2

variable (k) in
/-- The functor of arrows of degree `n`. -/
@[simps]
def arrows (n : ℤ) : DGCat.{w, v} k ⥤ Type max w v where
  obj D := D.Arrow n
  map F := ↾(Arrow.map F)

/-- A differential graded functor that is bijective on arrows of every degree is an isomorphism. -/
theorem isIso_of_bijective (F : D ⟶ E)
    (h : ∀ n : ℤ, Function.Bijective (Arrow.map F : D.Arrow n → E.Arrow n)) : IsIso F := by
  have hobj : Function.Bijective (DGFunctor.obj F) := by
    refine ⟨fun X Y hXY => (Arrow.mk.inj ((h 0).1 (a₁ := .one X) (a₂ := .one Y) ?_)).1,
      fun Y => ?_⟩
    · rw [Arrow.map_one, Arrow.map_one, hXY]
    · obtain ⟨f, hf⟩ := (h 0).2 (.one Y)
      exact ⟨f.src, (Arrow.mk.inj hf).1⟩
  obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 hobj
  have hmap (X Y : E.carrier) (n : ℤ) (f : (E.str.Map X Y).X n) :
      ∃ f' : (D.str.Map (g X) (g Y)).X n, Arrow.map F ⟨_, _, f'⟩ = ⟨X, Y, f⟩ := by
    obtain ⟨⟨X', Y', f'⟩, hf⟩ := (h n).2 ⟨X, Y, f⟩
    obtain rfl : g X = X' := by rw [← hg X']; exact congrArg g (Arrow.mk.inj hf).1.symm
    obtain rfl : g Y = Y' := by rw [← hg Y']; exact congrArg g (Arrow.mk.inj hf).2.1.symm
    exact ⟨f', hf⟩
  choose a ha using hmap
  have hinj {X Y : D.carrier} {n : ℤ} {f f' : (D.str.Map X Y).X n}
      (hf : DGFunctor.mapHom F f = DGFunctor.mapHom F f') : f = f' :=
    Arrow.mk_injective ((h n).1 (congrArg (Arrow.mk _ _) hf))
  have key {X Y : E.carrier} {n : ℤ} {f : (E.str.Map X Y).X n}
      {f' : (D.str.Map (g X) (g Y)).X n} (hf : DGFunctor.mapHom F f' ≍ f) : a X Y n f = f' :=
    hinj (eq_of_heq ((Arrow.mk.inj (ha X Y n f)).2.2.trans hf.symm))
  have haF (X Y : E.carrier) (n : ℤ) (f : (E.str.Map X Y).X n) :
      DGFunctor.mapHom F (a X Y n f) ≍ f := (Arrow.mk.inj (ha X Y n f)).2.2
  let G : E ⟶ D := DGFunctor.ofMapHom g (fun {X Y n} f => a X Y n f)
    (fun {X Y n} f f' => key (by
      rw [DGFunctor.mapHom_add]
      have h1 := haF X Y n f
      have h2 := haF X Y n f'
      revert h1 h2
      generalize DGFunctor.mapHom F (a X Y n f) = b
      generalize DGFunctor.mapHom F (a X Y n f') = b'
      revert b b'
      rw [hg' X, hg' Y]
      rintro _ _ ⟨⟩ ⟨⟩
      rfl))
    (fun {X Y n} c f => key (by
      rw [DGFunctor.mapHom_smul]
      have h1 := haF X Y n f
      revert h1
      generalize DGFunctor.mapHom F (a X Y n f) = b
      revert b
      rw [hg' X, hg' Y]
      rintro _ ⟨⟩
      rfl))
    (fun {X Y} n m f => key (by
      rw [DGFunctor.mapHom_d]
      have h1 := haF X Y n f
      revert h1
      generalize DGFunctor.mapHom F (a X Y n f) = b
      revert b
      rw [hg' X, hg' Y]
      rintro _ ⟨⟩
      rfl))
    (fun X => key (by rw [DGFunctor.mapHom_one, hg' X]))
    (fun {X Y Z p q n} hpq f f' => key (by
      rw [DGFunctor.mapHom_comp]
      have h1 := haF Y Z p f
      have h2 := haF X Y q f'
      revert h1 h2
      generalize DGFunctor.mapHom F (a Y Z p f) = b
      generalize DGFunctor.mapHom F (a X Y q f') = b'
      revert b b'
      rw [hg' X, hg' Y, hg' Z]
      rintro _ _ ⟨⟩ ⟨⟩
      rfl))
  have hGF : G ≫ F = 𝟙 E := hom_ext fun n f => ha _ _ _ f.hom
  refine ⟨G, hom_ext fun n f => (h n).1 ?_, hGF⟩
  rw [← Arrow.map_comp, Category.assoc, hGF]
  rfl

end DGCat

end HigherAlgebra
