module

public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import HigherAlgebra.Presentable.CorepresentableFunctors
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter3.EnrichedModel.FilteredCofibrantResolution
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Doubly marked simplicial sets and cofibrations over a base

A doubly marked simplicial set is a simplicial set equipped with two collections of marked edges,
each containing all degenerate edges. We construct colimits in `DoublyMarkedSSet`, prove that
`DoublyMarkedSSet` and the slice category `DoublyMarkedOver S` are locally presentable, and prove
that the monomorphisms in `DoublyMarkedOver S` are weakly saturated by a small set of generators.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory (weakSaturation)
open scoped Simplicial

universe u

namespace HigherAlgebra.BiCartesian

/-! ### Doubly marked simplicial sets -/

/-- A doubly marked simplicial set: a simplicial set equipped with two collections of marked edges,
each containing all degenerate edges. -/
structure DoublyMarkedSSet where
  /-- The underlying simplicial set. -/
  obj : SSet.{u}
  /-- The first collection of marked edges (for Cartesian edges). -/
  cart : Set ((Δ[1] : SSet.{u}) ⟶ obj)
  /-- The second collection of marked edges (for coCartesian edges). -/
  cocart : Set ((Δ[1] : SSet.{u}) ⟶ obj)
  /-- Every degenerate edge belongs to the first marking. -/
  const_mem_cart : ∀ x : obj _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ obj) ∈ cart
  /-- Every degenerate edge belongs to the second marking. -/
  const_mem_cocart : ∀ x : obj _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ obj) ∈ cocart

namespace DoublyMarkedSSet

/-- A morphism of doubly marked simplicial sets preserves both markings. -/
structure Hom (X Y : DoublyMarkedSSet.{u}) where
  /-- The underlying map of simplicial sets. -/
  hom : X.obj ⟶ Y.obj
  /-- Preservation of the first marking. -/
  map_mem_cart : ∀ {e}, e ∈ X.cart → e ≫ hom ∈ Y.cart
  /-- Preservation of the second marking. -/
  map_mem_cocart : ∀ {e}, e ∈ X.cocart → e ≫ hom ∈ Y.cocart

@[ext]
theorem Hom.ext {X Y : DoublyMarkedSSet.{u}} {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category.{u} DoublyMarkedSSet.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩
  comp f g := ⟨f.hom ≫ g.hom,
    fun h ↦ by rw [← Category.assoc]; exact g.map_mem_cart (f.map_mem_cart h),
    fun h ↦ by rw [← Category.assoc]; exact g.map_mem_cocart (f.map_mem_cocart h)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp] theorem id_hom (X : DoublyMarkedSSet.{u}) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[simp] theorem comp_hom {X Y Z : DoublyMarkedSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem hom_ext {X Y : DoublyMarkedSSet.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying simplicial set functor. -/
def forget : DoublyMarkedSSet.{u} ⥤ SSet.{u} where
  obj X := X.obj
  map f := f.hom

/-- The functor equipping a simplicial set with all edges marked in both markings. -/
def sharpSharp : SSet.{u} ⥤ DoublyMarkedSSet.{u} where
  obj X := ⟨X, Set.univ, Set.univ, fun _ ↦ trivial, fun _ ↦ trivial⟩
  map f := ⟨f, fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- The functor equipping a simplicial set with only degenerate edges marked in both markings. -/
def flatFlat : SSet.{u} ⥤ DoublyMarkedSSet.{u} where
  obj X := ⟨X, {e | ∃ x : X _⦋0⦌, e = SSet.const x}, {e | ∃ x : X _⦋0⦌, e = SSet.const x},
    fun x ↦ ⟨x, rfl⟩, fun x ↦ ⟨x, rfl⟩⟩
  map f := ⟨f,
    by rintro _ ⟨x, rfl⟩; exact ⟨_, SSet.const_comp x f⟩,
    by rintro _ ⟨x, rfl⟩; exact ⟨_, SSet.const_comp x f⟩⟩

/-- `forget` is left adjoint to `sharpSharp`. -/
def forgetSharpSharpAdjunction : forget.{u} ⊣ sharpSharp.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ⟨f, fun _ ↦ trivial, fun _ ↦ trivial⟩
          invFun g := g.hom
          left_inv _ := rfl
          right_inv _ := hom_ext rfl } }

/-- `flatFlat` is left adjoint to `forget`. -/
def flatFlatForgetAdjunction : flatFlat.{u} ⊣ forget.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := f.hom
          invFun g := ⟨g,
            by
              rintro _ ⟨x, rfl⟩
              change SSet.const x ≫ g ∈ Y.cart
              rw [SSet.const_comp]
              exact Y.const_mem_cart _,
            by
              rintro _ ⟨x, rfl⟩
              change SSet.const x ≫ g ∈ Y.cocart
              rw [SSet.const_comp]
              exact Y.const_mem_cocart _⟩
          left_inv _ := hom_ext rfl
          right_inv _ := rfl } }

instance : forget.{u}.IsLeftAdjoint := forgetSharpSharpAdjunction.isLeftAdjoint
instance : forget.{u}.IsRightAdjoint := flatFlatForgetAdjunction.isRightAdjoint
instance : flatFlat.{u}.IsLeftAdjoint := flatFlatForgetAdjunction.isLeftAdjoint
instance : sharpSharp.{u}.IsRightAdjoint := forgetSharpSharpAdjunction.isRightAdjoint

theorem yonedaEquiv_stdSimplex_map {m n : SimplexCategory} (θ : m ⟶ n) :
    SSet.yonedaEquiv (stdSimplex.map θ) = stdSimplex.objEquiv.symm θ := by
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Category.id_comp θ

/-- Every endomorphism of `⦋1⦌` in `SimplexCategory` is the identity or constant at `0` or `1`. -/
theorem simplex1_hom_cases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
  have hm : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
  obtain ⟨a, ha⟩ : ∃ a, θ.toOrderHom 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, θ.toOrderHom 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hm
  fin_cases a <;> fin_cases b
  · right; left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    · exact ha
    · exact hb
  · left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    · exact ha
    · exact hb
  · exact absurd hm (by decide)
  · right; right
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x
    · exact ha
    · exact hb

theorem comp_mem_of_const_mem {X : SSet.{u}} {E : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hconst : ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ E)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : e ∈ E) (α : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    α ≫ e ∈ E := by
  have hα : α = stdSimplex.map (stdSimplex.objEquiv (SSet.yonedaEquiv α)) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map, Equiv.symm_apply_apply]
  rw [hα]
  rcases simplex1_hom_cases (stdSimplex.objEquiv (SSet.yonedaEquiv α)) with h | h | h
  · rw [h, CategoryTheory.Functor.map_id, Category.id_comp]; exact he
  · rw [h, Functor.map_comp, Category.assoc]
    have h1 : stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e) =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
      rfl
    rw [h1]; exact hconst _
  · rw [h, Functor.map_comp, Category.assoc]
    have h0 : stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e) =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
      rfl
    rw [h0]; exact hconst _

/-- `Δ[1]` with all edges marked in the first marking and only degenerate edges in the second. -/
def cartEdge : DoublyMarkedSSet.{u} :=
  ⟨Δ[1], Set.univ, {e | ∃ x : (Δ[1] : SSet.{u}) _⦋0⦌, e = SSet.const x},
    fun _ ↦ trivial, fun x ↦ ⟨x, rfl⟩⟩

/-- `Δ[1]` with only degenerate edges marked in the first marking and all edges in the second. -/
def cocartEdge : DoublyMarkedSSet.{u} :=
  ⟨Δ[1], {e | ∃ x : (Δ[1] : SSet.{u}) _⦋0⦌, e = SSet.const x}, Set.univ,
    fun x ↦ ⟨x, rfl⟩, fun _ ↦ trivial⟩

/-! ### Colimits and local presentability of `DoublyMarkedSSet` -/

section Colimits

variable {J : Type u} [SmallCategory J] (F : J ⥤ DoublyMarkedSSet.{u})

/-- Explicit colimit cocone in `DoublyMarkedSSet`. -/
noncomputable def colimitCocone : Cocone F where
  pt :=
    { obj := colimit (F ⋙ forget)
      cart := {e | (∃ x : (colimit (F ⋙ forget)) _⦋0⦌, e = SSet.const x) ∨
        ∃ (j : J) (e₀ : (Δ[1] : SSet.{u}) ⟶ (F.obj j).obj),
          e₀ ∈ (F.obj j).cart ∧ e = e₀ ≫ colimit.ι (F ⋙ forget) j}
      cocart := {e | (∃ x : (colimit (F ⋙ forget)) _⦋0⦌, e = SSet.const x) ∨
        ∃ (j : J) (e₀ : (Δ[1] : SSet.{u}) ⟶ (F.obj j).obj),
          e₀ ∈ (F.obj j).cocart ∧ e = e₀ ≫ colimit.ι (F ⋙ forget) j}
      const_mem_cart x := Or.inl ⟨x, rfl⟩
      const_mem_cocart x := Or.inl ⟨x, rfl⟩ }
  ι :=
    { app j := ⟨colimit.ι (F ⋙ forget) j,
        fun he ↦ Or.inr ⟨j, _, he, rfl⟩,
        fun he ↦ Or.inr ⟨j, _, he, rfl⟩⟩
      naturality _ _ a := hom_ext (colimit.w (F ⋙ forget) a) }

/-- The explicit cocone is a colimit cocone. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc s :=
    let d : colimit (F ⋙ forget) ⟶ s.pt.obj := colimit.desc (F ⋙ forget) (forget.mapCocone s)
    ⟨d,
      by
        rintro _ (⟨x, rfl⟩ | ⟨j, e₀, he₀, rfl⟩)
        · change (SSet.const x : Δ[1] ⟶ colimit (F ⋙ forget)) ≫ d ∈ s.pt.cart
          rw [SSet.const_comp]; exact s.pt.const_mem_cart _
        · let ιj : (F.obj j).obj ⟶ colimit (F ⋙ forget) := colimit.ι (F ⋙ forget) j
          have hj : ιj ≫ d = (s.ι.app j).hom := colimit.ι_desc (forget.mapCocone s) j
          have h1 : (e₀ ≫ ιj) ≫ d = e₀ ≫ (s.ι.app j).hom := (Category.assoc e₀ ιj d).trans
            (congrArg (e₀ ≫ ·) hj)
          exact h1.symm ▸ (s.ι.app j).map_mem_cart he₀,
      by
        rintro _ (⟨x, rfl⟩ | ⟨j, e₀, he₀, rfl⟩)
        · change (SSet.const x : Δ[1] ⟶ colimit (F ⋙ forget)) ≫ d ∈ s.pt.cocart
          rw [SSet.const_comp]; exact s.pt.const_mem_cocart _
        · let ιj : (F.obj j).obj ⟶ colimit (F ⋙ forget) := colimit.ι (F ⋙ forget) j
          have hj : ιj ≫ d = (s.ι.app j).hom := colimit.ι_desc (forget.mapCocone s) j
          have h1 : (e₀ ≫ ιj) ≫ d = e₀ ≫ (s.ι.app j).hom := (Category.assoc e₀ ιj d).trans
            (congrArg (e₀ ≫ ·) hj)
          exact h1.symm ▸ (s.ι.app j).map_mem_cocart he₀⟩
  fac s j := hom_ext (colimit.ι_desc (forget.mapCocone s) j)
  uniq s m hm := hom_ext (colimit.hom_ext fun j ↦ by
    change colimit.ι (F ⋙ forget) j ≫ m.hom =
      colimit.ι (F ⋙ forget) j ≫ colimit.desc (F ⋙ forget) (forget.mapCocone s)
    rw [colimit.ι_desc]
    exact congrArg Hom.hom (hm j))

instance : HasColimitsOfSize.{u, u} DoublyMarkedSSet.{u} where
  has_colimits_of_shape _ _ := ⟨fun F ↦ ⟨⟨colimitCocone F, colimitCoconeIsColimit F⟩⟩⟩

end Colimits

private def evalFunctor (i : ℕ ⊕ Bool) : DoublyMarkedSSet.{u} ⥤ Type u :=
  match i with
  | .inl n => forget ⋙ (evaluation _ _).obj (op ⦋n⦌)
  | .inr false =>
      { obj X := X.cart
        map f := TypeCat.ofHom fun e ↦ ⟨e.1 ≫ f.hom, f.map_mem_cart e.2⟩
        map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ Subtype.ext (Category.comp_id e.1)
        map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦
          Subtype.ext (Category.assoc e.1 f.hom g.hom) }
  | .inr true =>
      { obj X := X.cocart
        map f := TypeCat.ofHom fun e ↦ ⟨e.1 ≫ f.hom, f.map_mem_cocart e.2⟩
        map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ Subtype.ext (Category.comp_id e.1)
        map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦
          Subtype.ext (Category.assoc e.1 f.hom g.hom) }

private instance (i : ℕ ⊕ Bool) : (evalFunctor.{u} i).IsCorepresentable := by
  cases i with
  | inl n =>
    exact ⟨⟨flatFlat.obj Δ[n], ⟨
      { homEquiv := fun {X} ↦ (flatFlatForgetAdjunction.homEquiv Δ[n] X).trans SSet.yonedaEquiv
        homEquiv_comp := fun {X Y} f g ↦ by
          let g' : (Δ[n] : SSet.{u}) ⟶ X.obj := g.hom
          exact SSet.yonedaEquiv_comp g' f.hom }⟩⟩⟩
  | inr b =>
    cases b
    · exact ⟨⟨cartEdge, ⟨
        { homEquiv := fun {X} ↦
            { toFun f := ⟨f.hom, by
                let fh : (Δ[1] : SSet.{u}) ⟶ X.obj := f.hom
                have h : 𝟙 (Δ[1] : SSet.{u}) ≫ fh ∈ X.cart := f.map_mem_cart trivial
                rwa [Category.id_comp] at h⟩
              invFun e := ⟨e.1, fun _ ↦ comp_mem_of_const_mem X.const_mem_cart e.2 _,
                by
                  rintro _ ⟨x, rfl⟩
                  change SSet.const x ≫ e.1 ∈ X.cocart
                  rw [SSet.const_comp]
                  exact X.const_mem_cocart _⟩
              left_inv _ := hom_ext rfl
              right_inv _ := Subtype.ext rfl }
          homEquiv_comp := fun _ _ ↦ Subtype.ext rfl }⟩⟩⟩
    · exact ⟨⟨cocartEdge, ⟨
        { homEquiv := fun {X} ↦
            { toFun f := ⟨f.hom, by
                let fh : (Δ[1] : SSet.{u}) ⟶ X.obj := f.hom
                have h : 𝟙 (Δ[1] : SSet.{u}) ≫ fh ∈ X.cocart := f.map_mem_cocart trivial
                rwa [Category.id_comp] at h⟩
              invFun e := ⟨e.1,
                by
                  rintro _ ⟨x, rfl⟩
                  change SSet.const x ≫ e.1 ∈ X.cart
                  rw [SSet.const_comp]
                  exact X.const_mem_cart _,
                fun _ ↦ comp_mem_of_const_mem X.const_mem_cocart e.2 _⟩
              left_inv _ := hom_ext rfl
              right_inv _ := Subtype.ext rfl }
          homEquiv_comp := fun _ _ ↦ Subtype.ext rfl }⟩⟩⟩

private theorem filtered_exists_edge_rep {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ DoublyMarkedSSet.{u}) (b : Bool)
    (e : (evalFunctor.{u} (.inr b)).obj (colimitCocone F).pt) :
    ∃ (j : J) (e₀ : (evalFunctor.{u} (.inr b)).obj (F.obj j)),
      (evalFunctor.{u} (.inr b)).map ((colimitCocone F).ι.app j) e₀ = e := by
  have hcol0 : IsColimit (((evaluation _ _).obj (op ⦋0⦌)).mapCocone (colimit.cocone (F ⋙ forget))) :=
    isColimitOfPreserves _ (colimit.isColimit (F ⋙ forget))
  cases b
  · rcases e with ⟨e, ⟨x, rfl⟩ | ⟨j, e₀, he₀, rfl⟩⟩
    · obtain ⟨j, x₀, hx₀⟩ := Types.jointly_surjective_of_isColimit hcol0 x
      refine ⟨j, ⟨SSet.const x₀, (F.obj j).const_mem_cart x₀⟩, Subtype.ext ?_⟩
      change SSet.const x₀ ≫ colimit.ι (F ⋙ forget) j = SSet.const x
      rw [SSet.const_comp]; exact congrArg SSet.const hx₀
    · exact ⟨j, ⟨e₀, he₀⟩, Subtype.ext rfl⟩
  · rcases e with ⟨e, ⟨x, rfl⟩ | ⟨j, e₀, he₀, rfl⟩⟩
    · obtain ⟨j, x₀, hx₀⟩ := Types.jointly_surjective_of_isColimit hcol0 x
      refine ⟨j, ⟨SSet.const x₀, (F.obj j).const_mem_cocart x₀⟩, Subtype.ext ?_⟩
      change SSet.const x₀ ≫ colimit.ι (F ⋙ forget) j = SSet.const x
      rw [SSet.const_comp]; exact congrArg SSet.const hx₀
    · exact ⟨j, ⟨e₀, he₀⟩, Subtype.ext rfl⟩

private theorem filtered_edge_rep_eq {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ DoublyMarkedSSet.{u}) (b : Bool) {j₁ j₂ : J}
    (e₁ : (evalFunctor.{u} (.inr b)).obj (F.obj j₁))
    (e₂ : (evalFunctor.{u} (.inr b)).obj (F.obj j₂))
    (h : (evalFunctor.{u} (.inr b)).map ((colimitCocone F).ι.app j₁) e₁ =
      (evalFunctor.{u} (.inr b)).map ((colimitCocone F).ι.app j₂) e₂) :
    ∃ (k : J) (a : j₁ ⟶ k) (c : j₂ ⟶ k),
      (evalFunctor.{u} (.inr b)).map (F.map a) e₁ =
        (evalFunctor.{u} (.inr b)).map (F.map c) e₂ := by
  have hcol1 : IsColimit (((evaluation _ _).obj (op ⦋1⦌)).mapCocone (colimit.cocone (F ⋙ forget))) :=
    isColimitOfPreserves _ (colimit.isColimit (F ⋙ forget))
  have hval : ∀ {j₁ j₂ : J} {u₁ : (Δ[1] : SSet.{u}) ⟶ (F.obj j₁).obj}
      {u₂ : (Δ[1] : SSet.{u}) ⟶ (F.obj j₂).obj},
      u₁ ≫ colimit.ι (F ⋙ forget) j₁ = u₂ ≫ colimit.ι (F ⋙ forget) j₂ →
      ∃ (k : J) (a : j₁ ⟶ k) (c : j₂ ⟶ k), u₁ ≫ (F.map a).hom = u₂ ≫ (F.map c).hom := by
    intro j₁ j₂ u₁ u₂ hu
    let ι₁ : (F.obj j₁).obj ⟶ colimit (F ⋙ forget) := colimit.ι (F ⋙ forget) j₁
    let ι₂ : (F.obj j₂).obj ⟶ colimit (F ⋙ forget) := colimit.ι (F ⋙ forget) j₂
    have hu' : (ι₁.app (op ⦋1⦌)) (SSet.yonedaEquiv u₁) =
        (ι₂.app (op ⦋1⦌)) (SSet.yonedaEquiv u₂) := by
      have h1 : SSet.yonedaEquiv (u₁ ≫ ι₁) = SSet.yonedaEquiv (u₂ ≫ ι₂) := congrArg _ hu
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
    obtain ⟨k, a, c, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hcol1).1 hu'
    refine ⟨k, a, c, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact hk
  cases b
  · obtain ⟨k, a, c, hk⟩ := hval (congrArg Subtype.val h)
    exact ⟨k, a, c, Subtype.ext hk⟩
  · obtain ⟨k, a, c, hk⟩ := hval (congrArg Subtype.val h)
    exact ⟨k, a, c, Subtype.ext hk⟩

private theorem preservesColimit_evalFunctor_inr {J : Type u} [SmallCategory J]
    [IsFiltered J] (F : J ⥤ DoublyMarkedSSet.{u}) (b : Bool) :
    PreservesColimit F (evalFunctor.{u} (.inr b)) := by
  refine preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F) ?_
  let G := evalFunctor.{u} (.inr b)
  let descFun (s : Cocone (F ⋙ G)) (e : G.obj (colimitCocone F).pt) : s.pt :=
    s.ι.app (filtered_exists_edge_rep F b e).choose
      (filtered_exists_edge_rep F b e).choose_spec.choose
  have hdesc (s : Cocone (F ⋙ G)) (j : J) (e₀ : G.obj (F.obj j)) :
      descFun s (G.map ((colimitCocone F).ι.app j) e₀) = s.ι.app j e₀ := by
    set e := G.map ((colimitCocone F).ι.app j) e₀
    obtain ⟨k, a, c, hk⟩ := filtered_edge_rep_eq F b
      (filtered_exists_edge_rep F b e).choose_spec.choose e₀
      (filtered_exists_edge_rep F b e).choose_spec.choose_spec
    have h1 := ConcreteCategory.congr_hom (s.w a)
      (filtered_exists_edge_rep F b e).choose_spec.choose
    have h2 := ConcreteCategory.congr_hom (s.w c) e₀
    exact h1.symm.trans ((congrArg (s.ι.app k) hk).trans h2)
  refine IsColimit.mk (fun s ↦ TypeCat.ofHom (descFun s))
    (fun s j ↦ ConcreteCategory.hom_ext _ _ fun e₀ ↦ hdesc s j e₀)
    (fun s m hm ↦ ConcreteCategory.hom_ext _ _ fun e ↦ ?_)
  obtain ⟨j, e₀, rfl⟩ := filtered_exists_edge_rep F b e
  exact (ConcreteCategory.congr_hom (hm j) e₀).trans (hdesc s j e₀).symm

attribute [local instance] Cardinal.fact_isRegular_aleph0

instance isCardinalLocallyPresentable_aleph0 :
    IsCardinalLocallyPresentable DoublyMarkedSSet.{u} Cardinal.aleph0.{u} := by
  have hacc (i : ℕ ⊕ Bool) : (evalFunctor.{u} i).IsCardinalAccessible Cardinal.aleph0.{u} := by
    cases i with
    | inl n =>
      refine ⟨fun J _ hJ ↦ ?_⟩
      change PreservesColimitsOfShape J (forget ⋙ (evaluation _ _).obj (op ⦋n⦌))
      infer_instance
    | inr b =>
      refine ⟨fun J _ hJ ↦ ⟨fun {F} ↦ ?_⟩⟩
      have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
      exact preservesColimit_evalFunctor_inr F b
  refine isCardinalLocallyPresentable_of_isCorepresentable Cardinal.aleph0.{u} evalFunctor.{u}
    (fun {X Y} f g h ↦ hom_ext ?_) (fun {X Y} f hf ↦ ?_)
  · ext n x
    exact h (.inl n.unop.len) x
  · have hobj : IsIso f.hom := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      exact hf (.inl n.unop.len)
    refine ⟨⟨inv f.hom, fun {e} he ↦ ?_, fun {e} he ↦ ?_⟩,
      hom_ext (IsIso.hom_inv_id f.hom), hom_ext (IsIso.inv_hom_id f.hom)⟩
    · obtain ⟨⟨e', he'⟩, h'⟩ := (hf (.inr false)).2 ⟨e, he⟩
      have h1 : e' ≫ f.hom = e := congrArg Subtype.val h'
      have h2 : e ≫ inv f.hom = e' := by rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rwa [h2]
    · obtain ⟨⟨e', he'⟩, h'⟩ := (hf (.inr true)).2 ⟨e, he⟩
      have h1 : e' ≫ f.hom = e := congrArg Subtype.val h'
      have h2 : e ≫ inv f.hom = e' := by rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rwa [h2]

instance : IsLocallyPresentable.{u} DoublyMarkedSSet.{u} :=
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

end DoublyMarkedSSet

/-! ### Doubly marked simplicial sets over a base -/

/-- The category of doubly marked simplicial sets over a simplicial set `S`. -/
abbrev DoublyMarkedOver (S : SSet.{u}) : Type (u + 1) :=
  Over (DoublyMarkedSSet.sharpSharp.obj S)

namespace DoublyMarkedOver

variable {S : SSet.{u}}

/-- The underlying map `X.left.obj ⟶ S` to the base simplicial set `S`. -/
abbrev baseMap (X : DoublyMarkedOver S) : X.left.obj ⟶ S := X.hom.hom

theorem baseMap_comp {X Y : DoublyMarkedOver S} (f : X ⟶ Y) :
    f.left.hom ≫ Y.baseMap = X.baseMap :=
  congrArg DoublyMarkedSSet.Hom.hom (Over.w f)

/-- A morphism in `DoublyMarkedOver S` is determined by its underlying map of simplicial sets. -/
theorem hom_ext {X Y : DoublyMarkedOver S} {f g : X ⟶ Y} (h : f.left.hom = g.left.hom) :
    f = g :=
  Over.OverMorphism.ext (DoublyMarkedSSet.hom_ext h)

/-- Construct a morphism in `DoublyMarkedOver S`. -/
def homMk {X Y : DoublyMarkedOver S} (f : X.left.obj ⟶ Y.left.obj)
    (hw : f ≫ Y.baseMap = X.baseMap)
    (hc : ∀ {e}, e ∈ X.left.cart → e ≫ f ∈ Y.left.cart)
    (hcc : ∀ {e}, e ∈ X.left.cocart → e ≫ f ∈ Y.left.cocart) : X ⟶ Y :=
  Over.homMk ⟨f, hc, hcc⟩ (DoublyMarkedSSet.hom_ext hw)

instance isLocallyPresentable (S : SSet.{u}) : IsLocallyPresentable.{u} (DoublyMarkedOver S) :=
  HigherToposTheory.EnrichedModel.FilteredResolution.isLocallyPresentable_over'
    (DoublyMarkedSSet.sharpSharp.obj S)

variable (S) in
/-- The underlying simplicial set functor `DoublyMarkedOver S ⥤ SSet`. -/
abbrev underlying : DoublyMarkedOver S ⥤ SSet.{u} :=
  Over.forget (DoublyMarkedSSet.sharpSharp.obj S) ⋙ DoublyMarkedSSet.forget

instance underlying_isLeftAdjoint (S : SSet.{u}) : (underlying S).IsLeftAdjoint := by
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := DoublyMarkedSSet.{u})
  have : HasFiniteLimits DoublyMarkedSSet.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have := (Over.forgetAdjStar (DoublyMarkedSSet.sharpSharp.obj S)).isLeftAdjoint
  infer_instance

/-! ### Cofibrations -/

variable (S) in
/-- The cofibrations of `DoublyMarkedOver S` are the morphisms whose underlying map of simplicial
sets is a monomorphism. -/
def cofibrations : MorphismProperty (DoublyMarkedOver S) :=
  fun _ _ f ↦ Mono f.left.hom

private def cofGenDom (k : ULift.{u} (ℕ ⊕ Bool)) : DoublyMarkedSSet.{u} :=
  match k.down with
  | .inl n => DoublyMarkedSSet.flatFlat.obj (boundary.{u} n)
  | .inr _ => DoublyMarkedSSet.flatFlat.obj Δ[1]

private def cofGenCod (k : ULift.{u} (ℕ ⊕ Bool)) : DoublyMarkedSSet.{u} :=
  match k.down with
  | .inl n => DoublyMarkedSSet.flatFlat.obj Δ[n]
  | .inr false => DoublyMarkedSSet.cartEdge
  | .inr true => DoublyMarkedSSet.cocartEdge

private def cofGenHom (k : ULift.{u} (ℕ ⊕ Bool)) : cofGenDom.{u} k ⟶ cofGenCod.{u} k :=
  match k with
  | ⟨.inl n⟩ => DoublyMarkedSSet.flatFlat.map (boundary.{u} n).ι
  | ⟨.inr false⟩ => ⟨𝟙 Δ[1], fun _ ↦ trivial, fun h ↦ h⟩
  | ⟨.inr true⟩ => ⟨𝟙 Δ[1], fun h ↦ h, fun _ ↦ trivial⟩

private abbrev cofibrationGeneratorsBase : MorphismProperty DoublyMarkedSSet.{u} :=
  MorphismProperty.ofHoms cofGenHom.{u}

private instance : IsSmall.{u} cofibrationGeneratorsBase.{u} :=
  MorphismProperty.isSmall_ofHoms.{u} cofGenHom.{u}

private theorem hasLiftingProperty_of_left {A B X Y : DoublyMarkedOver S} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty i.left p.left) : HasLiftingProperty i p := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq f.left i.left p.left g.left := ⟨congrArg CommaMorphism.left sq.w⟩
  have hw : sq'.lift ≫ X.hom = B.hom := by
    rw [← Over.w p, sq'.fac_right_assoc, Over.w g]
  exact ⟨⟨⟨Over.homMk sq'.lift hw, Over.OverMorphism.ext sq'.fac_left,
    Over.OverMorphism.ext sq'.fac_right⟩⟩⟩

private theorem rlp_inverseImage_forget_iff (G : MorphismProperty DoublyMarkedSSet.{u})
    {X Y : DoublyMarkedOver S} (p : X ⟶ Y) :
    (G.inverseImage (Over.forget (DoublyMarkedSSet.sharpSharp.obj S))).rlp p ↔ G.rlp p.left := by
  refine ⟨fun h A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩,
    fun h A B i hi ↦ hasLiftingProperty_of_left i p (h i.left hi)⟩
  let A' : DoublyMarkedOver S := Over.mk ((i ≫ g) ≫ Y.hom)
  let B' : DoublyMarkedOver S := Over.mk (g ≫ Y.hom)
  let i' : A' ⟶ B' := Over.homMk i rfl
  have := h i' hi
  have w : f ≫ X.hom = (i ≫ g) ≫ Y.hom := by
    rw [← Over.w p, reassoc_of% sq.w, Category.assoc]
  have sq' : CommSq (Over.homMk f w : A' ⟶ X) i' p (Over.homMk g rfl : B' ⟶ Y) :=
    ⟨Over.OverMorphism.ext sq.w⟩
  exact ⟨⟨⟨sq'.lift.left, congrArg CommaMorphism.left sq'.fac_left,
    congrArg CommaMorphism.left sq'.fac_right⟩⟩⟩

private theorem isSmall_inverseImage_forget (G : MorphismProperty DoublyMarkedSSet.{u})
    [IsSmall.{u} G] :
    IsSmall.{u} (G.inverseImage (Over.forget (DoublyMarkedSSet.sharpSharp.obj S))) := by
  let F (a : (G.inverseImage (Over.forget (DoublyMarkedSSet.sharpSharp.obj S))).toSet) :
      Σ g : G.toSet, (g.1.right.obj ⟶ S) :=
    ⟨⟨Arrow.mk a.1.hom.left, a.2⟩, baseMap a.1.right⟩
  refine ⟨small_of_injective (f := F) ?_⟩
  rintro ⟨⟨⟨X, ⟨⟨⟩⟩, x⟩, ⟨Y, ⟨⟨⟩⟩, y⟩, f⟩, hf⟩ ⟨⟨⟨X', ⟨⟨⟩⟩, x'⟩, ⟨Y', ⟨⟨⟩⟩, y'⟩, f'⟩, hf'⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  have h₃ : (⟨X, Y, f.left⟩ : Arrow DoublyMarkedSSet.{u}) = ⟨X', Y', f'.left⟩ :=
    congrArg Subtype.val h₁
  obtain ⟨rfl, rfl, h₄⟩ := Comma.mk.inj h₃
  obtain rfl : y = y' := DoublyMarkedSSet.hom_ext (eq_of_heq h₂)
  have h₅ : f.left = f'.left := eq_of_heq h₄
  obtain rfl : x = x' := (Over.w f).symm.trans ((congrArg (· ≫ y) h₅).trans (Over.w f'))
  obtain rfl : f = f' := Over.OverMorphism.ext h₅
  rfl

/-- The cofibrations of `DoublyMarkedOver S` are generated under weak saturation by a small set. -/
theorem exists_cofibrations_eq_weakSaturation (S : SSet.{u}) :
    ∃ (I : MorphismProperty (DoublyMarkedOver S)) (_ : IsSmall.{u} I),
      cofibrations S = weakSaturation.{u} I := by
  let I := cofibrationGeneratorsBase.{u}.inverseImage (Over.forget (DoublyMarkedSSet.sharpSharp.obj S))
  have : IsSmall.{u} I := isSmall_inverseImage_forget cofibrationGeneratorsBase.{u}
  refine ⟨I, this, le_antisymm ?_ ?_⟩
  · rw [HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    intro X Y f hf A B p hp
    have hp' : cofibrationGeneratorsBase.{u}.rlp p.left :=
      (rlp_inverseImage_forget_iff cofibrationGeneratorsBase.{u} p).1 hp
    have htriv : (monomorphisms SSet.{u}).rlp p.left.hom := by
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      have hli : HasLiftingProperty (cofGenHom.{u} (ULift.up (.inl n))) p.left :=
        hp' _ (MorphismProperty.ofHoms.mk (f := cofGenHom.{u}) (ULift.up (.inl n)))
      exact (DoublyMarkedSSet.flatFlatForgetAdjunction.hasLiftingProperty_iff _ p.left).1 hli
    have hcart : ∀ e : (Δ[1] : SSet.{u}) ⟶ A.left.obj,
        e ≫ p.left.hom ∈ B.left.cart → e ∈ A.left.cart := by
      intro e he
      have : HasLiftingProperty (cofGenHom.{u} (ULift.up (.inr false))) p.left :=
        hp' _ (MorphismProperty.ofHoms.mk (f := cofGenHom.{u}) (ULift.up (.inr false)))
      let top : cofGenDom.{u} (ULift.up (.inr false)) ⟶ A.left :=
        ⟨e,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ e ∈ A.left.cart
            rw [SSet.const_comp]
            exact A.left.const_mem_cart _,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ e ∈ A.left.cocart
            rw [SSet.const_comp]
            exact A.left.const_mem_cocart _⟩
      let bot : cofGenCod.{u} (ULift.up (.inr false)) ⟶ B.left :=
        ⟨e ≫ p.left.hom, fun _ ↦ DoublyMarkedSSet.comp_mem_of_const_mem B.left.const_mem_cart he _,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ (e ≫ p.left.hom) ∈ B.left.cocart
            rw [SSet.const_comp]
            exact B.left.const_mem_cocart _⟩
      have sq : CommSq top (cofGenHom.{u} (ULift.up (.inr false))) p.left bot :=
        ⟨DoublyMarkedSSet.hom_ext (Category.id_comp _).symm⟩
      let lh : (Δ[1] : SSet.{u}) ⟶ A.left.obj := sq.lift.hom
      have hl : lh = e :=
        (Category.id_comp _).symm.trans (congrArg DoublyMarkedSSet.Hom.hom sq.fac_left)
      have hmem : 𝟙 (Δ[1] : SSet.{u}) ≫ lh ∈ A.left.cart := sq.lift.map_mem_cart trivial
      rwa [Category.id_comp, hl] at hmem
    have hcocart : ∀ e : (Δ[1] : SSet.{u}) ⟶ A.left.obj,
        e ≫ p.left.hom ∈ B.left.cocart → e ∈ A.left.cocart := by
      intro e he
      have : HasLiftingProperty (cofGenHom.{u} (ULift.up (.inr true))) p.left :=
        hp' _ (MorphismProperty.ofHoms.mk (f := cofGenHom.{u}) (ULift.up (.inr true)))
      let top : cofGenDom.{u} (ULift.up (.inr true)) ⟶ A.left :=
        ⟨e,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ e ∈ A.left.cart
            rw [SSet.const_comp]
            exact A.left.const_mem_cart _,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ e ∈ A.left.cocart
            rw [SSet.const_comp]
            exact A.left.const_mem_cocart _⟩
      let bot : cofGenCod.{u} (ULift.up (.inr true)) ⟶ B.left :=
        ⟨e ≫ p.left.hom,
          by
            rintro _ ⟨x, rfl⟩
            change SSet.const x ≫ (e ≫ p.left.hom) ∈ B.left.cart
            rw [SSet.const_comp]
            exact B.left.const_mem_cart _,
          fun _ ↦ DoublyMarkedSSet.comp_mem_of_const_mem B.left.const_mem_cocart he _⟩
      have sq : CommSq top (cofGenHom.{u} (ULift.up (.inr true))) p.left bot :=
        ⟨DoublyMarkedSSet.hom_ext (Category.id_comp _).symm⟩
      let lh : (Δ[1] : SSet.{u}) ⟶ A.left.obj := sq.lift.hom
      have hl : lh = e :=
        (Category.id_comp _).symm.trans (congrArg DoublyMarkedSSet.Hom.hom sq.fac_left)
      have hmem : 𝟙 (Δ[1] : SSet.{u}) ≫ lh ∈ A.left.cocart := sq.lift.map_mem_cocart trivial
      rwa [Category.id_comp, hl] at hmem
    refine ⟨fun {a b} sq ↦ ?_⟩
    have := htriv f.left.hom hf
    have sq' : CommSq a.left.hom f.left.hom p.left.hom b.left.hom :=
      ⟨congrArg (fun k ↦ k.left.hom) sq.w⟩
    refine ⟨⟨⟨homMk sq'.lift (by
        rw [← baseMap_comp p, sq'.fac_right_assoc, baseMap_comp b])
      (fun {e} he ↦ hcart (e ≫ sq'.lift) (by
        rw [Category.assoc, sq'.fac_right]; exact b.left.map_mem_cart he))
      (fun {e} he ↦ hcocart (e ≫ sq'.lift) (by
        rw [Category.assoc, sq'.fac_right]; exact b.left.map_mem_cocart he)),
      hom_ext sq'.fac_left, hom_ext sq'.fac_right⟩⟩⟩
  · have hc : cofibrations S = (monomorphisms SSet.{u}).inverseImage (underlying S) := rfl
    have : HigherToposTheory.IsWeaklySaturated.{u} (cofibrations S) := hc ▸
      HigherToposTheory.isWeaklySaturated_inverseImage (Adjunction.ofIsLeftAdjoint (underlying S)) _
    refine HigherToposTheory.weakSaturation_le ?_
    intro X Y f hf
    change cofibrationGeneratorsBase.{u} f.left at hf
    have hmono : ∀ {A B : DoublyMarkedSSet.{u}} (g : A ⟶ B),
        cofibrationGeneratorsBase.{u} g → Mono g.hom := by
      rintro _ _ _ ⟨⟨k⟩⟩
      cases k with
      | inl n => exact inferInstanceAs (Mono (boundary.{u} n).ι)
      | inr b => cases b <;> exact inferInstanceAs (Mono (𝟙 (Δ[1] : SSet.{u})))
    exact hmono f.left hf

/-- Every object of `DoublyMarkedOver S` is cofibrant. -/
theorem cofibrations_initial [HasInitial (DoublyMarkedOver S)] (X : DoublyMarkedOver S) :
    cofibrations S (initial.to X) := by
  have h := (initialIsInitial (C := DoublyMarkedOver S)).isInitialObj (underlying S) _
  change Mono ((underlying S).map (initial.to X))
  rw [h.hom_ext ((underlying S).map (initial.to X))
    ((h.uniqueUpToIso initialIsInitial).hom ≫ initial.to _)]
  infer_instance

end DoublyMarkedOver

end HigherAlgebra.BiCartesian
