module

public import HigherAlgebra.Operad.TensorChoices
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.HomotopyCategoryFiber
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Tensor products on the homotopy category of a symmetric monoidal ∞-category

Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration that is an ∞-operad, that is, a symmetric monoidal
∞-category. Let `C` be its fiber over `⟨1⟩`. Choose a unit `e` and a tensor product
`T : C ⊗ C ⟶ C` as in `IsTensorChoice`. We prove that the homotopy category of `C` has a symmetric
monoidal structure with unit `e` and with the tensor product induced by `T`
(`exists_symmetricCategory_homotopyCategory`). The structure isomorphisms are described by equations
in the homotopy category of `X`.

The homotopy category of `X` is a symmetric monoidal fibration over the category of finite pointed
sets. The classes of the chosen coCartesian edges are coCartesian maps of this fibration, so they
present the values of `T` as tensor products and `e` as a unit object. The general result for such
fibrations gives the structure together with a pairing of operations, and the equations follow from
the properties of the pairing.
-/

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open HigherAlgebra.FinitePointed (collapse)
open HigherToposTheory (IsCocartesianFibration)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

/-- The edges of a family of coCartesian edges. -/
theorem exists_isCocartesianLift
    {A : SSet.{u}} {M N : FinitePointed.{u}} {f : M ⟶ N} {K : A ⊗ Δ[1] ⟶ X}
    (hK : IsCocartesianFamily p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) K) {g₀ g₁ : A ⟶ X}
    (h₀ : ι₀ ≫ K = g₀) (h₁ : ι₁ ≫ K = g₁) (c : A _⦋0⦌) :
    ∃ d : Edge (g₀.app (op ⦋0⦌) c) (g₁.app (op ⦋0⦌) c),
      SSet.yonedaEquiv.symm d.edge = lift (SSet.const c) (𝟙 _) ≫ K ∧ IsCocartesianLift p d f := by
  obtain ⟨d, hd⟩ := exists_edge_of_cylinder K h₀ h₁ c
  exact ⟨d, hd, edgeOver_of_cylinder hK.comp_eq hd, by rw [hd]; exact hK.isCocartesianEdge c⟩

open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda) in
/-- The edges of a homotopy `K` from `g₀` to `g₁` form commutative squares in the homotopy
category. The edges `d` and `d'` are given by equations. -/
theorem homMk_map_comp_homMk_of_cylinder {A : SSet.{u}} (K : A ⊗ Δ[1] ⟶ X) {g₀ g₁ : A ⟶ X}
    (h₀ : ι₀ ≫ K = g₀) (h₁ : ι₁ ≫ K = g₁) {a a' : A _⦋0⦌} (h : Edge a a')
    {d : Edge (g₀.app (op ⦋0⦌) a) (g₁.app (op ⦋0⦌) a)}
    {d' : Edge (g₀.app (op ⦋0⦌) a') (g₁.app (op ⦋0⦌) a')}
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ K)
    (hd' : SSet.yonedaEquiv.symm d'.edge = lift (SSet.const a') (𝟙 _) ≫ K) :
    homMk (h.map g₀) ≫ homMk d' = homMk d ≫ homMk (h.map g₁) := by
  let H : SSet.Homotopy g₀ g₁ :=
    { h := K
      h₀ := h₀
      h₁ := h₁
      rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  obtain rfl : d = homEdge H a :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hd.trans (homEdge_yoneda H a).symm))
  obtain rfl : d' = homEdge H a' :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hd'.trans (homEdge_yoneda H a').symm))
  exact homEdge_naturality H h

/-- The morphism `f` of the homotopy category is the class of the edge that the homotopy `G` gives
at the object `a`. -/
@[expose] public def IsComponent {A : SSet.{u}} (G : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌)
    {v w : X.HomotopyCategory} (f : v ⟶ w) : Prop :=
  ∃ d : Edge (HomotopyCategory.objEquiv v) (HomotopyCategory.objEquiv w),
    SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ G ∧ homMk d = f

/-- A component does not change if the target is replaced by an equal object. -/
theorem IsComponent.of_eqToHom {H A : SSet.{u}} {U : H ⟶ X} {G : A ⊗ Δ[1] ⟶ X} {a : A _⦋0⦌}
    {v : X.HomotopyCategory} {o o' : H.HomotopyCategory} {f : v ⟶ (mapHomotopyCategory U).obj o'}
    {g : v ⟶ (mapHomotopyCategory U).obj o} (hg : IsComponent G a g)
    (h : ∃ h : o' = o, f ≫ (mapHomotopyCategory U).map (eqToHom h) = g) : IsComponent G a f := by
  obtain ⟨rfl, rfl⟩ := h
  simpa using hg

/-- Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and `C` its fiber over `⟨1⟩`. Let `e`
be an object of `C` and `T : C ⊗ C ⟶ C` a functor that are computed by coCartesian edges as the
tensor product of no factors and of two factors. Then the homotopy category of `C` has a symmetric
monoidal structure with unit `e` whose tensor product is induced by `T`.

The structure isomorphisms are given by equations in the homotopy category of `X`. The object
`v x y` over `⟨2⟩` stands for the list of `x` and `y`, with the morphisms `k₁` and `k₂` to its
entries and the morphism `m` to the tensor product. The object `z` over `⟨0⟩` stands for the empty
list, with the morphism `n` to the unit. These morphisms are the classes of the given coCartesian
edges. -/
public theorem exists_symmetricCategory_homotopyCategory [X.Quasicategory]
    (hp : IsCocartesianFibration p) (h : IsInfinityOperad p)
    {e : (Δ[0] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1)}
    {T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1)}
    {x₀ : ULift.{u} (Fin 0) → ((Δ[0] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1))}
    {K₀ : ULift.{u} (Fin 0) → ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)} {H₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h₀ : IsTensorChoice p (FinitePointed.obj 0) x₀ K₀ H₀) (he : ι₁ ≫ H₀ = e ≫ nerveFiberι p _)
    {K : ULift.{u} (Fin 2) → ((nerveFiber p (FinitePointed.obj 1) ⊗
      nerveFiber p (FinitePointed.obj 1)) ⊗ Δ[1] ⟶ X)}
    {H : (nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1)) ⊗ Δ[1] ⟶ X}
    (h₂ : IsTensorChoice p (FinitePointed.obj 2) (fun i ↦ ![fst _ _, snd _ _] i.down) K H)
    (hT : ι₁ ≫ H = T ≫ nerveFiberι p _) :
    ∃ (_ : MonoidalCategory (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory)
      (_ : SymmetricCategory (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory),
        𝟙_ _ = HomotopyCategory.mk (SSet.yonedaEquiv e) ∧
        tensor (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory =
          Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T ∧
        let ι : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory ⥤ X.HomotopyCategory :=
          mapHomotopyCategory (nerveFiberι p _)
        ∃ (z : X.HomotopyCategory) (n : z ⟶ ι.obj (𝟙_ _))
          (v : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory →
            (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory → X.HomotopyCategory)
          (k₁ : ∀ x y, v x y ⟶ ι.obj x) (k₂ : ∀ x y, v x y ⟶ ι.obj y)
          (m : ∀ x y, v x y ⟶ ι.obj (x ⊗ y)),
          IsComponent H₀ (SSet.yonedaEquiv (𝟙 _)) n ∧
          (∀ x y : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌,
            IsComponent (K ⟨0⟩) (x, y) (k₁ (.mk x) (.mk y)) ∧
            IsComponent (K ⟨1⟩) (x, y) (k₂ (.mk x) (.mk y)) ∧
            IsComponent H (x, y) (m (.mk x) (.mk y))) ∧
          (∀ x y (s : v x y ⟶ v y x), s ≫ k₁ y x = k₂ x y → s ≫ k₂ y x = k₁ x y →
            m x y ≫ ι.map (β_ x y).hom = s ≫ m y x) ∧
          (∀ x (t : ι.obj x ⟶ z) (s : ι.obj x ⟶ v (𝟙_ _) x), s ≫ k₁ _ x = t ≫ n →
            s ≫ k₂ _ x = 𝟙 _ → s ≫ m _ x ≫ ι.map (λ_ x).hom = 𝟙 _) ∧
          (∀ x (t : ι.obj x ⟶ z) (s : ι.obj x ⟶ v x (𝟙_ _)), s ≫ k₁ x _ = 𝟙 _ →
            s ≫ k₂ x _ = t ≫ n → s ≫ m x _ ≫ ι.map (ρ_ x).hom = 𝟙 _) ∧
          ∀ x y z w (a : w ⟶ v x y) (b : w ⟶ v (x ⊗ y) z) (c : w ⟶ v y z) (d : w ⟶ v x (y ⊗ z)),
            b ≫ k₁ _ z = a ≫ m x y → d ≫ k₂ x _ = c ≫ m y z → d ≫ k₁ x _ = a ≫ k₁ x y →
            c ≫ k₁ y z = a ≫ k₂ x y → c ≫ k₂ y z = b ≫ k₂ _ z →
              b ≫ m _ z ≫ ι.map (α_ x y z).hom = d ≫ m x _ := by
  let C := nerveFiber p (FinitePointed.obj 1)
  let ι : C.HomotopyCategory ⥤ X.HomotopyCategory := mapHomotopyCategory (nerveFiberι p _)
  have h₁' : ι₁ ≫ K ⟨0⟩ = fst C C ≫ nerveFiberι p _ := h₂.ι₁_comp ⟨0⟩
  have h₂' : ι₁ ≫ K ⟨1⟩ = snd C C ≫ nerveFiberι p _ := h₂.ι₁_comp ⟨1⟩
  choose d₁ e₁ c₁ using exists_isCocartesianLift (h₂.isCocartesianFamily_ρ ⟨0⟩) (h₂.ι₀_comp ⟨0⟩) h₁'
  choose d₂ e₂ c₂ using exists_isCocartesianLift (h₂.isCocartesianFamily_ρ ⟨1⟩) (h₂.ι₀_comp ⟨1⟩) h₂'
  choose d e₀ c using exists_isCocartesianLift h₂.isCocartesianFamily rfl hT
  let v (x y : C.HomotopyCategory) : (C ⊗ C) _⦋0⦌ :=
    (HomotopyCategory.objEquiv x, HomotopyCategory.objEquiv y)
  obtain ⟨z, n, cn, en⟩ : ∃ (z : X.HomotopyCategory)
      (n : z ⟶ ι.obj (HomotopyCategory.mk (SSet.yonedaEquiv e))),
      (homotopyCategoryToBase p).IsStronglyCocartesian (collapse (FinitePointed.obj 0)) n ∧
        IsComponent H₀ (SSet.yonedaEquiv (𝟙 _)) n := by
    have hen : e.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv e := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    have hc : FinitePointed.toOne (FinitePointed.obj 0) = collapse (FinitePointed.obj 0) := by
      refine FinitePointed.hom_ext ?_
      rintro (_ | i)
      · rfl
      · exact i.down.elim0
    obtain ⟨n, en, cn⟩ := exists_isCocartesianLift h₀.isCocartesianFamily rfl he
      (SSet.yonedaEquiv (𝟙 _))
    rw [← hen, ← hc]
    exact ⟨_, homMk n, cn.isStronglyCocartesian_homMk, n, en, rfl⟩
  let D : TensorData (homotopyCategoryToBase p) ι (fun x y ↦
      (Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T).obj (x, y))
      (HomotopyCategory.mk (SSet.yonedaEquiv e)) :=
    { sum := fun x y ↦ HomotopyCategory.mk ((ι₀ ≫ H).app (op ⦋0⦌) (v x y))
      fst := fun x y ↦ homMk (d₁ (v x y))
      snd := fun x y ↦ homMk (d₂ (v x y))
      mul := fun x y ↦ homMk (d (v x y))
      isStronglyCocartesian_fst := fun x y ↦ (c₁ _).isStronglyCocartesian_homMk
      isStronglyCocartesian_snd := fun x y ↦ (c₂ _).isStronglyCocartesian_homMk
      isStronglyCocartesian_mul := fun x y ↦ (c _).isStronglyCocartesian_homMk
      empty := z
      one := n
      isStronglyCocartesian_one := cn }
  obtain ⟨mo, sy, m, hT', hu, hm⟩ :=
    (h.isSymmetricMonoidalFibration hp).exists_symmetricCategory_of_functor
      (isFiberInclusion_mapHomotopyCategory (IsPullback.of_hasPullback p _)) D
      fun {x y x' y'} f g ↦ by
        obtain ⟨κ, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        obtain ⟨μ, rfl⟩ := exists_edge_of_homotopyCategory_hom g
        let l : Edge (X := C ⊗ C) (v x y) (v x' y') := κ.tensor μ
        refine ⟨homMk (l.map (ι₀ ≫ H)),
          homMk_map_comp_homMk_of_cylinder (K ⟨0⟩) (h₂.ι₀_comp ⟨0⟩) h₁' l (e₁ _) (e₁ _),
          homMk_map_comp_homMk_of_cylinder (K ⟨1⟩) (h₂.ι₀_comp ⟨1⟩) h₂' l (e₂ _) (e₂ _),
          (homMk_map_comp_homMk_of_cylinder H rfl hT l (e₀ _) (e₀ _)).trans ?_⟩
        refine congrArg (homMk (d (v x y)) ≫ ·) ?_
        exact (congrArg (fun m ↦ ι.map ((mapHomotopyCategory T).map m))
          (Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk
            κ.toTruncated μ.toTruncated)).symm
  have dj := D.areDisjoint
  refine ⟨mo, sy, hu.choose, hT', z, m.unit z, D.sum, D.fst, D.snd,
    fun x y ↦ m.pair (D.fst x y) (D.snd x y) (dj x y), en.of_eqToHom hu,
    fun x y ↦ ⟨⟨_, e₁ _, rfl⟩, ⟨_, e₂ _, rfl⟩, .of_eqToHom ⟨_, e₀ (x, y), rfl⟩ (hm _ _)⟩,
    fun x y s h₁ h₂ ↦ ?_, fun x t s h₁ h₂ ↦ ?_, fun x t s h₁ h₂ ↦ ?_,
    fun x y z' w a b c' d' h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  · obtain ⟨_, k⟩ := m.exists_comp_pair_eq s (dj y x) h₁ h₂
    exact (m.pair_braiding _).trans k.symm
  · obtain ⟨_, k⟩ := m.exists_comp_pair_eq s (dj _ x) (h₁.trans (m.comp_unit t)) h₂
    rw [reassoc_of% k, m.unit_pair_leftUnitor]
  · obtain ⟨_, k⟩ := m.exists_comp_pair_eq s (dj x _) h₁ (h₂.trans (m.comp_unit t))
    rw [reassoc_of% k, m.pair_unit_rightUnitor]
  · obtain ⟨h₆, k₁⟩ := m.exists_comp_pair_eq a (dj x y) rfl rfl
    obtain ⟨h₇, k₂⟩ := m.exists_comp_pair_eq c' (dj y z') h₄ h₅
    obtain ⟨_, k₃⟩ := m.exists_comp_pair_eq b (dj _ z') (h₁.trans k₁) rfl
    obtain ⟨_, k₄⟩ := m.exists_comp_pair_eq d' (dj x _) h₃ (h₂.trans k₂)
    rw [reassoc_of% k₃, k₄, m.pair_associator h₆ h₇]

end HigherAlgebra.Operad
