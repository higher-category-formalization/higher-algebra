module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.Cartesian.TotalTensorProduct
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
import HigherAlgebra.Limits.ProductsOfComponents
import HigherAlgebra.Operad.Cartesian.WeakCartesianHomotopyCategory
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Quasicategory.TransportFamilies
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The tensor product of all components is a weak Cartesian structure

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category. The functor `T` takes the tensor product
of all components of an object of `X`, with values in the fiber over `⟨1⟩`. If the unit is final,
then `T` is defined on all maps of `X` and inverts the coCartesian maps over active maps
(`IsTotalTensorProduct.isIso_map`). If `p` is Cartesian, then `T` is a weak Cartesian structure
(`IsTotalTensorProduct.isWeakCartesianStructure`), and its restriction to the fiber over `⟨1⟩` is
isomorphic to the identity (`IsTotalTensorProduct.nonempty_iso`).
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategories
  HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (AreHomotopic IsCartesianEdge IsCocartesianEdge IsCocartesianFibration
  natTransHom nerveEdge nerveNatTransCylinder)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {T : X ⟶ nerveFiber p (.obj 1)} {R : X ⟶ X} {K : SSet.Homotopy R (𝟙 X)}
  {L : SSet.Homotopy R (T ≫ nerveFiberι p _)}

/-- The components of `L` are coCartesian in the homotopy category. -/
theorem IsTotalTensorProduct.isStronglyCocartesian_homMk (hT : IsTotalTensorProduct p T K L)
    (y : X _⦋0⦌) : (homotopyCategoryToBase p).IsStronglyCocartesian
      (adjoinLastToOne.app ((homotopyCategoryToBase p).obj (.mk y))) (homMk (homEdge L y)) := by
  have hN : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ _ := homotopyCategoryToBase_obj_eq_iff.1 rfl
  refine IsCocartesianLift.isStronglyCocartesian_homMk ⟨?_, hT.isCocartesianEdge y⟩
  refine (symm_edge_comp_eq_nerveEdge_iff (homEdge L y) (adjoinLastToOne.app _)).1 ?_
  rw [homEdge_yoneda, Category.assoc, hT.tensorProduct_comp]
  exact lift_const_whiskerRight_nerveNatTransCylinder _ hN

/-- Suppose that the unit is final. The tensor product of all components inverts each coCartesian
map `k` over `f` such that all components of the source over elements that `f` sends to the
basepoint are units. -/
theorem IsTotalTensorProduct.isIso_map (hT : IsTotalTensorProduct p T K L) (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) {M N : FinitePointed.{u}}
    {f : M ⟶ N} {s t : X.HomotopyCategory} {k : s ⟶ t}
    (hk : (homotopyCategoryToBase p).IsStronglyCocartesian f k)
    {z : ULift.{u} (Fin M.arity) → X.HomotopyCategory} {e : ∀ i, s ⟶ z i}
    (he : ∀ i, (homotopyCategoryToBase p).IsStronglyCocartesian (ρ M i) (e i))
    (hz : ∀ i, f.toFun (some i) = none → IsUnitObject (homotopyCategoryToBase p) (z i)) :
    IsIso ((mapHomotopyCategory T).map k) := by
  let π := homotopyCategoryToBase p
  obtain rfl : π.obj s = M := IsHomLift.domain_eq π f k
  obtain rfl : π.obj t = N := IsHomLift.codomain_eq π f k
  obtain rfl : π.map k = f := by simpa using IsHomLift.fac' π f k
  let μ : mapHomotopyCategory R ⟶ mapHomotopyCategory (T ≫ nerveFiberι p _) :=
    homotopyNatTrans (natTransHom L)
  have hμ (s) : π.IsStronglyCocartesian (adjoinLastToOne.app (π.obj s)) (μ.app s) := by
    induction s using HomotopyCategory.rec with | mk y => ?_
    have : μ.app (.mk y) = homMk (homEdge L y) := natTransComponent_natTransHom L y
    rw [this]
    exact hT.isStronglyCocartesian_homMk y
  have hQ {s t} (g : s ⟶ t) : π.IsHomLift (𝟙 (FinitePointed.obj.{u} 1))
      ((mapHomotopyCategory (T ≫ nerveFiberι p _)).map g) := by
    induction s using HomotopyCategory.rec with | mk x => ?_
    induction t using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ : ∃ e, homMk e = g :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    rw [mapHomotopyCategory_map_homMk]
    exact isHomLift_homMk_iff.2 (edgeOver_map_nerveFiberι (e.map T))
  have h₁ := (h.adjoinsUnit hp hop hT.adjoinUnit_comp hT.isCartesianEdge).isIso_map
    (hop.isSymmetricMonoidalFibration hp) (h.isFinalOverOne hp) hμ hQ he k hk hz
  obtain ⟨θ⟩ := hT.areHomotopic.nonempty_mapHomotopyCategory_iso
  have h₂ : IsIso ((mapHomotopyCategory T ⋙ mapHomotopyCategory (nerveFiberι p _)).map k) := by
    rw [← mapHomotopyCategory_comp_eq_comp]
    exact h₁
  have h₃ : IsIso ((mapHomotopyCategory (nerveFiberι p _ ≫ T)).map
      ((mapHomotopyCategory T).map k)) := by
    rw [mapHomotopyCategory_comp_eq_comp]
    exact inferInstanceAs (IsIso ((mapHomotopyCategory T).map
      ((mapHomotopyCategory T ⋙ mapHomotopyCategory (nerveFiberι p _)).map k)))
  have h₄ := (NatIso.isIso_map_iff θ _).1 h₃
  have hid : mapHomotopyCategory (𝟙 (nerveFiber p (.obj 1))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  rw [hid] at h₄
  exact h₄

/-- The restriction of the total tensor product to the fiber over `⟨1⟩` is isomorphic to the
identity. -/
theorem IsTotalTensorProduct.nonempty_iso (hT : IsTotalTensorProduct p T K L) :
    Nonempty (mapHomotopyCategory (nerveFiberι p _ ≫ T) ≅ 𝟭 _) := by
  obtain ⟨θ⟩ := hT.areHomotopic.nonempty_mapHomotopyCategory_iso
  exact ⟨θ ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))⟩

omit [X.Quasicategory] in
/-- An object of the homotopy category over `⟨1⟩` comes from the fiber. -/
private theorem exists_nerveFiber_obj {s : X.HomotopyCategory}
    (hs : (homotopyCategoryToBase p).obj s = .obj 1) :
    ∃ c : (nerveFiber p (.obj 1)).HomotopyCategory,
      (mapHomotopyCategory (nerveFiberι p _)).obj c = s := by
  induction s using HomotopyCategory.rec with | mk x => ?_
  obtain ⟨c, hc⟩ := exists_nerveFiber_vertex (homotopyCategoryToBase_obj_eq_iff.1 hs)
  exact ⟨.mk c, congrArg HomotopyCategory.mk hc⟩

/-- The total tensor product inverts coCartesian maps over active maps. -/
private theorem IsTotalTensorProduct.isIso_map_of_isActive (hT : IsTotalTensorProduct p T K L)
    (h : HasFinalUnit p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {M N : FinitePointed.{u}} (f : M ⟶ N) {s t : X.HomotopyCategory} (k : s ⟶ t)
    (hf : f.toFun ⁻¹' {none} = {none})
    (hk : (homotopyCategoryToBase p).IsStronglyCocartesian f k) :
    IsIso ((mapHomotopyCategory T).map k) := by
  obtain ⟨z, e, he⟩ := (hop.isSymmetricMonoidalFibration hp).exists_components
    (IsHomLift.domain_eq (homotopyCategoryToBase p) f k)
  refine hT.isIso_map h hp hop hk he fun i hi ↦ ?_
  have : some i ∈ f.toFun ⁻¹' {none} := hi
  rw [hf] at this
  cases this

/-- The total tensor product carries objects with no component to final objects. -/
private theorem IsTotalTensorProduct.exhibitsProduct_zero (hT : IsTotalTensorProduct p T K L)
    (h : HasFinalUnit p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {z : ULift.{u} (Fin 0) → (nerveFiber p (.obj 1)).HomotopyCategory} {s : X.HomotopyCategory}
    (e : ∀ i, (mapHomotopyCategory T).obj s ⟶ z i)
    (hs : (homotopyCategoryToBase p).obj s = .obj 0) : ExhibitsProduct e := by
  obtain ⟨t, k, hk⟩ := (hop.isSymmetricMonoidalFibration hp).exists_isStronglyCocartesian hs
    (toOne (.obj 0))
  obtain ⟨c, rfl⟩ := exists_nerveFiber_obj
    (IsHomLift.codomain_eq (homotopyCategoryToBase p) (toOne (.obj 0)) k)
  have := hT.isIso_map_of_isActive h hp hop _ k (toOne_preimage_none _) hk
  obtain ⟨θ⟩ := hT.nonempty_iso
  rw [mapHomotopyCategory_comp_eq_comp] at θ
  have hc : ExhibitsProduct fun i : ULift.{u} (Fin 0) ↦ (i.down.elim0 : c ⟶ z i) :=
    ExhibitsProduct.empty_iff.2 (by
      induction c using HomotopyCategory.rec with | mk c => ?_
      exact h c ⟨_, k, hk⟩)
  exact hc.of_iso (asIso ((mapHomotopyCategory T).map k) ≪≫ θ.app c) (fun i ↦ i.down.elim0)
    fun i ↦ i.down.elim0

/-- An identity for natural transformations, which follows from their naturality. -/
private theorem map_app_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {P : B ⥤ C} {ι : C ⥤ B} (θ : ι ⋙ P ≅ 𝟭 C) {W : A ⥤ B} {F G : A ⥤ C} (m : W ⟶ F ⋙ ι)
    (k : W ⟶ G ⋙ ι) {b w : A} (a : b ⟶ w) [IsIso (P.map (m.app b))] [IsIso (P.map (m.app w))]
    [IsIso (P.map (k.app w))] [IsIso (P.map (ι.map (G.map a)))] :
    P.map (k.app b) = (asIso (P.map (m.app b)) ≪≫ θ.app (F.obj b)).hom ≫ F.map a ≫
      ((asIso (P.map (m.app w)) ≪≫ θ.app (F.obj w)).symm ≪≫ asIso (P.map (k.app w)) ≪≫
        (asIso (P.map (ι.map (G.map a)))).symm).hom := by
  have h₁ := θ.hom.naturality (F.map a)
  have h₂ := congrArg P.map (m.naturality a)
  have h₃ := congrArg P.map (k.naturality a)
  simp only [Functor.comp_map, Functor.map_comp, Functor.id_map] at h₁ h₂ h₃
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Iso.trans_inv, Iso.app_hom,
    Iso.app_inv, Category.assoc, Functor.comp_obj, Functor.id_obj]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    IsIso.eq_comp_inv, ← h₃]
  refine congrArg (· ≫ _) ((IsIso.eq_comp_inv _).2 (h₂.trans ?_))
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, ← h₁]
  simp

/-- The total tensor product of a Cartesian symmetric monoidal ∞-category carries objects with two
components to the product of the values of the components. -/
private theorem IsTotalTensorProduct.exhibitsProduct_two (hT : IsTotalTensorProduct p T K L)
    (h : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {z : ULift.{u} (Fin 2) → X.HomotopyCategory} {s : X.HomotopyCategory} (e : ∀ i, s ⟶ z i)
    (he : ∀ i, (homotopyCategoryToBase p).IsStronglyCocartesian (ρ (.obj 2) i) (e i)) :
    ExhibitsProduct fun i ↦ (mapHomotopyCategory T).map (e i) := by
  have H := hop.isSymmetricMonoidalFibration hp
  obtain ⟨K', H', T', hK, hT', hb⟩ := h.exists_exhibitsProduct hp hop
  have : (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  obtain ⟨W, k, m, hk, hm⟩ := hK.exists_natTrans hT'
  obtain ⟨θ⟩ := hT.nonempty_iso
  rw [mapHomotopyCategory_comp_eq_comp] at θ
  -- The case of the objects `W(b)`.
  have hW (b) : ExhibitsProduct fun i ↦ (mapHomotopyCategory T).map ((k i).app b) := by
    obtain ⟨w, a, ha, ha', hw⟩ := hb b
    have hm' (b) : IsIso ((mapHomotopyCategory T).map (m.app b)) :=
      hT.isIso_map_of_isActive (h.hasFinalUnit hp hop) hp hop _ _ (toOne_preimage_none _) (hm b)
    have hk' (i) : IsIso ((mapHomotopyCategory T).map ((k i).app (w i))) := by
      refine hT.isIso_map (h.hasFinalUnit hp hop) hp hop (hk i (w i)) (fun j ↦ hk j (w i))
        fun j hj ↦ hw i j ?_
      rintro rfl
      simp [ρ_toFun] at hj
    let i₀ (b) : (mapHomotopyCategory T).obj ((mapHomotopyCategory W).obj b) ≅
        (mapHomotopyCategory T').obj b := asIso ((mapHomotopyCategory T).map (m.app b)) ≪≫ θ.app _
    exact ha.of_iso (i₀ b) (fun i ↦ (i₀ (w i)).symm ≪≫ asIso ((mapHomotopyCategory T).map
      ((k i).app (w i))) ≪≫ (asIso ((mapHomotopyCategory T).map ((mapHomotopyCategory
        (nerveFiberι p _)).map ((mapHomotopyCategory _).map (a i))))).symm) fun i ↦
          map_app_eq θ m (k i) (a i)
  -- Every object with two components is isomorphic to one of the objects `W(b)`.
  choose c hc using fun i ↦ exists_nerveFiber_obj
    (IsHomLift.codomain_eq (homotopyCategoryToBase p) (ρ (.obj 2) i) (e i))
  obtain ⟨b, hb₀, hb₁⟩ : ∃ b : (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)).HomotopyCategory,
      (mapHomotopyCategory (fst _ _)).obj b = c ⟨0⟩ ∧
      (mapHomotopyCategory (snd _ _)).obj b = c ⟨1⟩ :=
    ⟨.mk (HomotopyCategory.objEquiv (c ⟨0⟩), HomotopyCategory.objEquiv (c ⟨1⟩)), rfl, rfl⟩
  have hbz (i) : (mapHomotopyCategory (![fst _ _, snd _ _] i.down) ⋙
      mapHomotopyCategory (nerveFiberι p _)).obj b = z i := by
    rw [← hc i]
    obtain ⟨i⟩ := i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact congrArg (mapHomotopyCategory (nerveFiberι p _)).obj hb₀
    · exact congrArg (mapHomotopyCategory (nerveFiberι p _)).obj hb₁
  obtain rfl := funext hbz
  have hs := IsHomLift.domain_eq (homotopyCategoryToBase p) (ρ (.obj 2) ⟨0⟩) (e ⟨0⟩)
  have hsW := IsHomLift.domain_eq (homotopyCategoryToBase p) (ρ (.obj 2) ⟨0⟩) ((k ⟨0⟩).app b)
  obtain ⟨g, ⟨hg, hge⟩, -⟩ := H.existsUnique_isHomLift (fun i ↦ hk i b) hs hsW (𝟙 _)
    e fun i ↦ by rw [Category.id_comp]; exact (he i).toIsHomLift
  have hg' : (homotopyCategoryToBase p).IsStronglyCocartesian (𝟙 _) g :=
    (H.isStronglyCocartesian_iff (fun i ↦ hk i b) _ g hg).2 fun i ↦ by
      rw [hge, Category.id_comp]
      exact he i
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (homotopyCategoryToBase p)
    (𝟙 (FinitePointed.obj.{u} 2)) g
  refine (hW b).of_iso (asIso ((mapHomotopyCategory T).map g)) (fun i ↦ Iso.refl _) fun i ↦ ?_
  rw [Iso.refl_hom, Category.comp_id, ← hge i, Functor.map_comp]
  rfl

/-- Let `p` be a Cartesian symmetric monoidal ∞-category. The functor that takes the tensor product
of all components is a weak Cartesian structure with values in the fiber over `⟨1⟩`. -/
theorem IsTotalTensorProduct.isWeakCartesianStructure (hT : IsTotalTensorProduct p T K L)
    (h : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    IsWeakCartesianStructure p T := by
  have hu := h.hasFinalUnit hp hop
  refine (isWeakCartesianStructure_iff_homotopyCategory hp hop).2
    ⟨(isOperadMonoid_iff_homotopyCategory hp).2 fun N s z e hs he ↦ ?_,
      fun N s t k hk ↦ hT.isIso_map_of_isActive hu hp hop _ k (toOne_preimage_none _) hk⟩
  exact (hop.isSymmetricMonoidalFibration hp).exhibitsProduct_map
    (fun f _ _ k hf hk ↦ hT.isIso_map_of_isActive hu hp hop f k hf hk)
    (fun _ _ _ hs ↦ hT.exhibitsProduct_zero hu hp hop _ hs)
    (fun _ _ e he ↦ hT.exhibitsProduct_two h hp hop e he) e hs he

end HigherAlgebra.Operad
